# Lean Proofs: design (v1)

Lean Proofs is a **directory** of Solana programs ranked by what is machine-checked about them (§9, the front
page). Two things are pages of it: **Farms**, the app of the reference farm (§9.10 on), and **Bounties**, the proof
bounties that pay for the proofs (§1 to §7; first built under the name Lean Proof Market, which on-chain strings,
signed-record prefixes, file formats and service names keep). From 2026-12-09 until later that day the product was
called Lean Farms; the reference farm, its program `lean_farms` and the Farm Safety Standard keep their names (§9.15).

Protocols pay for proofs. A sponsor freezes an invariant of its Solana program as a Lean statement, escrows SOL or
$LEAN on chain, and anyone who proves the statement gets paid. An automatic checker builds each submitted proof in a
sandbox, re-checks it with Lean's kernel and an independent kernel, and signs the payout only if the proven theorem is
exactly the frozen statement and rests on Lean's three standard axioms alone.

Status, 2026-12-08: built (M1) and integrated: the end-to-end run (§7.5) passes on a local validator (M2: 48 checks)
and on devnet (M3: 50 checks; addresses in `devnet.json`). Not yet: the adversarial review (M4), mainnet (M5). This document is the reference for what was built: the interfaces (account layouts, instruction
encodings, hashes, the checker's formats and API) as they are on `main`. Where the build differs from the first
design, the text below says what was built and why (marked *As built*).

Repository: `Lean-Client/lean-proofs` (before 2026-12-09 `lean-proof-market`, then for a day `lean-farms`; the old names redirect). App: `proofs.leanclient.app` (`farms.leanclient.app` sends there, §9.15). Devnet first; mainnet
later, deployed from a fresh wallet the owner funds.

---

## 0. Decisions at a glance

| Question | Decision |
|---|---|
| Programs | Two small Lean programs (Kit + lean-svm): **market** (bounties, escrow, award, payout) and **treasury** (fee vault, buyback, $LEAN treasury). The market never calls the AMM. |
| Escrow | SOL: lamports held in the bounty account itself, paid out with no call (Kit `moveLamports`). $LEAN: a Token-2022 account owned by the bounty's PDA `["vlt1", bounty]`. |
| Funding and top-ups | Plain transfers to the bounty (SOL) or its vault ($LEAN). No funding instruction: the reward is whatever the escrow holds at payout. |
| Submissions | No submission accounts. `Submit` records a commitment `sha256("lpm-commit-v1" ‖ bounty ‖ payee ‖ sha256(archive))` in the transaction and increments the bounty's counter (its index). The archive is uploaded after the commit, within a reveal window. |
| Winner | First only: the lowest-index submission that passes, once every lower index is resolved. No partial payouts; one invariant per bounty. |
| Checker's power on chain | `Award` requires the checker key in force as a transaction signer; the signature covers the exact (bounty, index, commitment, payee, verdict hash). Funds move only in `Release`, after a veto window (`delay`, default 48 h on mainnet). A new checker key is in force only after a veto window of its own. |
| Cancel | Only while the bounty has had no submission. After the first `Submit`, only the refund after `expiry + grace`. |
| Fee | SOL bounties: `⌊amount / 20⌋` lamports (5%, rounded down) at payout, to the fee vault. $LEAN bounties: 0. No fee on refunds or vetoed awards. |
| Buyback | Treasury instruction signed by a **buyback authority** (hot key), with a mandatory `min_out`, a per-call cap and a minimum interval. It wraps fee SOL, swaps through the Lean AMM SOL/$LEAN pool, and the program itself checks that the treasury's $LEAN rose by at least `min_out`. |
| Treasury | Its $LEAN can leave only into the vault of an open $LEAN bounty whose refund goes back to the treasury; its SOL only into the buyback. Controlled by a treasury authority (multisig on mainnet). |
| Checker | Untrusted code (provers' and sponsors') is built only in a sandbox. Only an export (text) leaves it. A separate **signer** re-checks that export with `leanchecker --from-export` (Lean's kernel) and `nanoda_bin`, compares it with the statement's own export, checks axioms, checks the chain, then signs. Both tools ship in the official Lean 4.36.0 release. |
| Where | Devnet: build host and signer on this box at low priority, sandboxed, our own test proofs only (§6.7). Mainnet: a dedicated build server and a small signer VPS (not this box, not Railway). Indexer/API: Railway (as Lean AMM's backend). App: Vercel, `proofs.leanclient.app`. |
| Proofs of the programs | Every handler has source theorems with Kit (`make proofs`). The bytecode proof was attempted and is NOT PROVEN (§2.8): "source proven, bytecode tested". |

---

## 1. Actors and flows

### 1.1 Actors

* **Sponsor**: a protocol (or anyone) that posts a bounty, pays rent for the bounty account, and funds it. It may
  cancel only before any submission; it receives refunds and the bounty account's rent.
* **Top-upper**: anyone who adds to a bounty's escrow by a plain transfer. A top-up is a donation to the bounty: if
  the bounty is refunded it goes to the sponsor's refund address.
* **Prover**: anyone. Commits a submission on chain, uploads the archive, is paid to the `payee` named in the
  commitment.
* **Checker**: the service that verifies submissions (build host + signer, §3). Its key is the market config's
  `checker`. Trusted for payouts; its code is public and every check is logged.
* **Admin**: the market config's `admin` (multisig on mainnet). Rotates the checker key and the timing defaults,
  and may veto an award during its veto window. Cannot move escrow.
* **Treasury authority**: the treasury config's `admin` (multisig on mainnet). Posts and funds the project's own
  bounties from the treasury; sets the buyback authority and its limits. Cannot withdraw.
* **Buyback authority**: a hot key run by the backend's crank. May only run capped buybacks with a `min_out`.
* **Anyone**: may call `Release` once it is due (payouts go to fixed recipients) and `Refund` once it is due.

### 1.2 Lifecycle

```
              Post (+ funding transfer in the same transaction)
                 |
                 v
   +-------->  OPEN  ----- Refund (anyone, now >= expiry + grace) ----------> closed
   |             |   \---- Refund (sponsor signs, submissions == 0) --------> closed  ("cancel")
   |             |
   |             |  Submit (anyone, now < expiry): submissions += 1
   |             |  Award (checker signs, now < expiry + grace)
   |             v
   +-- Veto -- AWARDED  -- Release (anyone, now >= award_time + delay) ---> closed (paid)
     (admin, now < award_time + delay)
```

"Closed" means the bounty account is emptied (lamports 0, data zeroed) and the runtime deletes it at the end of the
transaction. History lives in transactions; the indexer keeps it (§5).

### 1.3 Posting

The sponsor prepares a **statement package** (§3.2): `Bounty.lean` defining `def Bounty.Target : Prop`, supporting
files, optionally the pinned program build (`program.so`) and sanity theorems, `README.md`, `bounty.json`. In the app
it uploads the package; the checker runs a **preflight** (§3.4): builds it in the chosen checker environment,
re-checks its export with both kernels, prints the statement as the kernel sees it, runs the vacuity probes, and
returns a signed preflight record. The app shows all of it before the sponsor signs.

One transaction then:

1. `System.createAccount(sponsor → bounty, 4,008,960 lamports, 448 bytes, owner = market)`; `bounty` is a fresh
   keypair made in the browser (and discarded afterwards).
2. $LEAN only: create the vault, the Token-2022 associated token account of `vault_auth = PDA(["vlt1", bounty])`
   for the $LEAN mint (owner off curve allowed).
3. `market.Post` with kind, expiry and the four hashes (program id, build hash, statement hash, environment hash).
4. Funding: SOL, `System.transfer(sponsor → bounty, reward)`; $LEAN, `Token-2022.transferChecked(sponsor's account →
   vault, reward)`.

The reward is not stated on chain. It is the escrow at payout: SOL, the bounty's lamports above `base` (its lamports
when posted, i.e. its rent); $LEAN, the vault's balance. The app shows the live value.

**Top-ups** are the same transfer as step 4, by anyone, at any time while the bounty is open. A transfer after the
bounty closes is lost (SOL lands in an account whose key was discarded; $LEAN in a vault no instruction will move
again); the app refuses to send one.

### 1.4 Submitting (commit, then reveal)

A submission is an archive (§3.2): `Solution.lean` and optionally `Solution/**/*.lean`, which must define
`theorem Solution.target : Bounty.Target`. Git URLs are out of scope for v1 (the checker would need network access).

1. **Commit.** The prover computes `h = sha256(archive)` locally (the app does it in the browser) and
   `commitment = sha256("lpm-commit-v1" ‖ bounty(32) ‖ payee(32) ‖ h(32))` (13 + 96 bytes in, ASCII prefix, no
   separators). It sends `market.Submit(commitment)` naming `payee` (SOL bounties: any account other than the
   sponsor, the fee vault or the bounty; $LEAN bounties: a Token-2022 $LEAN token account, normally the payee's
   associated token account). The bounty's `submissions` counter before the increment is the submission's
   **index**; the program logs it.
2. **Reveal.** Within the reveal window `R` after the Submit transaction's block time (mainnet 2 h, devnet 10 min),
   anyone uploads the archive for (bounty, index). The backend accepts it only if it hashes to that index's
   on-chain commitment with that index's payee. An archive not uploaded in time makes the submission **lapsed**.

Why this shape:

* Copying is useless: an archive is uploaded only after its commitment is on chain, and the commitment binds the
  payee, so a copier's commitment (with its own payee) always comes later. Front-running the Submit transaction
  gains nothing either: copying the commitment bytes would pay the original payee.
* Archives stay private until the bounty closes, then are published (fairness to provers whose near-miss could be
  completed by others; not needed for safety).
* No submission accounts: no rent, no close instruction, and the program stays small. The cost: the program does not
  know which payee belongs to which index; the checker does (it is trusted for that), and the watchdog (§6.1) checks
  every award against the public commit records.

### 1.5 Checking, awarding, paying

* The checker processes revealed submissions of a bounty, in parallel, and resolves each one as `accepted`,
  `rejected`, `lapsed` or `error` (infrastructure failure: retried, never final). It awards the **lowest accepted
  index once every lower index is resolved** (rejected or lapsed). The reveal window bounds the wait for unrevealed
  lower indices.
* **Award**: the signer sends `market.Award(index, commitment, verdict_hash)` with the payee account, signed by the
  checker key (also the fee payer). The verdict record (§3.8) is published under `verdict_hash`.
* **Veto window**: for `delay` seconds the admin may `Veto` (back to OPEN, award fields cleared), e.g. when the
  watchdog finds that an award does not match a commit record or a published verdict, or the checker key is
  suspected. The checker never awards a vetoed submission again.
* **Release**: anyone (the backend's crank, the winner through the app) once `delay` has passed. SOL: 95% (rounded
  up, since the fee rounds down) to the payee, 5% to the fee vault, the rent back to the sponsor. $LEAN: the whole
  vault to the payee's token account, the rent back to the sponsor.

### 1.6 Refunds and cancellation

* **Expiry refund**: once `now ≥ expiry + grace` and the bounty is OPEN, anyone may call `Refund`; the escrow goes to
  the refund address (SOL: the sponsor; $LEAN: the sponsor's $LEAN account), the rent to the sponsor. No fee.
* **Cancel**: the same instruction signed by the sponsor, allowed only while `submissions == 0`. A sponsor cannot
  cancel while a submission is committed, revealed or being checked: otherwise it could watch a valid proof arrive
  and withdraw.
* An AWARDED bounty cannot be refunded; it is released, or vetoed back to OPEN.
* Expiry cannot be extended in v1 (post a new bounty). `expiry` must lie within two years of posting, so that
  `expiry + grace` cannot overflow and lock the escrow.

### 1.7 Timing parameters

| Parameter | Where | Mainnet default | Devnet |
|---|---|---|---|
| `expiry` | bounty, chosen by the sponsor | now < expiry ≤ now + 2 years | minutes |
| `grace` (time after expiry for checking and awarding) | config, copied into the bounty at Post | 7 days | 15 min |
| `delay` (veto window before payout) | config, copied into the bounty at Post | 48 h | 60 s |
| `R` (reveal window) | checker and backend, published at `/api/config` | 2 h | 5 min |
| check budget per submission | checker environment | 60 min, 8 cores, 32 GB | same |

`grace` must exceed `R` plus the check budget with a wide margin. Copying `grace` and `delay` into the bounty means
the admin cannot change the terms of an existing bounty.

### 1.8 Partial invariants, several invariants

One bounty is one statement and one winner. A sponsor wanting several invariants posts several bounties; the app
groups them by the optional `campaign` field of `bounty.json`. A statement may be a conjunction; it is won as a whole.
Multiple winners and partial payouts are out of scope for v1.

---

## 2. On-chain programs

### 2.1 Why two programs

* **market** holds escrow and decides payouts. It makes no call at all on the SOL path, and on the $LEAN path only
  the calls Kit already specifies (System `Allocate` with seeds at Post, Token `TransferChecked` with seeds at
  payout). It does not depend on the AMM.
* **treasury** owns the fee vault, runs the buyback through the AMM and funds the project's bounties. Its failures
  (or its absence: devnet M1 runs without it) cannot touch escrow.

The market credits fees to the treasury's config account: any program may credit lamports to a writable account it
does not own; only debits need ownership.

Both are written in Lean with lean-svm and Kit, as Lean AMM is (§2.8 for what is proven and how), in the style of
`LeanAmm/Program.lean`: `Input.parseIxOnly`, then a walk over distinct accounts (`requireNonDup` on each; a duplicate
account entry is refused), `@[noinline]` handlers, one per instruction. *As built*, three accounts may repeat account
0: `SetConfig`'s `new_admin` (keeping the admin), `Submit`'s `payee` (the prover paying itself, the app's default for
SOL bounties) and treasury `Set`'s `new_admin`; every other account of every instruction must be distinct.

### 2.2 Conventions

* Integers little-endian; keys 32 bytes; times are the Clock sysvar's `unix_timestamp` (read with
  `sol_get_clock_sysvar`, which lean-svm and the kit's sBPF semantics model), treated as unsigned seconds.
* Account data offsets below are from the start of the account's data.
* "Check X" failing aborts the instruction with the listed error; nothing is written.
* Program ids: market `MKT…`, treasury `TRS…` (fresh keypairs at deploy time, different on devnet and mainnet).
  Token-2022 `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`, SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`,
  native mint `So11111111111111111111111111111111111111112`, System `11111111111111111111111111111111`.
* Rent-exempt minimum = `(128 + data_len) × 6960` lamports (mainnet; `market.js` funds the bounty account with it).
  Devnet's rent is lower today (an associated token account: 767,350 lamports, not 2,074,080): the programs read
  no rent, so the bounty's `base` is what the sponsor put in, and the end-to-end checks read rents from the chain.

### 2.3 Market accounts

**Config** (fresh keypair, owned by market, 200 bytes, rent 2,282,880 lamports). Anyone may create a config; the
app, indexer and checker use only the official one (its address is published). A different config is the same as a
fork of the program and harms no one else.

| Offset | Size | Field |
|---|---|---|
| 0 | 8 | magic `"LPMCONF1"` (u64 `0x31464e4f434d504c`) |
| 8 | 32 | `admin` |
| 40 | 32 | `checker` |
| 72 | 32 | `fee_vault` (official config: the treasury config account) |
| 104 | 32 | `lean_mint` |
| 136 | 1 | `lean_decimals` (read from the mint at init) |
| 137 | 7 | zero |
| 144 | 8 | `delay` (seconds) |
| 152 | 8 | `grace` (seconds) |
| 160 | 32 | `next_checker`: a checker key waiting out its veto window (zero: none) |
| 192 | 8 | `next_from`: when `next_checker` comes into force (0: nothing pending) |

The **checker in force** at time `now` is `next_checker` if `next_from ≠ 0 ∧ now ≥ next_from`, else `checker`
(`checkerAt` in `web/src/market.js`; the signer, backend and watchdog all use it). This is the owner's default of
§6.7 (a change of checker key takes effect after the veto window), so that the watchdog and the admin can react to a
stolen admin key before its checker can award.

**Bounty** (fresh keypair, owned by market, 448 bytes, rent 4,008,960 lamports).

| Offset | Size | Field |
|---|---|---|
| 0 | 8 | magic `"LPMBNTY1"` (u64 `0x3159544e424d504c`); 0 = not initialized |
| 8 | 1 | `state`: 1 OPEN, 2 AWARDED |
| 9 | 1 | `kind`: 0 SOL, 1 $LEAN |
| 10 | 1 | `vault_bump` ($LEAN) |
| 11 | 1 | zero |
| 12 | 4 | `submissions` (u32) |
| 16 | 32 | `config` |
| 48 | 32 | `sponsor` (may cancel; pays and gets back the rent) |
| 80 | 32 | `refund_to` (SOL: = sponsor; $LEAN: a $LEAN token account) |
| 112 | 32 | `vault` ($LEAN; zero for SOL) |
| 144 | 32 | `fee_vault` (SOL: copied from config; zero for $LEAN) |
| 176 | 8 | `base`: lamports when posted |
| 184 | 8 | `expiry` |
| 192 | 8 | `grace` (copied from config) |
| 200 | 8 | `delay` (copied from config) |
| 208 | 32 | `program_id`: the program the statement is about (zero: none) |
| 240 | 32 | `build_hash`: sha256 of the pinned `.so` file (zero: none) |
| 272 | 32 | `statement_hash` (§3.2) |
| 304 | 32 | `env_hash`: the checker environment image digest (§3.2) |
| 336 | 32 | `winner` (the awarded payee) |
| 368 | 32 | `commitment` (of the awarded submission) |
| 400 | 32 | `verdict_hash` |
| 432 | 8 | `award_time` |
| 440 | 4 | `award_index` (u32) |
| 444 | 4 | zero |

**Vault** ($LEAN bounties): a Token-2022 token account for `lean_mint` whose owner is
`vault_auth = create_program_address(["vlt1", bounty, [vault_bump]], market)`, with no delegate and no close
authority. The app makes it the associated token account of `vault_auth` (170 bytes with the ImmutableOwner
extension; rent 2,074,080 lamports). lean-svm signs with seeds `[tag u32, key 32, bump 1]`, so the client derives
it with `findProgramAddressSync([Buffer.from("vlt1"), bounty], market)` (tag `"vlt1"` = u32 `0x31746c76`), as Lean
AMM's page derives its pool authority from `["auth", pool]`. *As built* (owner's default, §6.7), the vault is
closed when the bounty closes: `Release` and `Refund` call Token-2022 `CloseAccount` after the transfer, and the
vault's rent goes to the sponsor. A transfer to the vault after that fails instead of being lost.

### 2.4 Market instructions

Tag = first byte of instruction data. `S` signer, `W` writable. Every handler first checks: the account count for its
tag (and kind), no duplicate entries (but §2.1), and the data length, exactly (17, 17, 139, 33, 69, 1, 1, 1; treasury
18, 17, 17, 9). `Release`/`Refund` with the account list of the other kind fail with `NotEnoughAccountKeys`. `Post`,
`InitConfig` and treasury `Init` zero the account's data before writing the record.

**0 InitConfig**: accounts `admin (S)`, `config (S, W)`, `checker`, `fee_vault`, `lean_mint`;
data `[0] ‖ delay u64 ‖ grace u64` (17 bytes).
Checks: admin signed; config signed, writable, owned by market, 200 bytes, magic 0; `lean_mint` owned by
Token-2022, a mint (82 bytes, or account type 1 at byte 165), initialized (byte 45 = 1); `delay ≤ 30 days`,
`grace ≤ 90 days`.
Writes: magic, admin, checker, fee_vault, lean_mint, lean_decimals = mint byte 44, delay, grace; nothing pending.

**1 SetConfig**: accounts `admin (S)`, `config (W)`, `new_admin`, `checker`, `fee_vault`; data as InitConfig with tag 1.
Checks: config owned by market, magic; admin signed and `admin == config.admin`; same bounds.
Writes: admin, fee_vault, delay, grace at once (`lean_mint` is fixed). The checker: a pending change that has come
due first becomes `checker`; then a `checker` account equal to the current checker clears what is pending, one equal
to the pending checker keeps its `next_from`, and any other is recorded as pending with `next_from = now + delay`
(the delay before this call, so the same call cannot shorten it). Existing bounties keep their copied `fee_vault`,
`delay`, `grace`; `Award` reads the checker in force, `Veto` the live `admin`.

**2 Post**: accounts SOL `sponsor (S)`, `bounty (S, W)`, `config`; $LEAN adds `refund_to`, `vault`,
`vault_auth (W)`, `system_program`. Data
`[2, kind u8, bump u8] ‖ expiry u64 ‖ program_id 32 ‖ build_hash 32 ‖ statement_hash 32 ‖ env_hash 32`
(139 bytes).
Checks: sponsor signed; bounty signed (so no one initializes another's account), writable, owned by market,
448 bytes, magic 0; config owned by market, 200 bytes, magic; `kind ≤ 1`; `now < expiry ≤ now + 63,158,400`
(two years). $LEAN: `vault` owned by Token-2022, data ≥ 165, mint (0..32) = `config.lean_mint`, owner (32..64) =
`vault_auth`'s key, delegate tag (72..76) = 0, state (108) = 1, close-authority tag (129..133) = 0;
`refund_to` owned by Token-2022, data ≥ 165, mint = `lean_mint`, state = 1; `vault_auth` did not sign;
`checkSystemProg`; then `systemAllocateSigned(system, vault_auth, 0, "vlt1", bounty, bump)`, which succeeds only if
the program can sign for `vault_auth` with these seeds (the pattern Lean AMM's OpenPool uses; Kit:
`systemAllocateSigned_ok`, `authority_signed_by_seeds` under `AgaveSigners`). So the vault belongs to this bounty
alone and the program can always pay out of it.
Writes: magic, state 1, kind, vault_bump, config, sponsor, refund_to (SOL: sponsor), vault, fee_vault (SOL:
`config.fee_vault`), base = bounty's lamports now, expiry, grace and delay from config, the four hashes.

**3 Submit**: accounts `prover (S)`, `bounty (W)`, `payee`; data `[3] ‖ commitment 32` (33 bytes).
Checks: prover signed; bounty owned by market, 448 bytes, magic; state OPEN; `now < expiry`;
`submissions < 2^32 − 1` (else `ArithmeticOverflow`).
Writes: `submissions += 1`. Logs `sol_log_64(0x4c504d53, index, 0, 0, 0)` (the first value a fixed tag the indexer looks for).
The payee is not checked here (it may be the prover); it is bound by the commitment and checked at Award.

**4 Award**: accounts `checker (S)`, `config`, `bounty (W)`, `payee`;
data `[4] ‖ index u32 ‖ commitment 32 ‖ verdict_hash 32` (69 bytes).
Checks: config owned by market, magic; `bounty.config == config`; checker signed and `==` the checker in force; state
OPEN; `index < submissions`; `now < expiry + grace` (checked add); payee is not the bounty, `sponsor`,
`refund_to`, `fee_vault` or `vault`, nor all zeros (so `Release` never sees a duplicate account); $LEAN: payee owned by
Token-2022, data ≥ 165, mint = `config.lean_mint`, state = 1.
Writes: state AWARDED, winner = payee's key, commitment, verdict_hash, award_index = index, award_time = now.

**5 Veto**: accounts `admin (S)`, `config`, `bounty (W)`; data `[5]`.
Checks: admin signed and `== config.admin`; `bounty.config == config`; state AWARDED; `now < award_time + delay`.
Writes: state OPEN; winner, commitment, verdict_hash, award_time, award_index zeroed.

**6 Release** (anyone): accounts SOL `bounty (W)`, `winner (W)`, `fee_vault (W)`, `sponsor (W)`; $LEAN
`bounty (W)`, `winner (W)`, `sponsor (W)`, `vault (W)`, `vault_auth`, `mint`, `token_program`; data `[6]`.
Checks: bounty owned by market, magic; state AWARDED; `now ≥ award_time + delay`; keys equal the recorded
`winner`, `sponsor`, and (SOL) `fee_vault`, ($LEAN) `vault`; ($LEAN) `token_program` is Token-2022, `mint` is the
vault's mint.
Effects, SOL: `a = lamports(bounty) − base`; `f = a / 20`; `moveLamports(bounty → winner, a − f)`;
`moveLamports(bounty → fee_vault, f)`; `moveLamports(bounty → sponsor, base)`; data zeroed (`zeroWords`, 56 words).
$LEAN: `t = vault.amount` (u64 at 64); if `t > 0`, `tokenTransferCheckedSigned(token_program, vault, mint, winner,
vault_auth, t, mint.decimals, "vlt1", bounty, vault_bump)`; Token-2022 `CloseAccount` (`[9]`; vault (W), sponsor
(W), vault_auth signed with the same seeds); `moveLamports(bounty → sponsor, lamports(bounty))`; data zeroed.

**7 Refund** (cancel or expiry): accounts SOL `bounty (W)`, `sponsor (W)`; $LEAN `bounty (W)`, `sponsor (W)`,
`refund_to (W)`, `vault (W)`, `vault_auth`, `mint`, `token_program`; data `[7]`.
Checks: bounty owned by market, magic; state OPEN; `sponsor == bounty.sponsor`; either `now ≥ expiry + grace`, or
the sponsor signed and `submissions == 0`; ($LEAN) `refund_to`, `vault` as recorded, Token-2022.
Effects, SOL: `moveLamports(bounty → sponsor, lamports(bounty))` (escrow and rent); data zeroed. $LEAN: the whole
vault to `refund_to` by the signed transfer (skipped when 0), `CloseAccount` of the vault to the sponsor, then all
lamports to the sponsor; data zeroed.

Errors (custom codes, `Err.custom n`; lean-svm's standard errors for signer, owner, data length, instruction length):

| Code | Name | Meaning |
|---|---|---|
| 1 | NotOpen | bounty not OPEN |
| 2 | NotAwarded | bounty not AWARDED |
| 3 | TooLate | Submit at or after expiry; Award at or after expiry + grace; Veto after the window |
| 4 | TooEarly | Release before award_time + delay; Refund before expiry + grace without the cancel right |
| 5 | WrongChecker | signer is not config.checker |
| 6 | WrongAdmin | signer is not config.admin |
| 7 | WrongAccount | an account is not the one recorded |
| 8 | BadVault | vault or refund account fails its checks |
| 9 | BadKind | kind > 1 |
| 10 | BadExpiry | expiry not in (now, now + 2 years] |
| 11 | BadPayee | payee forbidden or (for $LEAN) not a $LEAN token account |
| 12 | BadIndex | index ≥ submissions |
| 13 | HasSubmissions | cancel after a submission |
| 14 | BadConfig | delay or grace out of bounds; config not initialized |

### 2.5 Treasury program

**Treasury config** (fresh keypair, owned by treasury, 336 bytes, rent 3,229,440 lamports). It is also the **fee
vault**: the fees are its lamports above `base`.

| Offset | Size | Field |
|---|---|---|
| 0 | 8 | magic `"LPMTRSY1"` (u64 `0x31595352544d504c`) |
| 8 | 32 | `admin` (treasury authority) |
| 40 | 32 | `buyback_authority` |
| 72 | 32 | `market_program` |
| 104 | 32 | `amm_program` (mainnet `AMXwyCL9aEBrbEWdMEi1ro89VCwPhNrQPdeRkGCf9n8E`) |
| 136 | 32 | `pool` (mainnet `A9NyGSn7wUFMhH1SJpw2AwFepErrTGv1DkwWjBEKYoEn`) |
| 168 | 32 | `wsol`: SPL Token account for the native mint, owner `auth` |
| 200 | 32 | `lean_acct`: Token-2022 $LEAN account, owner `auth` (the treasury's $LEAN) |
| 232 | 32 | `lean_mint` |
| 264 | 1 | `auth_bump` (`auth = PDA(["trs1", treasury_config])`, tag u32 `0x31737274`) |
| 265 | 1 | `lean_decimals` |
| 266 | 6 | zero |
| 272 | 8 | `base` (lamports at init) |
| 280 | 8 | `max_in` (lamports per buyback) |
| 288 | 8 | `interval` (seconds between buybacks) |
| 296 | 8 | `last_buyback` |
| 304 | 32 | `market_config`: the official market config (Fund refuses bounties of any other) |

**0 Init**: accounts `admin (S)`, `tconfig (S, W)`, `auth (W)`, `wsol`, `lean_acct`, `lean_mint`, `market_program`,
`market_config`, `amm_program`, `pool`, `buyback_authority`, `system_program`; data `[0, bump] ‖ max_in u64 ‖ interval u64` (18 bytes).
Checks: tconfig signed, owned by treasury, 336 bytes, magic 0; `market_config` owned by `market_program`, magic
`LPMCONF1`; `auth` did not sign;
`systemAllocateSigned(auth, 0, "trs1", tconfig, bump)`; `wsol` owned by SPL Token, 165 bytes, mint = native mint,
owner = auth, no delegate, state 1, native (is_native tag at 109 = 1), no close authority; `lean_acct` owned by
Token-2022, mint = lean_mint, owner = auth, no delegate, no close authority, state 1; `lean_mint` owned by Token-2022;
`pool` owned by `amm_program`, 256 bytes, magic `"LEANAMM1"`, mint A (16..48) = native mint, mint B (48..80) =
lean_mint; `market_config.lean_mint == lean_mint`.
Writes all fields; `base = lamports(tconfig)`; `last_buyback = 0`.

**1 Set**: accounts `admin (S)`, `tconfig (W)`, `new_admin` (may be `admin`), `buyback_authority`; data `[1] ‖ max_in ‖ interval`.

**2 Buyback**: accounts `buyback_authority (S)`, `tconfig (W)`, `auth (W)`, `wsol (W)`, `lean_acct (W)`, `amm_program`,
`pool (W)`, `amm_auth`, `native_mint`, `lean_mint`, `amm_vault_in (W)`, `amm_vault_out (W)`, `token_program`,
`token_2022`, `system_program` (15 accounts); data `[2] ‖ amount u64 ‖ min_out u64` (17 bytes).
Checks: signer = `buyback_authority`; recorded keys match; `0 < amount ≤ max_in`; `min_out > 0`;
`now ≥ last_buyback + interval`; `lamports(tconfig) − amount ≥ base`.
Effects: `last_buyback = now`; `b0 = lean_acct.amount`; `moveLamports(tconfig → auth, amount)`; System `Transfer`
(`auth → wsol`, signed by `auth`'s seeds, naming `tconfig` as a third, unused writable account); SPL Token
`SyncNative` (data `[17]`, account `wsol (W)`); the AMM's `Swap` (data `[2, 0, amount u64, min_out u64]`, 18
bytes; accounts in the AMM's order `user = auth (S by seeds)`, `pool (W)`, `amm_auth`, `mint in = native mint`,
`mint out = lean_mint`, `vault in (W)`, `vault out (W)`, `user's in = wsol (W)`, `user's out = lean_acct (W)`,
`token program of in = SPL Token`, `of out = Token-2022`) signed with `["trs1", tconfig, auth_bump]`; then require
`lean_acct.amount − b0 ≥ min_out` (the program's own check: it does not rely on the AMM's). The AMM checks its own
accounts against the pinned pool (vaults, mints, authority: `checkPool`, `requireRecorded` in
`LeanAmm/Program.lean`).
The calls are written with lean-svm's `writeMeta`, `writeAccountInfo`, `writeInstruction` and `sysInvokeSignedC`
(lean-svm has no SyncNative or generic-swap helper). Call depth: treasury → AMM → token programs (2 of 4).
*As built*, the fees reach `wsol` through `auth` and a System transfer rather than a direct lamport move, because
Agave refuses a call when the caller's instruction looks unbalanced to it, and brings the caller's lamport changes
into a call only for the accounts the call names (`TransactionContext::push`): moving lamports to `wsol` and then
calling `SyncNative` (one account) fails with `UnbalancedInstruction`, and p-token refuses a second account in
`SyncNative`. Tested against the real p-token, System program and Lean AMM build.

**3 Fund**: accounts `admin (S)`, `tconfig`, `auth`, `lean_acct (W)`, `bounty`, `vault (W)`, `lean_mint`, `token_2022`;
data `[3] ‖ amount u64`.
Checks: admin signed; `bounty` owned by `market_program`, magic `LPMBNTY1`, `bounty.config == market_config`, state
OPEN, kind $LEAN,
`bounty.refund_to == lean_acct`, `bounty.vault == vault`.
Effects: `tokenTransferCheckedSigned(token_2022, lean_acct, lean_mint, vault, auth, amount, lean_decimals, "trs1",
tconfig, auth_bump)`.

The treasury reads the market's bounty layout at fixed offsets: that layout is frozen by §2.3 (a new layout needs
a new magic).

Treasury errors (`Err.custom n`): 1 NotOpen, 4 TooEarly, 6 WrongAdmin (also: not the buyback authority),
7 WrongAccount, 8 BadVault (wSOL / $LEAN account checks, authority signed), 9 BadKind, 14 BadConfig (market config
not the market's, or of another mint), 15 BadAmount (amount 0 or over `max_in`, `min_out` 0), 16 MinOutNotMet (the
program's own check after the swap), 17 BelowBase.

### 2.6 SOL vs $LEAN, Token-2022, rent

* **SOL** escrow is lamports in the bounty account: no token account, no call to pay out, and `moveLamports` is a
  Kit block with an exact theorem (takes exactly `amt`, gives it to `dst`, total unchanged).
* **$LEAN** (`B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111`), checked on mainnet at slot 478,888,543
  (`getAccountInfo`, jsonParsed): owned by **Token-2022**, 6 decimals, mint authority none, freeze authority none,
  extensions `metadataPointer` and `tokenMetadata` only (update authority none), supply 999,979,299.931749.
  Consequences: no transfer fee, hook, permanent delegate, pausing or default-frozen state, and none can be added
  (extensions are fixed at mint creation; there is no authority). Transfers move exactly the amount. Vault accounts
  carry ImmutableOwner (associated accounts); account-level extensions that could interfere (CPI guard, required
  memos) can be enabled only by the account's owner, the PDA, which never does.
* Only SOL and $LEAN are accepted (`kind`, and the vault and payee mint checks). No other token, so no extension
  whitelist is needed beyond pinning the mint.
* `TransferChecked` is used everywhere: the token program checks mint and decimals. Kit's `TransferCheckedSpec`
  does not describe delegate-signed or self transfers; the market never makes either (the vault has no delegate,
  the payee and refund account differ from the vault).
* Rent: bounty 4,008,960 and the $LEAN vault 2,074,080, both returned to the sponsor at close; market config
  2,282,880; treasury config 3,229,440; the treasury's wSOL and $LEAN accounts their usual minimums.

### 2.7 Upgrade authority

* Devnet: the owner's devnet deployer (`~/.config/lean-proof-market/devnet-deployer.json`, outside the repository)
  is the upgrade authority of the three devnet programs.
* Mainnet: deployed from a fresh wallet the owner funds (`lsk deploy` prints the commands; the owner runs them). Then
  the upgrade authority moves to a multisig (Squads) held by the owner. Every upgrade is announced at least 7 days
  ahead (an upgrade can change the rules for escrow already posted), built reproducibly and verified with Lean
  Verify (`ghcr.io/midtermdev/lean-verify:4.36.0`), and `make onchain`-style compared (program data = the `.so`
  followed by zeros). Once stable, the owner may make both programs immutable (`--final`); that decision is §6.6.

### 2.8 What is proven, and how (design for provability)

What the kit can do today (README, `Spec/AUTO.md`, CHANGELOG v0.2.0): `refine_auto` proves a whole program's build
refines its Lean source (`Refines`, or `RefinesOn (InputLaidOut ∧ CpiSeesContents)` when it makes calls) for
small programs: the templates, Vault, and tests/cpi/Tok (25 lines, 5.5 min, 19 GB). It does not yet handle large
programs (DutchAuction: 937 instructions, 258 exits, did not finish), most loops, or `Kit.moveLamports` (not in
`libDefs`). With calls, the theorem rests on two assumptions, and `CpiSeesContents` is assumed of Agave without its
pointer checks, argued and not proven; the theorem says nothing of what the called program does.

So:

1. **Source theorems (required, M1).** Each handler is a small `@[noinline]` function with a Kit-style `_ok`
   theorem. The properties, stated over one successful run of the instruction:
   * *Escrow conservation.* `Release` and `Refund` (SOL) leave the sum of lamports over the accounts they touch
     unchanged and the bounty at 0; every other instruction leaves every account's lamports unchanged.
     ($LEAN) the only token call is a transfer of exactly the vault's balance from the vault, under
     `TransferCheckedSpecFor` and `AgaveSigners` (Kit's `tokenTransferCheckedSigned_ok`); stated as such.
   * *Only the checker releases.* `Award` succeeds only if account 0 signed and its key equals `config.checker`
     and the bounty was OPEN, and it sets `winner` to the payee account's key. `Release` succeeds only if the
     bounty is AWARDED, `now ≥ award_time + delay`, and it pays only the account whose key is `winner` (plus fee
     vault and sponsor). No instruction but `Award` sets state AWARDED, and no instruction but `Award` and `Veto`
     writes `winner`. (That the checker's signature covers the payee and index is Solana's transaction
     signature, outside the theorem.)
   * *Refunds.* `Refund` succeeds only on an OPEN bounty, and only if `now ≥ expiry + grace` or (the sponsor signed
     and `submissions = 0`); it pays only `refund_to` and the sponsor.
   * *Fee.* `Release` of a SOL bounty pays `⌊a/20⌋` to the recorded `fee_vault` and `a − ⌊a/20⌋` to the winner,
     `a = lamports − base`; of a $LEAN bounty pays nothing to any fee account.
   * *Initialization.* `Post` refuses an initialized or unsigned bounty account; on the $LEAN path, under
     `AgaveSigners`, `vault_auth` is the PDA of `["vlt1", bounty, bump]`.
   * Treasury: `Buyback` moves exactly `amount ≤ max_in` lamports out of the fee vault, only when signed by the
     buyback authority and `interval` has passed, and succeeds only if `lean_acct` gained at least `min_out`;
     `Fund` moves $LEAN from `lean_acct` only to the recorded vault of an OPEN $LEAN bounty whose `refund_to` is
     `lean_acct`.
   These are per-instruction statements; that funds can only ever reach a payee through an `Award` is the
   conjunction of them, argued in prose in the proofs file, not a theorem about sequences of transactions.
2. **Bytecode.** `lsk prove`'s steps are run on both builds (`make prove`, `scripts/prove.sh`; `lsk prove` itself
   expects one module named `Program`). **Result (2026-12-08): NOT PROVEN, either program.** Neither attempt reached
   `refine_auto`: Lean ran out of a 20 GB cap while checking the kit's spec-gen module of the build itself
   (`Proof/Built/<name>.lean`, the instruction words decoded and checked by the kernel): market (2,109 instructions)
   after 843 s, treasury (1,787) after 238 s. The kit documents the same wall (Spec/AUTO.md: DutchAuction's module,
   937 instructions, about 25 GB). On a shared box do not raise the cap: a first attempt grew past 40 GB. Paths, in order of cost: (a) the kit's
   per-handler proofs (AUTO.md "Needed: per-handler proofs") plus `moveLamports` in `libDefs`: kit work, benefits
   everyone; (b) splitting SOL and $LEAN bounties into two programs, each nearer the prover's reach (two deploys,
   two verifications); (c) a hand proof as Lean AMM's. v1 does not wait for this. The README says "source
   proven, bytecode tested" until `lsk prove` prints PROVEN, and lists the assumptions of any theorem with calls.
   Every hypothesis of a published theorem gets a realistic witness proven to satisfy it (lesson of the v0.2.0
   correction).
3. **Tests**: LiteSVM for every instruction and failure path (§7.5; 146 checks), against the real SPL Token,
   Token-2022, and (treasury) the real Lean AMM build and an AMM stub that pays less than `min_out`.

---

## 3. The checker

### 3.1 Trust model in one paragraph

Everything a submission or a statement package contains is untrusted code: Lean runs code at compile time (`#eval`,
`run_cmd`, `initialize`, macros, custom elaborators, tactics, IO), can add declarations without kernel checking
(`set_option debug.skipKernelTC true`, `addDeclWithoutChecking`), can declare axioms, use `sorry`, `native_decide`
(`Lean.ofReduceBool`), `@[extern]`/`@[implemented_by]`, and can write any bytes into its `.olean` files. So the
checker never believes a build: it builds in a sandbox, takes out only a text **export** of the declarations, and a
separate **signer** re-checks that export from an empty environment with Lean's kernel and with an independent kernel,
compares it with the statement's export, checks the axioms and the chain, and only then signs. The signer never runs
submission code and never loads a submission's `.olean`.

Tested on this machine with the official Lean 4.36.0 release (which ships `leanexport` (lean4export 3.1.0),
`leanchecker`, `nanoda_bin` 0.4.17, `con-ron`, `con-leche`, `lean4lean`), statement `def Bounty.Target : Prop :=
∀ a b : Nat, a + b = b + a`:

| Submission | Build | Compare (§3.7) | `leanchecker --from-export` | `nanoda_bin` | `con-ron` |
|---|---|---|---|---|---|
| honest (`Nat.add_comm`) | ok | ok | accepts | accepts | accepts |
| `axiom cheat : Bounty.Target` | ok | rejects (axiom `cheat`) | accepts | refuses | declines (non-standard axiom) |
| `sorry` | ok (warning) | rejects (`sorryAx`) | accepts | refuses | |
| uses a `native_decide` lemma | ok | rejects (`nd._native.native_decide.ax_1_1`) | | | |
| `theorem Solution.target : True` | ok | rejects | | | |
| `skipKernelTC` + `addDecl` of a `True.intro` proof of `Bounty.Target` | **ok (rc 0)** | **ok** | **rejects** (type mismatch) | rejects | rejects |
| failed build, empty export | fails | rejects | accepts (nothing to check) | accepts | accepts |

The last two rows are why every step is required: a build can "succeed" with a false theorem that passes the type and
axiom comparison, and kernels accept an empty export. And a real bytecode proof is cheap to re-check: lean-amm's
`Spec.Auto.vault_refines` (refine_auto's proof of lean-svm's Vault build) exports to 20 MB (3,626 declarations);
`leanexport` 3.1 s / 1.7 GB, `leanchecker` 10.4 s / 1.0 GB, `nanoda_bin` 7.5 s / 0.3 GB, `con-ron` 22.5 s / 1.5 GB,
on this box under load. Building proofs is the expensive part (up to 19 GB and minutes for refine_auto, §3.10).

### 3.2 Formats (frozen)

**Statement package** (a directory, uploaded as `.tar.gz` ≤ 5 MB):

```
Bounty.lean            required: def Bounty.Target : Prop := ...   (no universe parameters)
Bounty/*.lean          optional: definitions the statement uses (models, specs)
Bounty/Sanity.lean     optional: sponsor-proven sanity theorems (§3.4)
program.so             optional: the pinned build; sha256 must equal build_hash
README.md              required: the invariant in words, links
bounty.json            required: {"version":1, "env":"<name>", "cluster":"mainnet-beta"|"devnet",
                                  "program":"<base58>"|null, "verify":{"repo","commit"}|null, "campaign":string|null}
```

* `statement_hash` = sha256 of the manifest: one line per regular file, sorted by path bytes, `"<sha256 hex>  <path>\n"`
  (path relative, `/`-separated, no `./`). Equivalent shell:
  `(cd pkg && find . -type f | sed 's|^\./||' | LC_ALL=C sort | xargs -d '\n' sha256sum) | sha256sum`. *As built*,
  only the files listed above are accepted (`Bounty/**/*.lean` with path segments `[A-Za-z0-9_]+`); anything else
  (links, other names, `lakefile*`, `lean-toolchain`, macOS `._*` files) refuses the package; directory entries are
  ignored. Packages and archives are read in memory by trusted Node code (`checker/common.mjs`, `web/src/pkg.js`:
  a ustar/pax reader over a size-capped gunzip); no `tar` runs on untrusted input, and only the checked files are
  written out and mounted read-only into the sandbox.
* Lint (sponsor files only): allowed commands are `import` (of the environment's modules and `Bounty.*`), `namespace`,
  `section`, `end`, `open`, `variable`, `universe`, `def`, `abbrev`, `theorem`, `lemma`, `structure`, `inductive`,
  `class`, `instance`, `example`, `noncomputable`, doc comments, and `set_option` for `maxHeartbeats`/`maxRecDepth`.
  Refused: `axiom`, `opaque`, `unsafe`, `partial`, `sorry`, `native_decide`, `macro`, `macro_rules`, `syntax`,
  `notation`, `infix`/`prefix`/`postfix`, `elab`, `elab_rules`, `initialize`, `builtin_initialize`, `#eval`, `#exit`,
  `run_cmd`, `run_elab`, `run_meta`, attributes `extern`, `implemented_by`, `init`, `export`. Purpose: what the
  sponsor reads is what the kernel gets, and preflight runs no sponsor-written compile-time code. The kernel's own
  printing of the statement (§3.4) is shown beside the source anyway. *As built*, the lint is a token-level
  blacklist over the source with comments and literals blanked: the list above plus `admit`, `run_tac`, `by_elab`,
  `attribute`, `declare_syntax_cat`, `ofReduceBool`, `trustCompiler`, `addDecl`, `skipKernelTC`, `debug`, `native`,
  `prelude`, `meta`, `module`, `seal`, simprocs and `register_*`, wherever they occur as a dotted component; any
  `#command`; identifiers ending in `%`; any backtick; control and bidirectional characters; imports other than
  `Init`, `Std*`, `Kit*`, `Spec*`, `LeanSVM*`, `Bounty*`; attributes other than `simp reducible irreducible
  semireducible inline noinline specialize ext grind instance local scoped`. It errs on the side of refusing.
  `Bounty/Built.lean` is not linted when `program.so` is present (it is generated in the sandbox and a sponsor's
  file must equal it).

**Checker environment** (`env`): an OCI image built by CI from `checker/env/<name>/Dockerfile` and pushed to
`ghcr.io/lean-client/lean-proof-env`; `env_hash` = the 32 bytes of its `sha256:` digest. *Until CI pushes it*,
`checker/envs.json` holds the local image ID of the image built on the devnet checker host, and the CI workflow
waits in `checker/env/ci.yml` (to move to `.github/workflows/`). It contains the official Lean
release (tarball sha256 pinned), Node (for the kit's `spec-gen.mjs`), and a prebuilt, read-only Lake workspace with the
pinned packages' `.olean`s, so that no build needs the network. `checker/envs.json` lists each name, digest and
contents. v1 has one: `lean-4.36.0-kit-0.2.0` (Lean 4.36.0; lean-solana-kit v0.2.0 with Kit and Spec; lean-svm
`0b534f9`). A Mathlib environment is later work (large image; §6.5). Old images stay available until every bounty
pinning them is closed.

**Submission archive** (`.tar.gz` ≤ 10 MB compressed, ≤ 50 MB and ≤ 500 files unpacked): only regular files whose
paths match `^Solution(/[A-Za-z0-9_]+)*\.lean$` or are `Solution.lean`; anything else (links, `..`, lakefiles,
`.olean`, other names) rejects the archive before any build. It must define `theorem Solution.target : Bounty.Target`
(no universe parameters) and may import the environment's modules, `Bounty.*` and `Solution.*`.

**Commitment**: `sha256("lpm-commit-v1" ‖ bounty ‖ payee ‖ sha256(archive bytes as uploaded))`.

### 3.3 What a statement can be about, and how it binds to the program

1. **Bytecode statements** (strongest). The checker generates `Bounty/Built.lean` from `program.so` with the
   environment's `spec-gen.mjs program.so prog` (namespace `Spec.Built`, `def prog : Prog`, the instruction words
   decoded and checked by the kernel); a sponsor file of that name must equal the generated one byte for byte. The
   statement speaks of `Spec.Built.prog` under the kit's sBPF v3 semantics (`Spec.run`, `Spec.start`, `Loaded`),
   for example "every run of the build that exits 0 leaves the counter no smaller", or `Spec.Refines
   Spec.Built.prog Program.entrypoint` together with a property of the Lean source (exactly what `lsk prove` and
   Kit theorems give for a program written with the kit).
   Binding: `sha256(program.so) = build_hash` (on chain). At preflight the checker also reads the program on
   chain (`program_id`, from its programdata account) and records whether its data is `program.so` followed by
   zeros (the comparison Lean AMM's `make onchain` makes; solana-verify's hash differs: it drops trailing zeros).
   The app requires a match to post. After posting, the pinned bytes are the statement's subject: an upgrade of the
   sponsor's program does not stop a payout (otherwise a sponsor could upgrade to dodge one); the app shows
   whether the chain still runs the pinned build.
   Limits, flagged by preflight: the semantics are sBPF v3 (what lean-svm emits and mainnet runs for it; most Rust
   programs are built for older versions); they model the syscalls `sol_log_`, `sol_log_64_`,
   `sol_log_compute_units_`, `sol_log_pubkey`, `sol_memcpy_`, `sol_memset_`, `sol_memcmp_`, `sol_sha256`,
   `sol_get_clock_sysvar`, `sol_invoke_signed_c`, and any other syscall stops the run. A statement about "runs that
   finish" is then vacuous on paths through an unmodelled syscall. The semantics are tested against Agave, not
   proven equal to it, and have no compute meter.
2. **Model statements.** About a Lean model of the protocol: the Lean source of a lean-svm program (its
   `entrypoint` under lean-svm's semantics), or a hand-written model of a Rust program. The binding to the deployed
   bytes is the sponsor's argument (a verified build, OtterSec or Lean Verify, linked in `bounty.json`, plus the
   model's fidelity). The app labels these "model-level".
3. A statement with hypotheses about the runtime (`InputLaidOut`, `CpiSeesContents`, Kit's call specs) is shown
   with its hypotheses listed, and the sponsor is asked for a witness lemma in `Sanity.lean` (as Spec/CpiSees.lean
   gives for `CpiSeesContents`).

### 3.4 Preflight (statement package, before posting)

Runs on the **signer host** (§3.10), in a sandbox, because the lint leaves only trusted elaboration code (Lean core
and the environment's packages) running on sponsor data:

1. Unpack, check the file rules, compute `statement_hash`, lint.
2. Generate `Bounty/Built.lean` if `program.so` is present; check the on-chain bytes (above); scan the build for
   the sBPF version and for syscalls outside the modelled list.
3. Build `Bounty` (and `Bounty.Sanity`) offline in the environment; export
   `leanexport Bounty -- Bounty.Target` → `X_S`, the statement's export; also the sanity theorems.
4. `leanchecker --from-export` and `nanoda_bin` (axioms permitted: `propext`, `Classical.choice`, `Quot.sound`;
   `unpermitted_axiom_hard_error: true`) accept `X_S` and each sanity export; `Bounty.Target` has no universe
   parameters, its type is `Prop`, the closure has no axiom outside the three.
5. Print the statement as the kernel sees it (`nanoda_bin`'s `pp_declars: ["Bounty.Target"]`; on the toy statement
   it prints `def Bounty.Target : Prop := forall (a b : Nat), Eq (HAdd.hAdd a b) (HAdd.hAdd b a)`).
6. **Vacuity probes**, 120 s each, in a sandbox: try `Bounty.Target` and `¬ Bounty.Target` with
   `try unfold Bounty.Target; first | decide | trivial | simp | omega | grind` (Lean core automation available in 4.36). A proof of
   `Target` flags **TRIVIAL** (the sponsor would pay for nothing); a proof of `¬ Target` flags **REFUTED** (no one
   can win). Also flagged: no `Sanity.lean`; hypotheses of the shape `∀ x, H x → …` with no `∃ x, H x` proven in
   `Sanity.lean`; unmodelled syscalls; non-v3 build; chain bytes differ. *As built*, the flags are `TRIVIAL`,
   `REFUTED`, `NO_SANITY`, `NO_SATISFIABLE` (no `Bounty.Sanity.satisfiable`, standing in for the hypothesis
   heuristic), `MODEL_LEVEL` (no `program.so`: the app's "model-level" label), `UNMODELLED_SYSCALL:<hashes>`,
   `NOT_SBPF_V3:<e_flags>`, `BAD_ELF`, `CHAIN_DIFFERS`, `CHAIN_NOT_CHECKED` (the chain comparison runs only when
   `bounty.json` names a program).
7. Record (signed, §3.8 format with `"kind":"preflight"`): statement_hash, env, `sha256(X_S)`, the kernel print,
   flags, tool versions. `X_S` is cached by statement hash; checks use the cached one.

Recommended sanity theorems (shown as badges): `Bounty.Sanity.satisfiable : ∃ …, Hyp …` (the hypotheses can hold,
ideally for a concrete input on which the pinned build runs to completion) and `Bounty.Sanity.discriminates`: the
same property fails for a deliberately broken build or model. The project will publish statement templates with
both (`templates/`).

### 3.5 The check (per submission)

**On the build host** (untrusted code runs here, only inside sandboxes):

* B1. Take a job (bounty, index) from the backend; fetch the archive, the statement package, and the
  environment image by digest.
* B2. In a sandbox: unpack the archive with the file rules (§3.2); write the workspace: the statement package
  (read-only), the archive's files, `lean-toolchain`, and the checker's own `lakefile.toml` (libraries `Bounty` and
  `Solution`, the environment's packages as read-only local packages). The submission cannot change the lakefile,
  the toolchain, Lean's command line (`--load-dynlib`, plugins) or the dependencies.
* B3. In the same sandbox: `lake build Solution`, then
  `leanexport Solution -- Solution.target Bounty.Target > out/solution.ndjson` (≤ 2 GB). Nothing else leaves the
  sandbox but the export, the build log (truncated to 8 MB) and the exit code.
* B4. Send `solution.ndjson`, the log and the job identifiers to the signer.

**On the signer host** (no submission code, no submission `.olean`):

* S1. Chain: read the bounty (owned by the market, `config` = official config, state OPEN, `now < expiry + grace`,
  `statement_hash`, `env_hash`); read the Submit transaction for this index from its own RPC (not from the backend):
  commitment `c`, payee `p`, block time `t`; the archive's upload time `u ≤ t + R` (from the backend's signed upload
  receipt); `sha256("lpm-commit-v1" ‖ bounty ‖ p ‖ sha256(archive)) = c`.
* S2. Load `X_S` (preflight cache for `statement_hash`; built now if missing).
* S3. In a sandbox without network (to contain parser bugs; the verdict is the exit codes):
  * `leanchecker --from-export solution.ndjson` must print "Lean default kernel accepts the solution" and exit 0:
    Lean's own kernel replays every declaration of the export into an empty environment (Quot post-check included).
  * `nanoda_bin` (same axiom settings as preflight, Nat and String extensions on) must exit 0 with no errors.
  * `checker/Compare.lean` (§3.7) must exit 0.
* S4. Verdict: `accepted` iff S1–S3 pass; `rejected` with the first failing step; `lapsed` if not uploaded within
  `R`; `error` (retry, not final) for infrastructure faults (timeouts of the signer's own tools, RPC failures).
  Build failures, timeouts and resource limits in B are `rejected` with the reason.
* S5. Sign and publish the verdict record (§3.8). If `accepted` and every lower index of the bounty is resolved
  (rejected or lapsed), send `Award` if the signer's key is the checker in force, and log it once confirmed. A later
  index accepted earlier waits. The signer runs S5 only for a bounty it has just read OPEN, so an index it awarded
  before was vetoed: that index is never awarded again, and counts as resolved for the indices above it.

*As built*: a bounty that is not OPEN (awarded to another index) gives `error` (retried), since a Veto can reopen
it; the Submit of an index is found among the market's top-level instructions of the bounty's finalized
transactions, matched with the market's own index logs (a Submit through another program's call is not recognized;
at most 50,000 signatures are scanned); a build failure reported by the build host is a final `rejected`, so a
compromised build host can reject honest submissions (it cannot get a false one accepted; re-building on a second
host would close this).

`con-ron` (a verified checker shipped with the release) is run as a third, advisory opinion and logged; it may
"decline" what it does not cover (its help lists such cases), so it does not decide v1 verdicts. If the two required
kernels disagree, the verdict is `error` and the case goes to the owner (logged; a kernel disagreement is a bug
worth reporting upstream). nanoda also refuses axioms outside the three, which leanchecker does not judge, so a
nanoda refusal counts as a disagreement only when Compare (which checks the axioms) accepts.

### 3.6 The sandbox (build host; also used by the signer for parsing and preflight)

* A fresh container per job: rootless Docker or Podman with the gVisor runtime (`runsc`) if Lean runs under it
  (to be confirmed by the checker builder; otherwise runc with the default seccomp profile). `--network none`,
  `--read-only` root, the environment's `/opt/env` read-only, one writable job directory on a quota'd filesystem,
  `--tmpfs /tmp` 1 GB, `--cap-drop ALL`, `--security-opt no-new-privileges`, user 65534, `--pids-limit 512`,
  `--memory 32g --memory-swap 32g`, `--cpus 8`, wall clock 60 min enforced from outside (`docker kill`), output caps.
  No secrets, no Docker socket, no host paths beyond the job directory.
* The build host holds nothing of value: no payout key, no wallet, no other service. A sandbox escape there can
  forge exports and logs, which the signer re-checks, but cannot sign.
* The signer host runs only the signer, the preflight and the kernels; reachable only from the build host and the
  backend (WireGuard or SSH), no public inbound port. The payout key is a file readable only by the signer's user
  (an HSM with ed25519, e.g. YubiHSM, is an option for mainnet: §6.6).

*As built on the devnet checker host (this box, §6.7)*: Docker 29 (rootful daemon) with runc, Docker's default
seccomp and AppArmor profiles. gVisor, rootless Docker/Podman, bubblewrap and nsjail are not available without sudo,
which was not used: the container shares the host kernel, and a kernel or runc escape would be root on this
machine. Acceptable only for our own test proofs; public uploads need the dedicated build host, ideally with gVisor,
and on the mainnet signer host a rootless sandbox (membership of the `docker` group is root-equivalent, and the
signer's user reads the checker key). Limits here: `--memory 16g` (`LPM_MEM`), `--cpus 4`, `--cpu-shares 64`,
`nice -n 19`, `LEAN_NUM_THREADS=4`; `/job` and `/tmp` are tmpfs inside the container (8 GB and 1 GB, counted in the
memory limit); outputs leave by `docker exec cat`, capped (stdout 8 MB, each file `LPM_EXPORT_CAP`, 256 MB by
default); `LPM_LOCK` runs one sandbox at a time across the build host and the signer. `checker/test/isolation.sh`
measures it (25 probes): no host file outside the mounts, read-only root and inputs, loopback-only network, uid
65534 with no capabilities, `NoNewPrivs`, seccomp, no Docker socket, own PID namespace, memory, pids, `/tmp` and
wall-clock limits enforced, no container left. Not isolated: the kernel, CPU caches and timing, host-wide `/proc`
information, disk I/O bandwidth.

### 3.7 The comparison (`checker/Compare.lean`)

A small Lean program run with the official toolchain (`lean --run`), reading both exports with the toolchain's own
reader `LeanExport.parseStream` (which, per its documentation, builds a plain map and adds nothing to the reading
process's environment). Accept iff:

1. every declaration of `X_S` (the whole closure of `Bounty.Target`) is present in the solution's export with an
   identical `ConstantInfo`, so the submission cannot redefine `Bounty.Target`, `Nat.add` or anything the statement
   means;
2. `Solution.target` is a theorem with no universe parameters whose type is exactly `.const Bounty.Target []`;
3. every axiom in the solution's export is one of `propext`, `Classical.choice`, `Quot.sound`;
4. no declaration in the export is marked unsafe (lean4export leaves unsafe declarations out by default; the check
   refuses an export that has one anyway).

Together with the kernel replay of the whole export, this is "Lean's kernel accepts a proof of exactly the frozen
statement using only the three axioms". The prototype (about 35 lines) gave the results in §3.1.

### 3.8 Signed records and the Award transaction

**Verdict record**: JSON with exactly these keys in this order, no whitespace, UTF-8:

```
{"v":1,"kind":"check","cluster":"devnet","market":"<program>","config":"<config>","bounty":"<bounty>",
 "index":7,"commitment":"<hex>","payee":"<base58>","archive_sha256":"<hex>","statement_hash":"<hex>",
 "env_hash":"<hex>","build_hash":"<hex>","result":"accepted","reason":"",
 "tools":{"leanchecker":"accept","nanoda":"accept","compare":"accept","con_ron":"accepted"},
 "export_sha256":"<hex>","log_sha256":"<hex>","started":1765190000,"finished":1765190600,
 "checker_commit":"<git sha>","prev":"<hex of the previous record's hash>"}
```

`verdict_hash = sha256(record bytes)`. `prev` chains the records (deletion or reordering is detectable; the first
record's `prev` is 64 zeros). Preflight records use, in this order: `v, kind, cluster, statement_hash, env_hash,
build_hash, program, x_s_sha256, kernel_print, flags, sanity, tools, chain_match, result, reason, started, finished,
checker_commit, prev` (`result` is `ok` or `refused`; `sanity` is `{satisfiable, discriminates}`; `chain_match` is
`match`, `differs`, `not_checked` or `none`). Records with result `error` (retried) are neither signed nor
published, so the chain holds final verdicts only. A signed record travels as `{record, verdict_hash, signature,
checker}` (signature and key base58; `record` the object whose JSON is the signed bytes). Signature: ed25519 by the checker key over `0xff ‖ "lean-proof-market verdict v1\n" ‖ verdict_hash`
(a leading `0xff` cannot begin a valid Solana transaction message, so a record signature is never a transaction
signature).

**Upload receipt** (§3.5 S1), signed by the backend: `{receipt: {v: 1, kind: "receipt", bounty, index,
archive_sha256, uploaded}, signature, signer}`, ed25519 by the backend's receipt key over
`0xff ‖ "lean-proof-market receipt v1\n" ‖ sha256(receipt JSON in that key order, no whitespace)`, base58. The key
is `receipt_key` in `/api/config`; the signer is given it (`LPM_BACKEND_KEY`).

**Award transaction**: built and signed by the signer, fee payer = checker key, one instruction `market.Award` with
`[checker, config, bounty, payee]` and data `[4] ‖ index ‖ commitment ‖ verdict_hash`. The transaction signature
covers the bounty, index, commitment, payee and verdict hash; a recent blockhash bounds its life; Award on a
bounty no longer OPEN fails.

### 3.9 Attack catalogue

| Attack | Defense |
|---|---|
| `sorry`, `axiom`, `native_decide` / `Lean.ofReduceBool`, `Lean.trustCompiler` | axiom whitelist in Compare and nanoda (§3.1 rows) |
| `debug.skipKernelTC`, `addDeclWithoutChecking`, environment hacking, tampered `.olean` | export replayed into an empty environment by two kernels (§3.1) |
| redefining `Bounty.Target` or anything in its closure | Compare: every `X_S` declaration identical |
| proving a different statement under the right name | Compare: type is exactly `Bounty.Target` |
| `#eval`/`initialize`/tactics doing IO: writing files, network, reading secrets | sandbox: no network, read-only root, no secrets on the host |
| fork/memory/time/disk bombs; huge export | cgroup limits, pids limit, wall clock, quotas, output caps |
| archive tricks (symlinks, `..`, lakefile, plugins, `.olean`) | file rules before any build; checker-owned lakefile and command line |
| malformed export exploiting a parser | parsers are Lean and Rust code, run in a sandbox on the signer host; verdict by exit codes |
| malicious statement package attacking the checker | lint (no compile-time code of the sponsor's), sandbox |
| statement says less than it reads | lint, the kernel's printing shown, vacuity probes, sanity badges |
| copying a revealed archive | commitments bind the payee; lowest index wins |
| front-running Submit | copying the commitment pays the original payee |
| compromised build host | cannot sign; signer re-checks exports and the chain itself |
| compromised backend | signer reads the chain itself; uploads are bound by commitments |
| compromised checker key | veto window + watchdog (§6.1); key rotation by the admin |
| sponsor upgrades its program to dodge payout | the statement is about the pinned bytes |
| sponsor cancels when a proof arrives | cancel only with zero submissions |

### 3.10 Where it runs, and what it needs

* **Not this box**: it runs the mainnet validator and holds the validator identity, deploy wallets and the lSOL
  keys; heavy proof jobs have already starved the live executor (2026-12-04). Untrusted code must not run next to
  those.
* **Not Railway**: no nested containers or privileged sandboxes, and memory caps below what kit proofs need.
* **Build host**: a dedicated server, about 16 cores, 128 GB RAM, 1 TB NVMe, running two or three checks at once.
  Sizing from the kit's own figures: refine_auto proofs take 3.5 GB (`--cpi` template, 30 s) to 19 GB (tests/cpi/Tok,
  5.5 min); a hand proof like Lean AMM's builds hundreds of modules (30-50 s each for the large ones).
* **Signer host**: a small VPS, 4 to 8 cores, 16 to 32 GB (kernel replay: 1 GB for the Vault proof; more for
  AMM-sized ones), no public inbound port.
* Devnet M3 may co-locate both roles on one external machine under two Unix users; mainnet uses two machines.
  Whether internal development (our own corpus only, no public uploads) may run on this box at low priority is the
  owner's call (§6.6).

Provers run the same pipeline locally: `checker/local-check.sh STATEMENT ARCHIVE` runs B2-B3 and S3 in the
environment image (no signing), so a prover knows the verdict before committing.

### 3.11 The devnet beta: checking by allow-list

The public devnet deployment (§5.1) keeps its checker on this box, whose sandbox is rootful Docker next to a
validator and wallets (§3.6, §3.10). The owner's rule for it (2026-12-09): anyone may browse, post and submit, but
**the checker builds code only from wallets on an allow-list**; every other upload is stored and shown as "waiting
for the checker (devnet beta: checking is by invitation)" until the checker has a server of its own.

* **The list** is a file on the checker machine, one address per line (`#` starts a comment):
  `~/.config/lean-proof-market/devnet/allow.txt`, the checker's `LPM_ALLOW`. It is read again for every job, so an
  edit takes effect without a restart. `LPM_ALLOW=open` means no restriction (tests; a checker on its own server);
  unset, neither checker process starts.
* **Which wallet an upload is from.** A *submission*: the signer of its Submit transaction (the instruction's first
  account, which the program requires to sign). The commitment in that instruction binds the archive's sha256, so
  the bytes built are the bytes that wallet committed to; naming a listed wallet as payee gives nothing. A
  *statement package*: a wallet's signature (wallet-standard `solana:signMessage`) over
  `"Lean Proof Market (<cluster>)\nI am uploading this statement package for the checker's preflight.\nstatement: <statement_hash hex>\n"`
  (`market.js uploadMessage`), sent with the upload as headers `X-Wallet` and `X-Signature` (base58). The statement
  hash covers every file of the package, so the signature cannot be moved to other code; replaying it only asks
  again for what its wallet asked for. A package may carry several wallets' signatures (16 kept). An upload with no
  signature, or a wallet without `signMessage`, is stored and waits.
* **What is built.** A preflight: only if a listed wallet signed the package's upload. A check: only if a listed
  wallet signed the Submit **and** a listed wallet signed the upload of the bounty's statement package (a check
  compiles the statement's files with the solution). A commitment never revealed still gets its `lapsed` record
  whoever made it: that builds nothing.
* **Enforced twice.** The backend makes preflight and check jobs in one place (`queueAllowed`), only for uploads
  that pass, and hands a job out only if it still passes (the list can shrink); with each job it sends the listed
  wallets' signatures (`statement_auth`). The build host and the signer trust none of that: before any sandbox
  starts each recomputes the statement hash from the package's bytes and verifies a listed wallet's signature over
  it, and reads the Submit transaction from the chain through its own RPC (the build host at `confirmed`, the signer
  at `finalized` as in S1), checks that its commitment is the archive's, and looks its signer up in the file. A job
  that fails is not built, and no record is signed for it. A compromised backend can therefore not make this box
  build an outsider's code; it could only withhold jobs.
* **How the backend learns the list**: from the checker. Both checker processes `PUT /internal/allow` (bearer
  token) whenever the file's content changed; the backend keeps it on its volume and starts with an empty list (no
  one) until told. `ALLOW_LIST` in the backend's environment overrides this (addresses separated by commas, or
  `open`). `/api/config` says `checking: "allow-list"` and `GET /api/allowed?wallet=` answers for one wallet (the
  list itself is not published).
* **Cost, accepted for the beta**: a waiting submission is unresolved, so the indices above it on the same bounty
  cannot be awarded (§1.5) until its wallet is invited, the checker opens, or the bounty expires and is refunded.
  Any wallet can therefore stall a devnet bounty by committing and revealing first. Test tokens only.
* Tests: `server/test/run.mjs` (the allow-list block: unsigned, unlisted, forged and replayed signatures, a listed
  payee with an unlisted signer, the list growing and shrinking, restart), `checker/test/api.mjs` (jobs for
  unlisted wallets handed to both processes with a stand-in `docker` first on `PATH`: it is never called; then a
  listed wallet's jobs through the real sandbox), and the outsider of `scripts/e2e.mjs`.

---

## 4. Fees, buyback, treasury

### 4.1 Fee arithmetic

* SOL: at `Release`, `a = lamports(bounty) − base`, `f = a / 20` (integer division: `⌊a · 500 / 10000⌋` exactly, with
  no overflow), winner `a − f`, fee vault `f`. `f + (a − f) = a`: nothing is created or lost; `f ≤ 0.05 a < f + 1`.
  Below 20 lamports the fee is 0.
* $LEAN: no fee; the winner gets the whole vault.
* When: at payout only. Refunds, cancels and vetoed awards pay no fee. Rationale: the market earns only when a proof
  is paid for, and a sponsor whose bounty finds no proof gets everything back.
* Minimums: none on chain. The app lists only bounties worth at least a listing minimum (proposed: 0.1 SOL, or $LEAN
  of similar value; §6.6), and the checker may skip bounties below it.

### 4.2 The pool, measured

`A9NyGSn7wUFMhH1SJpw2AwFepErrTGv1DkwWjBEKYoEn` (Lean AMM `AMXwyCL9…`), read from mainnet at slot ~478,888,543
(`getProgramAccounts`, decoded with the layout in `LeanAmm/Program.lean`): mint A = native mint (9 decimals), mint B =
$LEAN (6), fee 100 (1%), reserves 1.822374081 SOL and 208,496.888845 $LEAN, vault A `GEfnCjQERadwKALXDJmotA2x49LDCNttQ9oBemgybYEg`,
vault B `HrST2LuBYAm5QKd3z2TqFkH1djzvGgLCTWu75CBRCTXy`, authority `3tA9Df6V6348dCBXAsXtR1MdLHwHmeP9idcxwAcRxrM4`, not a
curve pool. A buyback is a swap in direction 0 (A for B).

The pool is shallow. With the AMM's formula (`out = in·0.99·resB / (resA + in·0.99)`), 0.01 SOL buys about 1,126
$LEAN against 1,144 at the spot price (1.5% below spot: 1% fee, 0.54% impact); 0.1 SOL pays about 5% impact plus the
fee. Buybacks must be small and frequent.

### 4.3 How the buyback runs safely

The danger: whoever learns that a swap of a known size is coming can buy first and sell after (a sandwich). A pool
price read in the same transaction can be moved by the attacker, so a min-out computed on chain from the pool's
reserves protects nothing.

| Option | Safety | Cost |
|---|---|---|
| Permissionless crank, no price bound | sandwichable, loses up to everything | none |
| Permissionless crank, min-out from the pool's reserves | the attacker sets the reserves | none |
| Permissionless crank, TWAP | sound if the TWAP is; the AMM keeps no price accumulator (its 256-byte pool has none), so it needs an AMM upgrade or an observer program cranked regularly | most code |
| **Authority-signed crank with `min_out`, caps, interval** (chosen) | the authority sets `min_out` from an outside reference; a sandwich can take at most the tolerance; a stolen key loses at most `max_in` per `interval` | a hot key, trust in it |
| Custodial (multisig withdraws fees and buys by hand) | as good as the multisig | no treasury program; no on-chain guarantee that fees become $LEAN |

The bot (backend crank): hourly; if the fee vault holds at least 0.005 SOL, `amount = min(max_in, fees)`; expected out
from the pool's reserves read just before sending and from an outside price (Jupiter's price API, as Lean AMM's page
uses); `min_out = min(both) × 0.99`. Proposed limits at today's depth: `max_in` = 0.5% of the pool's SOL reserve (about
0.009 SOL now; adjusted by the treasury authority as depth changes), `interval` = 1 h; so a stolen buyback key can
waste at most about 0.2 SOL a day, and the program's own `min_out` check bounds each swap. Sending through a private
relay (e.g. a Jito bundle) further reduces exposure; optional.

### 4.4 Treasury control

* $LEAN leaves the treasury only through `Fund`, into the vault of an OPEN $LEAN bounty whose refund goes back to the
  treasury: so it ends with a prover or back in the treasury.
* SOL leaves the fee vault only through `Buyback`, into the treasury's wSOL account and on to the pool; the bought
  $LEAN arrives in `lean_acct`.
* The treasury authority (multisig) posts the project's bounties (as their sponsor, with `refund_to = lean_acct`),
  funds them, sets the buyback authority and limits. It cannot withdraw.
* Trust that remains: the treasury authority chooses the statements; it could post a bounty it can trivially win
  through an accomplice. Defense: all treasury bounties are public with their preflight flags; the authority is a
  multisig. And the upgrade authority can change any program.

---

## 5. Backend, indexer, app

### 5.1 Components

| Component | Where | Code |
|---|---|---|
| App | Vercel project `lean-proof-market`, Root Directory `web`, domain `proofs.leanclient.app` (leanclient.app's DNS is on Vercel) | static, esbuild-bundled, `@solana/web3.js` and wallet-standard, as Lean AMM's page |
| API, indexer, uploads, job queue | Railway project `lean-proof-market`, service `lpm-api`, with a volume; built from the repository root (`Dockerfile`) | `server/index.mjs`, Node, no dependencies, as Lean AMM's backend |
| Cranks (release, buyback) | inside the backend when it is given their keys; in the public deployment a process of their own beside the checker, so that no key is on Railway | `server/crank.mjs`, `scripts/crank.mjs` |
| Build host, signer host | dedicated server, small VPS (devnet beta: this box, by allow-list, §3.11) | `checker/` |
| Watchdog | anywhere (the owner's machine, or Railway as a separate service) | `scripts/watch.mjs` |

*As deployed on devnet (2026-12-09)*: the app at `https://proofs.leanclient.app`, the API at
`https://lpm-api-production.up.railway.app`; the backend's only secret is the checker's bearer token, and its
receipt key is made on its volume at first start (`receipt_key` in `/api/config`; the signer pins it). Build host,
signer, cranks and watchdog are systemd services on this box (`deploy/`), in one slice capped at 24 GB that also
holds the sandbox containers. The node is devnet's public RPC: the relay answers a repeated read from a
two-second cache and retries a 429 twice; the indexer backs off after a failed pass.

The backend's lessons from Lean AMM carry over: parse requests inside `try`, per-address limits, upload slots counted
after the body is read, body and time caps, client address from `X-Real-IP` on Railway, the RPC key never in logs,
never crash-test production.

### 5.2 Indexer

* Bounties: `getProgramAccounts(market, dataSize 448, memcmp magic at 0, memcmp official config at 16)`, every 10 s;
  treasury: its config, wSOL and $LEAN accounts.
* History: `getSignaturesForAddress(bounty)` and `getTransaction(…, maxSupportedTransactionVersion: 1)` (Lean AMM met
  v1 transactions on mainnet): Submit (index from the program's log, prover, payee, commitment, slot, block time),
  Award, Veto, Release, Refund, and transfers into the escrow. Closed bounties are found from the program's own
  signatures. State is rebuilt from chain on restart and kept as JSON lines on the volume.
* Files on the volume, by sha256: statement packages, archives, exports, logs, records.

### 5.3 Public API

| Method | Path | What |
|---|---|---|
| GET | `/api/config` | official config and program ids, the checker key in force (`checker`; `next_checker`, `next_from` while one is pending), `R`, environments, listing minimums, `receipt_key` |
| GET | `/api/bounties?state=&kind=&program=&wallet=` | list with live reward; `wallet`: the bounties it sponsored or committed to, with `mine: {sponsor, claims}` |
| GET | `/api/bounties/:bounty` | detail: fields, live reward, submissions and their status, verdicts, preflight record |
| POST | `/api/statements` | upload a package (`.tar.gz` ≤ 5 MB), optionally signed by a wallet (headers `X-Wallet`, `X-Signature`, §3.11) → `{statement_hash, job, waiting}`; starts preflight, or stores the package to wait (`job: null`, `waiting`: the note to show) |
| GET | `/api/allowed?wallet=` | `{allowed}`: does the checker build for this wallet (§3.11) |
| GET | `/api/statements/:hash` | file list and sources, preflight record, the kernel's print, `subject` (`bytecode` or `model`) |
| GET | `/api/statements/:hash/package` | the package as uploaded (for `checker/local-check.sh`) |
| POST | `/api/submissions/:bounty/:index/archive` | upload (`.tar.gz` ≤ 10 MB); accepted only if it matches that index's on-chain commitment and arrives within `R`; returns a receipt signed by the backend (upload time) |
| GET | `/api/verdicts?bounty=&after=&limit=` and `/api/verdicts/:hash` | records with signatures; `after=<hash>` pages forward, oldest first (`after=` 64 zeros: from the first); without it the newest `limit` |
| GET | `/api/logs/:hash` | build and check logs |
| GET | `/api/archives/:sha256` | an archive, once its bounty is closed |
| GET | `/api/treasury` | fee vault balance, buybacks, treasury $LEAN, treasury bounties |
| GET, POST | `/api/programs`, `/api/programs/:address` | the directory of programs (§9.6) |
| POST | `/api/rpc` | whitelist relay for the page (mainnet's public RPC refuses browser origins), passing only the market's and treasury's instructions and the transfers the page sends |

### 5.4 Checker API (internal, bearer token, build host and signer only)

| Method | Path | What |
|---|---|---|
| GET | `/internal/jobs?role=build\|sign&limit=` | `{jobs: [{id, type: "preflight"\|"check", bounty, index, statement_hash, env_hash, env, archive_sha256, upload_receipt, statement_file, export_sha256, log_sha256, exit_code, lapsed, statement_auth}]}` (`statement_auth`: `[{wallet, signature}]`, the allow-listed wallets that signed the statement's upload); taking a job leases it (70 min for a build, 20 for a signature), then it is offered again |
| GET | `/internal/files/:sha256` | a package (`statement_file`: the sha256 of its `.tar.gz`; `statement_hash` is a manifest hash), archive, export or log |
| POST | `/internal/jobs/:id/export` | build host: `application/octet-stream`, headers `X-Exit-Code` and `X-Log-Length`, the body the build log (≤ 8 MiB) followed by the export (≤ 2 GB; empty: none) → `{ok, log_sha256, export_sha256}` (`null`: no export); the job moves to the signer |
| PUT | `/internal/allow` | the checker's allow-list, JSON `{wallets: [base58]}` (§3.11) → `{ok, wallets}`; jobs are then made for stored uploads that now pass |
| POST | `/internal/jobs/:id/result` | signer: JSON `{record, verdict_hash, signature, checker}` (§3.8) → `{ok, hash}`. Accepted only if signed by the checker in force, chained onto the last stored record (the signer reads it from `/api/verdicts?limit=1` before each job), and about this job's bounty, index and archive (or statement). The signer sends an Award only after its record is stored, and takes a record the backend refused back out of its log; the backend learns of Awards from the chain |

One client implements this for both sides, `api()` in `checker/common.mjs`: the build host and the signer use it,
and the backend's tests drive the real backend with it. A submission not revealed within `R` gets a sign job with
`lapsed: true` and no archive, for the signer's `lapsed` record. A posted `error` record re-queues its job after
5 minutes, at most 5 times. The signer trusts nothing from this API that it can read from chain, and re-checks
every file by hash. The backend imports `web/src/market.js` and `web/src/pkg.js`, so it is deployed from the
repository root.

### 5.5 Pages

* **Directory** and **Program**: §9.6 (the front page since 2026-12-09).
* **Browse** (`#bounties`): open, awarded and closed bounties; filters by token, program, campaign; reward, expiry, flags.
* **Bounty**: the statement (source with the kernel's print beside it), preflight flags and sanity badges, program id
  with build-match status and verified-build status (OtterSec's API, as leanclient.app/verify does), reward and top-up,
  countdowns (expiry, grace, veto window), submissions (index, payee, time, status), verdict and log links,
  actions (top up, submit, cancel or refund, release when due), "run the check yourself" instructions.
* **Post**: upload the package → preflight result → token, amount, expiry → one transaction.
* **Submit**: choose the archive (hashed in the browser), payee (defaults to the wallet or its $LEAN associated
  account) → commit transaction → automatic upload; warns when the reveal window is closing.
* **My bounties / my claims**: by connected wallet.
* **Treasury**: fee vault, buybacks (with min-out and received), treasury bounties.
* **Checker**: key, code commit, environments, the verdict log, how the check works, the watchdog's status.

### 5.6 Published logs

Every preflight and check produces a signed record (§3.8), the build log and the export's hash; all are public at
`/api/verdicts` and `/api/logs` (archives after the bounty closes). Records form a hash chain (`prev`); each Award
puts its record's hash on chain. A weekly copy of the record log goes to IPFS (the project already pins with Pinata).

---

## 6. Threat model and open questions

### 6.1 Threats

| Threat | Effect | Mitigation |
|---|---|---|
| Checker key stolen | can award any bounty with ≥ 1 submission to any payee (the program does not know payees per index) | `delay` veto window; the watchdog checks every Award against the commit records and published verdicts and alerts; the admin vetoes and rotates the key; key on a separate signer host (HSM optional) |
| Admin key stolen | can install its own checker and not veto | admin is a multisig; admin changes are public and watched; a new checker is in force only `delay` after the change (§2.3), so the watchdog sees it first |
| Upgrade authority stolen | can rewrite any rule | multisig; announced, verified upgrades; immutability later |
| Treasury authority stolen | can fund bounties it wins | multisig; public statements and flags |
| Buyback key stolen | wastes at most `max_in` per `interval` to slippage | caps, interval, program-checked `min_out`, rotation |
| Checker down | no awards; after `expiry + grace` sponsors refund | grace sized for outages; alerts |
| Kernel bug | a false proof accepted | two independent kernels must accept; advisory third |
| Vacuous statement | sponsor pays for nothing, or provers chase the impossible | §6.2 |
| RPC lies to the signer | wrong commit or payee | signer uses its own RPC provider; the watchdog uses another |

The **watchdog** (`scripts/watch.mjs`, anyone can run it): for every Award, fetch the Submit record of that index and
check commitment and payee match, fetch the verdict record by its hash and check that the Award's own signer signed
it, its fields and the chain (records may be signed by any checker key the config has named); alert (and, for the
owner, propose the Veto transaction) on any mismatch; report every SetConfig.

### 6.2 Vacuous or trivial statements

Sponsors are warned, not blocked: TRIVIAL and REFUTED probes, missing sanity theorems, satisfiability of hypotheses not
shown, unmodelled syscalls, non-v3 build, chain bytes differ (§3.4). Statement templates come with both sanity
theorems. The app shows the flags on the bounty page for provers too. A sponsor who posts a trivially true statement
loses its reward; that is the sponsor's risk, stated in the terms.

### 6.3 Griefing

* **Submit spam.** Costs only transaction fees. Effects: (1) a single submission removes the sponsor's cancel right
  (refund then waits for `expiry + grace`); (2) many revealed junk archives lower in index delay an award (each must
  be resolved first), bounded by the check budget and the build host's parallelism. Off-chain limits: per-payee and
  per-address upload limits, checks of a bounty run in parallel, junk that fails fast costs little. If it becomes a
  problem: a submit fee set by the sponsor at Post and paid into the bounty by a System transfer in `Submit` (it would
  add the kit's proven System-transfer call to the program). Open question (§6.6).
* **Dust top-ups**: harmless (they only add to the reward).

### 6.4 Legal and financial notes (to take advice on)

Stated neutrally, for the owner to discuss with counsel before mainnet:

* Using a protocol fee to buy a token and hold it in a treasury can be read as value accruing to that token's holders,
  which some jurisdictions consider when deciding whether a token is a security or an investment contract. The
  treasury spending only on bounties, and the treasury authority's control over it, are facts counsel will want.
* Bounties are payments for services to pseudonymous parties: tax treatment for sponsors and winners, sanctions
  screening of payees, and whether the operator has reporting duties.
* The operator holds an award key, a veto, and upgrade authority over escrowed funds: counsel may treat this as
  custody or control; terms of service should state the checker's role, the veto, the refund rules and that proofs
  are not audits.
* Intellectual property: submissions are published; the terms should have submitters license their proofs (e.g.
  Apache-2.0, as the kit and AMM).
* Statements about third parties' programs: a bounty implies nothing about the program's safety; the app should say so.

### 6.5 Out of scope for v1

Multiple winners, partial payouts, tokens other than SOL and $LEAN, git-URL submissions, on-chain ed25519 verification
of the checker (the transaction signer is enough), several checkers (k-of-n) or a decentralized checker, a Mathlib
environment, disputes beyond the veto, expiry extension, a submit fee, sponsor reputation, an on-chain TWAP, the
whole-program bytecode proof of the market (attempted, not proven).

### 6.6 Open questions for the owner

1. **Treasury program or custodial buyback?** Designed: an on-chain treasury that can only buy $LEAN and fund bounties.
   The lighter alternative is a multisig that receives fees and buys by hand (no treasury program).
2. **Buyback venue.** Only the Lean AMM pool (1.82 SOL deep today) as specified; buying where $LEAN is deepest would
   cost less, but needs other integrations.
3. **Veto window and admin powers.** 48 h `delay` and an admin veto are proposed; also: should a change of the checker
   key take effect only after a timelock (e.g. `delay` + 1 day), so watchers can react?
4. **Submit fee** against spam (none in v1)?
5. **Listing minimum** (proposed 0.1 SOL or the $LEAN equivalent) and whether the checker skips smaller bounties.
6. **Hosting**: a dedicated build server and a small signer VPS (cost); may development use this box at low priority
   with only our own test corpus?
7. **Key custody**: checker key in a file on the signer host, or in an HSM; admin, treasury authority and upgrade
   authority as one multisig or separate ones; who holds the keys.
8. **Immutability**: make the programs final after a stable period, or keep upgradeable behind the multisig?
9. **Close the $LEAN vault** at payout (one more call; returns 0.002 SOL per bounty)? (Answered in §6.7: yes; built.)
10. **Legal advice** before mainnet (§6.4).
11. **Statements about non-Lean programs**: allow model-level bounties at launch, or bytecode statements only?

---

### 6.7 The owner's answers (2026-12-08)

* **Checker host:** this box for devnet, at low priority (nice, LEAN_NUM_THREADS ≤ 4, one job at a time), sandboxed
  with no network, test proofs only. Before mainnet it moves to a dedicated build server plus a small signer VPS.
* **Buyback:** the on-chain treasury program as designed (§2.5, §4), through the Lean AMM SOL/$LEAN pool.
* **Statements:** both kinds at launch: about the deployed bytecode (kit sBPF model) or about a Lean model of the
  program's source, and the app labels clearly which kind a bounty is.
* **Defaults taken for the other questions, until the owner says otherwise:** veto window 48 h on mainnet (short on
  devnet); a change of checker key takes effect after the veto window; no submission fee in v1; listing minimum
  0.1 SOL (or its $LEAN equivalent); on devnet one key file per role, on mainnet multisigs and the checker key off
  this box; programs upgradeable during devnet; the $LEAN vault is closed at payout; legal advice before mainnet.
* **Public devnet deployment (2026-12-09):** "Public site, checking by allow-list": the app and the backend are
  public, and the checker on this box builds only for the owner's and invited testers' wallets; everything else
  waits, visibly, until the checker moves to its own server (§3.11).
* **Devnet wallet:** `APZHcFXNkypZEsgUDoR2G7BGNtjjFy98HBeaBpRRnv5B` (`/home/ubuntu/.config/lean-proof-market/
  devnet-deployer.json`, outside the repo), funded with devnet SOL. Scripts may use it on devnet only.

## 7. Build plan

### 7.1 Repository layout

```
DESIGN.md
lakefile.toml, lean-toolchain      requires lean-solana-kit v0.2.0 (Lean 4.36.0)
Market/Program.lean                market program
Market/Proofs.lean                 its source theorems (Kit)
Treasury/Program.lean, Treasury/Proofs.lean
tests/                             Rust, LiteSVM 0.18.2 (as lean-amm/tests), real SPL Token, Token-2022, Lean AMM build
checker/                           env/<name>/Dockerfile, envs.json, build.sh, sign.mjs, Compare.lean, lint,
                                   local-check.sh, corpus/{honest,malicious}/
server/index.mjs                   API, indexer, uploads, job queue, release and buyback cranks
web/                               the app
scripts/                           devnet-setup.mjs (prints the steps; runs those with no CLI), e2e.sh and e2e.mjs
                                   (the end-to-end run, local validator or devnet), watch.mjs
devnet.json                        the devnet addresses (public keys only)
keys/                              gitignored; never committed (devnet keys live in ~/.config/lean-proof-market/devnet)
Makefile                           build, test, proofs, prove (lsk), onchain
```

Module roots must not be `Spec` (the kit owns it).

### 7.2 Frozen interfaces

This document freezes: the three account layouts (§2.3, §2.5) and magics; every instruction's tag, account order,
data encoding and error codes (§2.4, §2.5); PDA seeds `["vlt1", bounty]` and `["trs1", treasury_config]`; the
commitment formula; the statement package rules, manifest hash and lint; the environment registry and `env_hash`;
the archive rules; `Bounty.Target` and `Solution.target`; the verdict and preflight records, their hashing and
signature prefix; the Award transaction; the public and internal APIs (§5.3, §5.4). A change needs an edit of this
file first.

### 7.3 Milestones

| | What | Done when |
|---|---|---|
| M0 | this design | owner answers §6.6 |
| M1 (parallel) | program builder: market; checker builder: build + signer pipeline offline, corpus; app builder: indexer and API against LiteSVM fixtures and a local validator, pages with fixtures | each piece's tests (§7.5) pass |
| M2 | integration on a local validator (Agave 4.3 binaries; the 3.x CLI does not know sBPF v3) with SPL Token, Token-2022 and the Lean AMM build loaded; treasury program | the e2e script passes locally |
| M3 | devnet (§7.6): both programs, test mint, Lean AMM and pool, checker hosts, app on a preview domain | the e2e script passes on devnet; a public trial with invited provers |
| M4 | review: an adversarial review of programs, checker and backend (as done for Lean AMM); fixes; optionally an external audit | findings closed |
| M5 | mainnet: fresh wallet funded by the owner, programs deployed and verified, configs initialized, upgrade authority to the multisig, `proofs.leanclient.app` live | first treasury bounty posted |

### 7.4 Three builders

* **Program builder** (`Market/`, `Treasury/`, `tests/`): the two programs exactly as §2, source theorems (§2.8),
  `lsk prove` attempted and its result written down, LiteSVM tests, a `devnet-setup.mjs` that prints the deploy and
  init commands (the owner runs them; no keys are made by the scripts). Delivers to the others: `build/market.so`,
  `build/treasury.so`, an instruction-builder module in JS (`web/src/market.js`, shared with the server) and a
  fixtures file of encoded instructions and account images.
* **Checker builder** (`checker/`): the environment image and CI, `build.sh` (B1-B4), `sign.mjs` (S1-S5, Node with no
  dependencies: ed25519 by Node's crypto, legacy transaction serialization by hand), `Compare.lean`, the lint,
  preflight with probes, `local-check.sh`, the corpus. Delivers: the API client side of §5.4 and sample records.
* **App/backend builder** (`server/`, `web/`, `scripts/watch.mjs`): indexer, API, uploads with commitment checks,
  job queue, release crank, buyback bot, relay, pages. Uses the program builder's JS module and fixtures, and the
  checker's sample records, until the real pieces arrive.

### 7.5 Tests that prove each piece

**Program (LiteSVM)**, each a pass/fail check:
* InitConfig/SetConfig: success; unsigned config; re-init; wrong admin; bounds.
* Post, SOL and $LEAN: success; unsigned or initialized bounty; wrong owner or size; expiry in the past or beyond two
  years; vault of the wrong mint, wrong owner, with a delegate, with a close authority, not the PDA; `vault_auth`
  signed; wrong refund account.
* Submit: success and index log; after expiry; closed bounty.
* Award: success; wrong or unsigned checker; index out of range; after `expiry + grace`; payee = sponsor, fee vault,
  bounty, vault, or (for $LEAN) a non-$LEAN account; already awarded.
* Veto: success; wrong admin; after the window.
* Release: SOL fee arithmetic for 0, 1, 19, 20, 21, 1 SOL and 2^63 lamports of escrow (lamports conserved
  exactly, bounty gone); before the delay; wrong winner, fee vault or sponsor; $LEAN with a real Token-2022 mint
  carrying metadata extensions as mainnet's; top-ups after posting included in the payout.
* Refund: cancel with zero submissions; cancel refused after one; expiry refund by a third party; too early; awarded
  bounty refused; duplicates refused.
* Treasury: Init checks; Buyback against the real Lean AMM build and a pool in LiteSVM: success (fees → $LEAN in
  `lean_acct`), over `max_in`, before `interval`, `min_out` not met (AMM refuses; with an AMM stub that pays less, the
  program's own check refuses), wrong pool or accounts, would dip below `base`; Fund: success, bounty of another
  program, SOL bounty, refund not to the treasury, closed bounty.

**Checker**: the corpus must give the expected verdicts, repeatably:
* honest: the toy statement; `lsk new` counter's `Refines` statement with its `lsk prove` proof; a refine_auto proof
  with calls (tests/cpi style); a proof using `Bounty.*` helpers.
* malicious: each row of §3.9 (sorry, axiom, `native_decide`, `implemented_by`/`extern` used in a proof,
  `skipKernelTC` + `addDecl`, redefinition of the statement or of a constant in its closure, wrong type, universe
  polymorphic target, target as an axiom or opaque, `#eval` and `initialize` attempting file writes, network and
  reading `/proc`, infinite elaboration, memory bomb, fork bomb, huge export, symlinks and `..` in the archive, a
  lakefile, an `.olean`, unicode look-alike names); a statement package failing the lint; a statement with an
  unmodelled syscall; a TRIVIAL and a REFUTED statement.
* the signer refuses: a forged export from a "compromised" build host (e.g. the honest export with a changed type),
  a commitment mismatch, an upload past `R`, a lower index unresolved.

**App/backend**: indexer against fixtures and a local validator; upload limits and commitment checks; the relay
whitelist; crash tests on a local copy only.

**End to end (`scripts/e2e.sh local|devnet`, which runs `scripts/e2e.mjs`)**: on a local validator it deploys the
three programs with the Agave 4.3 CLI and makes the test $LEAN mint (Token-2022 with metadata pointer and token
metadata), the pool and both configs; on devnet it uses what `devnet-setup.mjs` made. Then, with the backend and the
checker running (sandboxed, one sandbox at a time): the toy and counter statements are uploaded and preflighted; a
SOL bounty (toy) gets a malicious (`sorry`) and an honest archive (the backend refuses an archive that is not the
committed one), a $LEAN bounty (counter, a bytecode statement) an honest refinement proof; the checker rejects one and
awards the others; one award is vetoed; the backend's crank releases after `delay` (5% fee into the fee vault, the
$LEAN vault closed); its buyback crank swaps fees through the Lean AMM pool into the treasury; the treasury authority
posts a $LEAN bounty refunding to the treasury, funds it with the bought $LEAN and cancels it; the vetoed bounty is
refunded by anyone after `expiry + grace`; a bounty with no submission is cancelled. Every balance is checked
exactly from the transactions' own records; then the backend's views, the record chain, and the watchdog.

### 7.6 Devnet setup

There is no $LEAN and no Lean AMM pool on devnet; the flow is exercised with stand-ins:

* **Test $LEAN**: a Token-2022 mint with 6 decimals, the metadata pointer and token metadata extensions as on mainnet
  (name "Lean Client (devnet)"), freeze authority none. Unlike mainnet, the devnet admin key keeps the mint
  authority, for a faucet (the backend's "get test $LEAN" faucet is not built yet).
* **Lean AMM on devnet**: the same bytes mainnet runs (c4f6e7e8…, `tests/programs/lean_amm.so`), and a pool native
  SOL / test $LEAN opened with OpenPool at 1% fee, 0.5 SOL and 57,500 test $LEAN (mainnet's price, a quarter of its
  depth, to spare devnet SOL). The treasury config points at this AMM and pool. A real AMM rather than a stub, so
  that the Buyback call is tested as it will run.
* All three programs deployed by the owner's devnet deployer (also their upgrade authority); one key file per role
  in `~/.config/lean-proof-market/devnet/` (mode 600, outside the repository); official devnet configs; timing
  `delay` 60 s, `grace` 15 min, `R` 5 min; buyback `max_in` 0.01 SOL, `interval` 60 s. The addresses are in
  `devnet.json`.
* `scripts/devnet-setup.mjs` prints every command in order (keygen, deploy, mint, pool, inits) and runs the steps
  that have no CLI; `scripts/e2e.sh devnet` then runs the backend and the checker on this box and the scenario.

### 7.7 Mainnet steps (later)

A fresh deployer wallet (made at that time, kept in `keys/`, gitignored) whose address and required amount are given to
the owner to fund; the owner deploys; verify both programs with Lean Verify and OtterSec; initialize the market config
(official) and the treasury config with the real AMM, pool and $LEAN accounts; set the admin, treasury authority and
upgrade authority to the multisig; fresh checker and buyback keys; app to `proofs.leanclient.app`; no deployment details
in README files unless the owner asks.

---

## 9. The directory of programs

Lean Proofs' front page. Anyone lists a program's address; for every listed program the backend reads three facts,
keeps reading them, and ranks the rows by them. Nothing on it is an opinion: each fact is a read of the chain or a
record the checker signed, shown with where it came from. It is designed against a hostile project (§9.9): one
that wants a top row for a program with a hidden drain, and controls everything a project can control. Built 2026-12-09 (`server/programdata.mjs`,
`server/programs.mjs`, `checker/standards.mjs`, `checker/inside/Standard.lean`, the app's `#`, `#p/<address>`).

### 9.1 Listing

`POST /api/programs` with JSON `{address, cluster: "mainnet-beta" | "devnet", name?, url?, description?}`. Open to
anyone; **listing runs no code** (an address is read from the chain, nothing is built). The backend reads the
account now and lists it only if it is an executable program of a known loader on that cluster; the row is kept as a
`prog` line of `state.jsonl`. Listing the same address again changes nothing (the first listing's texts stay).

* Limits: a 4 KB body; 8 attempts in ten minutes from one address (each attempt costs reads of a public node), 120
  accepted listings an hour from everyone, `PROGRAMS_MAX` rows (2,000).
* The lister's texts are shown, so they are cleaned (one line, NFC, no control, bidirectional or zero-width
  characters; name ≤ 48 characters of plain ASCII, so that no look-alike letter passes for another name; description
  ≤ 280 characters; the link must be `https` with a host and no credentials) and rendered as text. They are inputs of
  nothing: the row's identity is the address, which leads every row and page, and the name follows in quotes marked
  *self-described*. Two rows may carry the same name; they cannot carry the same address. A name or description with a claim word (audited, safe, guaranteed, risk free, verified,
  official, certified, …) is refused: the page states facts, and a lister's text stands beside them. The program
  page labels these texts "from whoever listed it, not checked".
* The owner can hide a row or replace its texts: `PUT /internal/programs` (bearer token) with `{address, cluster,
  hidden?, name?, url?, description?}`, kept as `progset` lines. A hidden address cannot be listed again.

### 9.2 Fact one: frozen

Read from the program's own accounts (`server/programdata.mjs`, `factsOf`):

| Loader (the account's owner) | Reading |
|---|---|
| upgradeable loader | the program account (tag 2) names its program-data account; that account's header is a 4-byte tag (3), the slot of the last deployment (8 bytes), an option byte and 32 bytes of upgrade authority, and the code follows at byte 45. **Frozen** when the option byte is 0 (no authority); **upgradeable** with the authority's address otherwise; **closed** when the program-data account is gone, of another owner or emptied |
| loader v1, v2 | **frozen**: these loaders have no upgrade instruction (the code is the program account's data) |
| loader v4 | header: slot (8), authority or next version (32), status (8). Finalized is **frozen**, deployed is **upgradeable**, retracted is **unknown**. Written from the loader's published layout and tested on made-up accounts only: no v4 program was at hand |
| native loader | **unknown** ("built into the validator: it changes with the cluster's software") |
| anything else, or not executable | not a program: not listed; a listed one that stops being a program reads **unknown** |

"Unknown" is never rounded to frozen. The row shows the authority, the last-deploy slot, the loader, and the time
and slot of the reading.

### 9.3 Fact two: build match, and stale proofs

The rule is §3.3's, in one place for the checker's preflight and the directory (`digestsMatch`, `bytesMatch`,
`chainMatch` in `server/programdata.mjs`; `checker/sign.mjs` imports it): the program's bytes on chain are the
pinned `program.so` followed by zeros only. The backend keeps no chain bytes: of the code it keeps the sha256 with
trailing zeros trimmed, the trimmed length and the stored size, and compares those with the same three numbers of
each statement package's `program.so` (which it has, from the upload). Equal hash, equal trimmed length and a stored
size at least the file's is exactly "the file, then zeros".

Every bytecode property is compared with the code as last read. When they differ the property is **stale**: the
program was upgraded since, or never ran that build. A stale property is shown, marked, and does not count. The
program-level verdict is `match` (every proven bytecode property is of the code on chain; or nothing is proven and
a posted statement's build is on chain), `stale`, `differs` (builds are pinned, none proven, none on chain) or
`none`.

**Reading.** On listing, then again every `PROGRAMS_REFRESH` seconds (600) per program, one program at a time, the
stalest first. The first read of a program is 64 bytes; the code is read whole only when the last-deploy slot or the
program-data address changed (code changes only by a deployment, which sets the slot), and then the header is taken
from that same read. The facts are kept with `read_at` and `read_slot` (`pfact` lines: written when a fact changed,
otherwise every six hours). The market's own cluster is read through its RPC node; the other cluster through a
second, read-only client (`MAINNET_RPC_URL` or `DEVNET_RPC_URL`, the public endpoint by default) that is sent
account reads and `getSlot` and nothing else: no wallet, no transaction, no secret. Rate limits are retried with
backoff (`rpcClient`), and a cluster whose node keeps failing waits, doubling up to ten minutes; visitors' requests
never reach a node (they are answered from the kept facts; the list is derived at most every five seconds).

### 9.4 Fact three: proven properties, and the standard's slots

A property of a listed program is: a signed `check` record with result `accepted`, of a bounty whose on-chain
`program_id` is the program, whose statement has a signed preflight with result `ok`. One per statement. Records
are the market's cluster's: a program listed on the other cluster has none, whatever shares its address. Each
property carries its statement hash, title, level, the preflight's flags, its build verdict (§9.3) and the hashes
of both records, which the page links. The level is what the statement is about: **bytecode** (the pinned
`program.so`), **source** (a standard slot applied to a program's Lean source: below) or **model** (anything else
without a pinned build). A property **counts** when its preflight raised neither `TRIVIAL` nor `REFUTED` and, at
bytecode level, its build is on chain; a source-level property that pins a build counts only while that build is
the code on chain.

Binding a property to a program by the bounty's `program_id` alone would let anyone post a statement about some
other code under a program's address. For a bytecode statement the build match closes that (the proof counts only
if the program runs the pinned bytes). A model-level statement has no such binding, which is why it is labelled,
ranks below bytecode and never fills a slot towards the top tier.

**Standard slots.** The Farm Safety Standard v1.1 (`farm/standard/`, whose README is the source of truth for what
follows) is a fixed list of seven properties, stated once as Lean definitions over an adapter a protocol supplies:
P1 no admin path, P2 custody, P3 solvency, P4 exit, P5 rewards bounded by what was funded, P6 nothing else is moved
(no step changes any account's lamports, owner or data length: a program that has it holds no SOL it could move
and nothing in Token-2022), P7 rewards per staked unit (rewards reach positions through one figure per farm, in
proportion to stake).

*What all seven mean:* a program with P1 to P7 proven of its deployed, frozen bytecode keeps users' stake in SPL
Token accounts only it can sign for, returns it only to the staker who signs, and always has it (P2, P3); cannot
stop a staker from taking principal back, whatever happens to rewards (P4); has nobody who can change a farm's
terms or reduce what someone else holds or is owed (P1); never owes or pays more reward than was really deposited
(P5), and credits rewards through one figure per farm, in proportion to stake (P7); moves nothing else (P6).
*What they do not mean:* nothing about price; nothing about the tokens (a mint authority can inflate a token, a
freeze authority can freeze a vault or an account, and then even an exit fails); nothing about anything that is
not an SPL Token account ("SPL Token custody only"); nothing about the chain beyond the model (no compute limits,
no memory faults); nothing about whether rewards come at a fair pace. **And P4 is proven of sources only, never of
bytecode: the standard has no `P4.of_build`. So no program can be Pure today, the reference farm included**; the
page says so.

v1 (five slots, 2026-12-09) was superseded the same day after a red-team review. It stays in
`checker/standards.json` as a second entry marked `superseded_by`: the checker still recognises its statements
(two were preflighted and proven before the change), the directory keeps them on the program's page, folded under "Statements of a
superseded standard", and they fill no slot and count for nothing in the row (`server/programs.mjs`: only the first entry of the file, the standard
in force, has slots; run.mjs "hostile: all five are source-level statements of a superseded standard"). A
badge must mean the standard's statement and not a statement named after it, so preflight tags a record
`"standard": "farm-safety-v1.1", "slot": "P3"` only when both of these hold:

* (a) **The files.** The package carries the standard's files, each byte for byte the pinned one, and nothing else
  in the standard's folder (`checker/standards.json`: package path → sha256; `standards.mjs` `candidates`, on the
  package's bytes, in trusted Node code). The pinned files import only the environment's modules and each other
  (checked when they are pinned), so what they define is fixed by their bytes and the environment.
* (b) **The application, and its level.** `Bounty.Target`'s value, as elaborated, is an application whose head is
  the slot's constant (`FarmSafety.P3`), declared by one of the pinned files' modules, to exactly two arguments, a
  program and an adapter. The standard's slots take the program as a semantics, and there are two ways to give
  one, both declared by the pinned files: `FarmSafety.ofBuild b` for a build's instruction words and
  `FarmSafety.ofSource e` for a Lean entrypoint. The record's `level` is decided by which it is:
  * `FarmSafety.ofBuild Spec.Built.prog`, where `Spec.Built.prog` is the constant of module `Bounty.Built` (the
    definition the sandbox generates from the package's `program.so`): **`bytecode`**. A package without a
    `program.so`, `ofBuild` of any other term, or of a `Spec.Built.prog` declared elsewhere: no slot.
  * `FarmSafety.ofSource e` for one term `e`: **`source`**. The statement is about that Lean source, whatever
    `program.so` the package carries beside it; nothing in it says the build does what the source says. A
    source-level slot is recorded and shown as "source level" and never counts towards the top tier (§9.5).
  * anything else in the program's place (a function of the package's own, the bare build, a term written in
    place): no slot.

  (`checker/standards.json`: `"build": {"arg": 0, "const": "Spec.Built.prog", "of": "FarmSafety.ofBuild", "source":
  "FarmSafety.ofSource"}`; a standard without `of` takes the program itself, as the tests' first stand-in does, and
  its level is `bytecode` when a build is pinned and `model` otherwise.) This is read by checker code inside the sandbox
  (`checker/inside/Standard.lean`), not by searching text: once from the built library, which knows the module
  that declares each constant (written to a file of its own, `standard.json`, not to the build log, where compiler
  messages could imitate a line), and once more by the signer from the export the two kernels accepted (the head
  and argument names again, one application deep). Names are compared as lists of components, so
  `«FarmSafety.P3»` is not `FarmSafety.P3`. Both readings must agree.

So none of these gets a slot (each is a corpus statement, `checker/corpus/statements/std-forged-*`, and a case of
`checker/test/api.mjs`): the standard's folder with a changed file; the pinned files carried unchanged and unused
while another module of the package declares `FarmSafety.P3`; the standard's property inside a larger statement
(`P3 … ∨ True`); the slot applied to a program that is not the pinned build; under a standard that takes a
semantics (`std-forged-sem-*`), `ofBuild` of another program and a function of the package's own in `ofBuild`'s
place, while `std-source` (level `source`, with a build pinned beside it) and `std-sem-bytecode` (level `bytecode`)
are recognised. A package that has files in the
standard's folder and earns no slot is flagged `STANDARD_NOT_RECOGNISED`. What the mechanism does not judge is the
adapter: a protocol that tells the standard the wrong vault has proven the standard's statement about the wrong
account. The page links every slot to its statement for that reason, and the `TRIVIAL` probe still applies.

**The adapter.** The standard's statements are about whatever the protocol's adapter points them at (which
account is the vault, how a position is read), and a hostile project will choose a degenerate one. The checker
cannot judge an adapter, so three things are done. A tagged record carries `adapter`: the sha256 over the slot's
arguments other than the build (each the name of a constant and the module declaring it; at source level the
entrypoint's constant is among them) and over the package's Lean
files that are neither the standard's nor generated (`adapterHash`); `Bounty.lean`, which differs from slot to slot,
is left out only when every argument is a constant declared in another file, so that seven statements over one
adapter file have one hash, and an adapter written in place has a hash of its own. The top tier requires all seven
slots under one adapter hash (§9.5): custody of one vault and solvency of another is not the standard of anything.
And the program page shows the adapter's files in full, with the hash, above everything else it derives.

A tagged preflight record has four more keys, `standard`, `slot`, `level` and `adapter`, after `chain_match`
(`PREFLIGHT_KEYS_STD`); every other record is byte for byte as before. A tagged record without a valid `level`
fills no slot. The file rules and the allow-list are as in §3.2 and §3.11 (the standard's files are sponsor files
like any other, under `Bounty/`, and must pass the lint). One word left the lint's refused list when the standard
was pinned: `init`, which the standard uses as a constructor's name (`Reach.init`). As an attribute it can only be
written inside `@[…]`, where the lint's list of allowed attributes decides, or after the command `attribute`,
which stays refused, as do `initialize` and `builtin_initialize` (`checker/test/api.mjs` has the cases).

**Pinning.** A standard with `"files": {}` fills no slot (the page says so). `farm-safety-v1.1` is pinned since
2026-12-09 from `farm/standard/` (three files: `Bounty/FarmSafety.lean`, `Bounty/FarmSafety/Chain.lean`,
`Bounty/FarmSafety/Standard.lean`):

```
node checker/standards.mjs pin farm-safety-v1.1 farm/standard/FarmSafety
```

This copies the folder's `.lean` files and the root file beside it (`FarmSafety.lean`) as a package carries them
(`Bounty/FarmSafety/…`, `Bounty/FarmSafety.lean`, their imports of `FarmSafety.…`
rewritten to `Bounty.FarmSafety.…`) to `checker/standards/farm-safety-v1.1/`, refuses them if the statement lint
would refuse a package carrying them or if they import anything of `Bounty` outside themselves, and writes their
hashes into `checker/standards.json`. Then: check that the slot constants (`FarmSafety.P1` … `P7`), the build
argument (`"build"`: the position of the program among the slot's explicit and implicit arguments, and the two
constants that make a semantics) and `"arity"` in `standards.json` are the standard's; commit `checker/standards.json` and `checker/standards/`; run `node checker/test/corpus.mjs`;
install the checker at that commit (`deploy/install.sh <commit>`) and redeploy the backend (it reads the titles and
whether the standard is pinned from the same file). A sponsor then copies `checker/standards/farm-safety-v1.1/Bounty/`
into the package unchanged; `node checker/standards.mjs carried PACKAGE` says whether the file rule holds.
Tests use a stand-in standard (`checker/corpus/standards.json`, `LPM_STANDARDS`), never the production file.

### 9.5 Tiers and order

One pure function, `tierOf` (`server/programs.mjs`), from the frozen fact and the properties; it sees no bounty and
no amount.

| Tier | When |
|---|---|
| **Pure** | frozen, and each of the standard's seven slots has a counting property at bytecode level (so: build match), all seven under one adapter hash. (None can be today: P4 has no bytecode form yet, §9.4.) A source-level or model-level property never fills a slot towards it: only a statement about the exact bytes on chain can |
| **Frozen, partly proven** | frozen, and at least one property counts |
| **Proven, upgradeable** | at least one property counts, and the code can still be replaced (or that is not known) |
| **Listed, unproven** | nothing counts (nothing proven, or only stale or flagged proofs), or the program is closed |

Within a tier (`compareRows`): more slots at bytecode level, more slots at any level, more bytecode properties,
more source-level ones, more model-level ones, fewer flagged statements. Only then, to break ties: the SOL in the program's open bounties,
the $LEAN, the older listing, the address. Mutation-kill scores (the invariant-bounty proposal) will slot in before the tie-breakers.

### 9.6 API and pages

| Method | Path | What |
|---|---|---|
| GET | `/api/farms`, `/api/farms/positions?owner=`, `/api/faucet?wallet=`; POST `/api/faucet` | the reference farm on devnet (§9.10) |
| GET | `/api/programs` | `{programs, standard, cluster, clusters, read_every}`: the rows in order, each with its texts, `facts` (`frozen`, `authority`, `last_deploy_slot`, `loader`, `programdata`, `code_sha256`, `code_length`, `read_at`, `read_slot`, `note`), `build_match`, `tier`, `slots` (per slot: level and record), `counts`, `open_bounties`, `escrow`, `records_here` |
| GET | `/api/programs/:address?cluster=` | one row with `properties` (statement, standard, slot, title, level, flags, build verdict, both record hashes, bounty), `builds` and `bounties`; `also`: the other cluster if the address is listed on both; 404 `{listed: false}` |
| POST | `/api/programs` | §9.1 |
| POST | `/api/programs/:address/mints` | `{cluster, mint}`: names a token mint for a listed program (§9.9); it must be a mint of SPL Token or Token-2022 on that cluster; at most eight per program |

* **Directory** (`/`, the front page): the ranked rows (tier, frozen, build match, the seven slots, open bounties and
  escrow, cluster, "devnet beta" on devnet rows), the unproven rows folded under the proven ones, "How to read
  this" (`/#read`), the listing form (`/#list`).
* **Program** (`/p/<address>`, `/p/<address>/<cluster>`): the three facts each with the time and slot of its
  reading, every property with its level, flags, stale mark and links to its statement, its signed check record
  and its signed preflight, the slots not proven, the program's bounties and "Fund a proof". An address that is not
  listed offers to list it.
* **Farms** (`/farms`, `/farms/<farm>[/<cluster>]`, `/farms/open[/<cluster>]`): the reference farm's own app (§9.10).
* **Bounties** (`/bounties`, `/bounties/<bounty>`, `/bounties/post`, `/bounties/mine`), with `/checker` and
  `/treasury`; a bounty's page links its program's row.

The pages were hash routes until 2026-12-09 (`#p/…`, `#farm/…`, `#b/…`, `#bounties`, `#post`, `#mine`, `#checker`,
`#treasury`), and sections written before then name them so; each still opens the page at its path (§9.15).

### 9.7 Wording

The directory says what is proven and under which assumptions, and nothing about whether a protocol is good to
use. It never calls a protocol audited, safe, guaranteed or free of risk; the top tier is named "Pure". "How to
read this" explains frozen, build match, the slots and the tiers in plain words, links the three assumptions every
bytecode proof rests on (the kit's sBPF model, its token call specifications, the runtime's behaviour at a
cross-program call), and says what no proof here covers: price risk, the tokens themselves, other programs, front
ends, keys, the validator software. Listers' texts are filtered for the same words (§9.1). A browser test
(`web/test/shots.mjs`) reads the rendered directory for them.

### 9.8 Tests

Besides what follows, every case of §9.9's table is a test.

`server/test/run.mjs`: the program-data parser (frozen, upgradeable, closed, wrong tag, short), the loaders (v1,
v2, v4 in its three states, native, not a program), the build-match rule (zeros, a changed byte, a build that ends
in zeros), the reader (the saved large read, an upgrade), tiers and order, listers' texts, and the backend on the
fixture chain with a second fake node as the other cluster: listing and its refusals, the three facts, a pure row,
cluster separation, an upgrade turning a proof stale and the row to unproven (and back), a closed program, the
limits, the owner's route, CORS, a restart from the volume. `checker/test/api.mjs` and `checker/test/corpus.mjs`:
standard recognition with the stand-in standard, the forged packages, the unpinned case, the adapter hash.

### 9.9 Threat model: the listed project is the attacker

Assume the project behind a row is a capable, well-funded attacker who wants the top tier for a program with a
hidden way to take deposits. It writes the program, the statement packages, the listing, and can pay for proofs; it
does not hold the checker key and cannot change what the chain says. The directory's answer to "is this row's tier
earned" must not depend on anything that project supplies.

**What feeds a tier.** Accounts the backend read itself (§9.2, §9.3, re-read on a timer) and records the checker
signed (§9.4). `tierOf` takes the frozen fact and the properties and nothing else; the name, description, link, a
statement's title or README, and whatever a package calls itself are never read by it.

| The project tries | What happens | Test |
|---|---|---|
| a famous or reassuring name, a description that claims proofs, extra fields (`tier`, `slots`, `facts`) in the listing | texts are *self-described*; claim words and non-ASCII names are refused; unknown fields are ignored; the tier is unchanged | run.mjs "hostile: a famous name…", "listing texts…" |
| a second row that looks like an honest program's | the address leads the row; the copy sits in its own tier (unproven) | shots.mjs "every row leads with its address…" |
| proofs of a clean build, a drain deployed | build match fails: every property stale, the row unproven | run.mjs "hostile: a frozen program with other code…" |
| proofs, then an upgrade | stale at the next reading; an upgradeable program is never above the third tier anyway | run.mjs "stale: after an upgrade…" |
| a package named after the standard: changed file, shadowing module, wrapped statement, another program in place of the build | no slot (`STANDARD_NOT_RECOGNISED`) | corpus `std-forged-*`, api.mjs |
| a record tagged with another standard, or a slot name outside the list | a custom property, no slot | run.mjs "hostile: P3's record tagged with another standard" |
| a statement that is trivially true, or refuted | flagged by the preflight; does not count | run.mjs "hostile: P4's statement flagged TRIVIAL" |
| model-level proofs of all five slots | never Pure | run.mjs "hostile: P2 proven at model level only", "all five at model level" |
| proofs of the Lean source of all five slots, with the real build pinned beside them and on chain | never Pure: the slots read "source level" | run.mjs "hostile: all five slots proven of the Lean source…", corpus `std-source` |
| `ofBuild` of another program, or a look-alike of `ofBuild`, to pass a source or model proof for bytecode | no slot | corpus `std-forged-sem-build`, `std-forged-sem-own`; api.mjs "level: …" |
| a tagged record without a level (an older checker's) | no slot | run.mjs "hostile: P1's tag carries no level" |
| different adapters for different slots | not Pure; the row says "slots use different adapters" | run.mjs "hostile: P5 proven with another adapter" |
| a bounty that names someone else's program for its own statement | bytecode: counts only if that program runs the pinned bytes; model-level: labelled, never fills a slot towards Pure | §9.4 |
| the same address on the other cluster | no records cross clusters | run.mjs "the mainnet program at the devnet AMM's address…" |
| a forged or replayed record | only records signed by the checker in force and chained are stored (§5.4) | run.mjs (checker API) |

**"Frozen" is about the program's own code.** A frozen program can still be affected from outside, so the program
page also reads and shows, as chain facts with their time:

* **Programs named in the code.** Whenever the code is read it is scanned (`scanBuild`): does it make
  cross-program calls (the system call's symbol or number), and which addresses of well-known programs (SPL Token,
  Token-2022, the associated-token program, Memo, Stake, Metaplex metadata) and of other listed programs appear
  among its bytes. Each one found is read like a listed program (frozen, upgradeable and by whom, unknown). A
  frozen program that names upgradeable code carries the warning `names_upgradeable_program` on its row.
* **Token mints.** For a mint named for the program (`POST /api/programs/:address/mints`, by anyone): its mint
  authority, its freeze authority (which can freeze a vault holding the token: shown as a red flag), its token
  program, and under Token-2022 its extensions, the ones that let someone else take, block or shrink a holding
  marked (permanent delegate, transfer hook, transfer fee, pausable, default account state, non-transferable, mint
  close authority).

These do **not** move the tier, and the page says so. Blocking Pure on them would need a mechanical link from the
proofs to "this is the stake mint" or "this is every program the code can call", and there is none today: the scan
sees constants, not addresses computed at run time, and the mints are named by visitors (so a project can omit one,
and a rival can name an irrelevant one; the page labels the list as the namer's word, and it puts no warning on the
row). The standard can close this from the inside (a slot whose statement fixes the token program and bounds what
any callee can do); the directory will then have it as a proven property rather than a scan.

**What a hostile project can still do to look better than it is** (each is said on the page, under "How to read
this"):

1. Choose an adapter that leaves the real funds out. The proofs are then true and beside the point. Mitigation:
   the adapter in full on the page, one adapter for all seven slots. Not decided mechanically; the standard's own
   definitions should make a degenerate adapter unprovable (for example by requiring the vault to be the account
   the program's transfers debit).
2. Hide a call target computed at run time, or rely on a token with a freeze authority or a Token-2022 extension
   that nobody named on the page.
3. Rely on what the model leaves out: compute limits, the validator, anything the sBPF model, the token
   specification or the CPI assumptions get wrong.
4. Pay for a custom property with a reassuring title. It shows as a custom property in the sponsor's words, ranks
   below any standard slot, and never reaches the top tier; its title is still sponsor text.
5. Compromise the checker (its key, or the sandbox on the shared devnet host: §3.10, §6.1). The watchdog and the
   public record log make that visible; they do not prevent a wrong record from being shown until someone looks.
6. Be listed under a trusted name before the real project is. The name is self-described; the address is the
   identity; the owner can hide a row.

### 9.10 The reference farm on devnet

**Devnet beta, test tokens only; the farm program is under review.** The standard's seven properties are proven of
its Lean source; the proof that the deployed bytes do what the source says is in progress (`farm/PROVING.md`), so
the compiled program is tested, not proven. Deployed 2026-12-09.

| | |
|---|---|
| Program | `GYHtKD4fzYYdVFyHjSFApeF9zFa9zuiJsAdHoJNoZXWb` (devnet), `farm/build/lean_farms.so`, 16,568 bytes, sha256 `47271d70694f10cd45aadad0b8fdd8e07c9d6c1f57d62c09efd74db59fada996`; deployed with `--final`: no upgrade authority |
| Demo farm | `5PRrXz2p7bMVjLbmgv82X5uSF921znJrz4FTGmfwgomN`: 0.01 test reward tokens a slot from slot 531,113,261 to 536,153,261 (about two weeks at devnet's pace), a budget of 50,400 |
| Test stake token | `HBfnwMRaP7WNK1gvRN5uU3rnRP1yk9C6P29Ctk8N4xSp`: SPL Token, 6 decimals, no freeze authority; its mint authority is the faucet's key |
| Test reward token | `86TtZvUBg18kgP8ik2gwqYDwzED1SZUjHTiiZ7bBpgAX`: SPL Token, 6 decimals, no freeze authority, no mint authority (70,400 minted once) |

The reward token is not the devnet test $LEAN mint: that mint is a Token-2022 mint (as $LEAN is on mainnet), and
the farm program refuses Token-2022. `devnet.json` has every address; `scripts/farm-devnet.mjs` made the mints and
the farm.

**The app** (`web/src/farmpage.js`, `web/src/farm.js`). `#farm` lists every farm account of the program (the
backend's `GET /api/farms`: one `getProgramAccounts`, kept 30 s); `#farm/<farm>` shows a farm's terms read from the
chain (the two mints with their freeze and mint authorities, rate, start and end as slots with estimated times,
budget, released, paid, staked, the vaults), the connected wallet's position (`GET /api/farms/positions?owner=`) and
its pending rewards, and sends Stake, Claim, Claim and exit (a Claim then an Exit in one transaction) and Exit only
(after a warning that it forfeits unclaimed rewards); `#farm/open` opens a farm for any two SPL Token mints (it
creates the farm account and the two vault token accounts, reads both mints and warns of a freeze authority, and
says that the budget is deposited up front and can never be withdrawn by anyone). The page states what the
program's author asked a front end to state: the clock is the slot; Exit returns principal only; a partial
withdrawal is an Exit then a Stake; rewards released while nobody is staked stay in the vault for ever; rent of
farm and position accounts is not returned; the tokens keep their own powers.

*Pending rewards* are computed in the browser exactly as the program computes them (`farm.js` `accrue`, `settle`:
the same 64-bit steps, failing where the program's checked arithmetic fails), for the slot the network is at.
`web/test/farm.mjs` checks that mirror against LiteSVM: `tests/farm-fixtures` runs the build through 450 random
Stakes, Claims and Exits on three farms (a small budget, a usual one, one near 2^64) and records the slot, both
records before and after each step and what each Claim paid; the mirror must reproduce every record and every
payment (`make farm-fixtures`).

*The relay* passes the page's farm transactions (`server/farms.mjs` `farmTransaction`): at least one instruction of
the farm program, and beside it only a System `createAccount` of a farm (152 bytes) or position (96) owned by the
farm program or of a token account (165) owned by SPL Token, SPL Token `InitializeAccount3`, an associated-token
account creation, and the wallet's compute-budget and memo instructions; or the creation of one or two associated
token accounts alone.

**The test-token faucet.** A visitor needs test stake tokens. A faucet instruction in the program is not possible
(the program has no key and no admin), so tokens are minted by a key. Design chosen, the more careful of the two
considered: **the key stays on the checker machine and the backend holds none** (as everywhere else, §5). The
backend only queues requests (`POST /api/faucet {wallet}`: one per wallet per day, six attempts per address per
day, 300 grants a day for everyone, at most 50 waiting; `GET /api/faucet?wallet=` for the state); a small service
on the checker machine (`lpm-faucet`, `scripts/faucet.mjs`, in the same slice as the checker) takes them with the
checker's bearer token (`GET`/`POST /internal/faucet`), mints 1,000 test stake tokens into the wallet's own
associated token account, and reports the signature. The visitor creates that token account first and pays its
rent (the page does it), so a grant costs the faucet key one transaction fee and nothing else. The key
(`~/.config/lean-proof-market/devnet/faucet.json`, mode 600, made on that machine and never copied) is the mint
authority of that one devnet test token and holds a few hundredths of a devnet SOL; a flood can use up the day's
grants and nothing more. The alternative, the key on the backend, would have put the first wallet key on a public
server for no gain. Devnet only: `scripts/faucet.mjs` stops on any other cluster.

**The public path.** The farm's row is filled the way any project's would be (`scripts/farm-packages.mjs`,
`scripts/farm-bounties.mjs`): seven statement packages, one per slot, each
`def Bounty.Target : Prop := FarmSafety.Pn (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter`, carrying
the pinned standard, the farm's source byte for byte (`Bounty/LeanFarms/Program.lean`), the adapter with the two
functions it reads cut unchanged out of the farm's files (`Bounty/LeanFarms/Adapter.lean`, the same bytes in the
seven: one adapter hash) and the build (`program.so`); uploaded by the seed sponsor, preflighted by the checker,
posted as seven small SOL bounties naming the program; the proofs (the farm's proof files, renamed into
`Solution/`) committed and revealed by the seed prover and judged by the checker in its sandbox (about one minute
to build and two for the kernels, within the sandbox's 16 GB and with no network: the kit and lean-svm are in the
environment image). The records are tagged `level: "source"`, so the row reads *Frozen, partly proven* with seven
source-level slots and a build match; it becomes *Pure* only when seven `ofBuild` statements of the same bytes are
proven, which needs the bytecode refinement and a bytecode form of P4 that the standard does not have yet. The directory computes that tier for this program as for any other.

*What went through on 2026-12-09, and what did not.* P1, P2, P3, P5, P6 and P7 were accepted by the live checker
(sandboxed build, Lean's kernel, nanoda, the comparison). **P4 was not**: its proof builds, Lean's kernel accepts
it and the comparison accepts it, but the second kernel, nanoda, overflows its stack on the proof's export (91 MB)
and does not finish: with the sandbox's usual 8 MB stack, with 64 MB, and with 1 GB it is stopped inside the
sandbox's limits. The signer treats "one kernel accepts, the other does not answer" as an error, signs nothing and
tries again, so the bounty stays open and the slot stays empty. The sandbox and the rule that both kernels must
accept were left as they are. What it would take: a proof of P4 whose terms nanoda can walk (the depth comes from
the exit's liveness proof, `farm/LeanFarms/Exit.lean` and `LiveSigned.lean`), or a nanoda that does not recurse
that deep. The proof was then restructured in `farm/` (each step of the exit's run is named, so the terms are shallow; the
statement is unchanged) and submitted again to the same bounty as index 1; the checker accepted it, and the row
shows seven source-level slots. Index 0, the proof nanoda cannot finish, is still unresolved (an error is no
verdict), so by the Award rule (the lowest accepted index, once every lower one is resolved) that bounty is not
awarded: its slot is filled by the signed check record, and its escrow goes back to the sponsor at expiry. (That job showed a fault of the queue: a job whose
lease runs out without a result was handed out again every 20 minutes for ever, keeping the one sandbox busy. The
backend now doubles the wait each time, `takeJobs`; no verdict rule changed.) The two v1 statements proven before v1.1
replaced v1 are shown on the program's page as statements of a superseded standard.

### 9.11 The reference farm on two clusters (prepared for mainnet, 2026-12-09)

The farm's app, the relay and the directory are ready for the reference farm on mainnet beside devnet's; mainnet is
switched on by configuration, and nothing of mainnet is relayed until then. The backend still holds no key and
sends nothing of its own.

**Configuration** (the backend's environment): `FARM_PROGRAM` is the market cluster's farm program (devnet's),
`FARM_PROGRAM_MAINNET` the other cluster's (unset until deployed), `MAINNET_RPC_URL` the mainnet node (the public
endpoint by default), `FARM_TOKEN2022` the clusters whose program takes Token-2022 mints (`mainnet-beta`, once the
new program is there). `/api/config`'s `farm.clusters` lists the configured clusters, mainnet first, each with its
program; the page is driven by it (`web/src/farmpage.js` `farmClusters`).

**The relay** (`POST /api/rpc?cluster=mainnet-beta`): refused altogether while no mainnet farm program is
configured. With one: the same read methods as devnet's, cached two seconds and backed off on the node's 429 as
before, 240 reads and 12 sends a minute per address (counted apart from devnet's); `sendTransaction` passes only
`farmTransaction` for the configured mainnet program: its instructions (at most four), beside them only a System
`createAccount` of an account owned by the farm program (at most 1,024 bytes) or of a token account owned by SPL
Token (165 bytes) or Token-2022 (165 to 512), `InitializeAccount3` of either token program, an associated token
account's creation for either, the wallet's compute-budget and memo instructions. No transfer of SOL or tokens, no
market instruction, no other program is ever sent to mainnet from here (`server/test/farms.mjs`).

**The page.** `#farm` lists each configured cluster's farms, mainnet's first, devnet's marked "devnet beta · test
tokens only"; `#farm/<farm>[/<cluster>]` and `#farm/open[/<cluster>]` (an address without a cluster is looked for
on mainnet first). Every read, every transaction, the wallet's chain, the explorer links and the clock (the slot
and its pace) are the farm's cluster's. On a mainnet farm there is no devnet or test wording and no faucet; it
says "Real funds. This program is frozen and under review", that its properties are proven of the Lean source and
the proof of the deployed bytes is in progress, and links what is and is not covered. Names: on mainnet only
$LEAN, lSOL, SOL and USDC are named, by their mint addresses; every other mint is shown by its address, marked
*unverified*. Mints of both token programs are read (decimals, freeze and mint authority); a Token-2022 mint's
extensions are listed and those through which someone else can take, block or shrink a holding are flagged (the
directory's list, until the program's own allow-list is mirrored). Token accounts are derived under each mint's own
token program. Amounts are kept in base units and shown with each token's own decimals (lSOL 9, $LEAN 6).

**Positions.** A position is an account its staker creates with a fresh key, so it cannot be derived. The page
remembers every position it creates (per cluster and wallet, in the browser) and reads those by address, and also
asks the backend to scan the program (`/api/farms/positions?owner=&cluster=`); when the node refuses the scan (a
public mainnet node may) the backend answers with an error and no positions, and the page shows the remembered ones
and says that a position made elsewhere is not shown. `/api/farms` likewise names the clusters whose scan failed;
a farm is still opened by its address.

**The directory.** A statement may be about a program on the other cluster: `bounty.json`'s `cluster` (bound by
the statement hash) says where the program is. The bounty and the records stay the market's (devnet); the
properties attach to the row of that cluster and address, and its build is compared with that cluster's chain,
read by the backend (run.mjs "mainnet statements: …"). The checker's preflight takes such a statement when
`LPM_OTHER_CLUSTER`/`LPM_OTHER_RPC` are set and reads the program there for `chain_match` (account reads only). A
farm program's page, on either cluster, links to its farms.

**To switch mainnet on:** set `FARM_PROGRAM_MAINNET` (and `MAINNET_RPC_URL`, `FARM_TOKEN2022=mainnet-beta`) on the
backend; update `web/src/farm.js` to the new program's interface (record sizes and layouts, the accounts of the
four instructions, the token program per token) and its allow-list of Token-2022 extensions, with new LiteSVM
fixtures; pin the new standard and put the statements through.

### 9.12 The Token-2022 program and standard v1.3 on devnet (2026-12-09)

**Devnet beta, test tokens only; under review** (a second red-team pass on this build was running when it was
deployed; mainnet waits for it).

| | |
|---|---|
| Program in force | `8nsfjAc2C9Ar7joqwqrSMvoXPMsr1McuxucbNfXHq8w2` (devnet), `farm/build/lean_farms.so`, 16,632 bytes, sha256 `50b7f31c3085825df6cbf964a0d0fbb1e949e035acd4adc78484ecbfac901767`, deployed `--final` |
| Demo farm | `Fe4bfZew858QdBmWGXwXiXyQfT9n3fFrhKEkDcgMAfie`: shaped like the farm intended for mainnet; 0.01 reward tokens a slot from slot 531,265,473 to 536,305,473, a budget of 50,400 |
| Test stake token | `FS58vsNERBqYSSTfkpqFGRx3zmQtFLafC9uqU7XzxWQM`: SPL Token, 9 decimals, no freeze authority; mint authority the faucet's key (1,000 a wallet a day) |
| Test reward token | `5vqa8ME6dh9GByWTT51tRw21D3nobcRQ7rU246bq8c4V`: Token-2022, 6 decimals, exactly the metadata pointer and token metadata extensions, no mint and no freeze authority (70,400 minted once) |
| Superseded | program `GYHtKD4fzYYdVFyHjSFApeF9zFa9zuiJsAdHoJNoZXWb` and its farms (§9.10): listed last under "Farms on a superseded program", still usable (claim, exit); `FARM_PROGRAM_SUPERSEDED` |

**What changed for a front end.** The accounts and data of the four instructions are as before; the token
program's place holds the program of that instruction's token (the reward token's for Open and Claim, the stake
token's for Stake and Exit), so `farm.js` builders take `tokenProgram` and the page takes it from each mint's
owner. Vaults are made as 165-byte accounts under their mint's program. The program refuses a Token-2022 mint
unless every extension is of type 18 to 23 (metadata pointer, token metadata, group pointer, group, member
pointer, member), error 7. `farm.js` mirrors that rule (`extensionAllowed`, `decodeMint().refusedExtensions`, at
most six entries as the program reads them), and **the open form applies it to both mints**: Open never sees the
stake mint, so without the form's check a farm could open with a stake token nobody can ever stake, its budget
stuck. The form also keeps the freeze-authority warning and asks again when a token has a mint authority.

**Checked.** `tests/farm-fixtures` now runs the new build with an SPL Token stake of 9 decimals for a Token-2022
reward of 6 and a Token-2022 stake (the mirror reproduces every record and payment); `web/test/farm.mjs` has the
allow-list's cases; the browser shots cover a refused stake mint and a superseded program's farm; the live walk
on devnet claims a Token-2022 reward. The standard in force is `farm-safety-v1.3` (v1.1 and v1 superseded); the
seven source-level statements for the new program went through the live checker as in §9.10.

### 9.13 The candidate-final program and standard v1.4 on devnet (2026-12-09)

**Devnet beta, test tokens only; under review; a candidate** (a third red-team pass on its arithmetic was running
when it was deployed; if it forces a change, this section's swap is done once more).

| | |
|---|---|
| Program in force | `39VjbTbcV2BHxkvPRyJJDcTSADiZ2ehhgVqy8Ruc9vKM` (devnet), `farm/build/lean_farms.so`, 16,000 bytes, sha256 `9b844c16d713dc1b64837b416ee44c30c23f87d5027df24155f454fe57425d1c`, deployed `--final` |
| Demo farm | `JBCmQsRSeNFewSNagzpv87c3wivAwdqCtGmBHNy5yUMJ`: 0.01 reward tokens a slot from slot 531,285,013 to 536,325,013, a budget of 50,400 |
| Test stake token | `FS58vsNERBqYSSTfkpqFGRx3zmQtFLafC9uqU7XzxWQM` (SPL Token, 9 decimals; the faucet's, as in §9.12) |
| Test reward token | `7kGcE8GdGYUx8fB9Fo21qz9HtKE52fYSb3juxZ9GakSs`: Token-2022, 6 decimals, metadata pointer and token metadata only, no mint and no freeze authority |
| Superseded | `8nsfjAc2C9Ar7joqwqrSMvoXPMsr1McuxucbNfXHq8w2` (§9.12, the interim build) and `GYHtKD4fzYYdVFyHjSFApeF9zFa9zuiJsAdHoJNoZXWb` (§9.10), with their farms |

**Records and arithmetic.** The farm record is still 152 bytes: bytes 104 to 112 unused, the reward per staked
unit in two words (fraction at 120 in units of 1 / S, whole units at 128; S = 2^64 − 1), no scale, no carry. A
position is 104 bytes: amount at 72, its mark in the same two words at 80 and 88, settled rewards at 96. `farm.js`
mirrors `accrue` and `settle` in the program's own 64-bit steps, and `web/test/farm.mjs` checks them against the
LiteSVM fixtures of this build and against the closed form (Acc = W·S + F; Acc' = Acc + ⌊rate·(min(now, end) −
last)·S / total⌋; pending = rewards + ⌊amount·(Acc' − Mark) / S⌋) at every step. Error 8: the token account a
Stake or an Open takes from is not the signer's own (the page uses the wallet's own associated accounts). The
pages no longer show a scale. A superseded program's farms are read with the records and arithmetic of their own
builds (`farm.js` `legacy`: every program in `FARM_PROGRAM_SUPERSEDED` is taken to have them); new stakes are not
offered there, claim and exit are.

**What the program does not protect from** (`farm/README.md`) is on every farm page and on the open form, in plain
words: a freeze authority; the stake token's mint authority; a change of Token-2022; an Exit without a Claim;
rewards released while nobody is staked; the compiled program (tested, not proven); price.

**The statements** (standard `farm-safety-v1.4` in force; v1.3, v1.1 and v1 superseded). The adapter reads the
constant `accSc` (2^64 − 1), which the farm's `Source.lean` declares `opaque` so that tactics never compute with
it. The statement lint refuses `opaque`, and was left as it is. As a plain definition the kernel unfolds the
constant and the proofs run out of recursion depth (tried: `deep recursion detected` in `Safety.lean`). So
`scripts/farm-packages.mjs` states it in the package as a choice from its type,
`Classical.choice ⟨⟨18446744073709551615, rfl⟩⟩ : { n : Nat // n = 18446744073709551615 }`: the type has one
member, so the value is what it was and is provable (`accSc.2`), nothing is hidden, and the kernel does not reduce
a choice (`Classical.choice` is one of the three axioms a proof may use). The definitions that read it become
noncomputable, and each proof file is wrapped in `noncomputable section`; no statement changes. This reaches,
without the word, what `opaque` gave the farm's own files: the owner may prefer that the farm's `Source.lean`
states the constant this way itself, or that the lint admits an `opaque` whose type fixes its value.

**The swap, as done** (and to do again for a later build): the new `.so` in `farm/build/`; deploy `--final` to a
new devnet id; the Token-2022 reward mint with `spl-token` and the farm with `scripts/farm-devnet.mjs`
(`devnet.json`: the earlier `farm` kept as `farm_vN`); on the backend `FARM_PROGRAM`, `FARM_DEMO`, the mints, and
the earlier id appended to `FARM_PROGRAM_SUPERSEDED`; `make farm-fixtures` and the mirror in `farm.js`; pin the
standard; `scripts/farm-packages.mjs`, `scripts/farm-bounties.mjs`; `web/test/farm-live.mjs`.

### 9.14 The reference farm on mainnet (2026-12-09)

**Real funds. The program is frozen and under review; its properties are proven of the Lean source, the proof of
the deployed bytes is in progress.** Deployed by the owner; nothing in this repository, and no service of it,
holds a mainnet key or sends a mainnet transaction of its own: the relay passes on what a visitor's wallet signed,
and only the farm program's transactions (§9.11).

| | |
|---|---|
| Program | `3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x` (mainnet), deployed `--final` at slot 479,540,332, no upgrade authority; its 16,000 bytes are `farm/build/lean_farms.so`, sha256 `9b844c16d713dc1b64837b416ee44c30c23f87d5027df24155f454fe57425d1c` (the build of §9.13) |
| Backend | `FARM_PROGRAM_MAINNET` set to it, `FARM_TOKEN2022=devnet,mainnet-beta`; `MAINNET_RPC_URL` is the owner's to set (until then the public node, which may refuse scans and limits requests) |
| Intended first farm | lSOL (`LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib`: SPL Token, 9 decimals, no freeze authority, a mint authority: its stake pool) staked for $LEAN (`B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111`: Token-2022, 6 decimals, metadata pointer and token metadata only, no mint and no freeze authority). Both are named on the program's page, with these facts read from the chain |

**The statements.** The seven v1.4 source-level statements for the mainnet program are the devnet ones with
`bounty.json` saying `cluster: "mainnet-beta"` and this program (`node scripts/farm-packages.mjs OUT <program>
mainnet-beta`; `PROGRAM=<program> node scripts/farm-bounties.mjs OUT`): uploaded by the seed sponsor, preflighted
by the checker with the build compared against the program **on mainnet** (`chain_match: match`, read through the
public node), posted as devnet bounties naming the mainnet program, proven by the seed prover, judged by the live
checker. The directory attaches them to the mainnet row and compares the build with mainnet's chain itself.

**Checked from outside, read only** (`web/test/mainnet-readonly.mjs`: no wallet, a `sendTransaction` would be
stopped and counted): the banner; `#farm` with mainnet's section first and a plain message while no farm is open
(or when the node refuses the scan); the mainnet open form reading the two real mints, flagging lSOL's mint
authority, showing the budget, the rate and the times, the "real funds" wording and what the program does not
protect from; PYUSD (a real Token-2022 mint with a transfer fee, a hook and a permanent delegate) refused as stake
and as reward; the program's page; at 1440 and 390 px.

---

### 9.15 Lean Proofs: the name and the addresses (2026-12-09)

The product is **Lean Proofs**: a directory of Solana programs ranked by what is machine-checked about them. Farms
and Bounties are pages of it. Nothing a deployed program or a signed record depends on was renamed: the program
`lean_farms`, the reference farm, the Farm Safety Standard, the `lean-proof-market` prefixes of signed records and
of the upload message, file formats, environment variables, the services (`lpm-*`) and the Vercel and Railway
projects (`lean-proof-market`) are as they were.

**Paths** (`web/src/routes.js`). A page is a path, moved to with the History API; `web/vercel.json` rewrites the
pages' paths to the one page and answers 404 to any other:

| Path | Page |
|---|---|
| `/` | the directory; `/#read`, `/#assumptions`, `/#list` are places on it |
| `/p/<address>[/<cluster>]` | a program |
| `/farms`, `/farms/<farm>[/<cluster>]`, `/farms/open[/<cluster>]` | the farms of the reference program, one farm, the form that opens one |
| `/bounties`, `/bounties/<bounty>`, `/bounties/post`, `/bounties/mine` | the bounties, one bounty, posting one, the wallet's own |
| `/checker`, `/treasury` | the checker's records, the treasury |

**Old links.** Links with hash routes were posted, so each still works: on arrival at `/` with an old route in the
hash, the page replaces the address with the path (`#farm/X/devnet` → `/farms/X/devnet`, `#farm` → `/farms`,
`#p/X` → `/p/X`, `#b/X` → `/bounties/X`, `#bounties` → `/bounties`, `#post` → `/bounties/post`, `#mine` →
`/bounties/mine`, `#checker`, `#treasury`), parameters kept; only letters, digits, `/` and `-` are taken from a hash.

**Hosts.** `proofs.leanclient.app` is the site. `farms.leanclient.app` (the address for a day) sends there: a path
is redirected by the server to the same path (307); the front page is served, because no server sees a hash, and
its first script (`web/theme.js`) sends the browser to `proofs.leanclient.app/` with the hash, where the rule
above makes it the path. So `farms.leanclient.app/#farm/X` arrives at `proofs.leanclient.app/farms/X`, and
`farms.leanclient.app/`, which meant the directory, at `proofs.leanclient.app/`. The `vercel.app` name serves the
same pages. The backend's CORS allows the three origins (`ALLOWED_ORIGINS`, by default all three).

**What a browser remembered.** A browser keeps a page's storage per origin, so the new address does not see what
the old one stored: the theme, the wallet's name, the notes of proofs committed and not yet uploaded, and the farm
positions the browser created. Positions do not depend on it: a wallet's positions are found from the chain by the
backend's scan (§9.10), and a farm's page says so. As the scan can be refused by a public node, the old address
also hands its storage over when it sends a visitor on: in the fragment of the address it sends to
(`#<old route>~h=<the values>`; a fragment is sent to no server, and the page sends no referrer). On arrival
`theme.js` takes the values in and removes them from the address. Since anyone can write such a link, only values
of the expected shape are taken (a theme of the two, position lists under `farm.positions.<cluster>.<wallet>`
of base58 addresses, well-formed pending notes of the last day), never over the new address's own, and a
position address taken in is only ever read: the page shows it if the chain says it is a position of that wallet
in that farm. Tests: `web/test/routes.mjs` (every old route and path, what each host answers, the hand-over and a
crafted one; `LIVE=1` asks the deployed hosts), `web/test/shots.mjs` (the same in a browser with the two origins).

## Appendix A. Facts checked for this design (2026-12-08)

* `B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111`: owner Token-2022, 6 decimals, no mint or freeze authority, extensions
  `metadataPointer`, `tokenMetadata` (one public `getAccountInfo`, slot 478,888,543).
* Pool `A9NyGSn7wUFMhH1SJpw2AwFepErrTGv1DkwWjBEKYoEn`: as §4.2 (one public `getProgramAccounts` with a dataSize and
  mint filter, decoded with `LeanAmm/Program.lean`'s layout).
* Lean AMM Swap: tag 2, data `[2, direction, amountIn u64, minOut u64]`, 11 accounts in the order of §2.5; it requires
  the user to sign, checks the pool and its recorded authority, mints and vaults, and pays out to `user's out` signed
  by the pool authority (`LeanAmm/Program.lean`, `swap`).
* lean-svm (rev `0b534f9`, the kit's): call helpers `systemTransfer`, `systemAllocateSigned`, `systemAssignSigned`,
  `tokenTransferChecked(Signed)`, `tokenMintToSigned`, `tokenBurn`, `tokenInitializeAccount3`; seeds
  `[tag u32, key 32, bump 1]`; syscalls modelled as in §3.3; no rent sysvar, no `sol_log_data`, no
  `create_program_address` syscall; custom errors are `Err.custom n`.
* Kit v0.2.0: `moveLamports` (exact, total unchanged), checks, `systemAllocateSigned_ok`, `tokenTransferCheckedSigned_ok`
  under stated hypotheses; `refine_auto`'s `libDefs` include the call helpers but not `moveLamports`.
* The official Lean 4.36.0 release ships `leanexport`, `leanchecker` (`--from-export` replays an export into an empty
  environment with Lean's kernel), `nanoda_bin`, `con-ron`, `con-leche`, `lean4lean`; the experiments of §3.1 used
  them, with `LeanExport.parseStream` for the comparison prototype.
