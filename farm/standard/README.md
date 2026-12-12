# Farm Safety Standard v1.4

Seven statements about a staking program ("farm") on Solana, written in Lean, that a proof can be checked against.
They are meant to be read with this threat model: **the project claiming them is a hostile, well-funded attacker,
and the claim is to be verified, not believed.**

## What a program that has all seven is, and is not

In plain words, a program with P1 to P7 proven of its deployed, frozen bytecode:

* keeps users' stake in token accounts only it can sign for, returns it only to the staker who signs, and
  always has it (P2, P3); cannot stop a staker from taking principal back, whatever happens to rewards (P4);
* has nobody who can change a farm's terms or reduce what someone else holds or is owed (P1);
* never owes or pays more reward than was really deposited for it (P5), and credits rewards through one figure
  per farm, in proportion to stake (P7);
* moves nothing else: no SOL, nothing through any other program, and no token whose transfers could move
  something other than what is asked (P6). Tokens are those of SPL Token and those of Token-2022 whose mint
  carries only extensions on the standard's allow-list (metadata and groups): no transfer fee, no transfer hook,
  no permanent delegate, nothing else.

It is **not** a statement that farming there is safe. It says nothing about:

* **price**: what the staked or the reward token is worth;
* **the tokens**: a mint authority can inflate a token, a freeze authority can freeze a vault or your account
  (then even an exit fails);
* **anything that is not a token account of those tokens**: the slots are about custody of such tokens only. A
  program that has P6 holds nothing else, so nothing else is at stake; a program without P6 may hold SOL, or
  tokens of a Token-2022 mint outside the list, that no slot protects;
* **the chain and the model**: the proofs are about a model of Solana's runtime and of the two token programs
  (below, "What is assumed"), with no compute limits and no memory faults;
* **whether rewards come at a fair pace**: P7 fixes how they are shared, not when they are released.

And today P4 has been proven of a source only. Of bytecode it needs more than the other slots: that the build's
run reaches an exit on every exit call (`P4.of_build`, below).

## The files

Pin them by hash; a claim is a theorem whose statement is `FarmSafety.Pn <program> <adapter>`.

| file | what it holds |
|---|---|
| `FarmSafety/Chain.lean` | the model: accounts (owner, lamports, length, data), token accounts (of SPL Token and of Token-2022) read from their bytes, the allow-list of Token-2022 mint extensions (`Mint2022Ok`), what one invocation of a program is (`Step`), what everything else may do (`Env`), the chains that can come about (`Reach`), and that a build proven to refine its source takes only its source's steps |
| `FarmSafety/Standard.lean` | the adapter and the seven slots `P1` … `P7` |
| `FarmSafety.lean` | imports the two |

They depend on [lean-solana-kit](https://github.com/Lean-Client/lean-solana-kit) v0.2.0 (`Kit`, and `Spec` for the
sBPF semantics) and on Lean 4.36.

## What a slot is about

`Pn sem A`, where `sem` is the program and `A` an adapter.

**The program is the whole program.** `sem` is `ofBuild b` for a build's instruction words `b`, or `ofSource e` for
a Lean entrypoint `e`. It has two parts: the machines the program's runs are claimed of (`sem.on`: every machine
for a source; for a build, those that have the build loaded and whose call handler answers from what a call
contains) and what a successful run does (`sem.run`). A step of the program (`Step`) is ANY successful invocation: any instruction data, any list
of accounts, any signers, at any clock slot. No slot quantifies over "the program's instructions" as its author
lists them, so an instruction nobody mentioned, or an input that behaves differently, is inside every slot.

**The chain is real bytes.** An account is its owner, its lamports, its length and its data bytes. A token balance
is bytes 64 to 72 of an initialized account owned by the SPL Token program or by Token-2022, 165 bytes long or
laid out as Token-2022 lays out an account with extensions (`IsToken`). A token account the
program *holds* (`Held`) is one whose token owner (bytes 32 to 64) is an address derived from the program's id:
only the program can sign for it. It is *sealed* (`Sealed`) if it also has no delegate and no close authority:
then nobody else can take from it, close it or give it away.

**The adapter is small.** It says which accounts are the program's records and where they keep what the slots read:

* a farm: an account owned by the program, of a given length, whose first 8 bytes are a given tag; the offsets of
  the addresses of its stake vault and its reward vault; the byte ranges of its parameters;
* a position: likewise owned, sized and tagged; the offsets of its farm's address, its owner's address and its
  staked amount (a u64);
* numbers computed from those bytes: what a position is `owed` in rewards at a slot (from its farm's record and
  its own), what a farm was `funded` with, what it has `paid`; and how `owed` is made up: a position's `settled`
  rewards and `mark`, a farm's reward `perUnit` at a slot and its `scale`;
* the exit instruction: its data, the order of its accounts, and the byte ranges of the reward state it must not
  depend on.

## The slots

**P1, no admin path.** In every step, whoever signs: every farm stays a farm with the same vaults, the same funded
amount and the same parameter bytes; and every position whose owner did not sign stays a position of the same farm
and the same owner, with the same stake, owed no less at that slot than before.

**P2, custody.** In every step: (i) every token account the program holds stays one it holds, of the same mint, and
a sealed one stays sealed; (ii) whatever leaves a token account the program holds leaves against the claim of a
position whose owner signed: that position's claim on that very account goes down by at least as much; (iii)
whatever the step takes from any other token account arrives, all of it, in a sealed token account the program
holds, and is either added to the stake of a position of the signer whose farm's stake vault that account is, or is
the funded amount of a farm that this step opens, in its reward vault. (i) and (ii) are about EVERY token
account, of either token program, whose token owner is derived from the program, named by the adapter or not, with or without a delegate.

**P3, solvency.** On every chain that can come about, for every token account, every slot and every list of
distinct positions: what those positions claim of that account (their stakes if it is their farm's stake vault, the
rewards owed at that slot if it is their farm's reward vault) is together at most its balance.

**P4, exit.** Take any chain that can come about and replace the reward state of every farm and position by
anything at all. An exit of a position, signed by its owner, to a token account that can receive the stake,
succeeds; afterwards the position's stake is 0 and the token account holds the whole stake more. The machine is
any the program's runs are claimed of (`sem.on`), and the chains are those that program itself reaches. This slot
assumes more than the others, and of a build it needs more to prove (below).

**P5, rewards bounded by what was funded.** On every chain that can come about, for every farm and slot and every
list of its positions: what the farm has paid plus what those positions are owed is at most what it was funded
with. The funding is real: the step that makes an account a farm leaves its reward vault, a sealed token account
the program holds, up by exactly the funded amount. The count is honest: `paid` never goes down, and whatever
leaves a token account the program holds is either a position's stake (which goes down by exactly that) leaving its
farm's stake vault, or a payment that some farm's `paid` goes up by exactly.

**P6, nothing else is moved.** In every step, on any input: no account's lamports change, no account's owner
changes, no account's data length changes. The model assumes nothing of a call to any program but
`TransferChecked` of SPL Token, and of Token-2022 on a mint whose extensions are all on the allow-list (not the
System program, not any other instruction of a token program, not a Token-2022 transfer of any other mint): such
a call could change the lamports of every account it is given writable. So a program that makes one with a
writable account cannot prove P6, and a program that has P6 moves value in one way only, `TransferChecked`
between token accounts of mints that move exactly what is asked. It can hold no SOL that it could ever move.
**A farm that takes a token with a transfer fee, a transfer hook, a permanent delegate or any other extension
outside the list cannot have P6**, nor can it prove what such a transfer moved for the other slots.

**P7, rewards per staked unit.** (i) What a position is owed is its settled rewards plus its stake times the rise,
since its mark, of ONE figure of its farm (the reward per staked unit at that slot), over the farm's scale, rounded
down: every position of a farm is measured against the same figure, each rounded in the vault's favour. (ii) In
every step, a position that was there before either keeps its farm, its stake, its mark and its settled rewards,
or is owed at that slot no more than before: no step rewrites a position's record in its favour. (iii) A position a
step brings into being is owed nothing at that slot. With P1 (no record is rewritten against its owner) and P3 (no
stake without tokens behind it), rewards reach a position in one way: through the farm's one figure, in proportion
to stake.

## What is assumed

Everything below is a hypothesis of the model (`Machine`, `Env`, `ofBuild`), not something proven about Solana.

* **The runtime's input** (`InputLaidOut`, `Machine.distinct`): accounts are serialized as Agave serializes them, a
  repeated account as a repeat. The stack is where the loader puts it.
* **SPL Token's `TransferChecked`** (`TransferCheckedSpec`): when a `TransferChecked` call of the SPL Token program
  succeeds, it made its checks (mint, owner, decimals, balances) and moved exactly the amount between the two
  balances, changing nothing else.
* **Token-2022's `TransferChecked`, for mints on the allow-list** (`TransferChecked2022Spec`): the same, of a
  call of Token-2022 whose mint account's data lists only allowed extensions (`Mint2022Ok`). **This is an
  assumption about Token-2022, argued from its source, not proven**; see "The allow-list" below. Nothing is
  assumed of a Token-2022 transfer of any other mint, **nor of any other call.**
* **Where that is narrower than the real token program, a claim must be read with care.** SPL Token also (a)
  accepts a transfer signed by the source's *delegate*, (b) accepts a transfer from an account to itself and moves
  nothing, (c) moves lamports for wrapped SOL. A run that makes such a call is not a step of the model, so the
  slots say nothing about it. A hostile program could aim at exactly these: pull from the accounts of users who
  approved one of its addresses as delegate, or credit a deposit for a transfer from an account to itself. A
  reviewer of a claim should check, in the source, that every transfer the program makes is from an account whose
  owner signed the transaction or from an account it holds, that it refuses repeated accounts, and that it never
  asks users for a delegation. (The reference farm: every transfer is from the signer's account on the signer's
  authority, or from a vault on the farm's own authority; an instruction with a repeated account is refused; no
  delegation is used; wrapped SOL vaults are refused.)
* **Signatures** (`AgaveSigners`, `Machine.keysHeld`): a call succeeds only if every account it asks to sign signed
  the invocation or is derived from the seeds passed. And no signer of an invocation is an address derived from
  the program (only the program itself could pass one on, by calling itself with seeds; a program that does that
  is outside the model).
* **Everything else on the chain** (`Env`): an account the program owns keeps its bytes; an account that becomes
  the program's is all zero; a *sealed* token account the program holds keeps its mint and its owner field, stays
  sealed (`Env.held`); and if its mint lists only allowed extensions, the mint stays so and the account does not
  lose tokens (`Env.kept`; of a Token-2022 account whose mint is outside the list nothing is assumed: a permanent
  delegate could empty it). Lamports may change freely (anyone can send lamports to any account). A held
  account that is not sealed is not protected here: its delegate could empty it. P2 (i) says no step unseals one;
  a farm's own vaults are shown sealed by P5's funding clause and by the claimant's invariant.
* **The start** (`Reach.init`): before the program's first step, every account it owns is all zero.
* **For a build** (`ofBuild`): the kit's sBPF semantics (tested against Agave, not proven equal to it), with no
  compute meter and no memory faults, and a call handler that answers from what a call contains
  (`CpiSeesContents`). `P1.of_build`, `P2.of_build`, `P3.of_build`, `P5.of_build`, `P6.of_build` and `P7.of_build`
  carry a slot from a source to a build the kit proves to refine it, provided the source never fails with code 0.
* **P4 of a build** (`P4.of_build`): P4 asks that a run exists, and a refinement speaks only of runs that finish.
  So besides P4 of the source it takes three things: (1) every chain the build reaches the source reaches (the
  refinement of the whole build and a source that never fails with code 0 give it: `Reach.of_build`, what the
  other six slots need anyway); (2) **a forward result**: on every input that holds an exit call, the build's run
  reaches an exit, with whatever code; (3) on those inputs the build refines its source with failure exits
  included, so that the build's exit code is the source's, which is success. A claim of P4 for bytecode that does
  not come with (2) proven is not a proof of P4.
* **For P4 only** (`TransferCheckedLive`): a token program does not refuse a transfer that meets its checks
  (accounts initialized, not frozen, not native, of one mint and of that program, without extensions that could
  refuse a transfer: none, or the immutable-owner extension of an associated token account; under Token-2022 a
  mint laid out as a mint with allowed extensions only; enough balance; the authority signing or derived), for
  accounts that lie in the input region without wrapping the end of memory (`InInput`).
  On a real chain an exit can still fail for reasons the model does not have: the compute budget, a frozen token
  account, a malformed transaction.

## The allow-list

`Mint2022Ok data len` (in `FarmSafety/Chain.lean`, so pinned with the standard): the mint's extension list, read as
Token-2022 reads it from byte 166 (type, two bytes; length, two bytes; value; until the end of the data or a type
0), has at most eight entries and every type is one of

| type | extension | why it is allowed |
|---|---|---|
| 18 | metadata pointer | names where the token's metadata is; no part in a transfer |
| 19 | token metadata | name, symbol, address of a description; no part in a transfer |
| 20 | group pointer | names where a group's record is; no part in a transfer |
| 21 | token group | a group's size; no part in a transfer |
| 22 | group member pointer | as 20, for membership |
| 23 | token group member | which group a mint belongs to; no part in a transfer |

Everything else is outside, known or not. In particular: transfer fee (1: a transfer delivers less than asked),
mint close authority (3: a mint could be closed and made again with other extensions), confidential transfers
(4, 16, 24), default account state (6: new accounts frozen), non-transferable (9), interest-bearing (10) and
scaled UI amounts (25) (they change only what amounts are shown as, but they are not needed and a token that
shows other amounts than it moves is a way to mislead), permanent delegate (12: someone can take any holder's
tokens), transfer hook (14: a transfer runs another program), pausable (26), permissioned burn (28), and any
number not yet assigned. An SPL Token mint is 82 bytes and lists nothing: it is allowed.

What is argued from Token-2022's source (spl-token-2022 8.0.1 and spl-token-2022-interface 3.1.2 were read; the
program on chain can be upgraded by its maintainers, and a later version is not covered by this argument):

* **A successful transfer of such a mint moves exactly the amount.** `TransferChecked` departs from SPL Token's
  transfer only where it finds an extension: a fee where the mint has a fee configuration, a call of another
  program where it has a hook, a refusal where it is paused or non-transferable, the permanent delegate as a
  second authority. None of 18 to 23 is looked at by a transfer. Extensions of the two *accounts* (required
  memos, a CPI guard, confidential credits only) can make the transfer fail; they cannot change what a successful
  one moves.
* **A mint that is allowed stays allowed.** Every extension but three is set before the mint is initialized and
  cannot be added later. The three that can (token metadata, token group, token group member, each needing the
  mint authority) are on the list. A mint can be closed, and its address used again, only if it has the
  mint-close-authority extension, which is not on the list. This is what `Env.kept` assumes, and it is why the
  list contains 20 to 23 though nothing needs them today: were they refused, a mint authority could add one to a
  staked token and so make a farm refuse the mint, exits included.
* **Nobody but its token owner can change a token account's extensions**, close it, set a delegate on it or take
  from it (given no delegate, no close authority and a mint without a permanent delegate). This is `Env.held` and
  `Env.kept`.

As for SPL Token, the assumption is narrower than the program where the program does more (delegates, a transfer
from an account to itself, wrapped SOL): see below.

## What the slots do not say

* Nothing about **price**, or about **the tokens themselves** (mint and freeze authorities).
* Nothing about value a program without P6 keeps outside the token accounts the standard models. With P6 there is
  none it can move.
* Nothing about a later version of Token-2022: the argument for the allow-list is about the source that was read.
* Nothing about **upgrades**: a slot is about one build. Whether the deployed program is that build and can never
  change is checked on chain, not here.
* **No liveness but exit's**: P1 to P3 and P5 to P7 say what cannot happen. That a stake or a claim succeeds is not
  a slot. Rewards can be lost to nobody (left in the vault) without breaking any slot.
* Nothing about **compute limits or memory faults** anywhere: an exit the model shows succeeding can still run out
  of compute budget on a real chain.
* **The pace of rewards.** P5 bounds the total and P7 fixes the shares, but when the farm's per-unit figure rises
  is not fixed. A hostile farm whose figure rises only when an insider triggers it could favour whoever is staked
  at those moments (for instance the insider, staked for an instant). What would close it is a slot that fixes
  the figure as a function of the record and the clock alone (a rate, a start, an end, the staked total) and
  says that steps change it only by bringing it up to the clock: that prescribes one accrual rule to every farm,
  and is left for a later version.

## What a hostile adapter could still hide, and how to read one

The proofs are checked by Lean; the adapter is read by a person. It is two dozen numbers and seven functions.
Check:

1. **The records are the program's real records.** The tags, lengths and offsets must be those the program's
   positions and farms actually use. An adapter that names a record type nobody uses makes P1, P3, P5 and P7 say
   nothing (no account is ever a "position"). What limits this: P2 (iii) says every token the program takes
   from anyone is credited to a position *as the adapter defines it* (or funds a farm as it defines it), and P6
   says the program takes nothing else. So a program that takes deposits of any kind cannot be given an adapter
   whose positions do not record them.
2. **`owed` is what a claim pays.** P2 (ii) forces `owed` to be at least what is paid out against it, and P3 and
   P5 are harder to prove the larger it is, so an adapter gains nothing by overstating. It can understate: a
   program may promise more in its documentation than `owed` says. Read `owed` against what the protocol
   advertises. P7 (i) shows how it is made up.
3. **`funded` and `paid` are read from the bytes they should be.** P5 ties `funded` to a real deposit and `paid`
   to real payments; check they are not constants.
4. **The parameter ranges cover what users rely on.** P1 freezes the vault addresses and `funded` whatever the
   adapter says, and the listed ranges besides: a rate or an end date outside the ranges is not frozen by P1.
5. **The exit is the instruction users would send**, with accounts they can supply, and the reward ranges cover
   the whole reward state: a narrow range makes P4 weaker.

What no adapter can hide: a second vault. P2 (i) and (ii) quantify over every token account, of SPL Token or of Token-2022, whose token owner
is derived from the program, sealed or not, so from an account the adapter never names nothing leaves in a step
except against a signer's recorded claim; and by P6 there is no other kind of account the program can move value
out of.

## Changes from v1

* `Account` has lamports; a `Step` ties them to the machine before and after (`Lamports`).
* `Held` no longer asks for no delegate and no close authority (that is `Sealed`); P2 (i), (ii) and P5's outflow
  clause now cover every held account; P2 (iii) and P5's funding clause promise a sealed one; `Env.held` is about
  sealed accounts.
* New slots `P6` and `P7`, with `P6.of_build` and `P7.of_build`; the adapter has four new fields (`settled`,
  `mark`, `perUnit`, `scale`).

## Changes from v1.1

v1.1 could not be met by any build in slot P4. `ofBuild` held, as part of "the build runs from `s` to `s'`", that
the machine's call handler answers from what a call contains and that the build is loaded. In the other slots a
run is assumed, so that was an assumption; P4 concludes that a run exists, so there it had to be proven of every
machine, which is false.

* `Sem` is now a pair: `on`, the machines a program's runs are claimed of, and `run`, what a successful run does.
  `ofBuild b` puts the loaded build and the handler's property in `on`; `ofSource e` claims every machine
  (`on` is `True`).
* A `Step` is a run on a machine with `sem.on`. For a build that is the v1.1 step, word for word rearranged; for a
  source it is the v1.1 step with `True` added. So P1, P2, P3, P5, P6 and P7 say exactly what they said, of
  sources and of builds.
* `P4` assumes `sem.on s` and concludes `sem.run s s'`. Of a source that is P4 of v1.1 exactly (the assumption is
  `True`). Of a build it is now a statement that can hold.
* That a source's step and a source's P4 are v1.1's is itself checked by Lean, for any source
  (`LeanFarms.step_source_iff`, `LeanFarms.p4_source_iff` in the reference farm's `LeanFarms/Sanity.lean`).
* New: `P4.of_build` (above) and `Stores.of_agree`. `Machine`, `Env`, `Reach`, the adapter, `ExitCall`,
  `SameButRewards` and `TransferCheckedLive` are unchanged.

Two points a reviewer of a bytecode claim of P4 will meet:

* **Which inputs must the forward result and the Exit refinement cover?** `P4.of_build` takes a class `Q` of
  inputs and asks that every input holding the adapter's exit call is in it. For the reference farm, "the
  instruction data begins with 3" is such a class, but it is wider than what `ExitCall` gives: an exit call has
  instruction data that is exactly the adapter's bytes (one byte, 3) and the adapter's eight accounts in full (so
  none is a repeat). Proving the two things on the wider class is sound and more than needed; the class of inputs
  that hold an exit call on some machine is the least that will do.
* **Which chains?** P4 of a build is about the chains *the build* reaches: the history of a deployed program is a
  history of its build. P4 "of the build's runs, over the chains the source reaches" needs only (2) and (3) above,
  but it is not the slot: a build that reaches a chain its source never does (a path the source does not have) is
  outside it. To get from there to the slot takes (1), the refinement of the whole build.

## Changes from v1.2

v1.2 modelled SPL Token only: a farm over a Token-2022 token could have none of the slots.

* `IsToken` (and with it `Held`, `Sealed` and every slot that speaks of token accounts) covers accounts of SPL Token
  and of Token-2022: 165 bytes, or laid out as Token-2022 lays out an account with extensions.
* The allow-list `Mint2022Ok` is part of the standard. `Machine` has a second call assumption,
  `TransferChecked2022Spec`: Token-2022's `TransferChecked` on a mint on the list. P6's reading changes with it:
  a program with P6 makes no Token-2022 transfer of a mint outside the list.
* `Env.held` no longer says that a sealed account keeps its balance; `Env.kept` says it of accounts whose mint is
  on the list (every SPL Token mint is), and that such a mint stays on it. In v1.2 terms this is the same
  assumption for SPL Token accounts, and no assumption at all about Token-2022 accounts of other mints.
* P4: `ExitCall` names the vault's own token program, asks that the vault and the receiving account have no
  extension but immutable owner (`Plain`) and that the mint is an initialized mint of that program, under
  Token-2022 with allowed extensions only; `TransferCheckedLive` is assumed of both programs.
* The adapter is unchanged.

## Changes from v1.3

* `TransferCheckedLive` is asked only of calls whose four accounts lie where the runtime serializes the accounts
  of an input, their data ending before the end of memory (`InInput`). Without that it contradicted
  `CpiSeesContents`, the assumption under which a build is related to its source (an account whose data wraps
  around the end of memory has bytes below the input region, which that assumption lets differ): no machine met
  both, so P4 of a build held of every program and said nothing. Every account a program is handed lies so
  (`Machine.laid`), so P4 of a source is proven as before, of every machine.
* Nothing else changes: the other slots, the allow-list and the other assumptions are those of v1.3.

What is shown and not shown of the assumptions holding together: one call handler meets `TransferCheckedSpec`,
`TransferChecked2022Spec`, `AgaveSigners` and the narrowed `TransferCheckedLive` together, and a concrete machine
with it meets `Machine` and runs an Open to success (the reference farm's `LeanFarms/Sanity.lean` and
`Witness.lean`). That this handler also has `CpiSeesContents`, and so that a build's `on` holds of a machine
together with the rest, is NOT proven: until it is, non-vacuity of P4 of a build is argued, not checked.
