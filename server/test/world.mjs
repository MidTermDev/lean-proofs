// A fixture chain for the tests and the screenshots: the market config, six bounties in every state (built with
// market.js, so with the design's layouts), their transactions as getTransaction returns them, the treasury, the
// statement packages and archives they commit to, and the checker's records in the order it will sign them.
// Keys are derived from public strings: they hold nothing.
import { createHash } from "node:crypto";
import { gunzipSync } from "node:zlib";
import * as M from "../../web/src/market.js";
import { encodeBounty, encodeConfig, encodeTreasury } from "./encode.mjs";
import { readTar, checkPackage } from "../../web/src/pkg.js";
import { signer, checkRecord, signedBytes, sha256 } from "../chain.mjs";
import { pkgTar, tar, toyStatement } from "./tar.mjs";

const seed = (name) => createHash("sha256").update("lpm-test:" + name).digest();
export const addr = (name) => M.b58encode(seed(name));
export const keyOf = (name) => signer(seed(name));
const SOL = 1_000_000_000n, LEANU = 1_000_000n;

// ------------------------------------------------------------------ the chain

export function newWorld() {
  return { accounts: new Map(), txs: [], slot: 300_000_000, sent: [] };
}
export function setAccount(w, address, { owner, lamports, data = Buffer.alloc(0), executable = false }) { w.accounts.set(address, { owner, lamports: BigInt(lamports), data: Buffer.from(data), executable }); }
export const UPGRADEABLE = "BPFLoaderUpgradeab1e11111111111111111111111", LOADER_V2 = "BPFLoader2111111111111111111111111111111111";
/** A program-data account's bytes: tag 3, the last-deploy slot, the authority (null: none), the code, `pad` zeros. */
export function programData({ so, authority = null, slot = 1, pad = 300 }) {
  const h = Buffer.alloc(45); h.writeUInt32LE(3, 0); h.writeBigUInt64LE(BigInt(slot), 4);
  if (authority) { h[12] = 1; h.set(M.b58decode(authority), 13); }
  return Buffer.concat([h, Buffer.from(so), Buffer.alloc(pad)]);
}
/** A deployed program of the upgradeable loader (its program and program-data accounts), or with `loader: LOADER_V2`
 * the code in the program account itself. `closed`: the program-data account is gone. */
export function setProgram(w, address, { so, authority = null, slot = 1, loader = UPGRADEABLE, closed = false, pad = 300 }) {
  if (loader !== UPGRADEABLE) return setAccount(w, address, { owner: loader, lamports: 1_000_000, data: Buffer.from(so), executable: true });
  const pd = addr(`programdata:${address}`), d = Buffer.alloc(36); d.writeUInt32LE(2, 0); d.set(M.b58decode(pd), 4);
  setAccount(w, address, { owner: UPGRADEABLE, lamports: 1_141_440, data: d, executable: true });
  if (closed) w.accounts.delete(pd); else setAccount(w, pd, { owner: UPGRADEABLE, lamports: 1_000_000, data: programData({ so, authority, slot, pad }) });
  return pd;
}
export function tokenAccount(mint, owner, amount) {
  const b = Buffer.alloc(165); b.set(M.b58decode(mint), 0); b.set(M.b58decode(owner), 32); b.writeBigUInt64LE(BigInt(amount), 64); b[108] = 1; return b;
}

/** A confirmed transaction of market.js-shaped instructions; `balances` / `tokens`: { address: [pre, post] }. */
export function addTx(w, { ixs, payer, time, logs = [], balances = {}, tokens = {}, inner = [], err = null, mint = null }) {
  const keys = [payer];
  for (const ix of ixs) for (const k of [...ix.keys.map((x) => x.pubkey), ix.programId]) if (!keys.includes(k)) keys.push(k);
  const sig = M.b58encode(createHash("sha512").update(`tx${w.txs.length}:${time}`).digest());
  const tb = (which) => Object.entries(tokens).map(([a, v]) => ({ accountIndex: keys.indexOf(a), mint: mint || addr("lean-mint"), uiTokenAmount: { amount: String(v[which]) } })).filter((x) => x.accountIndex >= 0);
  const tx = {
    slot: (w.slot += 150), blockTime: time,
    transaction: { signatures: [sig], message: { accountKeys: keys, recentBlockhash: addr("bh"),
      instructions: ixs.map((ix) => ({ programIdIndex: keys.indexOf(ix.programId), accounts: ix.keys.map((x) => keys.indexOf(x.pubkey)), data: M.b58encode(ix.data) })) } },
    meta: { err, fee: 5000, logMessages: logs, innerInstructions: inner,
      preBalances: keys.map((k) => Number(balances[k]?.[0] ?? 0)), postBalances: keys.map((k) => Number(balances[k]?.[1] ?? 0)),
      preTokenBalances: tb(0), postTokenBalances: tb(1) },
  };
  w.txs.push({ sig, keys, tx });
  return sig;
}
const transfer = (from, to, lamports) => ({ programId: M.SYSTEM, keys: [{ pubkey: from, isSigner: true, isWritable: true }, { pubkey: to, isSigner: false, isWritable: true }],
  data: Buffer.concat([Buffer.from([2, 0, 0, 0]), (() => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(lamports)); return b; })()]) });
const createAccount = (from, to, lamports, space, owner) => {
  const d = Buffer.alloc(52); d.writeUInt32LE(0, 0); d.writeBigUInt64LE(BigInt(lamports), 4); d.writeBigUInt64LE(BigInt(space), 12); d.set(M.b58decode(owner), 20);
  return { programId: M.SYSTEM, keys: [{ pubkey: from, isSigner: true, isWritable: true }, { pubkey: to, isSigner: true, isWritable: true }], data: d };
};
export const submitLogs = (market, index) => [`Program ${market} invoke [1]`, `Program log: 0x4c504d53, 0x${index.toString(16)}, 0x0, 0x0, 0x0`, `Program ${market} success`];

// ------------------------------------------------------------------ packages and archives

const counterLean = `import Spec
import Bounty.Built

namespace Bounty

/-- Every run of the pinned build that exits 0 leaves the counter (bytes 0..8 of account 0) no smaller. -/
def Target : Prop :=
  ∀ (s s' : Spec.State), Spec.Loaded Spec.Built.prog s →
    Spec.run Spec.Built.prog s = .exit 0 s' →
    Spec.readU64 s.accounts 0 0 ≤ Spec.readU64 s'.accounts 0 0

end Bounty
`;
export const PACKAGES = {
  counter: { ...toyStatement(), "Bounty.lean": counterLean, "program.so": Buffer.from("\x7fELF fixture build of counter.so ".repeat(40)),
    "Bounty/Sanity.lean": "import Bounty\n\nnamespace Bounty.Sanity\ntheorem satisfiable : ∃ s, Spec.Loaded Spec.Built.prog s := sorry_free_witness\nend Bounty.Sanity\n",
    "README.md": "# Counter never decreases\n\nThe kit's counter template, as deployed: a successful run never lowers the counter.\n",
    "bounty.json": JSON.stringify({ version: 1, env: "lean-4.36.0-kit-0.2.0", cluster: "devnet", program: addr("counter-program"), verify: { repo: "https://github.com/Lean-Client/lean-solana-kit", commit: "0b534f9" }, campaign: "Kit templates" }) },
  vault: { ...toyStatement(), "Bounty.lean": "import Kit\nimport Bounty.Model\n\nnamespace Bounty\n\n/-- The Vault model's withdraw never pays out more than was deposited. -/\ndef Target : Prop :=\n  ∀ (v : Model.Vault) (amt : Nat) (v' : Model.Vault), Model.withdraw v amt = some v' → v'.paid ≤ v.deposited\n\nend Bounty\n",
    "Bounty/Model.lean": "namespace Bounty.Model\nstructure Vault where\n  deposited : Nat\n  paid : Nat\n\ndef withdraw (v : Vault) (amt : Nat) : Option Vault :=\n  if v.paid + amt ≤ v.deposited then some { v with paid := v.paid + amt } else none\nend Bounty.Model\n",
    "README.md": "# Vault pays out no more than it holds\n\nA model of lean-svm's Vault example: withdrawals never exceed deposits.\n",
    "bounty.json": JSON.stringify({ version: 1, env: "lean-4.36.0-kit-0.2.0", cluster: "devnet", program: null, verify: null, campaign: "Lean Client treasury" }) },
  amm: { ...toyStatement(), "Bounty.lean": counterLean.replace("Every run of the pinned build that exits 0 leaves the counter (bytes 0..8 of account 0) no smaller.", "A swap that exits 0 never lowers the pool's product of reserves."),
    "program.so": Buffer.from("\x7fELF fixture build of lean_amm.so ".repeat(60)),
    "README.md": "# A swap never lowers k\n\nLean AMM's deployed build: after any successful swap, reserveA × reserveB is at least what it was.\n",
    "bounty.json": JSON.stringify({ version: 1, env: "lean-4.36.0-kit-0.2.0", cluster: "devnet", program: addr("amm-program"), verify: { repo: "https://github.com/Lean-Client/lean-amm", commit: "99d1f2d" }, campaign: null }) },
  deposit: { ...toyStatement(), "README.md": "# Deposits mint fair shares\n\nA model of the AMM's deposit: shares minted are proportional to the reserves added.\n" },
  zero: { ...toyStatement(), "Bounty.lean": "namespace Bounty\n\ndef Target : Prop := ∀ n : Nat, 0 + n = n\n\nend Bounty\n", "README.md": "# Zero is a left identity\n\nA warm-up.\n" },
  commutes: toyStatement(),
};
export const archiveOf = (name) => tar([{ path: "Solution.lean", data: `import Bounty\n\n-- ${name}\ntheorem Solution.target : Bounty.Target := by\n  intro a b\n  exact Nat.add_comm a b\n` }]);
export const buildLog = (name, ok) => `lake build Solution\n${ok ? "✔ [8/8] Built Solution" : "✖ [7/8] Building Solution\nerror: Solution.lean:4:2: unsolved goals"} (${name})\n`;

export async function packages() {
  const out = {};
  for (const [name, files] of Object.entries(PACKAGES)) {
    const gz = pkgTar(files);
    const p = await checkPackage(readTar(gunzipSync(gz)));
    out[name] = { gz, statementHash: p.statementHash, buildHash: p.buildHash, meta: p.meta };
  }
  return out;
}

// ------------------------------------------------------------------ the checker's records (§3.8)

export const FARM_ADAPTER = createHash("sha256").update("the fixture farm's adapter").digest("hex");
export function checker(name = "checker") {
  const key = keyOf(name);
  let prev = "0".repeat(64);
  const signRec = (obj) => {
    const text = JSON.stringify({ ...obj, prev });
    const hash = sha256(Buffer.from(text));
    prev = hash.toString("hex");
    return { text, hash: prev, signature: key.sign(signedBytes(hash)).toString("hex") };
  };
  return {
    key, signRec,
    // the keys and order of checker/common.mjs PREFLIGHT_KEYS
    preflight: (f) => signRec({ v: 1, kind: "preflight", cluster: "devnet", statement_hash: f.statementHash, env_hash: f.envHash, build_hash: f.buildHash ?? "", program: f.program ?? "",
      x_s_sha256: sha256(Buffer.from(f.statementHash)).toString("hex"), kernel_print: f.print, flags: f.flags || [], sanity: { satisfiable: !!f.satisfiable, discriminates: false },
      tools: { lint: "accept", build: "ok", leanchecker: "accept", nanoda: "accept", compare: "accept", con_ron: "accepted" }, chain_match: f.chainMatch ?? "none",
      ...(f.standard && { standard: f.standard, slot: f.slot, ...(f.level !== null && { level: f.level ?? "bytecode" }), adapter: f.adapter ?? FARM_ADAPTER }), result: f.result ?? "ok", reason: f.reason ?? "", started: f.t, finished: f.t + 40, checker_commit: "c0ffee1" }),
    check: (f) => signRec({ v: 1, kind: "check", cluster: "devnet", market: f.market, config: f.config, bounty: f.bounty, index: f.index, commitment: f.commitment,
      payee: f.payee, archive_sha256: f.archive ?? "", statement_hash: f.statementHash, env_hash: f.envHash, build_hash: f.buildHash ?? "", result: f.result, reason: f.reason ?? "",
      tools: f.result === "lapsed" ? {} : { leanchecker: "accept", nanoda: f.result === "accepted" ? "accept" : "refuse", compare: f.result === "accepted" ? "accept" : "reject", con_ron: f.result === "accepted" ? "accepted" : "declined" },
      export_sha256: f.export ?? "", log_sha256: f.log ?? "", started: f.t, finished: f.t + 300, checker_commit: "c0ffee1" }),
  };
}

// ------------------------------------------------------------------ the whole fixture

export const ENV_HASH = "5d0c2b1e6f3a49d8b7c6e5f4a3b2c1d0e9f8a7b6c5d4e3f2a1b0c9d8e7f6a5b4";

export const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
// the farm's fixture build: it calls other programs, and names the two token programs
export const FARM_SO = Buffer.concat([Buffer.from("\x7fELF fixture build of lean_farms.so ".repeat(50)), Buffer.from(M.b58decode(TOKEN)), Buffer.from(" sol_invoke_signed_c "), Buffer.from(M.b58decode(M.TOKEN_2022)), Buffer.from(" end")]);
/** A token mint's bytes (SPL Token: 82; Token-2022 with `extensions` [[type, length]]: padded to 165, then TLV). */
export function mintData({ mintAuthority = null, freezeAuthority = null, supply = 1_000_000n, decimals = 6, extensions = null }) {
  const b = Buffer.alloc(82);
  if (mintAuthority) { b.writeUInt32LE(1, 0); b.set(M.b58decode(mintAuthority), 4); }
  b.writeBigUInt64LE(BigInt(supply), 36); b[44] = decimals; b[45] = 1;
  if (freezeAuthority) { b.writeUInt32LE(1, 46); b.set(M.b58decode(freezeAuthority), 50); }
  if (!extensions) return b;
  const tlv = Buffer.concat(extensions.map(([t, n]) => { const h = Buffer.alloc(4 + n); h.writeUInt16LE(t, 0); h.writeUInt16LE(n, 2); return h; }));
  return Buffer.concat([b, Buffer.alloc(83), Buffer.from([1]), tlv]);
}
export const farmPackage = (slot, program, so = FARM_SO, cluster = "devnet") => ({ ...toyStatement(), "Bounty.lean": `import Bounty.Built\nimport Bounty.FarmSafety.Slots\n\n/-- Farm Safety ${slot} of the pinned build. -/\ndef Bounty.Target : Prop := FarmSafety.${slot} Spec.Built.prog Bounty.Adapter.farm\n`,
  "Bounty/FarmSafety/Slots.lean": "-- (the fixture's stand-in for the standard's files)\n",
  "Bounty/Adapter.lean": "import Bounty.FarmSafety.Slots\n\nnamespace Bounty.Adapter\n\n/-- Which accounts the standard's statements are about, for this farm. -/\ndef farm : FarmSafety.Adapter where\n  stakeVault := 3\n  rewardVault := 4\n  position := 1\n\nend Bounty.Adapter\n", "program.so": so, "README.md": `# Reference farm: ${slot}\n\nThe farm's deployed build, slot ${slot} of the standard.\n`,
  "bounty.json": JSON.stringify({ version: 1, env: "lean-4.36.0-kit-0.2.0", cluster, program, verify: null, campaign: "Farm Safety Standard v1" }) });

/** `farm`: also a frozen farm program with the standard's five slots proven of its build (five open bounties, each
 * with an accepted record), the deployed AMM and counter programs, so that the directory has every tier. */
export async function buildWorld(T = Math.floor(Date.now() / 1000), { farm = false, hostile = null } = {}) {
  const w = newWorld(), market = addr("market"), config = addr("config"), treasury = addr("treasury"), tconfig = addr("tconfig");
  const leanMint = addr("lean-mint"), leanAcct = addr("treasury-lean"), admin = addr("admin"), tadmin = addr("treasury-admin");
  const ck = checker(), pk = await packages();
  const farmProgram = addr("farm-program"), farmSlots = farm ? ["P1", "P2", "P3", "P4", "P5", "P6", "P7"] : [];
  for (const n of farmSlots) { const gz = pkgTar(farmPackage(n, farmProgram, FARM_SO, hostile === "mainnet" ? "mainnet-beta" : "devnet")), p = await checkPackage(readTar(gunzipSync(gz))); pk[`farm${n}`] = { gz, statementHash: p.statementHash, buildHash: p.buildHash, meta: p.meta }; }
  const delay = 172800, grace = 604800, rentB = M.BOUNTY_RENT;
  setAccount(w, config, { owner: market, lamports: M.rent(M.CONFIG_SIZE), data: encodeConfig({ admin, checker: ck.key.publicKey, feeVault: tconfig, leanMint, delay, grace }) });
  const tFees = 50_000_000n + 120_000_000n; // released fee + earlier fees
  setAccount(w, tconfig, { owner: treasury, lamports: BigInt(M.rent(336)) + tFees, data: encodeTreasury({ admin: tadmin, buybackAuthority: addr("buyback"), marketProgram: market,
    ammProgram: addr("amm-program"), pool: addr("pool"), wsol: addr("treasury-wsol"), leanAcct, leanMint, authBump: 253, leanDecimals: 6, base: M.rent(336), maxIn: 9_000_000, interval: 3600,
    lastBuyback: T - 3700, marketConfig: config }) });
  setAccount(w, leanAcct, { owner: M.TOKEN_2022, lamports: 2_074_080, data: tokenAccount(leanMint, addr("treasury-auth"), 1_268_400n * LEANU) });
  const pool = Buffer.alloc(256); pool.write("LEANAMM1"); pool.writeUInt16LE(100, 12); pool.set(M.b58decode(M.NATIVE_MINT), 16); pool.set(M.b58decode(leanMint), 48);
  pool.set(M.b58decode(addr("pool-vault-a")), 80); pool.set(M.b58decode(addr("pool-vault-b")), 112); pool.set(M.b58decode(addr("pool-auth")), 176);
  pool.writeBigUInt64LE(1_822_374_081n, 208); pool.writeBigUInt64LE(208_496_888_845n, 216);
  setAccount(w, addr("pool"), { owner: addr("amm-program"), lamports: 2_672_640, data: pool });

  const sponsor = addr("sponsor-1"), sponsor2 = addr("sponsor-2");
  const B = { counter: addr("bounty-counter"), vault: addr("bounty-vault"), amm: addr("bounty-amm"), deposit: addr("bounty-deposit"), zero: addr("bounty-zero"),
    ...Object.fromEntries(farmSlots.map((n) => [`farm${n}`, addr(`bounty-farm-${n}`)])) };
  const records = [], subs = {}, preflightT = T - 7 * 86400;
  // preflights first, in this order
  const prints = {
    counter: "def Bounty.Target : Prop := forall (s s' : Spec.State), (Spec.Loaded Spec.Built.prog s) -> (Eq (Spec.run Spec.Built.prog s) (Spec.Outcome.exit 0 s')) -> (LE.le (Spec.readU64 (Spec.State.accounts s) 0 0) (Spec.readU64 (Spec.State.accounts s') 0 0))",
    vault: "def Bounty.Target : Prop := forall (v : Bounty.Model.Vault) (amt : Nat) (v' : Bounty.Model.Vault), (Eq (Bounty.Model.withdraw v amt) (Option.some v')) -> (LE.le (Bounty.Model.Vault.paid v') (Bounty.Model.Vault.deposited v))",
    amm: "def Bounty.Target : Prop := forall (s s' : Spec.State), (Spec.Loaded Spec.Built.prog s) -> (Eq (Spec.run Spec.Built.prog s) (Spec.Outcome.exit 0 s')) -> (LE.le (HMul.hMul (Spec.readU64 (Spec.State.accounts s) 1 208) (Spec.readU64 (Spec.State.accounts s) 1 216)) (HMul.hMul (Spec.readU64 (Spec.State.accounts s') 1 208) (Spec.readU64 (Spec.State.accounts s') 1 216)))",
    deposit: "def Bounty.Target : Prop := forall (a b : Nat), Eq (HAdd.hAdd a b) (HAdd.hAdd b a)",
    zero: "def Bounty.Target : Prop := forall (n : Nat), Eq (HAdd.hAdd 0 n) n",
  };
  const flags = { counter: [], vault: ["MODEL_LEVEL", "NO_SANITY"], amm: ["UNMODELLED_SYSCALL:0x9377323c", "NO_SANITY"], deposit: ["MODEL_LEVEL", "NO_SANITY"], zero: ["MODEL_LEVEL", "TRIVIAL", "NO_SANITY"] };
  for (const n of farmSlots) { prints[`farm${n}`] = `def Bounty.Target : Prop := FarmSafety.${n} Spec.Built.prog Bounty.Adapter.farm`; flags[`farm${n}`] = []; }
  for (const name of Object.keys(B)) records.push({ kind: "preflight", statementHash: pk[name].statementHash, rec: ck.preflight({ statementHash: pk[name].statementHash, envHash: ENV_HASH,
    buildHash: pk[name].buildHash, program: pk[name].meta.program, print: prints[name], flags: flags[name], satisfiable: name === "counter" || name.startsWith("farm"), chainMatch: pk[name].buildHash ? "match" : "none",
    // `hostile`: what a project after a top row might get the checker to sign, one at a time: "adapter" (P5 proven
    // with another adapter than P1..P4), "trivial" (P4's statement flagged TRIVIAL), "standard" (P3 tagged with
    // another standard), "model" (P2 at model level), "source" (all five slots applied to the program's Lean
    // source, each package pinning the build that is on chain), "nolevel" (P1's tag carries no level), "mainnet" (not hostile: the seven
    // statements say the program is on mainnet-beta, in bounty.json), "superseded" (all five are source-level statements of a
    // standard the one in force replaced)
    ...(name.startsWith("farm") && { standard: hostile === "standard" && name === "farmP3" ? "farm-safety-v0" : "farm-safety-v1", slot: name.slice(4),
      ...(hostile === "adapter" && name === "farmP5" && { adapter: "b".repeat(64) }), ...(hostile === "source" && { level: "source" }), ...(hostile === "nolevel" && name === "farmP1" && { level: null }), ...(hostile === "superseded" && { standard: "farm-safety-v0", level: "source" }) }),
    ...(hostile === "trivial" && name === "farmP4" && { flags: ["TRIVIAL"] }), ...(hostile === "model" && name === "farmP2" && { flags: ["MODEL_LEVEL"] }), t: preflightT }) });

  const post = (name, { kind = M.SOL, sp = sponsor, time, reward, refundTo, vault, bump = 0, expiry }) => {
    const b = B[name], p = pk[name];
    const ixs = [createAccount(sp, b, rentB, M.BOUNTY_SIZE, market), M.post({ market: market, kind, sponsor: sp, bounty: b, config, refundTo, vault, vaultAuth: kind === M.LEAN ? addr("vault-auth") : undefined,
      bump, expiry, programId: p.meta.program, buildHash: p.buildHash, statementHash: p.statementHash, envHash: ENV_HASH })];
    if (kind === M.SOL) ixs.push(transfer(sp, b, reward));
    return addTx(w, { ixs, payer: sp, time });
  };
  const submit = (name, index, prover, time) => {
    const b = B[name], payee = addr(`payee-${prover}`), archive = archiveOf(`${name}-${index}`);
    const commitment = createHash("sha256").update(Buffer.concat([Buffer.from("lpm-commit-v1"), M.b58decode(b), M.b58decode(payee), sha256(archive)])).digest("hex");
    subs[`${name}:${index}`] = { bounty: b, index, payee, prover: addr(prover), archive, commitment, time };
    addTx(w, { ixs: [M.submit({ market: market, prover: addr(prover), bounty: b, payee, commitment })], payer: addr(prover), time, logs: submitLogs(market, index) });
  };
  const verdict = (name, index, result, reason = "") => {
    const s = subs[`${name}:${index}`], lapsed = result === "lapsed", log = lapsed ? null : buildLog(`${name}-${index}`, result === "accepted");
    const rec = ck.check({ market, config, bounty: s.bounty, index, commitment: s.commitment, payee: s.payee, archive: lapsed ? "" : sha256(s.archive).toString("hex"),
      statementHash: pk[name].statementHash, envHash: ENV_HASH, buildHash: pk[name].buildHash, result, reason, export: lapsed ? "" : sha256(Buffer.from(`export ${name}-${index}`)).toString("hex"),
      log: log ? sha256(Buffer.from(log)).toString("hex") : "", t: s.time + 60 });
    records.push({ kind: "check", bounty: s.bounty, index, rec, log, exportText: lapsed ? null : `export ${name}-${index}` });
    return rec;
  };
  const award = (name, index, time, rec) => {
    const s = subs[`${name}:${index}`];
    return addTx(w, { ixs: [M.award({ market: market, checker: ck.key.publicKey, config, bounty: s.bounty, payee: s.payee, index, commitment: s.commitment, verdictHash: rec.hash })], payer: ck.key.publicKey, time });
  };

  // the history, oldest first
  post("deposit", { time: T - 6 * 86400, reward: 1n * SOL, expiry: T + 5 * 86400 });
  post("amm", { sp: sponsor2, time: T - 5 * 86400, reward: 10n * SOL, expiry: T + 10 * 86400 });
  post("counter", { time: T - 2 * 86400, reward: 25n * SOL / 10n, expiry: T + 20 * 86400 });
  post("vault", { kind: M.LEAN, sp: tadmin, time: T - 86400, refundTo: leanAcct, vault: addr("vault-2"), bump: 254, expiry: T + 60 * 86400 });
  addTx(w, { ixs: [M.fund({ treasury, admin: tadmin, tconfig, auth: addr("treasury-auth"), leanAcct, bounty: B.vault, vault: addr("vault-2"), leanMint, amount: 250_000n * LEANU })],
    payer: tadmin, time: T - 86400 + 30, tokens: { [leanAcct]: [1_400_000n * LEANU, 1_150_000n * LEANU], [addr("vault-2")]: [0, 250_000n * LEANU] } });
  addTx(w, { ixs: [transfer(addr("fan"), B.counter, SOL / 2n)], payer: addr("fan"), time: T - 86400 + 600 });
  post("zero", { time: T - 12 * 3600, reward: 2n * SOL / 100n, expiry: T + 3 * 86400 });
  submit("counter", 0, "prover-c", T - 3 * 3600); // never revealed: lapsed
  for (const [i, t] of [[0, T - 2 * 3600], [1, T - 3600]]) {
    addTx(w, { ixs: [M.buyback({ treasury, tconfig, buybackAuthority: addr("buyback"), wsol: addr("treasury-wsol"), leanAcct, ammProgram: addr("amm-program"), pool: addr("pool"), leanMint,
      auth: addr("treasury-auth"), ammAuth: addr("pool-auth"), vaultIn: addr("pool-vault-a"), vaultOut: addr("pool-vault-b"), amount: 9_000_000n, minOut: 1_000_000_000n })],
      payer: addr("buyback"), time: t, tokens: { [leanAcct]: [(1_150_000n + 59_000n * BigInt(i)) * LEANU, (1_150_000n + 59_000n * BigInt(i + 1)) * LEANU] } });
  }
  submit("deposit", 0, "prover-a", T - 100 * 60);
  submit("amm", 0, "prover-a", T - 60 * 60);
  submit("counter", 1, "prover-b", T - 50 * 60);
  submit("amm", 1, "prover-d", T - 40 * 60);
  submit("counter", 2, "prover-e", T - 5 * 60); // committed, not yet revealed
  verdict("counter", 0, "lapsed", "not uploaded within the reveal window");
  const depRec = verdict("deposit", 0, "accepted");
  const ammRec = verdict("amm", 0, "accepted");
  verdict("counter", 1, "rejected", "build: unsolved goals at Solution.lean:4:2");
  verdict("amm", 1, "rejected", "compare: Solution.target's type is not Bounty.Target");
  award("deposit", 0, T - 90 * 60, depRec);
  award("amm", 0, T - 30 * 60, ammRec);
  const dep = subs["deposit:0"];
  addTx(w, { ixs: [M.release(market, B.deposit, { kind: M.SOL, winner: dep.payee, feeVault: tconfig, sponsor })], payer: addr("cranker"), time: T - 20 * 60,
    balances: { [B.deposit]: [BigInt(rentB) + SOL, 0n], [dep.payee]: [0n, 950_000_000n], [tconfig]: [0n, 50_000_000n], [sponsor]: [0n, BigInt(rentB)] } });

  // the accounts as they stand now (deposit is closed: gone)
  const acct = (name, f, lamports) => setAccount(w, B[name], { owner: market, lamports, data: encodeBounty({ config, sponsor, base: rentB, grace, delay, envHash: ENV_HASH,
    statementHash: pk[name].statementHash, buildHash: pk[name].buildHash, programId: pk[name].meta.program, ...f }) });
  acct("counter", { expiry: T + 20 * 86400, submissions: 3 }, BigInt(rentB) + 3n * SOL);
  acct("vault", { kind: M.LEAN, sponsor: tadmin, refundTo: leanAcct, vault: addr("vault-2"), vaultBump: 254, feeVault: null, expiry: T + 60 * 86400 }, rentB);
  setAccount(w, addr("vault-2"), { owner: M.TOKEN_2022, lamports: 2_074_080, data: tokenAccount(leanMint, addr("vault-auth"), 250_000n * LEANU) });
  const a0 = subs["amm:0"];
  acct("amm", { sponsor: sponsor2, expiry: T + 10 * 86400, submissions: 2, state: M.AWARDED, winner: a0.payee, commitment: a0.commitment, verdictHash: ammRec.hash, awardTime: T - 30 * 60, awardIndex: 0, feeVault: tconfig }, BigInt(rentB) + 10n * SOL);
  acct("zero", { expiry: T + 3 * 86400 }, BigInt(rentB) + 2n * SOL / 100n);
  for (const n of ["counter", "zero"]) { const a = w.accounts.get(B[n]); a.data = Buffer.from(encodeBounty({ ...M.decodeBounty(a.data), feeVault: tconfig })); }

  if (farm) {
    // the programs themselves: the farm frozen, the AMM upgradeable, the counter frozen; each runs its pinned build
    setProgram(w, farmProgram, { so: FARM_SO, authority: null, slot: 299_000_000 });
    setProgram(w, TOKEN, { so: Buffer.from("the token program"), loader: LOADER_V2 });
    setProgram(w, M.TOKEN_2022, { so: Buffer.from("the token-2022 program"), authority: addr("token-2022-authority"), slot: 290_000_000 });
    setAccount(w, addr("stake-mint"), { owner: TOKEN, lamports: 1_461_600, data: mintData({ freezeAuthority: addr("a-freezer") }) });
    setAccount(w, addr("reward-mint"), { owner: TOKEN, lamports: 1_461_600, data: mintData({}) });
    setProgram(w, addr("amm-program"), { so: PACKAGES.amm["program.so"], authority: addr("amm-upgrade-authority"), slot: 298_000_000 });
    setProgram(w, addr("counter-program"), { so: PACKAGES.counter["program.so"], authority: null, slot: 297_000_000 });
    farmSlots.forEach((n, i) => {
      const name = `farm${n}`;
      post(name, { time: T - 4 * 3600 + i, reward: SOL / 2n, expiry: T + 30 * 86400 });
      submit(name, 0, "prover-f", T - 45 * 60 + i);
      verdict(name, 0, "accepted");
      acct(name, { expiry: T + 30 * 86400, submissions: 1, feeVault: tconfig }, BigInt(rentB) + SOL / 2n);
    });
  }
  return { w, T, market, config, treasury, tconfig, leanMint, leanAcct, admin, ck, pk, B, subs, records, sponsor, farmProgram };
}
