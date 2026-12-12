#!/usr/bin/env node
// The reference farm's seven statements as statement packages, and the proof of each as a submission archive
// (DESIGN.md §9.10): what anyone listing a farm would upload, made from the files in farm/ without changing a
// definition.
//   node scripts/farm-packages.mjs OUT [PROGRAM_ID [CLUSTER]]   (CLUSTER: where the program is, devnet or mainnet-beta: bounty.json's)
//     → OUT/P1 … P7 (packages), OUT/P1-solution … (archives)
//
// A package (the statement, by the sponsor):
//   Bounty.lean                       def Bounty.Target : Prop := FarmSafety.Pn (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter
//   Bounty/FarmSafety.lean, Bounty/FarmSafety/{Chain,Standard}.lean   the standard, as pinned (checker/standards/farm-safety-v1.4)
//   Bounty/LeanFarms/Program.lean     farm/LeanFarms/Program.lean, byte for byte: the source the statement is about
//   Bounty/LeanFarms/Adapter.lean     the adapter and the two functions it reads, each cut out of the farm's files
//                                     unchanged (accrueSpec, earnedSpec: farm/LeanFarms/Arith.lean; adapter: Model.lean)
//   program.so                        farm/build/lean_farms.so: the build this source compiles to. The statement is
//                                     about the SOURCE (ofSource); the build is pinned so that the page can say
//                                     whether the program on chain is that build. Nothing here proves the build.
// The four files other than Bounty.lean are the same in the seven packages: one adapter hash.
// An archive (the proof, by the prover): Solution.lean (`theorem Solution.target : Bounty.Target := LeanFarms.pN`)
// and Solution/*.lean, the farm's proof files with their imports renamed (LeanFarms.X → Solution.X) and the
// definitions that moved into the package cut out.
import { readFileSync, writeFileSync, mkdirSync, rmSync, readdirSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = join(dirname(fileURLToPath(import.meta.url)), '..');
const [out, program = JSON.parse(readFileSync(join(root, 'devnet.json'), 'utf8')).programs.lean_farms, cluster = 'devnet'] = process.argv.slice(2);
if (!['devnet', 'mainnet-beta'].includes(cluster)) { console.error('cluster: devnet or mainnet-beta'); process.exit(2); }
if (!out) { console.error('usage: node scripts/farm-packages.mjs OUT [PROGRAM_ID [CLUSTER]]'); process.exit(2); }
const rd = (...p) => readFileSync(join(root, ...p), 'utf8');
const put = (f, data) => { mkdirSync(dirname(f), { recursive: true }); writeFileSync(f, data); };

/** A declaration cut out of a file: from its doc comment to the blank line that ends it. Returns [block, rest]. */
function cut(src, start, name) {
  const a = src.indexOf(start);
  if (a < 0) throw new Error(`${name}: not found`);
  let b = src.indexOf('\n\n', a);
  b = b < 0 ? src.length : b + 2;
  return [src.slice(a, b), src.slice(0, a) + src.slice(b)];
}
/** The declaration that begins `head` (a regular expression's source), with its doc comment if it has one. */
const decl = (src, head, name) => cut(src, (src.match(new RegExp(`(/--(?:(?!-/)[\\s\\S])*-/\\n)?${head}`)) || [])[0] ?? '\u0000', name);
const arith = rd('farm/LeanFarms/Arith.lean'), model = rd('farm/LeanFarms/Model.lean'), source = rd('farm/LeanFarms/Source.lean');
const [accrue, arith1] = decl(arith, 'def accrueSpec', 'accrueSpec');
const [earned, arith2] = decl(arith1, 'def earnedSpec', 'earnedSpec');
// the accumulator's fixed point (Source.lean): `opaque accSc : { n : Nat // n = 2^64 − 1 } := ⟨…, rfl⟩` and `def accS := accSc.1`.
// The statement lint refuses `opaque`, and the farm's proofs need the kernel never to compute with this numeral
// (as a plain definition it is unfolded, and the proofs run out of recursion depth). So the package states the same
// constant as a choice from its type, `Classical.choice ⟨⟨2^64 − 1, rfl⟩⟩`: the type has exactly one member, so the
// value is what it was and nothing is hidden (it is provably 2^64 − 1, `accSc.2`), and the kernel does not reduce a
// choice. Definitions that use it become noncomputable (`noncomputable section`), which changes no statement.
const [accScOpaque, source1] = decl(source, 'opaque accSc', 'accSc');
const [accSDef, source2] = decl(source1, 'def accS : Nat := accSc\\.1', 'accS');
if (!/^opaque accSc : \{ n : Nat \/\/ n = 18446744073709551615 \} := ⟨18446744073709551615, rfl⟩$/m.test(accScOpaque)) throw new Error('accSc: not the declaration this script knows');
const accSc = accScOpaque.replace(/^opaque accSc : \{ n : Nat \/\/ n = 18446744073709551615 \} := ⟨18446744073709551615, rfl⟩$/m,
  'def accSc : { n : Nat // n = 18446744073709551615 } := Classical.choice ⟨⟨18446744073709551615, rfl⟩⟩');
if (accSc === accScOpaque) throw new Error('accSc: not rewritten');
/** `noncomputable section` after a file's imports. */
const noncomputable = (src) => src.replace(/^((?:import [^\n]*\n)+)/, '$1\nnoncomputable section\n');
const [accN, model0] = decl(model, 'def accN', 'accN');
const [markN, model00] = decl(model0, 'def markN', 'markN');
const [adapter, model1] = cut(model00, "/-- The farm's records, for the standard:", 'adapter');
if (!/^def adapter : Adapter where$/m.test(adapter)) throw new Error('adapter: the block cut from Model.lean is not the definition');

const adapterFile = `import Bounty.FarmSafety.Standard
import Bounty.LeanFarms.Program

/-!
The reference farm's adapter for the Farm Safety Standard v1.4: where the farm keeps its records, and what a position
is owed. Each definition below is cut out of the farm's files (\`accrueSpec\` and \`earnedSpec\` from
farm/LeanFarms/Arith.lean; \`accN\`, \`markN\` and \`adapter\` from Model.lean; \`accSc\` and \`accS\` from Source.lean),
unchanged but for one declaration: \`accSc\`, the constant 2^64 - 1, is \`opaque\` in the farm's file (so that no
proof computes with the numeral) and here a choice from its type, which has that one member: a statement may not
use \`opaque\`, and this hides nothing (\`accSc.2\` proves the value). They are what the statement reads, so they
are part of the statement.
-/

namespace LeanFarms

open LeanSVM Kit FarmSafety

noncomputable section

${accSc}${accSDef}${accrue}${earned}${accN}${markN}${adapter.trimEnd()}

end

end LeanFarms
`;

const std = join(root, 'checker/standards/farm-safety-v1.4');
const walk = (d, rel = '') => readdirSync(join(d, rel), { withFileTypes: true }).flatMap((e) => e.isDirectory() ? walk(d, join(rel, e.name)) : [join(rel, e.name)]);
const slots = JSON.parse(rd('checker/standards.json'))['farm-safety-v1.4'].slots;
const envName = JSON.parse(rd('checker/envs.json'))[0].name;

// the proof files, as an archive carries them
const proofFiles = {};
for (const n of readdirSync(join(root, 'farm/LeanFarms')).filter((f) => f.endsWith('.lean') && f !== 'Program.lean' && f !== 'Sanity.lean')) {
  let s = n === 'Arith.lean' ? 'import Bounty.LeanFarms.Adapter\n\n' + arith2 : n === 'Model.lean' ? model1 : n === 'Source.lean' ? source2 : rd('farm/LeanFarms', n);
  s = s.replace(/^import LeanFarms\.Program$/m, 'import Bounty.LeanFarms.Adapter').replace(/^import FarmSafety(?=[.\s]|$)/gm, 'import Bounty.FarmSafety')
    .replace(/^import LeanFarms\./gm, 'import Solution.');
  proofFiles[n] = noncomputable(s);
}
/** The files a proof needs: `top` and what it imports, transitively. */
function closure(top) {
  const seen = new Set(), go = (n) => { if (seen.has(n)) return; seen.add(n); for (const m of proofFiles[n].matchAll(/^import Solution\.(\w+)$/gm)) go(m[1] + '.lean'); };
  go(top + '.lean');
  return [...seen].sort();
}

rmSync(out, { recursive: true, force: true });
for (const [slot, s] of Object.entries(slots)) {
  const n = slot.slice(1), dir = join(out, slot);
  for (const f of walk(std)) put(join(dir, f), readFileSync(join(std, f)));
  put(join(dir, 'Bounty/LeanFarms/Program.lean'), readFileSync(join(root, 'farm/LeanFarms/Program.lean')));
  put(join(dir, 'Bounty/LeanFarms/Adapter.lean'), adapterFile);
  put(join(dir, 'program.so'), readFileSync(join(root, 'farm/build/lean_farms.so')));
  put(join(dir, 'bounty.json'), JSON.stringify({ version: 1, env: envName, cluster, program, verify: null, campaign: 'Farm Safety Standard v1.4' }) + '\n');
  put(join(dir, 'Bounty.lean'), `import Bounty.FarmSafety
import Bounty.LeanFarms.Adapter

/-- Slot ${slot} of the Farm Safety Standard v1.4 (${s.title}), of the SOURCE of the Lean Farms reference farm
(\`LeanFarms.entrypoint\`, Bounty/LeanFarms/Program.lean) with the farm's adapter (Bounty/LeanFarms/Adapter.lean).
A statement about the Lean source: it says nothing of the compiled program by itself. -/
def Bounty.Target : Prop := FarmSafety.${slot} (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter
`);
  put(join(dir, 'README.md'), `# Lean Farms reference farm, source level: ${slot} ${s.title}

Slot ${slot} of the Farm Safety Standard v1.4, stated of the **Lean source** of the reference farm:

    FarmSafety.${slot} (FarmSafety.ofSource LeanFarms.entrypoint) LeanFarms.adapter

${s.text}

This is a source-level statement. \`program.so\` is the build that source compiles to (${readFileSync(join(root, 'farm/build/lean_farms.so')).length} bytes), pinned so
that the directory can compare it with the program on chain; that the build does what the source says is tested, not
proven, and this statement does not claim it. The standard's files (\`Bounty/FarmSafety*\`) are the pinned ones; what
they assume and what they leave out is in farm/standard/README.md of https://github.com/Lean-Client/lean-proofs.
`);
  const top = slot === 'P4' ? 'Exit' : 'Safety', sol = join(out, `${slot}-solution`);
  for (const f of closure(top)) put(join(sol, 'Solution', f), proofFiles[f]);
  put(join(sol, 'Solution.lean'), `import Bounty\nimport Solution.${top}\n\ntheorem Solution.target : Bounty.Target := LeanFarms.p${n}\n`);
}
console.log(`${Object.keys(slots).length} packages and their proofs in ${out} (program ${program} on ${cluster})`);
