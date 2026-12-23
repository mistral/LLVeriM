import LLVM2Lean.Frontend.Metadata

/-!
# The strip contract for alias metadata (docs: metadata, "Alias metadata")

LangRef makes an access that violates its alias metadata immediate UB: `!tbaa`
(LangRef c46feed:7598-7600) and the scoped `!alias.scope`/`!noalias` (LangRef c46feed:7720).
`!llvm.access.group` with the loop property `llvm.loop.parallel_accesses` asserts that the
accesses of the group carry no loop-carried dependence, else UB (LangRef c46feed:8702-8721);
`!tbaa.struct` lets a copy leave its padding unspecified (LangRef c46feed:7707-7708); and
`!llvm.errno.tbaa` states the TBAA type of `errno` for alias analysis across libcalls
(LangRef c46feed:9979-9999). The base semantics gives none of them a meaning: the module the
elaborator produces has none of them (`Elab.mdKindsDropped`). The elaborator checks them as LLVM's
verifier does and reads them into a table beside the module (`IR.AATable`,
`Elab.elabModuleAA`), for the alias judgement; the table of `strip M` is empty.

So LLVM2Lean's base meaning of a module `M` is the meaning of `strip M`, the module without them, and
`elaborate (strip M) = elaborate M` (`LLVM2Lean/Tests/Frontend/Strip.lean`). Under LLVM, `strip M` has none
of their UB, and dropping them removes UB without adding any (each one only adds UB, or
nondeterminism for `!tbaa.struct`). Hence **a safety proof about `M` holds for a binary built from
`strip M`**, not for one built from `M`: LLVM's back end still reads the tags (the scheduler's
`MachineInstr::mayAlias`). `llvm2lean-run --emit-verified` writes `strip M` with its SHA-256 digest
(`Frontend.Verified`); the build compiles that text with code generation only (`llc`), or with
`clang --target=x86_64-unknown-linux-gnu` and the two `-mllvm` flags below, without which the
inliner can derive scoped metadata again from `noalias` parameters (`Frontend.buildRecipe`; without
`--target`, `clang` replaces the module's triple and layout with the host's). `--require-no-alias-md` (`Elab.Options.noAliasMd`) rejects a module that carries any
of them, for builds that keep them out from the source (`clang -fno-strict-aliasing -mllvm
-enable-noalias-to-md-conversion=false -mllvm -loop-version-annotate-no-alias=false`); those flags
do not remove the access groups that `#pragma clang loop vectorize(assume_safety)` and
`#pragma omp simd` produce, which the check catches.

**What `strip` removes:** the five attachment kinds `aliasMdKinds` on every instruction and
terminator; the named metadata `!llvm.errno.tbaa`; every `llvm.loop.parallel_accesses` property
from the metadata tuples (loop identifiers and their follow-ups), and from an inline `!llvm.loop`.
**What it keeps:** every metadata node, now possibly unreferenced (`opt -S` drops those), and the
`llvm.experimental.noalias.scope.decl` calls. A declaration only marks where a scope instance
starts (LangRef c46feed:26540-26544); with no access in any scope it constrains nothing, its
operand still names a valid scope list, and the elaborator turns it into the same no-op step
either way, so keeping it is what makes `elaborate (strip M) = elaborate M` hold exactly.
-/

namespace LLVM2Lean.Frontend.Raw

/-- The instruction attachments of alias information, whose violation is UB in LLVM and which the
elaborator drops (`Elab.mdKindsDropped`). -/
def aliasMdKinds : List String :=
  ["tbaa", "tbaa.struct", "alias.scope", "noalias", "llvm.access.group"]

/-- The named metadata that gives `errno`'s TBAA type (LangRef c46feed:9979-9999). -/
def errnoTbaa : String := "llvm.errno.tbaa"

/-- The loop property that makes an access group's accesses free of loop-carried dependences. -/
def parallelAccesses : String := "llvm.loop.parallel_accesses"

/-- Every kind `strip` removes, in the order of the census (`aliasMdCensus`). -/
def aliasMdAllKinds : List String := aliasMdKinds ++ [errnoTbaa, parallelAccesses]

/-- Whether a tuple element is an `llvm.loop.parallel_accesses` property (`!{!"llvm.loop.
parallel_accesses", !G…}`, written inline or as a reference). -/
def MdIndex.isParallelAccesses (ix : MdIndex) (e : Md) : Bool :=
  match ix.tuple? e with
  | some (n :: _) => (ix.resolve n).string? == some parallelAccesses
  | _ => false

/-- A tuple without its `llvm.loop.parallel_accesses` properties; any other metadata unchanged. -/
def MdIndex.dropParallel (ix : MdIndex) : Md → Md
  | .tuple d es => .tuple d (es.filter fun e => !ix.isParallelAccesses e)
  | md => md

/-- The number of `llvm.loop.parallel_accesses` properties in a tuple. -/
def MdIndex.countParallel (ix : MdIndex) : Md → Nat
  | .tuple _ es => (es.filter ix.isParallelAccesses).length
  | _ => 0

/-- A statement's attachments without the alias kinds; an inline `!llvm.loop` loses its
`llvm.loop.parallel_accesses` properties. -/
def stripAttachments (ix : MdIndex) (md : List (String × Md)) : List (String × Md) :=
  md.filterMap fun (k, v) =>
    if aliasMdKinds.contains k then none
    else if k == "llvm.loop" then some (k, ix.dropParallel v)
    else some (k, v)

/-- The statements of a module, as their attachment lists. -/
def Module.attachmentLists (m : Module) : List (List (String × Md)) :=
  m.functions.flatMap fun f => (f.body.getD []).flatMap fun b =>
    b.insts.map (·.md) ++ [b.term.md]

/-- Map the attachment lists of every statement of a function. -/
def Function.mapAttachments (g : List (String × Md) → List (String × Md)) (f : Function) :
    Function :=
  { f with body := f.body.map (·.map fun b =>
      { b with insts := b.insts.map fun s => { s with md := g s.md }
               term := { b.term with md := g b.term.md } }) }

end LLVM2Lean.Frontend.Raw

namespace LLVM2Lean.Frontend

open Raw

/-- **`strip M`**: the module without its alias metadata (module docstring). -/
def strip (m : Module) : Module :=
  let ix := m.mdIndex
  { m with
    functions := m.functions.map (Function.mapAttachments (stripAttachments ix))
    namedMd := m.namedMd.filter (·.1 != errnoTbaa)
    mdNodes := m.mdNodes.map fun (i, n) => (i, ix.dropParallel n) }

/-- A count per kind of `aliasMdAllKinds`, in that order. -/
abbrev AliasMdCensus := List (String × Nat)

/-- How many of each kind `strip` removes a module carries: attachments for the attachment kinds,
`1` for a present `!llvm.errno.tbaa`, and properties for `llvm.loop.parallel_accesses` (in
numbered tuples and inline `!llvm.loop` attachments). -/
def aliasMdCensus (m : Module) : AliasMdCensus :=
  let ix := m.mdIndex
  let atts := m.attachmentLists.flatten
  let inlineLoops := atts.filterMap fun (k, v) =>
    if k == "llvm.loop" && !(v matches .ref _) then some v else none
  aliasMdAllKinds.map fun k => (k,
    if k == errnoTbaa then (m.namedMd.filter (·.1 == errnoTbaa)).length
    else if k == parallelAccesses then
      (m.mdNodes.map (ix.countParallel ·.2) ++ inlineLoops.map ix.countParallel).sum
    else (atts.filter (·.1 == k)).length)

/-- The kinds present in a census, with their counts. -/
def AliasMdCensus.present (c : AliasMdCensus) : AliasMdCensus := c.filter (·.2 > 0)

/-- `kind ×count, …`, for messages. -/
def AliasMdCensus.describe (c : AliasMdCensus) : String :=
  ", ".intercalate (c.map fun (k, n) => s!"{k} ×{n}")

end LLVM2Lean.Frontend
