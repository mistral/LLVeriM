import LLVM2Lean.Kit.VC.Labels
import LLVM2Lean.Kit.VC.Named
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Spec.Block

/-!
Tests of `LLVM2Lean.Kit.VC.Labels`: label and register identifiers, and `llvm_labels` (constants usable as
`match` patterns) on a module of this file; and of `blockOf?` (`LLVM2Lean.Kit.VC.Named`), which
reads the block under proof at a numeral label or at a name for one.
-/

open Lean LLVM2Lean.IR LLVMKit.VC

run_meta do
  let env ← getEnv
  for (s, want) in [("%while.body", "while_body"), ("%5", "bb5"), ("%return", "return_"),
      ("%\"a b\"", "a_b")] do
    unless labelIdent env s == want do throwError "labelIdent {s}: {labelIdent env s}"
  for (s, want) in [("%cmp.not", "cmp_not"), ("%5", "v5")] do
    unless valueIdent env s == want do throwError "valueIdent {s}: {valueIdent env s}"
  unless fnParts? `M.f12 == some (`M, 12) && fnParts? `M.foo == none do throwError "fnParts?"

namespace LLVMKitTests.VC

ll_def tMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @f(i32 %n, i32 %d) {
entry:
  %c = icmp eq i32 %d, 0
  br i1 %c, label %return, label %0

0:
  %q = udiv i32 %n, %d
  %m = add i32 %q, -1
  br label %return

return:
  %r = phi i32 [ 0, %entry ], [ %m, %0 ]
  ret i32 %r
}
"

llvm_labels tMod

-- The same module from a file, by `ll_def_file`.
ll_def_file tFile "labels/udiv.ll"

-- `llSource?` reads an `ll_def_file` module's text from the file it names, so that `llvm_lvcs`
-- names its registers as an `ll_def` module's: the two modules have the same text and blocks.
run_meta do
  let some a ← llSource? ``tMod | throwError "llSource? tMod: none"
  let some b ← llSource? ``tFile | throwError "llSource? tFile: none"
  unless a == b do throwError "llSource? tFile: {b}"
  let some srcs ← blockSrcs? ``tFile.f0 | throwError "blockSrcs? tFile.f0: none"
  unless srcs.size == 3 do throwError "blockSrcs? tFile.f0: {srcs.size} blocks"

open tMod.f0 in
/-- A map keyed on source labels, by `llvm_labels`' constants as `match` patterns. -/
def names : Label → String
  | L.entry => "entry"
  | L.bb0 => "0"
  | L.return_ => "return"
  | _ => "?"

#guard tMod.labels_f0 == ["%entry", "%0", "%return"]
#guard names 0 == "entry" && names 1 == "0" && names 2 == "return" && names 3 == "?"

/-- A label of the prover's own: a plain definition, not reducible. -/
def ownLabel : Label := 2

/-- `blockOf?` reads the block of `fnBody … tMod.f0 (l, ρ)` at a numeral label, at `llvm_labels`'
constant for it (`L.bb0`, label 1) and at a label of the prover's own. -/
example [Who] (_call : CallTarget → M Ret) (_ρ : Env) : True := by
  run_tac do
    for (l, want) in [(← `(1), 1), (← `(tMod.f0.L.bb0), 1), (← `(ownLabel), 2)] do
      let t ← Elab.Term.elabTerm
        (← `(fnBody {} tMod $(mkIdent `_call) 0 tMod.f0 ($l, $(mkIdent `_ρ)))) none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let got ← blockOf? t
      unless got == some (``tMod.f0, want) do throwError "blockOf? {l}: {got}"
  trivial

ll_def_file fMod "../../Frontend/strip/all-kinds.ll"
  (digest := "264abd757fa37fdc72784c0939f919cfd192e30999fcdaf51775c72ff025ed23")

run_meta do
  let some bs ← blockSrcs? ``fMod.f0 | throwError "blockSrcs? failed on ll_def_file module"
  unless bs.map (·.label) == #["%entry", "%loop", "%exit"] do
    throwError "unexpected blockSrcs labels: {bs.map (·.label)}"

end LLVMKitTests.VC
