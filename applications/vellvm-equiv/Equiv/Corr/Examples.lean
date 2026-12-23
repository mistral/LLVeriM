import Equiv.Corr.Sound
import Equiv.Corr.Literal

/-!
# `Corr` on corpus programs: non-vacuity and mutation tests

The Vellvm side of each pair is the dump of Vellvm's OCaml parser in `data/vellvm-ocaml/`;
the LLVM2Lean side is the elaborator's module of the same `.ll` file
(`third_party/llvm2lean/corpus/stage0/fidelity/`). Both are literals (`Equiv.Corr.Literal`),
and the kernel evaluates `corr?` on them (`decide +kernel`).

* **Non-vacuity**: `Corr` holds of three corpus pairs: `poison_br.ll` (`add nsw`, `icmp sgt`,
  conditional branch), `phi2.ll` (a loop with a φ-node) and `recurse.ll` (direct recursive calls).
* **Mutations**: one constant, opcode, flag, predicate or operand of `poison_br.ll`, or a φ-node's
  incoming value in `phi2.ll`, changed on the LLVM2Lean side (its text, mutated), against the
  unchanged Vellvm program: `Corr` does not hold.
-/

namespace Equiv.Corr.Examples

open Equiv.Corr

/-! ## Non-vacuity -/

def poisonBrV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll.v.ast"
def poisonBrM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/poison_br.ll"

theorem corr_poison_br : Corr poisonBrV poisonBrM := corr?_sound' (by decide +kernel)

def phi2V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll.v.ast"
def phi2M : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/phi2.ll"

theorem corr_phi2 : Corr phi2V phi2M := corr?_sound' (by decide +kernel)

def recurseV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll.v.ast"
def recurseM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/recurse.ll"

theorem corr_recurse : Corr recurseV recurseM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests

`poison_br.ll` is
```
define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}
```
Each mutant changes one token of the entry block; `Corr.entryCode` refutes `Corr`. -/

/-- A constant: `1` becomes `2`. -/
def mutConst : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 2
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}"

theorem not_corr_mutConst : ¬ Corr poisonBrV mutConst :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- An opcode: `add` becomes `sub`. -/
def mutOpcode : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = sub nsw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}"

theorem not_corr_mutOpcode : ¬ Corr poisonBrV mutOpcode :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A flag: `nsw` becomes `nuw`. -/
def mutFlag : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = add nuw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}"

theorem not_corr_mutFlag : ¬ Corr poisonBrV mutFlag :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A predicate: `sgt` becomes `sge`. -/
def mutPred : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sge i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}"

theorem not_corr_mutPred : ¬ Corr poisonBrV mutPred :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- An operand: `%a` swapped with the constant. -/
def mutOperand : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sgt i32 0, %a
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}"

theorem not_corr_mutOperand : ¬ Corr poisonBrV mutOperand :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The unchanged text is accepted: the mutants differ from it only by their mutation. -/
def unmutated : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}"

theorem corr_unmutated : Corr poisonBrV unmutated := corr?_sound' (by decide +kernel)

/-- A mutation outside the entry block (a returned constant), rejected by the checker. -/
def mutRet : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 2
f:
  ret i32 0
}"

example : (corr? poisonBrV mutRet).toBool = false := by decide +kernel

/-- A φ-node's incoming value: in `phi2.ll`, `%i` enters the loop at `1` instead of `0`. The value
travels on the entry block's edge, so `Corr.entryTerm` refutes `Corr`. -/
def mutPhi : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  br label %h
h:
  %i = phi i32 [1, %entry], [%i1, %h]
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 2
  br i1 %c, label %h, label %e
e:
  ret i32 %i1
}"

theorem not_corr_mutPhi : ¬ Corr phi2V mutPhi :=
  fun h => absurd (Corr.entryTerm h) (by decide +kernel)

/-! ## Programs LLVM2Lean rejects have no counterpart

`stage1/upstream/verify.ll` and its expansions `verify.r0.ll`, `verify.r1.ll` have a φ-node with two
entries for the one edge `entry → next` (`phi i32 [0, %entry], [1, %entry]`). Vellvm runs it and
returns `0` (`assoc` takes the first entry); LLVM2Lean's elaborator rejects it (`checkPhis`). No
module corresponds to it: `PhisWf` fails on the Vellvm program alone. -/

def verifyV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/upstream/verify.ll.v.ast"
def verifyR0V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/verify.r0.ll.v.ast"
def verifyR1V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/verify.r1.ll.v.ast"

/-- Some definition of `p` has φ-nodes that do not match the predecessors. -/
def phisBad (p : VProg) : Bool := p.m_definitions.any fun d => !decide (PhisWf d.df_instrs.blks)

theorem not_corr_of_phisBad {p : VProg} (hp : phisBad p = true) (m : LLVM2Lean.IR.Module) :
    ¬ Corr p m := fun h => by
  obtain ⟨d, hd, hb⟩ := List.any_eq_true.1 hp
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
  exact hb (h.phisWf d hd)

theorem not_corr_verify : ∀ m, ¬ Corr verifyV m := not_corr_of_phisBad (by decide +kernel)
theorem not_corr_verify_r0 : ∀ m, ¬ Corr verifyR0V m := not_corr_of_phisBad (by decide +kernel)
theorem not_corr_verify_r1 : ∀ m, ¬ Corr verifyR1V m := not_corr_of_phisBad (by decide +kernel)

end Equiv.Corr.Examples
