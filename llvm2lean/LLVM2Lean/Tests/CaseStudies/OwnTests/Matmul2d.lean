import LLVM2Lean.Tests.CaseStudies.F2.Matmul2d
import LLVM2Lean.IR.Own.Concrete

/-!
# F2 `matmul_2d`: the contract applies at a concrete state

`main`'s array `a = {{1, 2, 3}, {4, 5, 6}}` at a concrete state (`st`: one global block holding the
six `int`s, aligned to 4, nothing active): `at`'s contract over the array's stored bytes
(`at_call_bytes`) applies at `main`'s call `at(a, 0, 3)` (past the row) and at `at(a, 1, -1)` (a
negative column); the re-derived statements give element 3 (`at_spec`, the card's) and element 2
(`at_spec_signed`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace CaseStudies.OwnTests.Matmul2d

open CaseStudies.F2.Matmul2d (matMod matMod.f1)

/-- `main`'s array, row by row. -/
def xs : List (BitVec 32) := [1, 2, 3, 4, 5, 6]

/-- One global block holding `xs`, aligned to 4. -/
def arrMem : Mem := globalsMem [GBlock.ints 32 xs 4]

/-- The caller state: `arrMem`, nothing active. -/
def st : St := { mem := arrMem }

section
variable {w : Who}

theorem arrMem_wf : arrMem.Wf := globalsMem_wf _ _

/-- The array's data bytes read as `xs`. -/
theorem arr_reads : ReadsInts 32 (globOf arrMem) (gptr 0) (intBytes 32 xs) xs :=
  readsInts_intBytes (by decide) _ _ _ (by decide)

-- the reading of the array, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact arr_reads)

theorem get_at : matMod.funcs[1]? = some matMod.f1 := rfl

/-- **`at_call_bytes` applies at `main`'s call `at(a, 0, 3)`**, element 3, past the row. -/
theorem at_call_bytes_applies :
    Applies (CaseStudies.Ported.F2.Matmul2d.at_call_bytes (w := w) matMod 1 get_at (gptr 0)
      Perm.full (intBytes 32 xs) xs 0#32 3#32 (by unfold Ported.F2.Matmul2d.AtIdx; decide) [] arrMem st)
      st := by
  concrete_applies

/-- **`at_call_bytes` applies at `at(a, 1, -1)`**, a negative column: element 2. -/
theorem at_call_bytes_neg_applies :
    Applies (CaseStudies.Ported.F2.Matmul2d.at_call_bytes (w := w) matMod 1 get_at (gptr 0)
      Perm.full (intBytes 32 xs) xs 1#32 (-1#32) (by unfold Ported.F2.Matmul2d.AtIdx; decide) []
      arrMem st) st := by
  concrete_applies

/-- The card's `at_spec` at `main`'s call `at(a, 0, 3)`: element 3, `4`. -/
example : wp (Module.call {} matMod ⟨.fn 1, CaseStudies.F2.Matmul2d.args (gptr 0) 0#32 3#32, [], {}⟩ :
      M Ret) (fun r _ s _ => r = .ret (.int 32 (.val 4#32)) ∧ St.KeptR st s) ET Orc.zero st [] :=
  (CaseStudies.F2.Matmul2d.at_spec (w := w) matMod 1 get_at (gptr 0) xs 0#32 3#32 (by decide)
    (by decide) (by decide) [] st).le_wp Orc.zero st []
    ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      by decide +kernel, by decide +kernel, arrMem_wf⟩

/-- `at_spec_signed` at `at(a, 1, -1)`: element 2, `3`. -/
example : wp (Module.call {} matMod
      ⟨.fn 1, CaseStudies.Ported.F2.Matmul2d.args (gptr 0) 1#32 (-1#32), [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val 3#32)) ∧ St.KeptR st s) ET Orc.zero st [] :=
  (CaseStudies.Ported.F2.Matmul2d.at_spec_signed (w := w) matMod 1 get_at (gptr 0) xs 1#32 (-1#32)
    (by decide) (by decide) (by decide) (by decide) [] st).le_wp Orc.zero st []
    ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false,
      by decide +kernel, by decide +kernel, arrMem_wf⟩

end

end CaseStudies.OwnTests.Matmul2d
