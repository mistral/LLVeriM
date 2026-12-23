import LLVM2Lean.Tests.CaseStudies.Control.NegOffsetPlain
import LLVM2Lean.Tests.CaseStudies.Control.NegOffsetKit
import LLVM2Lean.IR.Own.Concrete

/-!
# F2 `neg_offset`: the contracts apply at a concrete state

`main`'s call `sum_back(a + 4, 4)`, `a = {3, 5, 7, 11}`, at a concrete state (`st`: one global block
holding the four `int`s, aligned to 4, nothing active; `endPtr` one past the last): in both ports
(`NegOffsetPlain`, `NegOffsetKit`), the contract over the stored bytes below `endPtr`
(`sum_back_call_bytes`) and the empty one (`sum_back_call_nil`, at the block's start, `n = 0`) apply,
and the re-derived `sum_back_spec` gives `52`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace CaseStudies.OwnTests.NegOffset

open CaseStudies.Control

/-- `main`'s array. -/
def xs : List (BitVec 32) := [3, 5, 7, 11]

/-- One global block holding `xs`, aligned to 4. -/
def arrMem : Mem := globalsMem [GBlock.ints 32 xs 4]

/-- `main`'s `a + 4`: one past the array's last element. -/
def endPtr : Ptr := (gptr 0).add 16

/-- The caller state: `arrMem`, nothing active. -/
def st : St := { mem := arrMem }

section
variable {w : Who}

theorem arrMem_wf : arrMem.Wf := globalsMem_wf _ _

/-- The array's data bytes, below `endPtr`, read as `xs`. -/
theorem arr_reads :
    ReadsInts 32 (globOf arrMem) (ptrBelow endPtr (xs.length * 4)) (intBytes 32 xs) xs :=
  readsInts_intBytes (by decide) _ _ _ (by decide)

-- the reading below `endPtr`, for `concrete_applies`
macro_rules | `(tactic| concrete_leaf) => `(tactic| exact arr_reads)

/-! ## Without the kit -/

theorem plain_get : NegOffsetPlain.negMod.funcs[0]? = some NegOffsetPlain.negMod.f0 := rfl

/-- **`sum_back_call_bytes` applies at `main`'s call** (`NegOffsetPlain`). -/
theorem plain_call_bytes_applies :
    Applies (NegOffsetPlain.sum_back_call_bytes (w := w) NegOffsetPlain.negMod 0 plain_get endPtr
      Perm.full (intBytes 32 xs) xs 4#32 (by decide) (by decide) NegOffsetPlain.main_args.1 []
      arrMem st) st := by
  concrete_applies

/-- **`sum_back_call_nil` applies at the block's start, `n = 0`** (`NegOffsetPlain`). -/
theorem plain_call_nil_applies :
    Applies (NegOffsetPlain.sum_back_call_nil (w := w) NegOffsetPlain.negMod 0 plain_get (gptr 0) []
      rfl 0#32 rfl [] st) st := by
  concrete_applies

/-- The re-derived `sum_back_spec` at `main`'s call: `sum_back(a + 4, 4)` returns `52`. -/
example : wp (Module.call {} NegOffsetPlain.negMod
      ⟨.fn 0, [.ptr (.val endPtr), .int 32 (.val 4#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val 52#32)) ∧ St.KeptR st s) ET Orc.zero st [] := by
  have h := (NegOffsetPlain.sum_back_spec (w := w) NegOffsetPlain.negMod 0 plain_get endPtr xs 4#32
    (by decide) (by decide) NegOffsetPlain.main_args.1 [] st).le_wp Orc.zero st []
    ⟨rfl, List.not_mem_nil, fun _ => .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos)
      rfl false, ⟨by decide, by decide +kernel⟩, by decide +kernel, arrMem_wf⟩
  rwa [show NegOffsetPlain.bsum xs xs.length = 52#32 from NegOffsetPlain.main_args.2] at h

/-! ## With the kit -/

theorem kit_get : NegOffsetKit.negMod.funcs[0]? = some NegOffsetKit.negMod.f0 := rfl

/-- **`sum_back_call_bytes` applies at `main`'s call** (`NegOffsetKit`). -/
theorem kit_call_bytes_applies :
    Applies (NegOffsetKit.sum_back_call_bytes (w := w) NegOffsetKit.negMod 0 kit_get endPtr
      Perm.full (intBytes 32 xs) xs 4#32 (by decide) (by decide) NegOffsetKit.main_call_args.1 []
      arrMem st) st := by
  concrete_applies

/-- **`sum_back_call_nil` applies at the block's start, `n = 0`** (`NegOffsetKit`). -/
theorem kit_call_nil_applies :
    Applies (NegOffsetKit.sum_back_call_nil (w := w) NegOffsetKit.negMod 0 kit_get (gptr 0) []
      rfl 0#32 rfl [] st) st := by
  concrete_applies

/-- The re-derived `sum_back_spec` at `main`'s call: `sum_back(a + 4, 4)` returns `52`. -/
example : wp (Module.call {} NegOffsetKit.negMod
      ⟨.fn 0, [.ptr (.val endPtr), .int 32 (.val 4#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val 52#32)) ∧ St.KeptR st s) ET Orc.zero st [] := by
  have h := (NegOffsetKit.sum_back_spec (w := w) NegOffsetKit.negMod 0 kit_get endPtr xs 4#32
    (by decide) (by decide) NegOffsetKit.main_call_args.1 [] st).le_wp Orc.zero st []
    ⟨rfl, List.not_mem_nil, fun _ => .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos)
      rfl false, by decide +kernel, by decide +kernel, arrMem_wf⟩
  rwa [show NegOffsetKit.bsum xs xs.length = 52#32 from NegOffsetKit.main_call_args.2.2] at h

end

end CaseStudies.OwnTests.NegOffset
