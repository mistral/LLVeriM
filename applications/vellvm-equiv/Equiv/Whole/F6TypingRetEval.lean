import Equiv.Whole.F6TypingLocalsFit

/-!
# `retEval`

`RetEvalLeaf`: an F5 terminator (`termOkD5`) that returns `.inr v` is `ret dt e` with `e`
evaluating to `v` at `dt`, or `ret void` with `v = NONE`. The proof is `UBFreeF4VecPadOnly.term_inr`'s
case analysis at `termOkD5`. The `ret` arm does not read the fragment fact, the `ret void` arm
also gives `t = TERM_Ret_void`, and the other arms refute a `.inr`
result. `termOkD5_eq_termOkD4` records that `termOkD5` and `termOkD4` agree off `ret`.
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr Vellvm.Semantics.EOU

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `termOkD5` and `termOkD4` agree off `ret` (both are `termOkD true`). -/
theorem termOkD5_eq_termOkD4 {gl : List global_id} {t : terminator dtyp}
    (ht : ∀ te, t ≠ TERM_Ret te) : Equiv.Corr.termOkD5 gl t = Equiv.Corr.termOkD4 gl t := by
  cases t with
  | TERM_Ret te => exact absurd rfl (ht te)
  | _ => rfl

/-- **`RetEvalLeaf`**: what an F5 terminator returns. `ret dt e` returns its operand's value and
`ret void` returns `NONE` (the disjunct names the terminator). No
other terminator that `termOkD5` accepts returns `.inr`: those arms are `term_inr`'s refutations
(`UBFreeF4VecPadOnlyRet`), repeated here because `term_inr`'s conclusion does not export them. -/
theorem retEval : RetEvalLeaf := by
  intro F iid t md s s' v gl ht h
  have h1 := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  cases t with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, h2, h3⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only [ITree.pure_eq, VRun_ret] at h3
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h3
    simp only [Prod.mk.injEq, Sum.inr.injEq] at this
    obtain ⟨-, rfl⟩ := this
    exact .inl ⟨dt, e, s1, rfl, h2⟩
  | TERM_Ret_void =>
    refine .inr ⟨rfl, ?_⟩
    simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h1
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h1
    simp at this; exact this.2.symm
  | TERM_Br te b1 b2 =>
    exfalso
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, -, h2⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only at h2
    split at h2
    · split at h2 <;>
      · simp only [ITree.pure_eq, VRun_ret] at h2
        have := Equiv.Whole.RunHypF3.TauTo.ret_ret h2; simp at this
    · exact Equiv.Whole.UBFreeF4VecPadOnly.noret_raiseUB _ _ _ _ h2
    · exact Equiv.Whole.RunHypF3Loop.VRun_EOU_noret _ (raise_error _) (fun _ h => by cases h) Ret s1 _
        (by rw [bind_ret_r]; exact h2)
  | TERM_Br_1 b =>
    exfalso
    simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h1
    have := Equiv.Whole.RunHypF3.TauTo.ret_ret h1; simp at this
  | TERM_Switch te dflt dests =>
    exfalso
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, VRun_bind] at h1
    obtain ⟨⟨s1, a⟩, -, h2⟩ := RelF4.tauTo_bind_ret_inv4 h1
    simp only at h2
    split at h2
    · exact Equiv.Whole.UBFreeF4VecPadOnly.noret_raiseUB _ _ _ _ h2
    · rw [VRun_bind] at h2
      obtain ⟨⟨s2, b⟩, -, h3⟩ := RelF4.tauTo_bind_ret_inv4 h2
      simp only [ITree.pure_eq, VRun_ret] at h3
      have := Equiv.Whole.RunHypF3.TauTo.ret_ret h3; simp at this
  | TERM_Unreachable =>
    exfalso
    simp only [denote_terminator] at h1
    exact Equiv.Whole.UBFreeF4VecPadOnly.noret_raiseUB _ _ _ _ h1
  | _ => simp [Equiv.Corr.termOkD5, Equiv.Corr.termOkD] at ht

/-! ## Rule 6 -/

/-- The fragment premise `termOkD5` holds on `ret i32 0` (the first disjunct) and on `ret void`
(the second), so neither disjunct is excluded by the premise. -/
example : Equiv.Corr.termOkD5 []
    (TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))))
    = true := by decide

example : Equiv.Corr.termOkD5 [] (TERM_Ret_void : terminator dtyp) = true := by decide

end Equiv.Whole.F6Typing
