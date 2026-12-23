import Equiv.Whole.FnF4AggI64RunHypInv

/-!
# `c_free` and `c_boundMalloc` for `@h0(i64 7)`

Both clauses are discharged by the head-specific reductions already proved:
`FnF4AggI64RunHypPuts.not_badFree_h0_of` (needs liveness of `%h6` at the `free` head) and
`FnF4AggI64RunHypStore.not_badBoundMalloc_h0_of` (needs the budget at the `malloc` head). The
facts come from `reach_ipos`: the `free` head is instruction `k = 13`, where `H0Inv` gives `%h6` as
a fresh pointer (`H0Ptr`) to a live heap start (`H0Mem`); the `malloc` head is instruction `k = 7`,
where `H0Ptr`'s key bound `kb 7 = 353` bounds Vellvm's live bytes (`vlive_lt`) and its next
address at alignment 8 (`nextKey_le`).
-/

namespace Equiv.Whole.FnF4AggI64RunHypFree

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Equiv.Whole.FnF4AggI64RunHypInv
open Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
set_option autoImplicit false

set_option maxRecDepth 100000 in
/-- The only position of `@h0` whose head is `free(%h6)` is instruction `13`. -/
theorem k_of_free {va : Option _} {k : Nat} (hk : k ≤ 18) {m : List (metadata dtyp)} {c : code dtyp}
    (hc : (entryFrm h0Df h0B0 va).code.drop k = FnF4AggI64RunHypPuts.freeH6 m :: c) : k = 13 := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 va).code = _ := hc0
  rw [hc0'] at hc
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  all_goals simp only [List.drop, List.cons.injEq] at hc
  all_goals first
    | rfl
    | (exfalso; obtain ⟨rfl, -⟩ := hc
       first
         | (simp [isCall] at hq15; done)
         | (simp [isCall] at hq16; done)
         | (simp [isCall] at hq17; done)
         | (simp [isCall] at hq18; done))
    | (exfalso; obtain ⟨h, -⟩ := hc
       try simp only [Prod.mk.injEq, FnF4AggI64RunHypPuts.freeH6] at h
       try (obtain ⟨⟨h, -⟩, -⟩ := h; revert h; decide +kernel)
       done)

set_option maxRecDepth 100000 in
/-- The only position of `@h0` whose head is `%h6 = malloc(i64 8)` is instruction `7`. -/
theorem k_of_malloc {va : Option _} {k : Nat} (hk : k ≤ 18) {m : List (metadata dtyp)} {c : code dtyp}
    (hc : (entryFrm h0Df h0B0 va).code.drop k = FnF4AggI64RunHypStore.mallocH6 m :: c) : k = 7 := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 va).code = _ := hc0
  rw [hc0'] at hc
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  all_goals simp only [List.drop, List.cons.injEq] at hc
  all_goals first
    | rfl
    | (exfalso; obtain ⟨rfl, -⟩ := hc
       first
         | (simp [isCall] at hq15; done)
         | (simp [isCall] at hq16; done)
         | (simp [isCall] at hq17; done)
         | (simp [isCall] at hq18; done))
    | (exfalso; obtain ⟨h, -⟩ := hc
       try simp only [Prod.mk.injEq, FnF4AggI64RunHypStore.mallocH6] at h
       try (obtain ⟨⟨h, -⟩, -⟩ := h; revert h; decide +kernel)
       done)

/-- **`c_free`**: no `Reach4Call` position of `@h0(i64 7)` is `BadFree`. -/
theorem c_free_of : ∀ F x, Reach4Call i64P s64 "h0" argsV7 F x → ¬ BadFree F x := by
  refine FnF4AggI64RunHypPuts.not_badFree_h0_of ?_
  intro F x m c h hcx
  obtain ⟨va, st0, s0, -, ⟨-, -, -, k, hk, hc, hI⟩, -, -⟩ := reach_ipos h
  have hk13 := k_of_free hk (hc.symm.trans hcx)
  subst hk13
  obtain ⟨-, ⟨-, -, -, -, hH6⟩, ⟨-, -, -, hM6⟩⟩ := hI
  obtain ⟨a, i, ⟨hl, -⟩, -, -⟩ := hH6 (by decide)
  exact ⟨a, i, hl, ((hM6 (by decide) a i hl).2 (by decide)).2⟩

/-- **`c_boundMalloc`**: no `Reach4Call` position of `@h0(i64 7)` is `BadBoundMalloc`. -/
theorem c_boundMalloc_of : ∀ F x, Reach4Call i64P s64 "h0" argsV7 F x → ¬ BadBoundMalloc F x := by
  refine FnF4AggI64RunHypStore.not_badBoundMalloc_h0_of ?_
  intro F x m c h hcx
  obtain ⟨va, st0, s0, -, ⟨-, -, -, k, hk, hc, hI⟩, -, -⟩ := reach_ipos h
  have hk7 := k_of_malloc hk (hc.symm.trans hcx)
  subst hk7
  obtain ⟨-, ⟨hK, -⟩, -⟩ := hI
  have hK' : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) 353 := hK
  refine ⟨?_, ?_⟩
  · have := Equiv.Ops.MemInvInitF4.vlive_lt (by decide) hK'
    unfold vlive; unfold Equiv.Ops.LiveBound.VLive at this
    unfold BV Equiv.Ops.PlaceOk.B; omega
  · have := (Equiv.Ops.MemInvInitF4.nextKey_le (by decide) hK' (N.ofNat 8)).2
    rw [Equiv.Bridge.Num.N_toNat_ofNat] at this
    simp only [Equiv.Ops.memV] at this
    unfold nextAddr; omega

end Equiv.Whole.FnF4AggI64RunHypFree
