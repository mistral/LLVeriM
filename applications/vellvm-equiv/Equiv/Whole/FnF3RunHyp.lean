import Equiv.Whole.FnF4Defs
import Equiv.Whole.NoIntrReachF3

/-!
# `RunHypF4Call`'s F4-only clauses on F3 programs

`runHypF4Call_F3_4`: on a program in F3 (`Equiv.Fragment.InF3 p`), four of `RunHypF4Call`'s six
clauses hold over **every** call's positions (`Reach4Call p dt f a`, any `dt`, `f`, `a`):
`BadConstWrite`, `BadBoundMalloc`, `BadIntrAccess` and `BadFree`. The other two, `Bad` (at
`withLogG`) and `BadPutsByte`, are not syntactic on F3, so they stay premises of the F3 corollary.

The reason is syntactic, as in `NoIntrReachF3`:
* `lower p` is in F3 (`lower_F3`), so it has no globals (`f3frD?`'s `m_globals.isEmpty`). No
  `store` can be into a `constant` global (`BadConstWrite`).
* No instruction of a definition of `lower p` calls an intrinsic (`libIntr? i = none`,
  `NoIntrReachF3.libIntr_none_of_inF3D`). `malloc`, `free` and the memory intrinsics are intrinsics
  (`isMallocExp`/`isFreeExp` read `intrinsic_exp`, and `Corr.memIntr?` reads `lookup_intrinsic`),
  so `headMalloc`, `headFree` and `headMemIntr` are `none` at every position whose head comes from
  such a definition.
The frame invariant is `NoIntrReachF3.Inv` (every frame's code and block map are intrinsic-free).
It is kept by `VStep` (`NoIntrReachF3.inv_step`) and by `LibCallStep`, which only drops the head
instruction, so by `VSteps4`. The entry is `VFnEntry`'s `entryFrm` of a definition of `lower p`.
-/

set_option autoImplicit false

namespace Equiv.Whole.FnF3RunHyp

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Whole.FnF4
open Equiv.Corr (VProg InF3D f3frD?)
open Equiv.Whole.NoIntrReachF3 (Inv FrmQ frmQ_entry inv_step)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem inv_lib {F : FTab} {x y : VPos} (hx : Inv x) (h : LibCallStep F x y) : Inv y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | intr fr i c cs s s' log log' n hc =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩

theorem inv_steps4 {q : VProg} {F : FTab} (hq : InF3D q) {x y : VPos}
    (hx : Inv x) (h : VSteps4 q F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (h1.1.elim (fun h => inv_step hq hx h.1) (fun h => inv_lib hx h.1))

/-- The entry of a call of a definition of an F3 module is `Inv`. -/
theorem inv_fnEntry {q : VProg} (hq : InF3D q) {F : FTab} {f : String}
    {fv : Vellvm.Semantics.DynamicValues.dvalue}
    {a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue)}
    {s0 : Vellvm.Semantics.InterpretationStack.FusedS} {x : VPos} (h : VFnEntry q F f fv a s0 x) :
    Inv x := by
  obtain ⟨df, b0, -, -, -, -, -, hdf, -, -, hb, -, -, -, rfl⟩ := h
  exact ⟨frmQ_entry hq hdf hb _, by simp⟩

/-- **Every position of a call's run of an F3 program satisfies `Inv`.** -/
theorem reach4Call_inv {p : Equiv.Fragment.Prog} (hq : InF3D (Equiv.Corr.lower p))
    {dt : dtyp} {f : String} {a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue)}
    {F : FTab} {x : VPos} (h : Reach4Call p dt f a F x) : Inv x := by
  obtain ⟨fv, a', s0, x0, -, he, hs, -⟩ := h
  exact inv_steps4 hq (inv_fnEntry hq he) hs

/-- An F3 module has no globals. -/
theorem globals_nil {q : VProg} (hq : InF3D q) : q.m_globals = [] := by
  unfold InF3D f3frD? at hq
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hq
  exact hq.1.1.1.1.1

/-- **The four clauses at a position whose head calls no intrinsic, in a module without globals.** -/
theorem f3_clauses (q : VProg) (F : FTab) (x : VPos) (hg : q.m_globals = [])
    (hq : ∀ i c, x.top.code = i :: c → libIntr? i = none) :
    ¬ BadConstWrite q F x ∧ ¬ BadBoundMalloc F x ∧ ¬ BadIntrAccess q F x ∧ ¬ BadFree F x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, _, _, _, g, -, -, -, hgm, -⟩
    rw [hg] at hgm; cases hgm
  · rintro ⟨_, _, _, _, h, _⟩
    unfold headMalloc at h
    split at h
    · rename_i f _ _ _ _ _ _ _ hc
      have := hq _ _ hc
      simp only [libIntr?] at this
      simp [isMallocExp, this] at h
    · cases h
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩
    unfold headMemIntr at h
    split at h
    · rename_i s _ _ _ _ _ hc
      have := hq _ _ hc
      simp only [libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at this
      split at this
      · cases this
      · rename_i hl
        simp [Equiv.Corr.memIntr?, hl] at h
    · cases h
  · rintro ⟨_, _, _, _, h, _⟩
    unfold headFree at h
    split at h
    · rename_i f _ _ _ _ _ _ _ hc
      have := hq _ _ hc
      simp only [libIntr?] at this
      simp [isFreeExp, this] at h
    · cases h

/-- **`RunHypF4Call`'s four F4-only clauses on an F3 program**, for every call (any `dt`, `f`,
`a`): `BadConstWrite`, `BadBoundMalloc`, `BadIntrAccess` and `BadFree`. -/
theorem runHypF4Call_F3_4 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF3 p) (dt : dtyp)
    (f : String) (a : List (dtyp × Vellvm.Semantics.DynamicValues.dvalue)) :
    (∀ F x, Reach4Call p dt f a F x → ¬ BadConstWrite (Equiv.Corr.lower p) F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadBoundMalloc F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadIntrAccess (Equiv.Corr.lower p) F x) ∧
    (∀ F x, Reach4Call p dt f a F x → ¬ BadFree F x) := by
  have hq := Equiv.Corr.lower_F3 p hp
  have k := fun F x (h : Reach4Call p dt f a F x) =>
    f3_clauses (Equiv.Corr.lower p) F x (globals_nil hq)
      (fun i c hc => (reach4Call_inv hq h).1.1 i (by rw [hc]; exact List.mem_cons_self))
  exact ⟨fun F x h => (k F x h).1, fun F x h => (k F x h).2.1, fun F x h => (k F x h).2.2.1,
    fun F x h => (k F x h).2.2.2⟩

end Equiv.Whole.FnF3RunHyp
