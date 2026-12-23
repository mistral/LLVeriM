import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.RunHypF3fr

/-!
# `RunHypF3fr` on programs without memory instructions

`runHypF3fr_noMem`: `RunHypF3NoMem.runHypF3_noMem` for F3fr's run machine (`RunHypF3fr.VStepFr`,
steps over `F1fr.Good` runners, so a `freeze` is stepped over). If no block of any definition of
`lower p` has a `load`, `store`, `alloca` or `getelementptr` (`memFreeD`), then `RunHypF3fr p`
holds in full: every `ReachFr` position has memory-free code in its top frame and in every caller's
frame (`RunHypF3NoMem.Inv`, preserved by `VStepFr` as by `VStep`: the invariant only reads the
frames' code and block maps, which `VStepFr`'s constructors build exactly as `VStep`'s), so
`not_bad_of_noMem` applies at every one.

`freeze` is not a memory instruction (`noMemI` is `true` on it), so the corpus's freeze programs are
covered (`ExamplesRunF3frCorpus`).
-/

set_option autoImplicit false

namespace Equiv.Whole.RunHypF3frNoMem

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3fr
open Equiv.Whole.RunHypF3NoMem (memFreeD noMemI FrmQ Inv frmQ_entry not_bad_of_noMem)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem inv_stepFr {q : mcfg dtyp} {F : FTab} (hq : memFreeD q = true) {x y : VPos}
    (hx : Inv x) (h : VStepFr q F x y) : Inv y := by
  obtain ⟨⟨hc0, hm0⟩, hcs⟩ := hx
  cases h with
  | instr fr i c cs s s' log log' hc _ _ _ =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    exact ⟨⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩, hcs⟩
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc _ _ _ hdf _ hb0 =>
    simp only at hc0 hm0 hcs ⊢
    rw [hc] at hc0
    refine ⟨frmQ_entry hq hdf hb0 _ rfl, ?_⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨fun j hj => hc0 j (List.mem_cons_of_mem _ hj), hm0⟩
    · exact hcs c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hf _ =>
    simp only at hc0 hm0 hcs ⊢
    exact ⟨⟨hm0 tgt b hf, hm0⟩, hcs⟩
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    simp only at hcs ⊢
    exact ⟨hcs c List.mem_cons_self, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')⟩

theorem inv_stepsFr {q : mcfg dtyp} {F : FTab} (hq : memFreeD q = true) {x y : VPos}
    (hx : Inv x) (h : VStepsFr q F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (inv_stepFr hq hx h1)

/-- Every `ReachFr` position of a memory-free program satisfies `Inv`. -/
theorem reachFr_inv {p : Equiv.Fragment.Prog} (hq : memFreeD (Equiv.Corr.lower p) = true)
    {F : FTab} {x : VPos} (h : ReachFr p F x) : Inv x := by
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩, hs, -, -⟩ := h
  exact inv_stepsFr hq ⟨frmQ_entry hq hdf hb _ rfl, by simp⟩ hs.vstepsFr

/-- **`RunHypF3fr` on a memory-free program**: all four clauses hold over `ReachFr` when no
definition of `lower p` has a `load`, `store`, `alloca` or `getelementptr`. -/
theorem runHypF3fr_noMem {p : Equiv.Fragment.Prog} (hq : memFreeD (Equiv.Corr.lower p) = true) :
    RunHypF3fr p := by
  have key : ∀ F x, ReachFr p F x → ¬ Bad F x := by
    intro F x hx
    have hi := reachFr_inv hq hx
    exact not_bad_of_noMem fun i c h => hi.1.1 i (by rw [h]; exact List.mem_cons_self)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-- `runHypF3fr_noMem` through a computed lowering `lower p = q`. -/
theorem runHypF3fr_noMem' {p : Equiv.Fragment.Prog} {q : mcfg dtyp} (hl : Equiv.Corr.lower p = q)
    (hq : memFreeD q = true) : RunHypF3fr p := runHypF3fr_noMem (hl ▸ hq)

end Equiv.Whole.RunHypF3frNoMem
