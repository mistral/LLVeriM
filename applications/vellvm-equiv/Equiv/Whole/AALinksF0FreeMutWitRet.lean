import Equiv.Whole.AALinksF0FreeMut
import Equiv.Whole.AAWitnessRetTplReach
import Equiv.Whole.RelocMappedRunLib

/-!
# Reached instance on `witness_ret.ll`

The rule-6 instance of `AALinksF0FreeMut.freeZeroOk_of_ne0` on `witness_ret.ll`, whose `free(%q)`
and `free(%p)` (block indices 7 and 8) are reached.

* `wr_log_pos`: at every reached position of `witness_ret.ll`, every logged base is positive. This is
  an induction over `Reach6` (`RelocMappedRun.reach6_log_induct`). Each step keeps the log or logs a
  `malloc` block at `mallocKey x` (`VMainF1.next_key_pos`). The block has no `alloca`, so the
  `alloca` case of `LogCase` cannot occur.
* `wr_free_ne0`: at every reached `free` head, the freed address is non-zero. The head is index 7 or
  8, and the table `WRJ` (`Lg`) puts the freed local at its logged base.
* `freeZeroOk_witness_ret`: `FreeZeroOk witness_retP F E Bx` at every table, exemption and `Bx`, by
  `freeZeroOk_of_ne0`. The proof covers both `free` heads (indices 7, 8) through `WRJ`'s `Lg` facts,
  not the absence of heads as on `ret1.ll`; their reachability (a position at index 7 or 8 with
  `Reach6 witness_retP (F0 witness_retP)`) is not stated here.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Sim.VInstr (locals)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.AALinksF0FreeMut

open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.FreeSiteF6 (FreeZeroOk)
open Equiv.Whole.AARelocWitnessF6More (witness_retP witness_retB0 inF6_witness_ret)
open Equiv.Whole.AAWitnessRetNoObs (wr_code reach_wr_suffix)
open Equiv.Whole.AAWitnessRetNoObs Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetTplSteps

/-- **Every logged base is positive** at every reached position of `witness_ret.ll`. -/
theorem wr_log_pos {F : FTab} : ∀ x, Reach6 witness_retP F x →
    ∀ aid le, x.log aid = some le → 0 < le.base.toInt := by
  refine Equiv.Whole.RelocMappedRun.reach6_log_induct (fun x _ h0 aid le hl => ?_)
    (fun x y hx hs ih aid le hl => ?_)
  · rw [h0] at hl; cases hl
  · rcases Equiv.Whole.RelocMappedRun.reach6_log_cases
      (Equiv.Whole.RelocMappedRun.libLogStep_of_inF6 inF6_witness_ret F) hx hs with
      h | ⟨id, dt, anns, md, c, -, -, hc, -⟩ | ⟨-, n, h⟩
    · rw [h] at hl; exact ih aid le hl
    · exfalso
      obtain ⟨k, hk⟩ := reach_wr_suffix F x hx
      obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
      rw [hcode] at hk
      rw [hk] at hc
      match k, hc with
      | 0, hc => cases hc | 1, hc => cases hc | 2, hc => cases hc | 3, hc => cases hc
      | 4, hc => cases hc | 5, hc => cases hc | 6, hc => cases hc | 7, hc => cases hc
      | 8, hc => cases hc | _ + 9, hc => simp at hc
    · rw [h] at hl
      unfold Equiv.Whole.RelocMappedRun.logAt at hl
      split at hl
      · cases hl; exact Equiv.Sim.VMainF1.next_key_pos _ _
      · exact ih aid le hl

/-- **At every reached `free` head of `witness_ret.ll` the freed address is non-zero**: it is the
logged base of the freed local (`WRJ`'s `Lg` at indices 7 and 8), and logged bases are positive. -/
theorem wr_free_ne0 {F : FTab} (x : VPos) (t : dtyp) (y : local_id) (addr : Z) (aid : N)
    (hR : Reach6 witness_retP F x)
    (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])))) :
    addr.toInt ≠ 0 := by
  have hpos : ∀ z, Equiv.Whole.AAWitnessRetTplFacts.Lg z x → y = z → addr.toInt ≠ 0 := by
    rintro z ⟨a, aid', hy, hl⟩ rfl
    rw [hly] at hy
    cases hy
    exact Int.ne_of_gt (wr_log_pos x hR _ _ hl)
  obtain ⟨k, hk⟩ := reach_wr_suffix F x hR
  have hJ := fun hk8 => AAWitnessRetTplReach.wrJ_at hR (k := k) hk8 hk
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  unfold Equiv.Whole.GlueF4.headFree at hhf
  rw [hk, hcode] at hhf
  match k, hhf, hJ with
  | 7, hhf, hJ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hhf
    simp only [AAWitnessRetNoObs.isFree_freeE, ite_true] at hhf
    simp only [Option.some.injEq, Prod.mk.injEq, exp.EXP_Ident.injEq, ident.ID_Local.injEq] at hhf
    exact hpos _ ((hJ (by omega)).2.2.2.2.2 (by omega) (by omega)).2 hhf.2.symm
  | 8, hhf, hJ =>
    simp only [List.drop_succ_cons, List.drop_zero] at hhf
    simp only [AAWitnessRetNoObs.isFree_freeE, ite_true] at hhf
    simp only [Option.some.injEq, Prod.mk.injEq, exp.EXP_Ident.injEq, ident.ID_Local.injEq] at hhf
    exact hpos _ ((hJ (by omega)).2.2.2.2.2 (by omega) (by omega)).1 hhf.2.symm
  | 0, hhf, _ => simp at hhf
  | 1, hhf, _ => simp at hhf
  | 2, hhf, _ => simp at hhf
  | 3, hhf, _ => simp at hhf
  | 4, hhf, _ => simp at hhf
  | 5, hhf, _ => simp at hhf
  | 6, hhf, _ => simp at hhf
  | _ + 9, hhf, _ => simp at hhf

/-- **Reached instance of (d)**: on `witness_ret.ll`, `FreeZeroOk` holds at every
table, every exemption `E` (in particular `fun _ => True`) and every `Bx`, through
`freeZeroOk_of_ne0`; the proof covers both `free` heads (indices 7, 8), whose freed locals are logged
malloc bases. That those heads are reached is not stated here. -/
theorem freeZeroOk_witness_ret (F : FTab) (E : N → Prop) (Bx : VPos → Prop) :
    FreeZeroOk witness_retP F E Bx :=
  freeZeroOk_of_ne0 (fun x t y addr aid hR _ _ hhf hly => wr_free_ne0 x t y addr aid hR hhf hly) E

end Equiv.Whole.AALinksF0FreeMut
