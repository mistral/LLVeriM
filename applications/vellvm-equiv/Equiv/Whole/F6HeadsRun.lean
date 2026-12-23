import Equiv.Whole.F6Heads
import Equiv.Whole.F6Mutations

/-!
# `HeadsEval6` on a real F6 run, and its mutation (rule 6)

* **Instance**: on `sir_store_ok.ll`, the entry position of `main` (head `alloca i32, align 4`)
  is reached and `HeadsEval6` holds there, by `headsEval6_of_InF6 inF6_sir_store_ok`. The
  `alloca` witness is explicit: count `1`, LLVM2Lean type `i32`, alignment `4`.
* **Instance** (`malloc` arm): on `heap_gap.ll`, `main`'s entry position (head
  `%p = call ptr @malloc(i64 8)`) is reached and its size evaluates (`heap_gap_heads`).
* **Mutation**: a position headed by `alloca iptr` (not `InF6`: `memTyOk 6` rejects `iptr`)
  fails `HeadsEval6`, whatever the table and state, since `iptr` has no LLVM2Lean type.
-/

namespace Equiv.Whole.F6HeadsRun

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Corr Equiv.Whole.F6Mutations Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypF3 (AllocaCount VPos FTab)
open Equiv.Whole.F6 (Reach6 HeadsEval6 allocaAlignL)
open Equiv.Whole.RunHypF3Reach (xId i32 al4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Instance** (`sir_store_ok.ll`): `main`'s entry position is reached, its head is
`alloca i32, align 4`, and `HeadsEval6` holds there, with the `alloca` witness `(1, i32, 4)`. -/
theorem sir_store_ok_heads : ∃ F x, Reach6 sir_store_okP F x ∧
    (∃ md c, x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) :: c) ∧
    HeadsEval6 F x ∧ AllocaCount F [al4] x.st 1 ∧
    Equiv.Bridge.toTy? i32 = some (.int 32) ∧ allocaAlignL i32 [al4] = some 4 := by
  obtain ⟨hdf, hgl, hfind, hargs, mdA, mdS, mdA2, mdS2, c, hcode⟩ := so_facts
  obtain ⟨F, x, hR, hx, -⟩ := reach6_main0_entry sir_store_okP sir_store_okM soDf soB0
    modF4_so (by rw [lower_sir_store_ok]; decide +kernel) (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok, hgl]; decide) (by rw [lower_sir_store_ok, hgl]; decide)
    (by rw [lower_sir_store_ok, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold soDf sir_store_okV; rfl) hargs hfind
  refine ⟨F, x, hR, ⟨mdA, _, by rw [hx, hcode]; rfl⟩,
    Equiv.Whole.F6Heads.headsEval6_of_InF6 inF6_sir_store_ok F x hR, ?_, rfl, rfl⟩
  unfold AllocaCount; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Instance** (`heap_gap.ll`, a `malloc` head): `main`'s entry position is reached, its head is
`%p = call ptr @malloc(i64 8)`, and `HeadsEval6` holds there, so its literal size `i64 8` evaluates
to a base value. -/
theorem heap_gap_heads : ∃ F x, Reach6 heap_gapP F x ∧
    (∃ m1 m2 c, x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c) ∧
    HeadsEval6 F x ∧ Equiv.Whole.GlueF4.headMalloc x = some (DTYPE_Base (DTYPE_I 64), c8) ∧
    ∃ v, Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base (DTYPE_I 64))) c8 x.st v := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, c, hcode, -⟩ := hg_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have hH := Equiv.Whole.F6Heads.headsEval6_of_InF6 inF6_heap_gap F x hR
  have hm : Equiv.Whole.GlueF4.headMalloc x = some (DTYPE_Base (DTYPE_I 64), c8) := by
    have hM : Equiv.Whole.GlueF4.isMallocExp mallocE = true := by decide +kernel
    unfold Equiv.Whole.GlueF4.headMalloc; rw [hxc]; simp only [hM, if_true]
  obtain ⟨v, -, hev, -⟩ := hH.2 _ _ hm
  exact ⟨F, x, hR, ⟨m1, m2, c, hxc⟩, hH, hm, v, hev⟩

/-- `iptr` is not an F6 memory type: an `alloca iptr` is not `InF6` (`instrF3`'s
`memTyOk 6 t` conjunct). -/
theorem memTyOk_iptr : Equiv.FragX.memTyOk 6 TYPE_Iptr = false := rfl

/-- **Mutation**: a position headed by `alloca iptr` (outside F6) fails `HeadsEval6`, for every
table and state: `iptr` has no LLVM2Lean type (`toTy? iptr = none`). -/
theorem not_headsEval6_alloca_iptr {F : FTab} {x : VPos} {id : raw_id}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Alloca (.DTYPE_Base .DTYPE_Iptr) anns), md) :: c) :
    ¬ HeadsEval6 F x := fun h => by
  obtain ⟨_, _, _, -, ht, -⟩ := h.1 _ _ _ _ _ hc
  cases ht

end Equiv.Whole.F6HeadsRun
