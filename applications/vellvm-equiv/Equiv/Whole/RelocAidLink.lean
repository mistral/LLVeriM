import Equiv.Whole.HeapLogAlign
import Equiv.Whole.F6FullAA
import Equiv.Whole.RelF6

/-!
# `RelocSet ⊆ F6FullAA.RelocAid`

The seam between the memory-side relocated set `RelocSet μ m` (a mapped `.heap .malloc` block of
LLVM2Lean at a Vellvm base `8 mod 16`, `RelocSet.lean`) and the log-based sink set
`F6FullAA.RelocAid x` (logged with alignment `GlueF4.mallocAlign` at a base `8 mod 16`).

* `relocAid_of_relocSet`: `HeapLogged`, `LogMatch` and the AA layer's `HeapLogAlign`
  (`HeapLogAlign.lean`, with its carries) at `x` give `RelocSet μ m aid → RelocAid x aid`.
  `HeapLogged` gives the log entry, `LogMatch` pins its base to the map's base (so it is
  `8 mod 16`), and `HeapLogAlign` its alignment. `relocAid_of_liveF6` reads the first two from
  `LiveF6`.
* Rule 6 (section `examples`, on `HeapLogAlign`'s example):
  - instance: the relocated `malloc` block (Vellvm base `24`) is in `RelocAid` through the link
    (`relocAid_ex`);
  - mutation (strictness): an `alloca` with alignment `8` at the same base is in `RelocAid` but not
    in `RelocSet` (`relocAid_not_relocSet_alloca`). So only `RelocSet ⊆ RelocAid` holds;
  - mutation (`HeapLogAlign` is needed): the relocated block logged with alignment `16` is in
    `RelocSet` but not in `RelocAid`, and `HeapLogAlign` fails there
    (`relocSet_not_relocAid_align16`).

Open: a reached `heap_gap.ll` instance at the AA invariant (with rule 6 for the `malloc` arm).
-/

namespace Equiv.Whole.RelF6.Reloc

open Equiv.Bridge (MemMap PtrMap)
open LLVM2Lean.IR (Mem BlockMeta BlockId)
open Equiv.Whole.RunHypF3 (VPos LogE)

set_option autoImplicit false

/-- **The inclusion** `RelocSet μ m ⊆ F6FullAA.RelocAid x`. -/
theorem relocAid_of_relocSet {μ : MemMap} {x : VPos} {m : Mem} {aid : N}
    (hHL : RelF4.HeapLogged μ x m) (hLM : RelF3.LogMatch μ x m) (hA : HeapLogAlign μ x m)
    (h : RelocSet μ m aid) : F6FullAA.RelocAid x aid := by
  obtain ⟨b, base, k, hb, hk, hkind, hmod⟩ := h
  obtain ⟨le, hl⟩ := Option.isSome_iff_exists.1 (hHL aid b base k .malloc hb hk hkind).1
  obtain ⟨b', k', hb', -⟩ := hLM aid le hl
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨-, hbase⟩ := hb'
  exact ⟨le, hl, hA aid b base k le hb hk hkind hl, by rw [← hbase]; exact hmod⟩

/-- **The inclusion from the run invariant's `LiveF6`** (its `LogMatch` and `HeapLogged`). -/
theorem relocAid_of_liveF6 {μ : MemMap} {ex : Option Vellvm.Syntax.LLVMAst.local_id} {x : VPos}
    {ρ : LLVM2Lean.IR.Env} {m : Mem} {wild : Bool} {aid : N} (hL : LiveF6 μ ex x ρ m wild)
    (hA : HeapLogAlign μ x m) (h : RelocSet μ m aid) : F6FullAA.RelocAid x aid :=
  relocAid_of_relocSet hL.2.2.1 hL.1.2.2.2 hA h

/-! ## Rule 6 -/

section examples

open Equiv.Whole.RelF6.PlaceInvRelocExamples (μR relocAddr blockOf_μR)

theorem heapLogged_R (x : VPos) (al : N) : RelF4.HeapLogged μR (posR x al) heapR := by
  intro aid b base k fam hb hk _
  obtain ⟨rfl, rfl, rfl⟩ := blockOf_μR hb
  simp only [heapR, Equiv.Ops.MemF3Examples.mem1, Mem.meta?] at hk; cases hk
  exact ⟨by simp [posR, logR], rfl, by decide, by decide⟩

theorem logMatch_R (x : VPos) (al : N) (hal : al = 8) : RelF3.LogMatch μR (posR x al) heapR := by
  intro aid le hl
  simp only [posR, logR] at hl
  split at hl
  · rename_i ha; subst ha; cases hl; subst hal
    exact ⟨1, _, by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl, rfl, by decide, by decide⟩
  · cases hl

/-- **Instance**: the relocated `malloc` block is in `RelocAid`, through the link. -/
theorem relocAid_ex (x : VPos) : F6FullAA.RelocAid (posR x GlueF4.mallocAlign) (N.ofNat 3) :=
  relocAid_of_relocSet (heapLogged_R x _) (logMatch_R x _ rfl) (heapLogAlign_R x) relocSet_heapR

/-- **Mutation (strictness)**: an `alloca` of alignment `8` (`declAlign`, equal to `mallocAlign`) at
the base `24` is in `RelocAid` but not in `RelocSet`. -/
theorem relocAid_not_relocSet_alloca (x : VPos) :
    F6FullAA.RelocAid (posR x GlueF4.mallocAlign) (N.ofNat 3) ∧ ¬ RelocSet μR stackR (N.ofNat 3) :=
  ⟨⟨⟨Z.ofInt 24, 4, GlueF4.mallocAlign⟩, by simp [posR, logR], rfl, by decide⟩,
   relocSet_not_stack (b := 1) (base := Z.ofInt 24) (by simp [μR, MemMap.ofList, PtrMap.ofList]; rfl)
     rfl rfl⟩

/-- **Mutation (`HeapLogAlign` is needed)**: the relocated block logged with alignment `16` is in
`RelocSet` but not in `RelocAid`, and `HeapLogAlign` fails. -/
theorem relocSet_not_relocAid_align16 (x : VPos) :
    RelocSet μR heapR (N.ofNat 3) ∧ ¬ F6FullAA.RelocAid (posR x 16) (N.ofNat 3) ∧
      ¬ HeapLogAlign μR (posR x 16) heapR := by
  refine ⟨relocSet_heapR, ?_, not_heapLogAlign_align16 x⟩
  rintro ⟨le, hl, hal, -⟩
  simp only [posR, logR, ite_true, Option.some.injEq] at hl
  rw [← hl] at hal; revert hal; decide

end examples

end Equiv.Whole.RelF6.Reloc
