import Equiv.Whole.CallArgsF6
import Equiv.Ops.MemF3Examples
import Equiv.Whole.CallStepF6Examples

/-!
# Rule 6 for `CallArgsF6` and `CallF6.call_sim6`'s new premises

The state is one dead stack block: `MemF3Examples.mem1` with block `1` of kind `.stack` and
`live := .dead`, a 4-byte block at address 4096. This is the block that `dangle_stack.ll`'s `@f`
leaves behind after its `ret`, and that the caller's `%p` then holds. `μAt 4096` maps allocation `1`
to that block at Vellvm base 4096. The argument is that pointer, `(4096, some [1])`, on both sides,
with LLVM2Lean's value `.ptr (.val ⟨1, 0, []⟩)`.

* **Instance** `argsLiveF6_dangling`: the dangling stack-pointer argument satisfies `ArgsLiveF6` at
  every Vellvm position whose log has allocation `1` at base 4096.
* **Mutation** `not_argsLiveF4_dangling`: `RelF4.ArgsLiveF4` rejects the same argument. Its stack
  disjunct asks `k.live = .alive`, and the block is neither global/const nor heap. This is why the
  callee entry at F6 needs `ArgsLiveF6`.
* **Mutation** `not_argsLiveF6_unlogged_heap`: `ArgsLiveF6` is not vacuous. With a block of kind
  `.heap` but no log entry, no disjunct holds.
* **Corpus call** `dangle_stack_call_callOkD5`: `dangle_stack.ll`'s `%p = call ptr @f()` meets
  `call_sim6`'s fragment premise `hF : callOkD5 …` (from `InF6` through `CallStepF6.callOkD5_of_inF6`).
  That call returns the dangling pointer that this state models.
* `call_sim6`'s premises at this state: `blocksMapped_dangling` (`BlocksMapped`, which still holds
  for a dead block) and `not_blocksMapped_empty` (`Mem.empty` has no block `1`, so the premise
  is not vacuous either).
-/

namespace Equiv.Whole.CallArgsF6Examples

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos LogE)
open Equiv.Whole.CallArgsF6 (ArgsLiveF6)
open Equiv.Ops.MemF3Examples (blk mem1 μAt)
open LLVM2Lean.IR (Mem BlockMeta Ptr)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The dead stack block (a returned callee's `alloca`). -/
def kDead : BlockMeta := { blk .stack with live := .dead }

/-- The memory with the dead stack block `1`. -/
def memD : Mem := mem1 kDead

/-- Vellvm's pointer to allocation `1` at its base 4096. -/
def pV : Equiv.Bridge.VPtr := (Z.ofInt 4096, some [1])

/-- The argument list: one pointer argument. -/
def argsD : List (dtyp × dvalue) := [(DTYPE_Pointer, DVALUE_Pointer pV)]

/-- LLVM2Lean's argument: block `1`, offset 0. -/
def wsD : List LLVM2Lean.IR.Val := [.ptr (.val ⟨1, 0, []⟩)]

theorem blockOf_1 : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel

theorem dvAids_pV : RelF3.dvAids (DVALUE_Pointer pV) = [1] := rfl

/-- **Instance**: the dangling stack-pointer argument satisfies `ArgsLiveF6`. -/
theorem argsLiveF6_dangling (x : VPos) (sz al : N) (hx : x.log 1 = some ⟨Z.ofInt 4096, sz, al⟩) :
    ArgsLiveF6 (μAt 4096) x memD argsD wsD := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha p hp
    simp only [argsD, List.mem_singleton] at ha; subst ha
    simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
    exact .inl ⟨1, rfl⟩
  · intro w hw
    simp only [wsD, List.mem_singleton] at hw; subst hw; rfl
  · intro a ha aid hai
    simp only [argsD, List.mem_singleton] at ha; subst ha
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    refine ⟨fun ⟨b, r, k, hb, hk, hkd⟩ => ?_, .inr (.inr ⟨_, 1, kDead, hx, blockOf_1, rfl,
      rfl, rfl, rfl, fun o => rfl⟩)⟩
    rw [blockOf_1] at hb; cases hb
    simp only [memD, mem1, Mem.meta?] at hk
    cases hk; rcases hkd with h | h <;> cases h

/-- **Mutation**: `ArgsLiveF4` rejects the dangling argument (its stack disjunct asks
`k.live = .alive`). -/
theorem not_argsLiveF4_dangling (x : VPos) :
    ¬ RelF4.ArgsLiveF4 (μAt 4096) x memD argsD wsD := by
  intro hA
  obtain ⟨-, -, h⟩ := hA
  have h1 := (h _ (List.mem_singleton_self _) 1 (by rw [dvAids_pV]; exact List.mem_singleton_self _)).2
  rcases h1 with ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, hb, hk, hkd, -⟩ |
      ⟨le, b, k, -, hb, hk, hlive, -⟩
  · rw [blockOf_1] at hb; cases hb
    simp only [memD, mem1, Mem.meta?] at hk; cases hk; rcases hkd with h | h <;> cases h
  · rw [blockOf_1] at hb; cases hb
    simp only [memD, mem1, Mem.meta?] at hk; cases hk; cases hkd
  · rw [blockOf_1] at hb; obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
    simp only [memD, mem1, Mem.meta?] at hk; cases hk; cases hlive

/-- **Mutation**: a heap block with no log entry (`HeapAid` asks `(x.log 1).isSome`) and no stack
kind: `ArgsLiveF6` fails, so it is not vacuous. -/
theorem not_argsLiveF6_unlogged_heap (x : VPos) (hx : x.log 1 = none) :
    ¬ ArgsLiveF6 (μAt 4096) x (mem1 (blk (.heap .malloc))) argsD wsD := by
  intro hA
  obtain ⟨-, -, h⟩ := hA
  have h1 := (h _ (List.mem_singleton_self _) 1 (by rw [dvAids_pV]; exact List.mem_singleton_self _)).2
  rcases h1 with ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, hb, hk, -, -, hl⟩ |
      ⟨le, b, k, hl, -⟩
  · rw [blockOf_1] at hb; cases hb
    simp only [mem1, Mem.meta?] at hk; cases hk; rcases hkd with h | h <;> cases h
  · rw [hx] at hl; cases hl
  · rw [hx] at hl; cases hl

/-- `call_sim6`'s `hmap` at the dangling state: the dead block keeps its record. -/
theorem blocksMapped_dangling : Equiv.Sim.CallF6.BlocksMapped (μAt 4096) memD := by
  intro aid b base h
  simp only [μAt, MemMap.ofList, Equiv.Bridge.PtrMap.ofList, List.find?] at h
  split at h <;> simp at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨kDead, rfl⟩

/-- **Mutation**: `BlocksMapped` fails when the mapped block has no record (`Mem.empty`). -/
theorem not_blocksMapped_empty : ¬ Equiv.Sim.CallF6.BlocksMapped (μAt 4096) Mem.empty := fun h => by
  obtain ⟨k, hk⟩ := h 1 1 _ blockOf_1
  simp [Mem.meta?, Mem.empty] at hk

/-- **Corpus instance of `call_sim6`'s `hF`**: `dangle_stack.ll`'s call of its definition `@f` is
`callOkD5`, the fragment premise `call_sim6` shares with `call_sim5`. -/
theorem dangle_stack_call_callOkD5 : ∃ d ∈ (Equiv.Corr.lower Equiv.Whole.F6Corpus.dangle_stackP).m_definitions,
    ∃ vb ∈ d.df_instrs.blks, ∃ id i md, ((id, i), md) ∈ vb.blk_code ∧
      Equiv.Corr.callOkD5
        (Equiv.Corr.defNamesD (Equiv.Corr.lower Equiv.Whole.F6Corpus.dangle_stackP) ++
          Equiv.Corr.declNamesD (Equiv.Corr.lower Equiv.Whole.F6Corpus.dangle_stackP))
        (Equiv.Corr.declNamesD (Equiv.Corr.lower Equiv.Whole.F6Corpus.dangle_stackP))
        (Equiv.Corr.globNamesD (Equiv.Corr.lower Equiv.Whole.F6Corpus.dangle_stackP))
        (Equiv.Corr.hasAllocaD d) id i = true := by
  obtain ⟨d, hd, vb, hvb, id, dt, args, anns, obs, md, hi⟩ :=
    Equiv.Whole.CallStepF6Examples.dangle_stack_callF
  exact ⟨d, hd, vb, hvb, id, _, md, hi, Equiv.Whole.CallStepF6.callOkD5_of_inF6
    Equiv.Whole.F6Corpus.inF6_dangle_stack hd hvb hi ⟨_, _, _, _, rfl⟩⟩

end Equiv.Whole.CallArgsF6Examples
