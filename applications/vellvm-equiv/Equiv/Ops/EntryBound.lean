import Equiv.Ops.LiveBound
import Equiv.Ops.MemInvVOnlyExamples
import Equiv.Ops.MemAgg

/-!
# `EntryBound`: Vellvm's entry memory is bounded by its provenance

The `∀`-`Reach` controls of `RunHypF3` (`AccessInRange`, `MemBound`: `nextAddr` and `vlive`) need
absolute bounds on Vellvm's memory at `@main`'s entry `s0`. `MemInvInitMain.VEntryF3` gives none:
it is closed under any number of definition slots. The bounds here are **relative to the
provenance counter**, so they hold at `build_main_args`' state `a4` and are kept by every slot
(`allocate_declaration`'s 8-byte `alloca ptr` at `next_key_with_alignment _ 8`, with a fresh id):

* `keys`: every key of the memory map is below `16 · prov`;
* `live`: the number of bindings (`LiveBound.VLive`) is at most `8 · prov`.

A slot adds 8 bytes at `pad_to 8 (1 + g) ≤ g + 8` (`g` the greatest key), so the greatest key grows
by at most 15 and the live count by at most 8, while `prov` grows by 1.

With `prov(s0) = 2 + |definitions|` (`interpreter_main_entry_F3`'s counting conclusion), they bound
`nextAddr` and `vlive` at the entry by the module's size.

* `EntryBound σ`, `entryBound_a4`, `EntryBound.slot`;
* `EntryBound.nextKey_le`: the next key at alignment `al > 0` is at most `16 · prov + al`.
-/

namespace Equiv.Ops.EntryBound

open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV Memory_stack_memory
  state_memory_stack)
open Vellvm.Utils.IntMaps
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Vellvm's memory is bounded by its provenance counter** (module docstring). -/
structure EntryBound (σ : VState) : Prop where
  keys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack σ)) ≠ none →
    k.toInt < 16 * (σ.state_provenance.toNat : Int)
  live : VLive σ ≤ 8 * σ.state_provenance.toNat

/-! ## Arithmetic -/

theorem pad_to_lt (al sz : N) (hal : 0 < al.toNat) :
    (Vellvm.Semantics.Handlers.Memory.pad_to al sz).toNat < sz.toNat + al.toNat := by
  unfold Vellvm.Semantics.Handlers.Memory.pad_to Vellvm.Semantics.Handlers.Memory.pad_amount
  show (N.add _ _).toNat < _
  rw [Equiv.Bridge.Num.N_add_toNat]
  have : (N.modulo (N.sub al (N.modulo sz al)) al).toNat < al.toNat := by
    rw [Equiv.Bridge.Num.N_modulo_toNat]; exact Nat.mod_lt _ hal
  exact Nat.add_lt_add_left this _

/-- The number of bindings grows by at most the block's length. -/
theorem size_add_all_le {A : Type} (vs : List A) (i : Z) (M : IM.t A) :
    (IM.elements (add_all_index_acc vs i M)).length ≤ (IM.elements M).length + vs.length := by
  induction vs generalizing i M with
  | nil => simp [add_all_index_acc]
  | cons v vs ih =>
    refine Nat.le_trans (ih _ _) ?_
    have : (IM.elements (Vellvm.Utils.IntMaps.add i v M)).length ≤ (IM.elements M).length + 1 := by
      let T : Std.TreeMap Z A IM.cmp := M
      show (Std.TreeMap.toList (T.insert i v)).length ≤ (Std.TreeMap.toList T).length + 1
      rw [Std.TreeMap.length_toList, Std.TreeMap.length_toList]
      exact Std.TreeMap.size_insert_le
    simp only [List.length_cons]; omega

/-- **The next key** at alignment `al > 0` under `EntryBound`'s key bound. -/
theorem nextKey_le {A : Type} (mem : IM.t A) (P : Nat) (al : N) (hal : 0 < al.toNat)
    (hk : ∀ k, IM.find k mem ≠ none → k.toInt < 16 * (P : Int)) :
    (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment mem al).toInt ≤ 16 * (P : Int) + al.toNat := by
  unfold Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  cases hg : IM_greatest_key mem with
  | none =>
    simp only [Equiv.Bridge.Num.Z_of_N_toInt]
    have := pad_to_lt al 1 hal
    have : (1 : N).toNat = 1 := rfl
    omega
  | some km =>
    simp only [Equiv.Bridge.Num.Z_of_N_toInt]
    have h1 := pad_to_lt al (1 + Z.to_N km) hal
    have h2 : (1 + Z.to_N km : N).toNat = 1 + km.toInt.toNat := by
      show (N.add _ _).toNat = _
      rw [Equiv.Bridge.Num.N_add_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
    have hkm : IM.find km mem ≠ none := by
      let T : Std.TreeMap Z A IM.cmp := mem
      have hm : km ∈ T := Std.TreeMap.mem_iff_contains.2 (Std.TreeMap.contains_maxKey? hg)
      show T.get? km ≠ none
      rw [Std.TreeMap.get?_eq_getElem?]
      exact Option.isSome_iff_ne_none.1 (Std.TreeMap.mem_iff_isSome_getElem?.1 hm)
    have := hk km hkm
    omega

/-! ## `a4` and the slot -/

/-- `build_main_args [\"todo\"]`'s state: keys `8..20` (13 bindings), provenance 2. -/
theorem entryBound_a4 : EntryBound MemInvVOnlyExamples.a4 := by
  have hp : MemInvVOnlyExamples.a4.state_provenance.toNat = 2 := by decide +kernel
  have hl : VLive MemInvVOnlyExamples.a4 = 13 := by decide +kernel
  have hall : (IM.elements (Memory_stack_memory (state_memory_stack MemInvVOnlyExamples.a4))).all
      (fun x => decide (x.1.toInt < 32)) = true := by decide +kernel
  refine ⟨fun k hk => ?_, by rw [hl, hp]; decide⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hk
  have := List.all_eq_true.1 hall _ (IM_mem_elements hv)
  simp only [decide_eq_true_eq] at this
  rw [hp]; push_cast; omega

/-- **A definition's slot keeps `EntryBound`** (the state of `VMainF1.decl_loop`'s step and
`MemInvInitMain.VEntryF3.slot`). -/
theorem EntryBound.slot {σ : VState} (hB : EntryBound σ) :
    EntryBound (VState.allocStack
      ⟨σ.state_memory_stack, Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance⟩
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance)
      (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
        (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment)
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
        (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes ptrT)))) := by
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment = 8 := by
    decide +kernel
  have hlen : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes ptrT))).length = 8 := by
    decide +kernel
  have hgt : (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance).toNat =
      σ.state_provenance.toNat + 1 := by
    change (N.succ _).toNat = _
    rcases σ.state_provenance with _ | p <;> simp [N.succ, N.toNat, Pos.toNat_succ]
  generalize hb : Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes ptrT)) = bytes at hlen ⊢
  rw [hal]
  have hnk := nextKey_le σ.state_memory_stack.Memory_stack_memory σ.state_provenance.toNat 8
    (by decide) hB.keys
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  constructor
  · intro k hk
    show k.toInt < 16 * ((Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance).toNat : Int)
    rw [hgt]
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ k = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [Z.toInt_ofInt]; push_cast; omega
    · have := hB.keys k (by
        have e := find_add_all_index_acc_out (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
          σ.state_provenance)) bytes) (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
            σ.state_memory_stack.Memory_stack_memory 8) σ.state_memory_stack.Memory_stack_memory k
          (by simpa [memory_bytes_to_bytes_eq] using fun j hj he => hin ⟨j, hj, he⟩)
        have hk' := hk
        erw [allocStack_mem] at hk'
        rw [e] at hk'; exact hk')
      push_cast; omega
  · unfold VLive
    rw [allocStack_mem]
    change _ ≤ 8 * (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance).toNat
    rw [hgt, memory_bytes_to_bytes_eq]
    have := size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      σ.state_provenance)) bytes) (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8) σ.state_memory_stack.Memory_stack_memory
    rw [memory_bytes_to_bytes_eq] at this
    rw [List.length_map, hlen] at this
    have hB2 := hB.live
    unfold VLive at hB2
    exact Nat.le_trans this (by omega)

end Equiv.Ops.EntryBound
