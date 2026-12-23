import Equiv.Ops.MemF3
import Equiv.Ops.MemInvInit

/-!
# `MemF3`: an instance and a mutation per new field (rule 6)

`MemF3` (`Equiv/Ops/MemF3.lean`) adds `NoCopy`, `VAddrBound` (`base`, `zero`), `nofrag` and `padG`
to `MemInv ∧ SizeBound ∧ PtrFragCanon`. None of them follows from the other fields, so each gets a
state where it fails:

* instance `memF3_empty`: the program's start (Vellvm's `initial_state`, LLVM2Lean's `Mem.empty`,
  the empty map), where every field holds;
* `padG`: the same states with a padding table naming block 5, which does not exist. `MemInv`,
  `SizeBound`, `NoCopy`, `PtrFragCanon`, `VAddrBound` and `nofrag` all still hold
  (`padG_only_fails`), so `padG` is the only field broken;
* `nc`: an alive `byval` copy block (`copy := true`);
* `nofrag`: a stack block whose byte 0 is a pointer fragment;
* `vab.base`: a mapped block whose Vellvm base is `0`;
* `vab.zero`: a Vellvm byte at address `0`.

The last four show each field rules out a concrete state (`¬ MemF3` through that field alone).
-/

namespace Equiv.Ops.MemF3Examples
open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem BlockMeta Ptr)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance**: every field of `MemF3` holds at the program's start. -/
theorem memF3_empty (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    MemF3 (MemMap.empty pad) initial_state Mem.empty where
  inv := memInv_empty pad
  sb := fun _ _ _ _ h => (nomatch h)
  nc := fun b k hk _ => by
    simp only [Mem.meta?, Mem.empty] at hk
    match b, hk with
    | 0, hk => cases hk; rfl
  canon := fun _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, h, _⟩ => (nomatch h)
  vab := ⟨fun _ _ _ _ h _ => (nomatch h), initial_mem_find _⟩
  nofrag := fun b k hk hs => by
    simp only [Mem.meta?, Mem.empty] at hk
    match b, hk with
    | 0, hk => cases hk; cases hs
  padG := fun b o h => by rw [show (MemMap.empty pad).pad b o = pad b o from rfl, hpad] at h; cases h

/-- The padding table that names block 5 (no such block in `Mem.empty`). -/
def pad5 : LLVM2Lean.IR.BlockId → Nat → Bool := fun b _ => b == 5

/-- **Mutation of `padG`, with every other field kept**: `MemInv`, `SizeBound`, `NoCopy`,
`PtrFragCanon`, `VAddrBound` and `nofrag` hold, and `padG` fails. -/
theorem padG_only_fails :
    MemInv (MemMap.empty pad5) initial_state Mem.empty ∧
    LiveBound.SizeBound (MemMap.empty pad5) Mem.empty ∧ LiveBound.NoCopy Mem.empty ∧
    PtrFragCanon (MemMap.empty pad5) initial_state Mem.empty ∧
    VAddrBound (MemMap.empty pad5) initial_state Mem.empty ∧
    (∀ b k, Mem.empty.meta? b = some k → k.kind = .stack → ∀ o q j as,
      Mem.empty.byteAt b o ≠ .frag q j as) ∧
    ¬ MemF3 (MemMap.empty pad5) initial_state Mem.empty := by
  have h := memF3_empty (fun _ _ => false) (fun _ _ => rfl)
  refine ⟨memInv_empty pad5, fun _ _ _ _ h0 => (nomatch h0), h.nc,
    fun _ _ _ _ _ ⟨_, _, _, _, _, _, _, _, h0, _⟩ => (nomatch h0),
    ⟨fun _ _ _ _ h0 _ => (nomatch h0), h.vab.zero⟩, h.nofrag, fun hM => ?_⟩
  obtain ⟨k, hk, -⟩ := hM.padG 5 0 rfl
  simp [Mem.meta?, Mem.empty] at hk

/-- An alive block of kind `kd`, 4 bytes. -/
def blk (kd : LLVM2Lean.IR.Kind) (copy : Bool := false) : BlockMeta :=
  { size := 4, align := 4, addr := 4096, kind := kd, live := .alive, copy := copy }

/-- `Mem.empty` with one more block `1`. -/
def mem1 (k : BlockMeta) (c : Mem.Contents := ∅) : Mem :=
  { Mem.empty with blocks := #[BlockMeta.null, k], contents := c }

/-- **Mutation of `nc`**: an alive `byval` copy. -/
theorem nc_fails (μ : MemMap) (σ : VState) : ¬ MemF3 μ σ (mem1 (blk .stack true)) := fun h => by
  have := h.nc 1 _ rfl rfl
  cases this

/-- **Mutation of `nofrag`**: a stack block whose byte 0 is a fragment of the null pointer. -/
theorem nofrag_fails (μ : MemMap) (σ : VState) :
    ¬ MemF3 μ σ (mem1 (blk .stack) ((∅ : Mem.Contents).insert (1, 0) (.frag Ptr.null 0 0))) :=
  fun h => h.nofrag 1 _ rfl rfl 0 Ptr.null 0 0 (by
    simp [Mem.byteAt, mem1])

/-- The map with allocation 1 at block 1, Vellvm base `b0`. -/
def μAt (b0 : Int) : MemMap := MemMap.ofList [(1, 1, Z.ofInt b0)] [(1, 4)] []

/-- **Mutation of `vab.base`**: a mapped block at Vellvm base `0`. -/
theorem vabBase_fails (σ : VState) : ¬ MemF3 (μAt 0) σ (mem1 (blk .stack)) := fun h => by
  have := (h.vab.base 1 1 (Z.ofInt 0) _ (by decide +kernel) rfl).1
  revert this; decide +kernel

/-- Vellvm's state with one byte at address `0`. -/
def σNull : VState :=
  { (initial_state : VState) with state_memory_stack := (mkMemoryStack (Vellvm.Utils.IntMaps.add (Z.ofInt 0)
      (Vellvm.Semantics.MemoryBytes.poison_memory_byte, (some 1 : Option N)) memory_empty)
      frame_empty heap_empty) }

/-- **Mutation of `vab.zero`**: a Vellvm byte at address `0`. -/
theorem vabZero_fails (μ : MemMap) (m : Mem) : ¬ MemF3 μ σNull m := fun h => by
  have := h.vab.zero
  revert this; decide +kernel

end Equiv.Ops.MemF3Examples

