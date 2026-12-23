import Equiv.Whole.RelF6
import Equiv.Ops.MemF3Examples
import Equiv.Ops.PtrRunExamples
import Equiv.Ops.PtrFragCanonRangeExamples
import Equiv.Whole.GlueF6NullBlkExamples
import Equiv.Whole.RelF4Examples

/-!
# `R_F6`: rule-6 examples for `MemF6`

`MemF6` (`Whole/RelF6.lean`) is `Ops.MemF3` without `nofrag`, with the lock named (`LockF6`) and the
new fields `addr`, `live`, `owned`, `vcover`, `place`, `glue`, `heap` and `stackSz`.

* instance `memF6_empty`: the program's start (Vellvm's `initial_state`, LLVM2Lean's `Mem.empty`, the
  empty map), where every field holds (`AddrAgree`/`LiveAgree` vacuously: nothing is mapped);
* `lock` (`PtrBytesOk ∧ FragsIn`): `PtrRunExamples.ptrV2`, a Vellvm pointer byte with wildcard
  provenance forged under a stored pointer's fragment, breaks `PtrBytesOk`
  (`PtrFragCanonRangeExamples.not_ptrBytesOk_V2`) and so `MemF6` (`lock_fails`); the same state breaks
  the pairwise `PtrFragCanon` (`PtrRunExamples.ptr_not_canon`), which `MemF6.canon` derives;
* `addr` (`AddrAgreeNoArgv`, `AddrAgree` outside `argv`'s allocations `1` and `2`): allocation `3`
  at Vellvm base 8 with its block at LLVM2Lean address 4096 (`addr_fails`). The same mismatch at
  allocation `1`, `argv`'s array, is allowed (`addr_argv_ok`): that is the `argc` entry's shape, where
  the oracle places `argv` at `argvLow` (`RelF6EntryArgvExamples.not_memF6addrAll_argc_entry`
  shows `AddrAgree` over every allocation is false there). `LoadExamples.ptr_not_addr` (a `store ptr`
  run at the all-zero oracle) maps only allocations `1` and `2`, so it now breaks `AddrAgree` but not
  `MemF6.addr`;
* `owned` (`StackOwned`): an alive stack block in no frame (`owned_fails`; the state is `addr_fails`'s
  memory, so the field is independent of `addr`'s mapping);
* `vcover` (`VFrameCover`): a frame naming byte 8 of allocation 5 while byte 9 of it is in memory
  (`vcover_fails`); the instance names both (`vFrameCover_fr`), and the start has one empty frame
  (`vFrameCover_initial`);
* `live`: one alive LLVM2Lean block whose allocation has no Vellvm byte (`live_fails`). That state
  (base 4096) satisfies `AddrAgree` (`addr_ok_live_fails`), so `LiveAgree` is broken with `AddrAgree` kept;
* `place` (`PlaceInv = PlaceSize ∧ ArgvHigh`): instance `placeInv_ok` (a
  4-byte allocation at a 4-byte block); `placeSize_fails` (an 8-byte LLVM2Lean block for a 4-byte
  allocation) and `argvHigh_fails` (`argv`'s array at 4096, `addr_argv_ok`'s state);
* `nofrag` is gone on purpose (F6 stores pointers, `sir_store_ok.ll`): `LoadExamples`' `store ptr`
  run puts pointer fragments in a stack block, and the lock holds there (`lock_ptr`, from
  `PtrFragCanonRangeExamples`' checkers). A whole-`MemF6` instance at a pointer-holding memory is
  covered by the entry examples.
* `glue` (`GlueInvF6 = NullBlk ∧ NoLabelMapped`): `memF6_empty` is the instance
  (`Mem.empty`'s block 0 is `BlockMeta.null`, and the empty map maps nothing; `GlueF6NullBlkExamples`'
  `glueInv_μG` is one at a memory with a label block). Mutations, one per half: a memory with no
  null block (`glue_null_fails`, `GlueF6NullBlkExamples.memNone`) and a map onto a label block
  (`glue_label_fails`, `μL` onto `memLab`'s `allocFunc` block).
* `heap` (`HeapMalloc`): every heap block is of the `malloc` family.
  Instances `heapMalloc_empty` (in `memF6_empty`) and `heapMalloc_malloc16` (after `malloc(16)`,
  `MemHeapExamples.malloc16L`, through `HeapMalloc.malloc`); mutation `heap_fails`, an alive
  `new`-family heap block (on which LLVM2Lean's `free` is UB).

* `stackSz` (`StackSized`): every mapped stack block, alive or dead, has
  at least its allocation's Vellvm size. Instances in `memF6_empty` (nothing mapped) and
  `stackSized_dead` (a dead 4-byte stack block for a 4-byte allocation); mutation `stackSz_fails`,
  the same block with 2 bytes, which `PlaceSize` allows (`placeSize_deadStk2`: it reads alive blocks
  only).

`ActsF6 m s = ActsF4 s ∧ NofreeDefs m s` (the activation conjunct of
`AtBlockF6`/`MidBlockF6`): instance `actsF6_s1Act` (one default activation); mutation
`not_nofreeDefs_s1nf`, a `nofree` activation (`HeapCallExecExamples.s1nf`, where `free` is UB) in a
module with no `nofree` definition.

`CalleeKeep6`'s third conjunct `StackVisKept6` holds when the callee leaves the records as they were
(`stackVisKept6_refl`), fails when it leaves a visible stack block hidden (`not_stackVisKept6_hidden`),
and is the only conjunct broken there (`calleeKeep6_needs_stackVis`).

The block-position mutations are `RelF6.AtBlockF6.not_false`/`MidBlockF6.not_false`.
-/

namespace Equiv.Whole.RelF6.Examples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem BlockMeta Ptr)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance of `owned`**: `StackOwned` at the program's start (`Mem.empty`). -/
theorem stackOwned_empty : StackOwned Mem.empty := fun b k hk hs _ => by
  simp only [Mem.meta?, Mem.empty] at hk
  match b, hk with
  | 0, hk => cases hk; cases hs

/-- **Instance of `vcover`**: `VFrameCover` at the program's start (one empty frame). -/
theorem vFrameCover_initial : VFrameCover (initial_state : VState) := fun f hf p hp => by
  have : f = [] := by simpa [initial_state, empty_memory_stack, frame_empty, framesV] using hf
  subst this; cases hp

/-- A Vellvm state with one frame `fr` and allocation 5's bytes at 8 and 9. -/
def σFr (fr : List VPtr) : VState :=
  ⟨⟨Vellvm.Utils.IntMaps.add 9 (Vellvm.Semantics.MemoryBytes.poison_memory_byte, some (N.ofNat 5))
      (Vellvm.Utils.IntMaps.add 8 (Vellvm.Semantics.MemoryBytes.poison_memory_byte, some (N.ofNat 5))
        Vellvm.Utils.IntMaps.empty),
    .Singleton fr, heap_empty⟩, (initial_state : VState).state_provenance⟩

theorem σFr_read (fr : List VPtr) (a : Z) :
    read_byte_raw_mem (σFr fr).state_memory_stack.Memory_stack_memory a =
      if a = 9 ∨ a = 8 then some (Vellvm.Semantics.MemoryBytes.poison_memory_byte, some (N.ofNat 5))
      else none := by
  simp only [σFr, read_byte_raw_mem, Vellvm.Utils.IntMaps.add, Vellvm.Utils.IntMaps.empty,
    Equiv.Bridge.IM_find_add']
  have he : Vellvm.Utils.IntMaps.IM.find a (@Vellvm.Utils.IntMaps.IM.empty (Vellvm.Semantics.MemoryBytes.memory_byte ×
      Option N)) = none := Std.TreeMap.getElem?_emptyc
  by_cases h9 : (9 : Z) = a <;> by_cases h8 : (8 : Z) = a <;> simp_all
  exact ⟨fun h => h9 h.symm, fun h => h8 h.symm⟩

/-- **Instance of `vcover` at a frame with entries**: both bytes of allocation 5 are entries. -/
theorem vFrameCover_fr : VFrameCover (σFr [(8, some [N.ofNat 5]), (9, some [N.ofNat 5])]) := by
  intro f hf p hp aid haid a mb hr
  simp only [σFr, framesV, List.mem_singleton] at hf; subst hf
  rw [σFr_read] at hr
  split at hr
  · rename_i h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h.symm⟩
    · exact ⟨_, List.mem_cons_self .., h.symm⟩
  · cases hr

/-- **Mutation of `vcover`**: the frame names only byte 8 of allocation 5, and byte 9 of
allocation 5 is in memory. -/
theorem vcover_fails (μ : MemMap) (m : Mem) : ¬ MemF6 μ (σFr [(8, some [N.ofNat 5])]) m := fun h => by
  obtain ⟨p', hp', he⟩ := h.vcover _ (by simp [σFr, framesV]) (8, some [N.ofNat 5])
    (List.mem_singleton_self _) (N.ofNat 5) rfl 9 Vellvm.Semantics.MemoryBytes.poison_memory_byte
    (by rw [σFr_read]; simp)
  simp only [List.mem_singleton] at hp'; subst hp'; cases he

/-- **Instance of `heap`**: `HeapMalloc` at the program's start (block 0 is the null block, a
constant). -/
theorem heapMalloc_empty : HeapMalloc Mem.empty := fun b k fam hk hh => by
  simp only [Mem.meta?, Mem.empty] at hk
  match b, hk with
  | 0, hk => cases hk; cases hh

/-- **Instance of `heap` after `malloc`**: `malloc(16)` from the empty memory
(`MemHeapExamples.malloc16L`) makes a `.heap .malloc` block, through the preservation lemma. -/
theorem heapMalloc_malloc16 : HeapMalloc Equiv.Ops.HeapExamples.malloc16L := by
  unfold Equiv.Ops.HeapExamples.malloc16L
  cases hM : Mem.empty.malloc .malloc 16 16 true 0 with
  | error e =>
    have h0 : (Mem.empty.malloc .malloc 16 16 true 0).toBool = true := by decide +kernel
    rw [hM] at h0; cases h0
  | ok r =>
    exact heapMalloc_empty.malloc (p := r.1) (by decide) hM

/-- **Mutation of `heap`**: an alive `new`-family heap block (what `operator new` would make), on
which LLVM2Lean's `free` is UB. -/
theorem heap_fails (μ : MemMap) (σ : VState) : ¬ MemF6 μ σ (mem1 (blk (.heap .new))) := fun h => by
  have := h.heap 1 _ .new rfl rfl
  cases this

/-- **Instance**: every field of `MemF6` holds at the program's start. -/
theorem memF6_empty (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    MemF6 (MemMap.empty pad) initial_state Mem.empty :=
  MemF6.of_memF3 (memF3_empty pad hpad)
    ⟨fun _ _ _ _ _ hr _ => (by
        unfold memV at hr; rw [initial_mem_find] at hr; cases hr),
      fun _ _ _ _ _ _ _ h => (by
        simp only [Mem.byteAt, Mem.empty] at h; cases h),
      fun _ _ _ _ _ _ _ hr _ _ _ => (by
        unfold memV at hr; rw [initial_mem_find] at hr; cases hr)⟩
    (fun _ _ _ _ _ h _ => nomatch h) (fun _ _ _ h => nomatch h) stackOwned_empty vFrameCover_initial
    ⟨fun _ _ _ _ _ h _ _ => (nomatch h), fun _ _ _ _ _ h _ => (nomatch h)⟩
    ⟨GlueF6NullBlk.nullBlk_empty, fun _ _ _ h => nomatch h⟩ heapMalloc_empty
    (fun _ _ _ _ h _ _ => nomatch h)

/-- **Mutation of `glue` (`NullBlk`)**: a memory without block 0. -/
theorem glue_null_fails (μ : MemMap) (σ : VState) : ¬ MemF6 μ σ GlueF6NullBlkExamples.memNone :=
  fun h => GlueF6NullBlkExamples.not_nullBlk_memNone h.glue.1

/-- **Mutation of `glue` (`NoLabelMapped`)**: allocation 1 mapped onto a label (code) block. -/
theorem glue_label_fails (σ : VState) :
    ¬ MemF6 GlueF6NullBlkExamples.μL σ GlueF6NullBlkExamples.memLab :=
  fun h => GlueF6NullBlkExamples.not_noLabelMapped_μL h.glue.2

/-- **Instance of `lock` at a pointer-holding memory**: after `store ptr p, q` (`LoadExamples`), a
stack block holds pointer fragments and `LockF6` holds. -/
theorem lock_ptr : RelF6.LockF6 LoadExamples.μP (Equiv.Bridge.MemExamples.final LoadExamples.ptrV)
    (LoadExamples.ptrL 0 0) :=
  ⟨PtrFragCanonRangeExamples.ptrBytesOk?_sound (by decide +kernel),
    PtrFragCanonRangeExamples.fragsIn?_sound (by decide +kernel),
    PtrFragCanonRangeExamples.ptrBytesFrag_ptr⟩

/-- **Mutation of `lock`'s third conjunct (`PtrBytesFrag`)**: LLVM2Lean stores the same address
without provenance, so its bytes are `.bits` against Vellvm's `BYTE_Pointer`s (`MemRel`'s
`ByteRel.noprov` shape), and `LockF6` fails. -/
theorem lock_noprov_fails :
    ¬ RelF6.LockF6 LoadExamples.μP (Equiv.Bridge.MemExamples.final LoadExamples.ptrV)
      PtrFragCanonRangeExamples.ptrLNoprov :=
  fun h => PtrFragCanonRangeExamples.not_ptrBytesFrag_noprov h.2.2

/-- **Mutation of `lock`**: a forged wildcard-provenance Vellvm pointer byte under a stored pointer's
fragment. -/
theorem lock_fails : ¬ MemF6 LoadExamples.μP PtrRunExamples.ptrV2 (LoadExamples.ptrL 0 0) :=
  fun h => PtrFragCanonRangeExamples.not_ptrBytesOk_V2 h.lock.1

/-- The map with allocation 3 (not `argv`'s) at block 1, Vellvm base `b0`. -/
def μ3At (b0 : Int) : MemMap := MemMap.ofList [(3, 1, Z.ofInt b0)] [(3, 4)] []

/-- **Mutation of `addr`**: allocation 3 at Vellvm base 8, its block at LLVM2Lean address 4096. -/
theorem addr_fails (σ : VState) : ¬ MemF6 (μ3At 8) σ (mem1 (blk .stack)) := fun h => by
  have := h.addr 3 1 (Z.ofInt 8) _ (by unfold ArgvAid; decide) (by decide +kernel) rfl
  revert this; decide +kernel

/-- **`argv`'s allocations are outside `addr`**: allocation 1 (`argv`'s array) at Vellvm base 8,
its block at LLVM2Lean address 4096 (the oracle's choice), satisfies `AddrAgreeNoArgv` while
breaking `AddrAgree`. This is the `argc` entry's case. -/
theorem addr_argv_ok :
    AddrAgreeNoArgv (μAt 8).ι (mem1 (blk .stack)) ∧ ¬ AddrAgree (μAt 8).ι (mem1 (blk .stack)) := by
  refine ⟨fun aid b base k hA hb hk => ?_, fun h => ?_⟩
  · simp only [μAt, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · rename_i he
      exact absurd (Or.inl (by simp at he; subst he; rfl) : ArgvAid aid) hA
    · cases hb
  · have := h 1 1 (Z.ofInt 8) _ (by decide +kernel) rfl
    revert this; decide +kernel

/-- **Mutation of `owned`**: an alive stack block that no frame owns. -/
theorem owned_fails (μ : MemMap) (σ : VState) : ¬ MemF6 μ σ (mem1 (blk .stack)) := fun h => by
  obtain ⟨fr, hfr, -⟩ := h.owned 1 _ rfl rfl rfl
  simp [mem1, Mem.empty] at hfr

/-- **Mutation of `live`**: allocation 1's block is alive in LLVM2Lean, and Vellvm's memory has no
byte (so no byte of allocation 1). -/
theorem live_fails : ¬ MemF6 (μAt 4096) initial_state (mem1 (blk .stack)) := fun h => by
  obtain ⟨a, mb, hr⟩ := (h.live 1 1 (Z.ofInt 4096) (by decide +kernel)).2 ⟨_, rfl, rfl⟩
  unfold F6.vmem at hr
  rw [initial_mem_find] at hr
  cases hr

/-- **`LiveAgree` alone fails there**: at base 4096, `AddrAgree` holds. -/
theorem addr_ok_live_fails :
    AddrAgree (μAt 4096).ι (mem1 (blk .stack)) ∧
      ¬ LiveAgree (μAt 4096).ι initial_state (mem1 (blk .stack)) := by
  refine ⟨fun aid b base k hb hk => ?_, fun hl => ?_⟩
  · simp only [μAt, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      cases hk; decide +kernel
    · cases hb
  · obtain ⟨a, mb, hr⟩ := (hl 1 1 (Z.ofInt 4096) (by decide +kernel)).2 ⟨_, rfl, rfl⟩
    unfold F6.vmem at hr
    rw [initial_mem_find] at hr
    cases hr

/-! ### `CalleeKeep6`'s third conjunct, `StackVisKept6` -/

/-- **Instance of `StackVisKept6`**: a callee that leaves the records as they were. -/
theorem stackVisKept6_refl : StackVisKept6 (mem1 (blk .stack)) (mem1 (blk .stack)) :=
  StackVisKept6.refl _

/-- **Mutation of `StackVisKept6`**: a callee return that leaves the visible stack block `1`
hidden. -/
theorem not_stackVisKept6_hidden :
    ¬ StackVisKept6 (mem1 (blk .stack)) (mem1 { blk .stack with hidden := true }) := by
  intro h
  obtain ⟨k', hk', hh⟩ := h 1 (blk .stack) rfl rfl rfl
  simp only [mem1, Mem.meta?] at hk'; cases hk'; cases hh

/-- **The third conjunct is needed**: the same pair of memories keeps the address table and the
globals (`GlobsKept`: block `0` is the null record in both), so only `StackVisKept6` makes
`CalleeKeep6` fail. -/
theorem calleeKeep6_needs_stackVis (s : LLVM2Lean.IR.St) :
    (s.setMem (mem1 { blk .stack with hidden := true })).addrs.globals =
        (s.setMem (mem1 (blk .stack))).addrs.globals ∧
      Equiv.Whole.GlueF4.GlobsKept (mem1 (blk .stack)) (mem1 { blk .stack with hidden := true }) ∧
      ¬ CalleeKeep6 (s.setMem (mem1 (blk .stack))) (s.setMem (mem1 { blk .stack with hidden := true })) := by
  refine ⟨rfl, fun b k hk hg hl hh => ?_, fun h => not_stackVisKept6_hidden h.2.2⟩
  match b, hk with
  | 0, hk => exact ⟨k, hk, rfl, hl, hh⟩
  | 1, hk =>
    simp only [mem1, Mem.meta?] at hk; cases hk
    rcases hg with hg | hg <;> cases hg

/-- **Instance of `place`** at a mapped block: allocation 3 (not `argv`'s, 4 bytes) at a 4-byte
block, and no `argv` allocation mapped. -/
theorem placeInv_ok : PlaceInv (μ3At 4096) (mem1 (blk .stack)) := by
  refine ⟨fun aid b base k _ hb hk _ => ?_, fun aid b base k hA hb _ => ?_⟩
  · simp only [μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · rename_i he
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp at he; subst he
      cases hk; decide +kernel
    · cases hb
  · simp only [μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · rename_i he
      simp at he; subst he
      rcases hA with h | h <;> cases h
    · cases hb

/-- **Mutation of `place` (`PlaceSize`)**: allocation 3 has 4 bytes in Vellvm and its block 8 in
LLVM2Lean (the `pad_gap_eq.ll` shape: LLVM2Lean's padding past Vellvm's bytes). -/
theorem placeSize_fails (σ : VState) :
    ¬ MemF6 (μ3At 4096) σ (mem1 { blk .stack with size := 8 }) := fun h => by
  have := h.place.1 3 1 (Z.ofInt 4096) _ (by unfold ArgvAid; decide) (by decide +kernel) rfl rfl
  revert this; decide +kernel

/-- **Mutation of `place` (`ArgvHigh`)**: allocation 1 (`argv`'s array) at LLVM2Lean address 4096,
below `argvLow`. `addr_argv_ok` shows the same state satisfies `MemF6.addr`. -/
theorem argvHigh_fails (σ : VState) : ¬ MemF6 (μAt 8) σ (mem1 (blk .stack)) := fun h => by
  have := h.place.2 1 1 (Z.ofInt 8) _ (Or.inl rfl) (by decide +kernel) rfl
  revert this; decide +kernel

/-! ## `stackSz` -/

/-- A dead 4-byte stack block (an `alloca` whose frame has returned), `n` bytes in LLVM2Lean. -/
def deadStk (n : Nat) : BlockMeta := { blk .stack with size := n, live := .dead }

/-- **Instance of `stackSz` at a dead stack block**: allocation 3 (4 bytes in Vellvm) at a dead
4-byte stack block, the state after the `alloca`'s frame is popped (`StackSized.popFrame`). -/
theorem stackSized_dead : StackSized (μ3At 4096) (mem1 (deadStk 4)) := by
  intro aid b base k hb hk _
  simp only [μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb ⊢
  split at hb
  · rename_i he
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp at he; subst he
    cases hk; decide +kernel
  · cases hb

/-- **Mutation of `stackSz`**: the same dead stack block with 2 bytes, fewer than Vellvm's 4 (a `gep
inbounds` 3 bytes past its base is poison in LLVM2Lean and in bounds for Vellvm's logged size). -/
theorem stackSz_fails (σ : VState) : ¬ MemF6 (μ3At 4096) σ (mem1 (deadStk 2)) := fun h => by
  have := h.stackSz 3 1 (Z.ofInt 4096) _ (by decide +kernel) rfl rfl
  revert this; decide +kernel

/-- **`stackSz` is not implied by `place`**: `PlaceSize` (and `MemF3.sb`) read alive blocks only,
so the mutation's state satisfies it. -/
theorem placeSize_deadStk2 : PlaceSize (μ3At 4096) (mem1 (deadStk 2)) :=
  fun aid b base k _ hb hk hl => by
    simp only [μ3At, MemMap.ofList, PtrMap.ofList, List.find?] at hb
    split at hb
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      cases hk; cases hl
    · cases hb

/-! ## `ActsF6` -/

/-- **Instance of `ActsF6`**: `RelF4Examples.s1Act` (one activation with the default attributes,
`nofree = false`) at a module with no definition, where `NofreeDefs`' antecedent holds. -/
theorem actsF6_s1Act : ActsF6 ({} : LLVM2Lean.IR.Module) RelF4Examples.s1Act :=
  ⟨RelF4Examples.actsF4_s1Act, fun _ a ha => by
    simp only [RelF4Examples.s1Act, List.mem_singleton] at ha; subst ha; rfl⟩

/-- **Mutation of `NofreeDefs`**: a `nofree` activation (`HeapCallExecExamples.s1nf`, whose `free`
is UB in LLVM2Lean, `free_mut_ub`) at a module without a `nofree` definition. -/
theorem not_nofreeDefs_s1nf : ¬ NofreeDefs ({} : LLVM2Lean.IR.Module) Equiv.Ops.HeapCallExecExamples.s1nf :=
  fun h => by
    have := h (fun g fn hg => by simp at hg) _ (List.mem_singleton_self _)
    cases this

end Equiv.Whole.RelF6.Examples
