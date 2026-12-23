import Equiv.Whole.RelF4
import Equiv.Whole.F6
import Equiv.Ops.MemF3Examples

/-!
# Vellvm memory's pointer bytes name admissible blocks (definitions)

`loadSim6`: a `load ptr` gives the new local a
pointer read from Vellvm's memory. `RelF6.LocalsLiveF6`'s (L0) and (L1) and `ArgvOnly4` for that
local have to come from somewhere, and no conjunct of `R_F6` says anything about the pointers that
memory holds. `MemPtrsLive6` is that invariant: every Vellvm memory byte's pointers have the (L0)
shape (one allocation id or the empty provenance), and every allocation id it carries is admissible
in (L1)'s sense (`AdmAid6`), with `ArgvOnly4`'s block facts for a global/const one.

* `AdmAid6 μ x mem aid`: `LocalsLiveF6`'s (L1) disjuncts at one aid, verbatim: `GlobalConstAid`,
  `HeapAid`, or a logged, mapped, visible, writable, unpadded stack block. No liveness: a dangling
  stack pointer stored in memory is a value at F6, as it is in a local.
* `mbitPtrs` / `mbPtrs`: the pointers of a Vellvm memory byte, `BYTE_Pointer`'s and each
  `BYTE_Mixed` `Bit_ptr`'s (`memory_bytes_to_pointer` reads either). The pointer analogue of
  `GlueF4.mbAids`.
* `MemPtrsByte6 μ x mem mb`: the per-byte predicate. (L0) over `mbPtrs mb`; `AdmAid6` over
  `GlueF4.mbAids mb`; and `GlobalConstAid → ` alive, visible, unpadded (`ArgvOnly4`'s conclusion,
  which `LivePtr6`'s global disjunct reads).
* `MemPtrsLive6 μ x mem`: every byte of `vmem x.st.1` whose owner is not Vellvm-only
  (`Bridge.VOnly μ.ι μ.vo`) meets `MemPtrsByte6`.

**The owner exemption.** A byte owned by a Vellvm-only allocation is exempt, as in
`Bridge.MemRel.bytesV`. Such a block has no LLVM2Lean counterpart, so no F6 load reads it: a
related pointer needs `μ.ι`, and `VOnly` says `μ.ι.blockOf aid = none`. Without the exemption the
invariant is false at the entry of `i32 @main()`: `build_main_args` puts `argv`'s array (allocation
1) and its string (allocation 2) in Vellvm's memory as Vellvm-only blocks
(`MemInvInitF4A.entry_a4`, `MemInvInitMain.push_vonly`), and `@main`'s varargs block, also
Vellvm-only (`MemInvInitMain.main_varargs_F3`), holds the pointer `(8, some [1])`, and `argv`'s
array holds `(16, some [2])` (`MemPtrsEntryF6.entry_ptrBytes_argv`). Those pointers name unmapped
allocations, so no `AdmAid6` disjunct holds for them. For `i32 @main(i32, ptr)`, `argv`'s blocks are
mapped global blocks (`RelF6EntryProof`'s `hgl`), and their pointer bytes are covered by the first
disjunct.

**Which allocations can be Vellvm-only along `Reach6`.** `vo` grows only through
`Ops.MemInvVOnly.addVo`, which is used by `alloca_vonly_global` (`build_main_args`'s `argv` blocks,
and the function declaration/definition slots of `build_global_environment`) and by `push_vonly`
(`@main`'s varargs block), all at the entry (`MemInvInitF4A`, `MemInvInitMain`, `MemEntryMain`).
No step adds to `vo`: an `alloca`, `malloc` or call frame allocates a fresh mapped allocation
(`fresh_not_vonly`), and `MemMap.Le.vo` keeps the set along the run. So the exempt owners are
exactly: `argv`'s array and string for `i32 @main()`, the function slots (pointer-sized global
blocks), and `@main`'s varargs block. Every block that an F6 instruction can address is mapped, so
the exemption never hides a byte that a related load reads.

`MemPtrsLive6 μ x mem` is the 7th conjunct of `RelF6.LiveF6`, read at every position `R_F6`
relates (so over reached states only; the satisfiability rule). The same definitions are used for
the conjunct and its producers. Preservation uses
`F6MemTyping.memKeepsBytes_step` and the entry facts. The consumer lemma
to `WalkOkF6.LivePtr6` lives next to `loadSim6`, which is where `LivePtr6` is.

Rule 6 (`§3`), at the byte level, on `MemF3Examples.mem1` with allocation 3 at block 1:
* instance `memPtrsByte6_heap`: a `BYTE_Pointer` to a logged `malloc` block (`f6-heapx/heapx_slot.ll`:
  the callee's `malloc` result stored in `@main`'s slot) meets `MemPtrsByte6` by `HeapAid`;
* instance `memPtrsByte6_deadStack`: a pointer to a dead, logged stack block (a dangling stack pointer
  stored in memory) meets it by the stack disjunct;
* mutation `not_memPtrsByte6_unlogged`: the same heap byte with no log entry fails (no disjunct);
* mutation `not_memPtrsByte6_twoAids`: a pointer whose provenance names two allocations fails (L0);
* mutation `not_memPtrsByte6_hiddenGlobal`: a pointer to a hidden `global` block fails the
  `GlobalConstAid` block facts.

and, at the level of `MemPtrsLive6`, on a one-byte Vellvm memory (`memB`):
* instance `memPtrsLive6_vonly_owner`: `@main`'s varargs byte `(8, some [1])`, owned by a Vellvm-only
  block, is exempt; mutation `not_memPtrsLive6_vonly_owner_mapped`: the same byte owned by a mapped
  block fails (allocation 1 is unmapped);
* instance `memPtrsLive6_freedHeap`: a pointer to a freed, logged, mapped heap block holds
  (`HeapAid` has no liveness); mutation `not_memPtrsLive6_freedHeap_unmapped`: the same byte with an
  unmapped pointee fails;
* satisfiability at the real entry of `i32 @main()` (condition (a)) is the statement
  `memPtrsLive6_entry0_stmt`, discharged with `MemPtrsEntryF6.entry_ptrBytes_argv`.
-/

namespace Equiv.Whole.MemPtrsF6Defs

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (MemMap VPtr)
open Equiv.Whole.RelF4 (GlobalConstAid HeapAid)
open Equiv.Whole.RunHypF3 (VPos LogE)
open Equiv.Whole.GlueF4 (mbAids)
open Equiv.Whole.F6 (vmem)
open LLVM2Lean.IR (Mem BlockMeta)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. Definitions -/

/-- **An admissible allocation id**: `RelF6.LocalsLiveF6`'s (L1) disjuncts at `aid`, verbatim. -/
def AdmAid6 (μ : MemMap) (x : VPos) (mem : Mem) (aid : N) : Prop :=
  GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false

/-- The pointers of a list of Vellvm memory bits (its `Bit_ptr`s). -/
def mbitPtrs : List memory_bit → List VPtr
  | [] => []
  | Bit_ptr p _ :: bs => p :: mbitPtrs bs
  | _ :: bs => mbitPtrs bs

/-- **The pointers of a Vellvm memory byte**: `BYTE_Pointer`'s, or each `Bit_ptr` of a
`BYTE_Mixed` (`GlueF4.mbAids`'s pointer analogue). -/
def mbPtrs : dvalue_bv 8 → List VPtr
  | BYTE_Pointer p _ => [p]
  | BYTE_I _ => []
  | BYTE_Mixed bits => mbitPtrs bits

/-- **(L0) at one stored pointer**: `RelF6.LeafProv6`'s two arms, restated here
because `RelF6` imports this file (`RelF6.memLeafProv6_eq` identifies them). At the default
`wild := false` a stored pointer has one allocation id or the empty provenance. At
`wild := true` it may also have Vellvm's wildcard provenance `p.2 = none`: an `inttoptr` result
stored to memory, whose bytes `MemRel` relates to LLVM2Lean's data bits (`ByteRel.noprov`). A
`load ptr` of it gives a local the `LeafProv6 true` leaf `p.2 = none`. Reducible, like `LeafProv6`,
so at `false` it unfolds to F4's clause and `.inl`/`.inr`/`rcases` work unchanged. -/
@[reducible] def MemLeafProv6 : Bool → VPtr → Prop
  | false, p => (∃ aid, p.2 = some [aid]) ∨ p.2 = some []
  | true, p => (∃ aid, p.2 = some [aid]) ∨ p.2 = some [] ∨ p.2 = none

/-- `MemLeafProv6` is monotone in `wild`. -/
theorem MemLeafProv6.weaken {p : VPtr} (h : MemLeafProv6 false p) : MemLeafProv6 true p := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **The per-byte predicate**: (L0) over the byte's pointers (`MemLeafProv6 wild`), (L1)
(`AdmAid6`) over its allocation ids, and `ArgvOnly4`'s block facts (alive, visible, unpadded) for a
global/const one. A wildcard pointer carries no allocation id (`VPtr.aid?`), so at `wild := true`
the extra (L0) disjunct adds no (L1) obligation. -/
def MemPtrsByte6 (μ : MemMap) (x : VPos) (mem : Mem) (mb : memory_byte) (wild : Bool := false) :
    Prop :=
  (∀ p ∈ mbPtrs mb, MemLeafProv6 wild p) ∧
  ∀ aid ∈ mbAids mb, AdmAid6 μ x mem aid ∧
    (GlobalConstAid μ mem aid →
      ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
        k.hidden = false ∧ ∀ o, μ.pad b o = false)

/-- **Vellvm memory's pointer bytes name admissible blocks**: every byte of
`x`'s Vellvm memory whose owner is not Vellvm-only meets `MemPtrsByte6`. The 7th conjunct of
`RelF6.LiveF6`. At `wild := true` a byte's pointers may have the wildcard provenance
(`MemLeafProv6 true`); at the default `wild := false` it is `MemLeafProv6 false`. -/
def MemPtrsLive6 (μ : MemMap) (x : VPos) (mem : Mem) (wild : Bool := false) : Prop :=
  ∀ (a : Z) (mb : memory_byte) (o : Option N), read_byte_raw_mem (vmem x.st.1) a = some (mb, o) →
    (∀ k, o = some k → ¬ Equiv.Bridge.VOnly μ.ι μ.vo k) → MemPtrsByte6 μ x mem mb wild

/-! ## 2. Basic facts -/

/-- A byte with no pointer and no allocation id (e.g. `BYTE_I`) meets the predicate. -/
theorem memPtrsByte6_int (μ : MemMap) (x : VPos) (mem : Mem) {mb : memory_byte} {wild : Bool}
    (hp : mbPtrs mb = []) (ha : mbAids mb = []) : MemPtrsByte6 μ x mem mb wild :=
  ⟨fun _ h => (by rw [hp] at h; cases h), fun _ h => by (rw [ha] at h; cases h)⟩

/-- `MemPtrsLive6` read at one byte whose owner is not Vellvm-only. -/
theorem MemPtrsLive6.byte {μ : MemMap} {x : VPos} {mem : Mem} {wild : Bool}
    (h : MemPtrsLive6 μ x mem wild) {a : Z}
    {mb : memory_byte} {o : Option N} (hr : read_byte_raw_mem (vmem x.st.1) a = some (mb, o))
    (hn : ∀ k, o = some k → ¬ Equiv.Bridge.VOnly μ.ι μ.vo k) :
    MemPtrsByte6 μ x mem mb wild :=
  h a mb o hr hn

/-- `MemPtrsByte6` is monotone in `wild` (`MemLeafProv6.weaken` on (L0)). -/
theorem MemPtrsByte6.weaken {μ : MemMap} {x : VPos} {mem : Mem} {mb : memory_byte}
    (h : MemPtrsByte6 μ x mem mb) : MemPtrsByte6 μ x mem mb true :=
  ⟨fun p hp => MemLeafProv6.weaken (h.1 p hp), h.2⟩

/-- **`MemPtrsLive6` is monotone in `wild`**: pointwise `MemPtrsByte6.weaken`. -/
theorem MemPtrsLive6.weaken {μ : MemMap} {x : VPos} {mem : Mem} (h : MemPtrsLive6 μ x mem) :
    MemPtrsLive6 μ x mem true :=
  fun a mb o hr hn => (h a mb o hr hn).weaken

/-- `MemPtrsLive6` depends on `x` only through its Vellvm memory and its log. -/
theorem MemPtrsLive6.congr {μ : MemMap} {x y : VPos} {mem : Mem} {wild : Bool}
    (hm : vmem y.st.1 = vmem x.st.1) (hl : y.log = x.log) (h : MemPtrsLive6 μ x mem wild) :
    MemPtrsLive6 μ y mem wild := by
  intro a mb o hr hn
  rw [hm] at hr
  obtain ⟨h0, h1⟩ := h a mb o hr hn
  refine ⟨h0, fun aid ha => ?_⟩
  obtain ⟨hA, hG⟩ := h1 aid ha
  refine ⟨?_, hG⟩
  rcases hA with hA | ⟨b, r, k, fam, hb, hk, hkd, hp, hlog⟩ | ⟨le, b, k, hlog, hrest⟩
  · exact .inl hA
  · exact .inr (.inl ⟨b, r, k, fam, hb, hk, hkd, hp, by rw [hl]; exact hlog⟩)
  · exact .inr (.inr ⟨le, b, k, by rw [hl]; exact hlog, hrest⟩)

/-- `MemPtrsLive6` reads LLVM2Lean's memory only through `meta?`: a memory with the same records
(e.g. after `Mem.pushFrame`) keeps it. -/
theorem MemPtrsLive6.of_meta {μ : MemMap} {x : VPos} {mem mem' : Mem} {wild : Bool}
    (hm : ∀ b, mem'.meta? b = mem.meta? b) (h : MemPtrsLive6 μ x mem wild) :
    MemPtrsLive6 μ x mem' wild := by
  intro a mb o hr hn
  obtain ⟨h0, h1⟩ := h a mb o hr hn
  refine ⟨h0, fun aid ha => ?_⟩
  obtain ⟨hA, hG⟩ := h1 aid ha
  refine ⟨?_, fun ⟨b, r, k, hb, hk, hkd⟩ => ?_⟩
  · rcases hA with ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, hb, hk, hrest⟩ | ⟨le, b, k, hlog, hb, hk, hrest⟩
    · exact .inl ⟨b, r, k, hb, by rw [hm]; exact hk, hkd⟩
    · exact .inr (.inl ⟨b, r, k, fam, hb, by rw [hm]; exact hk, hrest⟩)
    · exact .inr (.inr ⟨le, b, k, hlog, hb, by rw [hm]; exact hk, hrest⟩)
  · obtain ⟨b', r', k', hb', hk', hrest⟩ := hG ⟨b, r, k, hb, by rw [← hm]; exact hk, hkd⟩
    exact ⟨b', r', k', hb', by rw [hm]; exact hk', hrest⟩

/-! ## 3. Rule 6 (byte level) -/

open Equiv.Ops.MemF3Examples (blk mem1)

/-- Allocation 3 at block 1, Vellvm base 0. -/
def μH : MemMap := Equiv.Bridge.MemMap.ofList [(3, 1, Z.ofInt 0)] [(3, 4)] []

theorem blockOf_μH : μH.ι.blockOf 3 = some (1, Z.ofInt 0) := by decide +kernel

/-- `heapx_slot.ll`'s stored byte: fragment 0 of the pointer to allocation 3. -/
def byteH : memory_byte := BYTE_Pointer ((Z.ofInt 0, some [3]) : VPtr) 0

theorem mbAids_byteH : mbAids byteH = [3] := rfl

/-- **Instance** (`f6-heapx/heapx_slot.ll`): a pointer byte to a logged `malloc` block meets
`MemPtrsByte6` by `HeapAid`. -/
theorem memPtrsByte6_heap (x : VPos) (le : LogE) (hx : x.log 3 = some le) :
    MemPtrsByte6 μH x (mem1 (blk (.heap .malloc))) byteH := by
  refine ⟨fun p hp => ?_, fun aid ha => ?_⟩
  · simp only [byteH, mbPtrs, List.mem_singleton] at hp; subst hp
    exact .inl ⟨3, rfl⟩
  · rw [mbAids_byteH, List.mem_singleton] at ha; subst ha
    refine ⟨.inr (.inl ⟨1, Z.ofInt 0, blk (.heap .malloc), .malloc, blockOf_μH, rfl, rfl,
      fun _ => rfl, by rw [hx]; rfl⟩), fun ⟨b, r, k, hb, hk, hkd⟩ => ?_⟩
    rw [blockOf_μH] at hb; cases hb
    simp only [mem1, Mem.meta?] at hk; cases hk
    rcases hkd with h | h <;> cases h

/-- The dead stack block (a returned callee's `alloca`). -/
def kDead : BlockMeta := { blk .stack with live := .dead }

/-- **Instance**: a dangling stack pointer stored in memory meets `MemPtrsByte6` (no liveness). -/
theorem memPtrsByte6_deadStack (x : VPos) (sz al : N) (hx : x.log 3 = some ⟨Z.ofInt 0, sz, al⟩) :
    MemPtrsByte6 μH x (mem1 kDead) byteH := by
  refine ⟨fun p hp => ?_, fun aid ha => ?_⟩
  · simp only [byteH, mbPtrs, List.mem_singleton] at hp; subst hp
    exact .inl ⟨3, rfl⟩
  · rw [mbAids_byteH, List.mem_singleton] at ha; subst ha
    refine ⟨.inr (.inr ⟨_, 1, kDead, hx, blockOf_μH, rfl, rfl, rfl, rfl, fun _ => rfl⟩),
      fun ⟨b, r, k, hb, hk, hkd⟩ => ?_⟩
    rw [blockOf_μH] at hb; cases hb
    simp only [mem1, Mem.meta?] at hk; cases hk
    rcases hkd with h | h <;> cases h

/-- **Mutation**: the heap byte with no log entry for allocation 3 fails (`HeapAid` asks
`(x.log 3).isSome`, and the block is neither global nor stack). -/
theorem not_memPtrsByte6_unlogged (x : VPos) (hx : x.log 3 = none) :
    ¬ MemPtrsByte6 μH x (mem1 (blk (.heap .malloc))) byteH := by
  intro h
  rcases (h.2 3 (by rw [mbAids_byteH]; exact List.mem_singleton_self _)).1 with
      ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, -, -, -, -, hlog⟩ | ⟨le, b, k, hlog, -⟩
  · rw [blockOf_μH] at hb; cases hb
    simp only [mem1, Mem.meta?] at hk; cases hk
    rcases hkd with h | h <;> cases h
  · rw [hx] at hlog; cases hlog
  · rw [hx] at hlog; cases hlog

/-- A pointer byte whose provenance names two allocations. -/
def byte2 : memory_byte := BYTE_Pointer ((Z.ofInt 0, some [3, 3]) : VPtr) 0

/-- **Mutation** ((L0)): a pointer byte with a two-allocation provenance fails, whatever the blocks. -/
theorem not_memPtrsByte6_twoAids (μ : MemMap) (x : VPos) (mem : Mem) :
    ¬ MemPtrsByte6 μ x mem byte2 := by
  intro h
  rcases h.1 _ (List.mem_singleton_self _) with ⟨aid, ha⟩ | ha
  · cases ha
  · cases ha

/-- An `inttoptr` result stored to memory: byte 0 of `(16, none)`, Vellvm's wildcard provenance. -/
def byteW : memory_byte := BYTE_Pointer ((Z.ofInt 16, none) : VPtr) 0

/-- **Instance** (`wild := true`): a stored wildcard pointer byte meets
`MemPtrsByte6 … true`, at any position and memory (it carries no allocation id). -/
theorem memPtrsByte6_wild (μ : MemMap) (x : VPos) (mem : Mem) : MemPtrsByte6 μ x mem byteW true := by
  refine ⟨fun p hp => ?_, fun aid ha => ?_⟩
  · simp only [byteW, mbPtrs, List.mem_singleton] at hp; subst hp
    exact .inr (.inr rfl)
  · simp [byteW, mbAids, Equiv.Bridge.VPtr.aid?] at ha

/-- **Mutation** (`wild := false`): the same byte fails F6a's (L0), so the flag is not vacuous. -/
theorem not_memPtrsByte6_wild_false (μ : MemMap) (x : VPos) (mem : Mem) :
    ¬ MemPtrsByte6 μ x mem byteW := by
  intro h
  rcases h.1 _ (List.mem_singleton_self _) with ⟨aid, ha⟩ | ha
  · cases ha
  · cases ha

/-- **Mutation** (`wild := true`): a two-allocation provenance still fails. -/
theorem not_memPtrsByte6_twoAids_wild (μ : MemMap) (x : VPos) (mem : Mem) :
    ¬ MemPtrsByte6 μ x mem byte2 true := by
  intro h
  rcases h.1 _ (List.mem_singleton_self _) with ⟨aid, ha⟩ | ha | ha
  · cases ha
  · cases ha
  · cases ha

/-- A hidden `global` block. -/
def kHidG : BlockMeta := { blk .global with hidden := true }

/-- **Mutation** (`ArgvOnly4`'s block facts): a pointer byte to a hidden `global` block is
`AdmAid6` (by `GlobalConstAid`) but fails the global block facts. -/
theorem not_memPtrsByte6_hiddenGlobal (x : VPos) :
    ¬ MemPtrsByte6 μH x (mem1 kHidG) byteH := by
  intro h
  have hA := h.2 3 (by rw [mbAids_byteH]; exact List.mem_singleton_self _)
  obtain ⟨b, r, k, hb, hk, -, hh, -⟩ :=
    hA.2 ⟨1, Z.ofInt 0, kHidG, blockOf_μH, rfl, .inl rfl⟩
  rw [blockOf_μH] at hb; cases hb
  simp only [mem1, Mem.meta?] at hk; cases hk
  cases hh

/-! ## 4. Rule 6 (memory level): the owner exemption and freed heap blocks -/

section MemLevel

/-- Allocation 3 (`@main`'s slot) at block 1, Vellvm base 4096; allocation 4 (a `malloc` block) at
block 2, base 8192. -/
def μx : MemMap := Equiv.Bridge.MemMap.ofList [(3, 1, Z.ofInt 4096), (4, 2, Z.ofInt 8192)]
  [(3, 8), (4, 8)] []

/-- Block 1 a stack block, block 2 a `malloc` block in state `lv`. -/
def memx (lv : LLVM2Lean.IR.Live) : Mem :=
  { Mem.empty with
    blocks := #[BlockMeta.null, blk .stack, { blk (.heap .malloc) with live := lv }]
    frames := [{ blks := [1], usedAt := 0 }] }

/-- Vellvm's memory with one byte at 4096, owned by `o`. -/
def memB (mb : memory_byte) (o : Option N) : memory :=
  Vellvm.Utils.IntMaps.IM.add (Z.ofInt 4096) (mb, o) memory_empty

/-- `x0` with Vellvm's memory `M` and log `L`. -/
def withMem (x0 : VPos) (M : memory) (L : N → Option LogE) : VPos :=
  ⟨x0.top, x0.callers,
    (mkState (mkMemoryStack M (state_memory_stack x0.st.1).Memory_stack_frame_stack
      (state_memory_stack x0.st.1).Memory_stack_heap) x0.st.1.state_provenance, x0.st.2), L⟩

/-- The log: the slot (allocation 3) and the `malloc` block (allocation 4). -/
def logx : N → Option LogE := fun aid =>
  if aid = 3 then some ⟨Z.ofInt 4096, 8, 8⟩ else if aid = 4 then some ⟨Z.ofInt 8192, 8, 8⟩ else none

theorem read_memB (mb : memory_byte) (o : Option N) (a : Z) (mb' : memory_byte) (o' : Option N)
    (h : read_byte_raw_mem (memB mb o) a = some (mb', o')) : mb' = mb ∧ o' = o := by
  simp only [memB, read_byte_raw_mem, memory_empty, Vellvm.Utils.IntMaps.empty,
    Equiv.Bridge.IM_find_add', Equiv.Sim.IM_find_empty] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem read_memB_self (mb : memory_byte) (o : Option N) :
    read_byte_raw_mem (memB mb o) (Z.ofInt 4096) = some (mb, o) := by
  simp [memB, read_byte_raw_mem, Equiv.Bridge.IM_find_add']

theorem vmem_withMem (x0 : VPos) (M : memory) (L : N → Option LogE) :
    vmem (withMem x0 M L).st.1 = M := rfl

/-- No disjunct of `AdmAid6` holds for an allocation that `μ` does not map. -/
theorem not_admAid6_unmapped {μ : MemMap} {x : VPos} {mem : Mem} {aid : N}
    (h : μ.ι.blockOf aid = none) : ¬ AdmAid6 μ x mem aid := by
  rintro (⟨b, r, k, hb, -⟩ | ⟨b, r, k, fam, hb, -⟩ | ⟨le, b, k, -, hb, -⟩) <;> rw [h] at hb <;> cases hb

/-- `μx` with allocations 1 and 6 Vellvm-only (`i32 @main()`'s `argv` array and varargs block). -/
def μv : MemMap := { μx with vo := fun aid => aid == 1 || aid == 6 }

/-- A byte owned by allocation 3 (the mapped slot) is not Vellvm-only-owned. -/
theorem owner3_not_vonly (μ : MemMap) (h3 : μ.ι.blockOf 3 = some (1, Z.ofInt 4096)) :
    ∀ k, (some 3 : Option N) = some k → ¬ Equiv.Bridge.VOnly μ.ι μ.vo k := by
  intro k hk hv
  obtain rfl := Option.some.inj hk.symm
  rw [hv.2] at h3; cases h3

/-- **Instance of the owner exemption**: `@main`'s varargs block (allocation 6, Vellvm-only) holds
byte 0 of `argv`'s array pointer `(8, some [1])`, which names an unmapped allocation. The byte is
exempt. -/
theorem memPtrsLive6_vonly_owner (x0 : VPos) :
    MemPtrsLive6 μv (withMem x0 (memB (BYTE_Pointer ((Z.ofInt 8, some [1]) : VPtr) 0) (some 6)) logx)
      (memx .alive) := by
  intro a mb o hr hn
  rw [vmem_withMem] at hr
  obtain ⟨rfl, rfl⟩ := read_memB _ _ _ _ _ hr
  exact absurd ⟨rfl, by decide +kernel⟩ (hn 6 rfl)

/-- **Mutation of the owner exemption**: the same byte owned by the mapped slot (allocation 3)
breaks the invariant: allocation 1 is unmapped, so it is not `AdmAid6`. -/
theorem not_memPtrsLive6_vonly_owner_mapped (x0 : VPos) :
    ¬ MemPtrsLive6 μv (withMem x0 (memB (BYTE_Pointer ((Z.ofInt 8, some [1]) : VPtr) 0) (some 3)) logx)
      (memx .alive) := by
  intro h
  have := ((h (Z.ofInt 4096) _ _ (by rw [vmem_withMem]; exact read_memB_self _ _)
    (owner3_not_vonly μv (by decide +kernel))).2 1 (List.mem_singleton_self _)).1
  exact not_admAid6_unmapped (by decide +kernel) this

/-- **Instance (freed heap)**: the slot holds a pointer into a `malloc` block that `free` has
released. The block is still logged and mapped, and `HeapAid` reads no liveness, so the invariant
holds: a dangling heap pointer stored in memory is a value at F6. -/
theorem memPtrsLive6_freedHeap (x0 : VPos) :
    MemPtrsLive6 μx (withMem x0 (memB (BYTE_Pointer ((Z.ofInt 8192, some [4]) : VPtr) 0) (some 3)) logx)
      (memx .freed) := by
  intro a mb o hr _
  rw [vmem_withMem] at hr
  obtain ⟨rfl, rfl⟩ := read_memB _ _ _ _ _ hr
  have hb4 : μx.ι.blockOf 4 = some (2, Z.ofInt 8192) := by decide +kernel
  refine ⟨fun p hp => ?_, fun aid ha => ?_⟩
  · simp only [mbPtrs, List.mem_singleton] at hp; subst hp; exact .inl ⟨4, rfl⟩
  · simp only [mbAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at ha; subst ha
    refine ⟨.inr (.inl ⟨2, Z.ofInt 8192, _, .malloc, hb4, rfl, rfl, fun _ => rfl, rfl⟩),
      fun ⟨b, r, k, hb, hk, hkd⟩ => ?_⟩
    rw [hb4] at hb; cases hb
    cases hk; rcases hkd with h | h <;> cases h

/-- **Mutation (freed heap)**: the same byte pointing to allocation 5, which `μx` does not map,
fails. -/
theorem not_memPtrsLive6_freedHeap_unmapped (x0 : VPos) :
    ¬ MemPtrsLive6 μx (withMem x0 (memB (BYTE_Pointer ((Z.ofInt 8192, some [5]) : VPtr) 0) (some 3)) logx)
      (memx .freed) := by
  intro h
  have := ((h (Z.ofInt 4096) _ _ (by rw [vmem_withMem]; exact read_memB_self _ _)
    (owner3_not_vonly μx (by decide +kernel))).2 5 (List.mem_singleton_self _)).1
  exact not_admAid6_unmapped (by decide +kernel) this

end MemLevel

/-! ## 5. Satisfiability at `@main`'s real entry (root's condition (a)) -/

section Entry

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.InterpretationStack (FusedS)

/-- **`MemPtrsLive6` holds at the entry of `i32 @main()`** (statement).
Premises: the module facts and pin that
  `MemPtrsEntryF6.entry_ptrBytes_argv` takes (`ModF4`, no block addresses, `VMainEntry`, `PinF4`),
`@main` without parameters, and the entry memory map `μ0` that `R_F6_main_entry0` receives, with
`argv`'s array and string (allocations 1 and 2) and `@main`'s varargs block Vellvm-only
(`MemInvInitF4A.entry_a4`, `MemInvInitMain.push_vonly`). Then `entry_ptrBytes_argv` leaves only the
pointer bytes `(8, some [1])` (owned by the varargs block) and `(16, some [2])` (owned by
allocation 1), both exempt by their owner. -/
def memPtrsLive6_entry0_stmt : Prop :=
  ∀ (q : mcfg dtyp) (m : LLVM2Lean.IR.Module) (F : Equiv.Whole.RunHypF3.FTab) (fv : dvalue)
    (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : VPos) (μ0 : MemMap) (mem : Mem),
    Equiv.Ops.MemInvInitF4.ModF4 q m → mcfg_block_addresses q = [] →
    Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0 → Equiv.Whole.GlueF4.PinF4 q F s0 a →
    (∀ df ∈ q.m_definitions, dc_name (df_prototype df) = Name (string.ofString "main") →
      df_args df = []) →
    Equiv.Bridge.VOnly μ0.ι μ0.vo 1 → Equiv.Bridge.VOnly μ0.ι μ0.vo 2 →
    (∀ va aid, x0.top.va = some va → VPtr.aid? va = some aid → Equiv.Bridge.VOnly μ0.ι μ0.vo aid) →
    MemPtrsLive6 μ0 x0 mem

end Entry

end Equiv.Whole.MemPtrsF6Defs
