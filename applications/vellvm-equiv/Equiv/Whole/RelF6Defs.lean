import Equiv.Whole.F6

/-!
# The address and liveness invariants of `R_F6` (definitions)

F6's relation is `R_F6 := R_F5 ∧ AddrAgree ∧ LiveAgree`, with the oracle cursor tracked by
`RelF5Reads` at F6's machine. `R_F5` is F5's relation; `R_F6` itself is in `Whole/RelF6.lean`
(with `MemF3`'s `nofrag` and `InvF4`'s `NoFrag4` dropped, since F6 stores pointers). This file fixes
the names and shapes of the two new invariants so that the code and entry proofs can state against
them:

* `AddrAgree ι m` (`Bridge/Mem.lean`): every mapped block sits at Vellvm's address, modulo `2^64`.
* `LiveAgree ι σ m`: a mapped allocation is live in Vellvm (`F6.VLiveAid`) exactly when its block
  is `alive` in LLVM2Lean. Vellvm deletes the keys of a popped or freed allocation; LLVM2Lean marks
  the block `dead` or `freed`. With `AddrAgree` this is what lets `AddrAdmissible`'s exact form,
  stated on Vellvm's run, speak about LLVM2Lean's live ranges at each `Mem.place`.
* `ArgvAid aid`: `argv`'s two allocations, ids `1` (the array) and `2` (the string), which
  Vellvm's `build_main_args` makes before anything else (`TopLevel.lean:210`). `AddrAgreeNoArgv` is
  `AddrAgree` outside them, the form `MemF6.addr` takes: LLVM2Lean places `argv` at the oracle's
  `argvLow` (`initAns6`), not at Vellvm's `8`/`16`, so `AddrAgree` over every allocation is false at
  the `argc` entry. F6 keeps
  `argvUnused` (`x3Ok`, F6.lean's `BadPlaceInit` docstring), so no instruction reads `argv`'s address.
* `StackOwned m`: every alive stack block of LLVM2Lean is in a frame.
  F6's `LocalsLiveF6` drops F4's frame-ownership clause, so it is a field of `MemF6` instead.
* `HeapMalloc m`: every LLVM2Lean heap block is of the `malloc` family, what `free`'s step needs of
  the freed block.
* `StackSized μ m`: every mapped stack block, alive or dead, is no smaller in LLVM2Lean than its
  Vellvm allocation, what `gep` at a dangling stack base reads.
* `VFrameCover σ`: every byte of a frame entry's allocation is an entry of that frame, the frame
  analogue of `VHeapBytes`' cover; `TermStepF6.liveAgree_pop` uses it.
* `PlaceInv μ m := PlaceSize μ m ∧ ArgvHigh μ.ι m`: what LLVM2Lean's `Mem.place` needs, besides
  `AddrAgreeNoArgv` and `LiveAgree`, to put a new block at Vellvm's address
  (`PlaceF6.place_eq_vellvm`,
  for `alloca` and `malloc`). `PlaceSize`: an alive mapped block outside `argv` is no larger in
  LLVM2Lean than its Vellvm allocation, so LLVM2Lean's padding past Vellvm's bytes cannot hold the
  new block (`pad_gap_eq.ll`). `ArgvHigh`: `argv`'s blocks lie at or above `argvLow`, where
  `initAns6` puts them, above every Vellvm placement (`PlaceOk`'s fourth conjunct).
-/

namespace Equiv.Whole.RelF6

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV state_memory_stack
  Memory_stack_memory Memory_stack_frame_stack read_byte_raw_mem)

/-- **F6's address invariant** (re-export of `Bridge.AddrAgree`). -/
abbrev AddrAgree (ι : PtrMap) (m : LLVM2Lean.IR.Mem) : Prop := Equiv.Bridge.AddrAgree ι m

/-- **F6's liveness invariant**: for every mapped allocation, Vellvm liveness (some byte of the
map carries its id) agrees with LLVM2Lean's `alive` state of its block. -/
def LiveAgree (ι : PtrMap) (σ : Equiv.Bridge.VState) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base, ι.blockOf aid = some (b, base) →
    (F6.VLiveAid σ aid ↔ ∃ k, m.meta? b = some k ∧ k.live = .alive)

/-- **`argv`'s allocations**: ids `1` (the array) and `2` (the string) of Vellvm's
`build_main_args`, the first two allocations of every run. Allocation ids are never reused, so the
set is stable along the run. -/
def ArgvAid (aid : N) : Prop := aid = N.ofNat 1 ∨ aid = N.ofNat 2

/-- **F6's address invariant, outside `argv`** (`MemF6.addr`): every mapped allocation other than
`argv`'s (`ArgvAid`) sits at Vellvm's address, modulo `2^64`. The unfolded form of
`RelF6Entry.addrLive_entry_excl`'s first conclusion at `A := ArgvAid`. -/
def AddrAgreeNoArgv (ι : PtrMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, ¬ ArgvAid aid → ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.addr = BitVec.ofInt 64 base.toInt

/-- `AddrAgree` over every allocation gives the `argv`-free form. -/
theorem AddrAgreeNoArgv.of_addrAgree {ι : PtrMap} {m : LLVM2Lean.IR.Mem} (h : AddrAgree ι m) :
    AddrAgreeNoArgv ι m :=
  fun aid b base k _ hb hk => h aid b base k hb hk

/-- **The `argv`-free form is `AddrAgree` for a map without `argv`.** -/
theorem AddrAgreeNoArgv.addrAgree {ι : PtrMap} {m : LLVM2Lean.IR.Mem} (h : AddrAgreeNoArgv ι m)
    (hna : ∀ aid e, ι.blockOf aid = some e → ¬ ArgvAid aid) : AddrAgree ι m :=
  fun aid b base k hb hk => h aid b base k (hna aid _ hb) hb hk

/-- **Transport along a memory change that keeps every block's address** (e.g. `Mem.escape`, which
changes only `escaped`). -/
theorem AddrAgreeNoArgv.of_addr {ι : PtrMap} {m m' : LLVM2Lean.IR.Mem} (h : AddrAgreeNoArgv ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.addr = k'.addr) :
    AddrAgreeNoArgv ι m' := fun aid b base k' hA hb hk' => by
  obtain ⟨k, hk, he⟩ := hm b k' hk'
  rw [← he]; exact h aid b base k hA hb hk

/-- **Every alive stack block is owned by a frame** (`RelF6Live.lean`, as a field of `MemF6`):
`Mem.Wf.owned` goes only from frames to blocks,
and `LocalsLiveF6` no longer carries F4's frame-ownership clause. -/
def StackOwned (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ b k, m.meta? b = some k → k.kind = .stack → k.live = .alive → ∃ fr ∈ m.frames, b ∈ fr.blks

/-- **Every heap block is a `malloc` block**:
F6 allocates heap memory only through `malloc` (`argv` is `allocGlobal`, `alloca` a
stack block), so LLVM2Lean's `Mem.free .malloc` never meets a `.heap .new`/`.exc` block, on which it
is UB while Vellvm's `free` succeeds. `free`'s step (`HeapF6Step.free_step6`'s `hfam`) reads it. -/
def HeapMalloc (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ b k fam, m.meta? b = some k → k.kind = .heap fam → fam = .malloc

/-- **The common step**: every block of `m'` was a block of `m` of the same kind. -/
theorem HeapMalloc.of_kind {m m' : LLVM2Lean.IR.Mem} (h : HeapMalloc m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.kind = k'.kind) :
    HeapMalloc m' := fun b k' fam hb hh => by
  obtain ⟨k, hk0, he⟩ := hk b k' hb
  exact h b k fam hk0 (he.trans hh)

/-- **Every op that keeps the blocks' fixed fields** (`GlueF3.FixedKept`'s converse direction: no
new block, and a kept block keeps its kind). -/
theorem HeapMalloc.of_fixed {m m' : LLVM2Lean.IR.Mem} (h : HeapMalloc m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed) :
    HeapMalloc m' :=
  h.of_kind fun b k' hb => by
    obtain ⟨k, hk0, he⟩ := hk b k' hb
    exact ⟨k, hk0, congrArg LLVM2Lean.IR.Fixed.kind he⟩

/-- **Same metadata** (a store, a frame push, a change of the frames only). -/
theorem HeapMalloc.congr {m m' : LLVM2Lean.IR.Mem} (h : HeapMalloc m)
    (hm : ∀ b, m'.meta? b = m.meta? b) : HeapMalloc m' :=
  h.of_kind fun b k' hb => ⟨k', (hm b) ▸ hb, rfl⟩

/-- **A store** (`writeBytes`). -/
theorem HeapMalloc.writeBytes {m : LLVM2Lean.IR.Mem} (h : HeapMalloc m) (b : LLVM2Lean.IR.BlockId)
    (o : Nat) (bs : List LLVM2Lean.IR.Byte) : HeapMalloc (m.writeBytes b o bs) :=
  h.congr fun _ => rfl

/-- **A function entry** (`pushFrame`). -/
theorem HeapMalloc.pushFrame {m : LLVM2Lean.IR.Mem} (h : HeapMalloc m) : HeapMalloc m.pushFrame :=
  h.congr fun _ => rfl

/-- **A change of liveness** (`setLive`: `free`, a frame's end). -/
theorem HeapMalloc.setLive {m : LLVM2Lean.IR.Mem} (h : HeapMalloc m) (b0 : LLVM2Lean.IR.BlockId)
    (l : LLVM2Lean.IR.Live) : HeapMalloc (m.setLive b0 l) :=
  h.of_kind fun b k' hb => by
    rw [LLVM2Lean.IR.Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta] at hb
    split at hb
    · cases hk : m.meta? b with
      | none => rw [hk] at hb; cases hb
      | some k => rw [hk] at hb; cases hb; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hb, rfl⟩

/-- **`free`**: the freed block becomes `freed`, keeping its kind. -/
theorem HeapMalloc.free {m m' : LLVM2Lean.IR.Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (h : HeapMalloc m) (hF : m.free fam p = .ok m') : HeapMalloc m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-- **A function exit** (`popFrame`): the popped frame's blocks become dead, keeping their kind. -/
theorem HeapMalloc.popFrame {m m' : LLVM2Lean.IR.Mem} (h : HeapMalloc m) (hL : m.popFrame = .ok m') :
    HeapMalloc m' := by
  obtain ⟨-, -, -, -, -, hkind, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  refine h.of_kind fun b k' hb => ?_
  have := hkind b
  rw [hb] at this
  cases hk : m.meta? b with
  | none => rw [hk] at this; cases this
  | some k =>
    rw [hk] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨k, rfl, this.symm⟩

/-- **`alloca`**: the new block is a stack block. -/
theorem HeapMalloc.alloca {m m' : LLVM2Lean.IR.Mem} {size align c : Nat} {d : Bool}
    {p : LLVM2Lean.IR.Ptr} (h : HeapMalloc m) (hA : m.alloca size align d c = .ok (p, m')) :
    HeapMalloc m' := by
  obtain ⟨fr, frs, x, -, -, -, hp, rfl⟩ := LLVM2Lean.IR.Mem.alloca_eq_ok hA
  intro b k' fam hb hh
  by_cases hbn : b = m.blocks.size
  · subst hbn
    simp [LLVM2Lean.IR.Mem.meta?] at hb
    subst hb; cases hh
  · have hb0 : m.meta? b = some k' := by
      have := LLVM2Lean.IR.Mem.meta?_alloca hA (b := b) (by rw [hp]; exact hbn)
      rw [← this]; exact hb
    exact h b k' fam hb0 hh

/-- **`malloc`**: the new block is a `.heap .malloc` block (or nothing, at null). -/
theorem HeapMalloc.malloc {m m' : LLVM2Lean.IR.Mem} {size align c : Nat} {s : Bool}
    {p : LLVM2Lean.IR.Ptr} (h : HeapMalloc m) (hw : 0 < m.blocks.size)
    (hM : m.malloc .malloc size align s c = .ok (p, m')) : HeapMalloc m' := by
  by_cases hp : p = LLVM2Lean.IR.Ptr.null
  · subst hp; rw [LLVM2Lean.IR.Mem.malloc_null hM hw]; exact h
  obtain ⟨-, -, ⟨a, ha⟩, hold, -, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hM hp
  intro b k' fam hb hh
  by_cases hbp : b = p.blk
  · subst hbp; rw [ha] at hb; cases hb; cases hh; rfl
  · exact h b k' fam ((hold b hbp) ▸ hb) hh

/-- **A stack block is no smaller in LLVM2Lean than its Vellvm allocation, alive or dead**.
`MemF3.sb`
(`SizeBound`) and `PlaceSize` speak of alive blocks only; a dangling stack pointer's `gep` reads the
block's size whether it is alive or not (`blockSize?` reads the metadata), and Vellvm's
`BadInbounds` reads the logged size `μ.size aid`, so refuting `GepExcused` at a dead stack base needs
`μ.size aid ≤ k.size` there. It holds because a block's size is fixed at its `alloca`
(`n * allocSize ≥ n * storeSize`) and kept by every later step: `StackSized.of_fixed` covers each
op that keeps the blocks' fixed fields (a store, `pushFrame`/`popFrame`, `setLive`/`free`, and also
`setFrameHidden`, `setNoModRef` and `stackrestore`, which change only flags or liveness), so those
need no lemma of their own.

LLVM2Lean's byval copy blocks (`Mem.allocCopy`, `kind := .stack, copy := true`) are stack blocks as
well. They are outside `InF6`. If one is ever mapped to a Vellvm allocation, its producer must
give `StackSized.extend`'s size bound. `StackSized.alloca`'s `hmapped`
(every `μ`-mapped block has a record) comes from `MemF6`'s `AddrAgree`/`LiveAgree` at the walk's
`alloca`, as `SizeBound.alloca`'s does. -/
def StackSized (μ : MemMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.kind = .stack →
    μ.size aid ≤ k.size

/-- **Every op that keeps the blocks' fixed fields** (no new block; a kept block keeps its size and
kind): a store, a frame push or pop, a change of liveness, `free`. -/
theorem StackSized.of_fixed {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : StackSized μ m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed) :
    StackSized μ m' := fun aid b base k' hb hk' hs => by
  obtain ⟨k, hk0, he⟩ := hk b k' hk'
  have hsz : k.size = k'.size := congrArg LLVM2Lean.IR.Fixed.size he
  have hkd : k.kind = k'.kind := congrArg LLVM2Lean.IR.Fixed.kind he
  rw [← hsz]; exact h aid b base k hb hk0 (hkd.trans hs)

/-- **Same metadata** (a store, a frame push, a change of the frames only). -/
theorem StackSized.congr {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : StackSized μ m)
    (hm : ∀ b, m'.meta? b = m.meta? b) : StackSized μ m' :=
  h.of_fixed fun b k' hb => ⟨k', (hm b) ▸ hb, rfl⟩

/-- **A store** (`writeBytes`). -/
theorem StackSized.writeBytes {μ : MemMap} {m : LLVM2Lean.IR.Mem} (h : StackSized μ m)
    (b : LLVM2Lean.IR.BlockId) (o : Nat) (bs : List LLVM2Lean.IR.Byte) :
    StackSized μ (m.writeBytes b o bs) :=
  h.congr fun _ => rfl

/-- **A function entry** (`pushFrame`). -/
theorem StackSized.pushFrame {μ : MemMap} {m : LLVM2Lean.IR.Mem} (h : StackSized μ m) :
    StackSized μ m.pushFrame :=
  h.congr fun _ => rfl

/-- **A change of liveness** (`setLive`: `free`, a frame's end): size and kind are kept. -/
theorem StackSized.setLive {μ : MemMap} {m : LLVM2Lean.IR.Mem} (h : StackSized μ m)
    (b0 : LLVM2Lean.IR.BlockId) (l : LLVM2Lean.IR.Live) : StackSized μ (m.setLive b0 l) :=
  h.of_fixed fun b k' hb => by
    rw [LLVM2Lean.IR.Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta] at hb
    split at hb
    · cases hk : m.meta? b with
      | none => rw [hk] at hb; cases hb
      | some k => rw [hk] at hb; cases hb; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hb, rfl⟩

/-- **`free`**: the freed block becomes `freed`, keeping its size and kind. -/
theorem StackSized.free {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} {fam : LLVM2Lean.IR.Fam}
    {p : LLVM2Lean.IR.PPtr} (h : StackSized μ m) (hF : m.free fam p = .ok m') : StackSized μ m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-- **A function exit** (`popFrame`): the popped frame's blocks become dead with their size and kind
kept. This is the step `MemF3.sb` cannot carry, and the reason the field exists. -/
theorem StackSized.popFrame {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : StackSized μ m)
    (hL : m.popFrame = .ok m') : StackSized μ m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  refine h.of_fixed fun b k' hb => ?_
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hb
  cases hk : m.meta? b with
  | none => rw [hk] at hb; cases hb
  | some k =>
    rw [hk] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    refine ⟨k, rfl, ?_⟩
    split at hb <;> subst hb <;> rfl

/-- **A fresh block**: block `bn`, new in `m'`, mapped to a fresh allocation `aid` of `n` bytes that
is no larger than the block if it is a stack block; every other block keeps its metadata. -/
theorem StackSized.extend {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : StackSized μ m) {aid : N}
    {bn : LLVM2Lean.IR.BlockId} {addr : Z} {n : Nat}
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base))
    (hk : ∀ k, m'.meta? bn = some k → k.kind = .stack → n ≤ k.size)
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b) :
    StackSized (μ.extend aid bn addr n) m' := fun x b base k hb hk' hs => by
  simp only [MemMap.extend] at hb ⊢
  by_cases hxa : x = aid
  · subst hxa; simp at hb; obtain ⟨rfl, -⟩ := hb; simpa using hk k hk' hs
  · rw [if_neg hxa] at hb ⊢
    have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
    rw [hold b hbb] at hk'
    exact h x b base k hb hk' hs

/-- **A block with no allocation**: a new block that `μ` does not map (`malloc`'s null, a global
made before its allocation is mapped) keeps `StackSized`; every other block keeps its metadata. -/
theorem StackSized.fresh {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : StackSized μ m)
    {bn : LLVM2Lean.IR.BlockId} (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base))
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b) : StackSized μ m' := fun x b base k hb hk' hs => by
  have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
  rw [hold b hbb] at hk'
  exact h x b base k hb hk' hs

/-- **`alloca`**, at the extension `alloca_agree_ext` builds (as `SizeBound.alloca`): the new block
has `n * t.allocSize ≥ n * t.storeSize` bytes, Vellvm's size of the allocation, and every other
mapped block keeps its record. -/
theorem StackSized.alloca {μ : MemMap} {m m' : LLVM2Lean.IR.Mem}
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (h : StackSized μ m) {aid : N} (addr : Z) (n : Nat) (t : LLVM2Lean.IR.Ty)
    {al c : Nat} {d : Bool} {q : LLVM2Lean.IR.Ptr}
    (hL : m.alloca (n * t.allocSize) al d c = .ok (q, m')) :
    StackSized (μ.extend aid q.blk addr (n * t.storeSize)) m' := by
  have hfresh : m.meta? q.blk = none := (LLVM2Lean.IR.Mem.alloca_fresh hL).2.1
  refine h.extend (fun x base hx => ?_) (fun k hk _ => ?_)
    (fun b hb => LLVM2Lean.IR.Mem.meta?_alloca hL hb)
  · obtain ⟨k, hk⟩ := hmapped x _ base hx
    rw [hfresh] at hk; cases hk
  · obtain ⟨-, -, k0, hk0, hks, -⟩ := LLVMKit.MemOps.alloca_new hL
    rw [hk0] at hk; cases hk
    rw [hks]
    exact Nat.mul_le_mul_left _ (LLVM2Lean.IR.Ty.storeSize_le_allocSize (t := t))

/-- **A map extension that keeps `ι` and `size` on the mapped allocations** (`MemMap.Le`), at a
memory whose new mapped allocations satisfy the bound. -/
theorem StackSized.mono {μ μ' : MemMap} {m : LLVM2Lean.IR.Mem} (h : StackSized μ m) (hle : μ.Le μ')
    (hnew : ∀ aid b base k, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      m.meta? b = some k → k.kind = .stack → μ'.size aid ≤ k.size) :
    StackSized μ' m := fun aid b base k hb hk hs => by
  cases h0 : μ.ι.blockOf aid with
  | none => exact hnew aid b base k h0 hb hk hs
  | some e =>
    have h1 := hle.ι aid e h0
    rw [hb] at h1; cases h1
    rw [hle.size aid _ h0]
    exact h aid b base k h0 hk hs

section VCover
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Vellvm's frame cover** (the frame analogue of
`Ops.MemHeap.VHeapBytes`' cover): every byte of an allocation that a frame entry names is the
address of some entry of that frame. `TermStepF6.liveAgree_pop` needs it to see that popping a frame
frees exactly its allocations' bytes; it mentions only Vellvm's state. -/
def VFrameCover (s : VState) : Prop :=
  ∀ f ∈ framesV (Memory_stack_frame_stack (state_memory_stack s)), ∀ p ∈ f, ∀ aid,
    VPtr.aid? p = some aid → ∀ a mb,
    read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) a = some (mb, some aid) →
    ∃ p' ∈ f, p'.1 = a

end VCover

section Unnamed
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **The `unnamed` side condition, F6's single text** (`hun`): every mapped block that LLVM2Lean
marks `unnamed` is the block of an `unnamed_addr` constant global or function of `q`
(`F6.UnnamedAid`, read at the Vellvm state `st`). With it, LLVM2Lean's `unsupported` refusal of
`ptrtoint`/`icmp` (and of `puts` through an unnamed block) is `F6.BadUnnamedObs`/
`F6.BadUnnamedPuts`. Its consumers are `PtrOpStep6`'s `hun` and `callPuts6`'s `hun`, stated against
this def. The block relations carry it next to `GlueF4.ConstGlobals`
(`AtBlockF6`/`MidBlockF6`/`AtTermF6`). `PtrOpStepF6.UnnamedOk6` uses this text: one def, one
hypothesis for the glue. Re-exported by `GlueF6Step`. -/
def UnnamedOk6 (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp) (μ : MemMap)
    (st : Vellvm.Semantics.InterpretationStack.FusedS) (mem : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base, μ.ι.blockOf aid = some (b, base) → mem.unnamedAt b = true → F6.UnnamedAid q st aid

end Unnamed

/-- **F6's placement size bound** (`PlaceInv`'s first half): every alive mapped block outside
`argv` is no larger in LLVM2Lean than its Vellvm allocation (`μ.size`). `MemF3.sb` bounds it only
by `2 · μ.size aid`. It holds along F6 runs because `BadPlaceInit`/`BadPlace` exclude every global
and `alloca` whose sizes differ (D-0026), and `malloc` asks both sides for the same `n` bytes. -/
def PlaceSize (μ : MemMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, ¬ ArgvAid aid → μ.ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.live = .alive → k.size ≤ μ.size aid

/-- **`argv` is high** (`PlaceInv`'s second half): `argv`'s blocks (`ArgvAid`) lie at or above
`F6.argvLow`, where `initAns6` answers `argv`'s two reads. -/
def ArgvHigh (ι : PtrMap) (m : LLVM2Lean.IR.Mem) : Prop :=
  ∀ aid b base k, ArgvAid aid → ι.blockOf aid = some (b, base) → m.meta? b = some k →
    F6.argvLow ≤ k.addr.toNat

/-- **F6's placement invariant** (`MemF6.place`): `PlaceSize` and `ArgvHigh`. With `MemF6.addr`
and `MemF6.live` it makes every alive LLVM2Lean range disjoint from a range that `F6.PlaceOk`
admits, so `Mem.place` keeps Vellvm's address (`PlaceF6.place_eq_vellvm`). -/
def PlaceInv (μ : MemMap) (m : LLVM2Lean.IR.Mem) : Prop := PlaceSize μ m ∧ ArgvHigh μ.ι m

/-- **A step that keeps `μ` and every block's fixed fields, and makes no block alive**, keeps
`PlaceInv` (a store, `free`, a frame pop, `escape`). -/
theorem PlaceInv.of_fixed {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : PlaceInv μ m)
    (hk : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.fixed = k'.fixed ∧
      (k'.live = .alive → k.live = .alive)) :
    PlaceInv μ m' := by
  refine ⟨fun x b base k' hx hb hk' hl => ?_, fun x b base k' hx hb hk' => ?_⟩
  · obtain ⟨k, hk0, hf, hlv⟩ := hk b k' hk'
    have : k.size = k'.size := congrArg LLVM2Lean.IR.Fixed.size hf
    rw [← this]; exact h.1 x b base k hx hb hk0 (hlv hl)
  · obtain ⟨k, hk0, hf, -⟩ := hk b k' hk'
    have : k.addr = k'.addr := congrArg LLVM2Lean.IR.Fixed.addr hf
    rw [← this]; exact h.2 x b base k hx hb hk0

/-- **A frame pop keeps `PlaceInv`** (`PlaceInv.of_fixed`): it only marks the popped frame's blocks
dead. -/
theorem PlaceInv.popFrame {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : PlaceInv μ m)
    (hL : m.popFrame = .ok m') : PlaceInv μ m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  refine h.of_fixed fun b k' hk' => ?_
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hk'
  cases hk0 : m.meta? b with
  | none => rw [hk0] at hk'; cases hk'
  | some k0 =>
    rw [hk0] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k0, rfl, ?_⟩
    split at hk' <;> (subst hk'; exact ⟨rfl, fun hl => by first | cases hl | exact hl⟩)

/-- **A fresh block keeps `PlaceInv`**: block `bn`, new in `m'` with `n` bytes, mapped to a fresh
allocation `aid` outside `argv` of `n` bytes; every other block keeps its metadata. -/
theorem PlaceInv.extend {μ : MemMap} {m m' : LLVM2Lean.IR.Mem} (h : PlaceInv μ m) {aid : N}
    {bn : LLVM2Lean.IR.BlockId} {addr : Z} {n : Nat} (hna : ¬ ArgvAid aid)
    (hbm : ∀ x base, μ.ι.blockOf x ≠ some (bn, base)) (hk : ∀ k, m'.meta? bn = some k → k.size = n)
    (hold : ∀ b, b ≠ bn → m'.meta? b = m.meta? b) :
    PlaceInv (μ.extend aid bn addr n) m' := by
  refine ⟨fun x b base k hx hb hk' _ => ?_, fun x b base k hx hb hk' => ?_⟩
  · simp only [MemMap.extend] at hb ⊢
    by_cases hxa : x = aid
    · subst hxa; simp at hb; obtain ⟨rfl, -⟩ := hb; simp [hk k hk']
    · rw [if_neg hxa] at hb ⊢
      have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
      rw [hold b hbb] at hk'
      exact h.1 x b base k hx hb hk' ‹_›
  · simp only [MemMap.extend] at hb
    by_cases hxa : x = aid
    · subst hxa; exact absurd hx hna
    · rw [if_neg hxa] at hb
      have hbb : b ≠ bn := by rintro rfl; exact hbm x base hb
      rw [hold b hbb] at hk'
      exact h.2 x b base k hx hb hk'

end Equiv.Whole.RelF6
