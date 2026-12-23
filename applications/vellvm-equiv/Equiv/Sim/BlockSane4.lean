import Equiv.Bridge.Mem

/-!
# `BlockSane4`: the mapped blocks of F4 are aligned and heap blocks are visible

The memory facts `memIntr_sim4_rest` needs that no other F4 invariant gives. For every allocation
`aid` that `μ` maps to a block `b` with record `k`:
* (a) `0 < k.align`. LLVM2Lean's `Mem.alloc` records the requested alignment (it places at
  `max align 1`), so `align = 0` would make every `alignsAt` false (`BlockExcused`'s alignment
  disjunct) while Vellvm checks nothing. In F4 every block is allocated with a positive alignment:
  `alloca` with `alignOr t a ≥ 1` (`GlueF3.StackAlignPos`), `malloc` with 16, a global with
  `Global.blockAlign`, `argv`'s blocks with 8, functions with 1.
* (b) a heap block is not `hidden`. Only a `tail` call hides blocks (`Mem.setFrameHidden`), and it
  hides the caller's frame (stack blocks), never a heap block.
* (c) a heap block is a `malloc` block (`Fam.malloc`), the same shape as F6's `RelF6.HeapMalloc`
  (`RelF6Defs.lean:96`). `IR/Memory/Mem.lean:218-226` makes `BlockMeta.readOnly` true on
  `.heap .libRO` (strerror's buffer, `Sem/Libc/LibState.lean:277`), and its families also include
  `lib` (the `errno` object of another thread, `Kind.errnoKind`, `Sem/State.lean:1889`), `new*` and
  `exc`. F4 allocates heap memory only through `malloc`/`calloc`/`realloc` (`AllocaNew4`'s new blocks
  are stack or `.heap .malloc`), so no mapped heap block has another family; (c) refutes
  `BlockExcused`'s read-only disjunct at a heap block (`MemIntrRest4.not_rest_access`,
  `RelF4Walk.access_bad_heap`'s callers).

It reads `μ` and LLVM2Lean's memory only (no Vellvm state, no program), so it is a conjunct of
`RelF4.InvF4`. F3/F3fr are unchanged: nothing F3 states reads it.
-/

namespace Equiv.Sim.BlockSane4

open Equiv.Bridge (MemMap)

/-- **F4's mapped blocks are sane**: every block `μ` maps has a positive
alignment, and a heap block is not hidden and is a `malloc` block. -/
def BlockSane4 (μ : MemMap) (mem : LLVM2Lean.IR.Mem) : Prop :=
  ∀ (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      0 < k.align ∧ (∀ fam, k.kind = .heap fam → k.hidden = false) ∧
        (∀ fam, k.kind = .heap fam → fam = .malloc)

/-- The alignment clause at a block. -/
theorem BlockSane4.align_pos {μ : MemMap} {mem : LLVM2Lean.IR.Mem} (h : BlockSane4 μ mem)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k) : 0 < k.align :=
  (h aid b base k hb hk).1

/-- The visibility clause at a heap block. -/
theorem BlockSane4.heap_visible {μ : MemMap} {mem : LLVM2Lean.IR.Mem} (h : BlockSane4 μ mem)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {fam : LLVM2Lean.IR.Fam}
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k) (hf : k.kind = .heap fam) :
    k.hidden = false :=
  (h aid b base k hb hk).2.1 fam hf

/-- The family clause at a heap block: it is a `malloc` block. -/
theorem BlockSane4.heap_malloc {μ : MemMap} {mem : LLVM2Lean.IR.Mem} (h : BlockSane4 μ mem)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {fam : LLVM2Lean.IR.Fam}
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k) (hf : k.kind = .heap fam) :
    fam = .malloc :=
  (h aid b base k hb hk).2.2 fam hf

/-- A mapped block is not a heap block of the C library's read-only family (`Fam.libRO`). -/
theorem BlockSane4.not_libRO {μ : MemMap} {mem : LLVM2Lean.IR.Mem} (h : BlockSane4 μ mem)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hb : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k) :
    k.kind ≠ .heap .libRO :=
  fun hf => by cases h.heap_malloc hb hk hf

/-- **Preservation by a step that keeps the old records' fixed fields and visibility of heap
blocks, and gives every newly mapped block a sane record.** The form every F4 step discharges:
`μ ≤ μ'`, old blocks keep `align` and kind, a heap block's `hidden` is kept, and the blocks `μ'`
maps that `μ` did not are sane (positive alignment; a heap block visible and of family `malloc`). -/
theorem BlockSane4.step {μ μ' : MemMap} {mem mem' : LLVM2Lean.IR.Mem} (h : BlockSane4 μ mem)
    (hold : ∀ aid b base k', μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k' →
      (∃ k, μ.ι.blockOf aid = some (b, base) ∧ mem.meta? b = some k ∧ k.align = k'.align ∧
        k.kind = k'.kind ∧ k.hidden = k'.hidden) ∨
      (0 < k'.align ∧ (∀ fam, k'.kind = .heap fam → k'.hidden = false) ∧
        (∀ fam, k'.kind = .heap fam → fam = .malloc))) :
    BlockSane4 μ' mem' := by
  intro aid b base k' hb hk'
  rcases hold aid b base k' hb hk' with ⟨k, hb0, hk, hal, hkd, hhd⟩ | hnew
  · obtain ⟨ha, hh, hm⟩ := h aid b base k hb0 hk
    exact ⟨hal ▸ ha, fun fam hf => hhd ▸ hh fam (hkd ▸ hf), fun fam hf => hm fam (hkd ▸ hf)⟩
  · exact hnew

end Equiv.Sim.BlockSane4
