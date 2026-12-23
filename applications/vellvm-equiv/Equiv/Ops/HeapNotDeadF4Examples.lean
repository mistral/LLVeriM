import Equiv.Ops.HeapNotDeadF4

/-!
# Examples for `HeapNotDeadF4` (rule 6)

Concrete runs of LLVM2Lean's memory operations (`MemInst.run`) from `Mem.empty` with a pushed
frame, decided by the kernel through two Boolean checkers (`heapNotDead?`, `copyStack?`, proved
sound): `HeapNotDead ∧ CopyStack` holds after each of the new operations, and each run does what it
should (the restored or ended block is dead, the copy is a stack block marked as a copy), so the
instances are not vacuous.

Mutations: `heapNotDead_step` fails without either of its two new premises.
* `not_heapNotDead_freeCopy_heap`: on a well-formed memory with no dead heap block but a heap block
  marked as a copy (so `CopyStack` fails), `freeCopy` makes a dead heap block.
* `not_heapNotDead_alloc_deadHeap`: `Op.alloc` of a dead heap block (`AllocNotDeadHeap` fails)
  makes a dead heap block.
-/

namespace Equiv.Ops.HeapNotDeadF4Examples

open LLVM2Lean.IR Equiv.Ops

/-! ## The checkers -/

/-- `HeapNotDead`, decided over the block records. -/
def heapNotDead? (m : Mem) : Bool :=
  m.blocks.all fun k => match k.kind with
    | .heap _ => k.live != .dead
    | _ => true

/-- `CopyStack`, decided over the block records. -/
def copyStack? (m : Mem) : Bool :=
  m.blocks.all fun k => !k.copy || k.kind == .stack

theorem heapNotDead?_sound {m : Mem} (h : heapNotDead? m = true) : HeapNotDead m := by
  intro b k fam hk hkind
  have hb : b < m.blocks.size := Mem.meta?_lt hk
  have hk' : m.blocks[b] = k := by
    simp only [Mem.meta?] at hk
    rw [Array.getElem?_eq_getElem hb] at hk
    exact Option.some.inj hk
  have := (Array.all_eq_true.mp h) b hb
  rw [hk', hkind] at this
  simpa using this

theorem copyStack?_sound {m : Mem} (h : copyStack? m = true) : CopyStack m := by
  intro b k hk hc
  have hb : b < m.blocks.size := Mem.meta?_lt hk
  have hk' : m.blocks[b] = k := by
    simp only [Mem.meta?] at hk
    rw [Array.getElem?_eq_getElem hb] at hk
    exact Option.some.inj hk
  have := (Array.all_eq_true.mp h) b hb
  rw [hk', hc] at this
  simpa using this

/-- The memory of a run, `Mem.empty` if it failed. -/
def memOf {β : Type} : Except Outcome (β × Mem) → Mem
  | .ok (_, m) => m
  | .error _ => Mem.empty

/-- The answer of a run. -/
def ansOf {β : Type} [Inhabited β] : Except Outcome (β × Mem) → β
  | .ok (v, _) => v
  | .error _ => default

theorem eq_ok_of_isOk {β : Type} [Inhabited β] {r : Except Outcome (β × Mem)}
    (h : r.isOk = true) : r = .ok (ansOf r, memOf r) := by
  cases r with
  | error e => simp [Except.isOk, Except.toBool] at h
  | ok v => rfl

/-- `(kind, live, copy)` of block `b`. -/
def recOf (m : Mem) (b : BlockId) : Option (Kind × Live × Bool) :=
  (m.meta? b).map fun k => (k.kind, k.live, k.copy)

/-- The start: one frame, and a `malloc(16)` (block 1, a heap block). -/
def m0 : Mem := memOf (MemInst.run (.malloc .malloc 16 16 true 0) Mem.empty.pushFrame)

example : recOf m0 1 = some (.heap .malloc, .alive, false) := by decide +kernel
example : heapNotDead? m0 = true ∧ copyStack? m0 = true := by decide +kernel

/-! ## `stacksave` then `stackrestore` -/

/-- `t = stacksave` (block 2), `alloca 8` (block 3), `stackrestore t`: ends blocks 2's later
allocations, so block 3 is dead; the heap block stays alive. -/
def saveRestore : Except Outcome (Unit × Mem) := do
  let (t, m) ← MemInst.run (.stacksave 0) m0
  let (_, m) ← MemInst.run (.alloca 8 8 false 0) m
  MemInst.run (.stackrestore (.val t)) m

example : (saveRestore.toOption.map fun (_, m) => (recOf m 1, recOf m 3)) =
    some (some (.heap .malloc, .alive, false), some (.stack, .dead, false)) := by decide +kernel

theorem saveRestore_inv : HeapNotDead (memOf saveRestore) ∧ CopyStack (memOf saveRestore) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-! ## `allocCopy` then `freeCopy` -/

/-- A `byval` copy of 4 bytes (block 2), then its end. -/
def copyRun : Except Outcome (Ptr × Mem) :=
  MemInst.run (.allocCopy 4 4 (List.replicate 4 (.ofBits 7)) 0) m0

example : (copyRun.toOption.map fun (p, m) => (p.blk, recOf m 2)) =
    some (2, some (.stack, .alive, true)) := by decide +kernel

theorem copyRun_inv : HeapNotDead (memOf copyRun) ∧ CopyStack (memOf copyRun) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

def copyFree : Except Outcome (Unit × Mem) :=
  MemInst.run (.freeCopy (.ptr (.val (ansOf copyRun)))) (memOf copyRun)

example : (copyFree.toOption.map fun (_, m) => (recOf m 1, recOf m 2)) =
    some (some (.heap .malloc, .alive, false), some (.stack, .dead, true)) := by decide +kernel

theorem copyFree_inv : HeapNotDead (memOf copyFree) ∧ CopyStack (memOf copyFree) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-! ## The meta-only operations -/

/-- `alloca 8` (block 2), hide the frame, escape the heap block, set `noModRef` on block 2. -/
def metaRun : Except Outcome (Unit × Mem) := do
  let (_, m) ← MemInst.run (.alloca 8 8 false 0) m0
  let (_, m) ← MemInst.run (.setFrameHidden true) m
  let (_, m) ← MemInst.run (.escape 1) m
  let (_, m) ← MemInst.run (.setHidden 1 true) m
  MemInst.run (.setNoModRef [2] true) m

example : ((memOf metaRun).meta? 2).map (fun k => (k.hidden, k.noModRef)) = some (true, true) := by
  decide +kernel
example : ((memOf metaRun).meta? 1).map (fun k => (k.escaped, k.hidden)) = some (true, true) := by
  decide +kernel
example : recOf (memOf metaRun) 1 = some (.heap .malloc, .alive, false) := by decide +kernel
example : recOf (memOf metaRun) 2 = some (.stack, .alive, false) := by decide +kernel
example : metaRun.isOk = true := by decide +kernel

theorem metaRun_inv : HeapNotDead (memOf metaRun) ∧ CopyStack (memOf metaRun) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-! ## `calloc` and `realloc` -/

/-- `calloc(2, 8)` (block 2), `realloc(block 2, 32)` (block 3; block 2 freed). -/
def callocRealloc : Except Outcome (Ptr × Mem) := do
  let (p, m) ← MemInst.run (.calloc 2 8 true 0) m0
  MemInst.run (.realloc (.val p) 32 true 0) m

example : callocRealloc.isOk = true := by decide +kernel
example : (ansOf callocRealloc).blk = 3 := by decide +kernel
example : recOf (memOf callocRealloc) 2 = some (.heap .malloc, .freed, false) := by decide +kernel
example : recOf (memOf callocRealloc) 3 = some (.heap .malloc, .alive, false) := by decide +kernel

theorem callocRealloc_inv :
    HeapNotDead (memOf callocRealloc) ∧ CopyStack (memOf callocRealloc) :=
  ⟨heapNotDead?_sound (by decide +kernel), copyStack?_sound (by decide +kernel)⟩

/-! ## Mutations -/

/-- A well-formed memory with a heap block (block 1) marked as a `byval` copy: `HeapNotDead` holds,
`CopyStack` fails. -/
def mCopyHeap : Mem := m0.markCopy 1

theorem mCopyHeap_wf : mCopyHeap.Wf := by
  have h0 : m0.Wf := by
    have hp : (Mem.empty.pushFrame).Wf := Mem.Wf.empty.pushFrame
    unfold m0 memOf
    cases hr : MemInst.run (.malloc .malloc 16 16 true 0) Mem.empty.pushFrame with
    | error e => exact Mem.Wf.empty
    | ok r => exact MemInst.step_wf _ _ _ r.1 hp hr
  exact h0.markCopy (by decide +kernel)

theorem mCopyHeap_heapNotDead : HeapNotDead mCopyHeap := heapNotDead?_sound (by decide +kernel)

theorem not_copyStack_mCopyHeap : ¬ CopyStack mCopyHeap := by
  intro h
  have hk : mCopyHeap.meta? 1 = some ((mCopyHeap.meta? 1).getD BlockMeta.null) := by decide +kernel
  have := h 1 _ hk (by decide +kernel)
  revert this; decide +kernel

/-- **Without `CopyStack`, `freeCopy` makes a dead heap block**: the end of the heap block marked
as a copy succeeds, and leaves it dead. -/
theorem not_heapNotDead_freeCopy_heap :
    ∃ m', MemInst.run (.freeCopy (.ptr (.val ⟨1, 0, []⟩))) mCopyHeap = .ok ((), m') ∧
      ¬ HeapNotDead m' := by
  refine ⟨memOf (MemInst.run (.freeCopy (.ptr (.val ⟨1, 0, []⟩))) mCopyHeap),
    (eq_ok_of_isOk (by decide +kernel)).trans (by rfl), ?_⟩
  intro h
  have hk : (memOf (MemInst.run (.freeCopy (.ptr (.val ⟨1, 0, []⟩))) mCopyHeap)).meta? 1 =
      some { ((mCopyHeap.meta? 1).getD BlockMeta.null) with live := .dead } := by decide +kernel
  exact h 1 _ .malloc hk (by decide +kernel) rfl

/-- So the step lemma's statement without `CopyStack` is false. -/
theorem not_step_without_copyStack :
    ¬ ∀ {β : Type} (o : MemInst.Op β) (m m' : Mem) (v : β), m.Wf → HeapNotDead m → OpAllocOk o →
      MemInst.run o m = .ok (v, m') → HeapNotDead m' := by
  intro hs
  obtain ⟨m', hr, hn⟩ := not_heapNotDead_freeCopy_heap
  exact hn (hs _ _ _ _ mCopyHeap_wf mCopyHeap_heapNotDead (by simp [OpAllocOk]) hr)

/-- **Without `AllocNotDeadHeap`, `Op.alloc` makes a dead heap block.** -/
theorem not_heapNotDead_alloc_deadHeap :
    ∃ p m', MemInst.run (.alloc 16 16 (.heap .malloc) .dead 0) m0 = .ok (p, m') ∧
      ¬ HeapNotDead m' := by
  refine ⟨ansOf (MemInst.run (.alloc 16 16 (.heap .malloc) .dead 0) m0),
    memOf (MemInst.run (.alloc 16 16 (.heap .malloc) .dead 0) m0), eq_ok_of_isOk (by decide +kernel), ?_⟩
  intro h
  have hk : (memOf (MemInst.run (.alloc 16 16 (.heap .malloc) .dead 0) m0)).meta? 2 =
      some (((memOf (MemInst.run (.alloc 16 16 (.heap .malloc) .dead 0) m0)).meta? 2).getD
        BlockMeta.null) := by decide +kernel
  exact h 2 _ .malloc hk (by decide +kernel) (by decide +kernel)

theorem not_allocNotDeadHeap : ¬ AllocNotDeadHeap (.heap .malloc) .dead :=
  fun h => h .malloc rfl rfl

end Equiv.Ops.HeapNotDeadF4Examples
