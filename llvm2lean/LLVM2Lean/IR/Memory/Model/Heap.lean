import LLVM2Lean.IR.Memory.Model.Instance
import FVM.Core.Memory.Lowering
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# LLVM's memory as a generic memory over the heap, with threaded stack operations

(docs: what LLVM2Lean takes from FVM, "A stack per thread beside the shared part")

The instance of `Model.Instance` has the whole `Mem` as its state, the frames, the
stack use, its peak and the `byval` copies in its global part: one stack. With threads, each
thread has its own stack,
which lives in its state behind a lens disjoint from the memory lens
(`FVM/Core/Memory/Thread.lean`); the shared state is the heap (`IR/Memory/Split.lean`). This module
gives the instance over the heap (data); `Model.HeapLaws` proves the laws.

* `μ := Heap`; `Blk`, `Loc`, `Cell`, `Info` and the error type as in `Model.Instance`; the
  observers are those of the memory with the heap on any stack (`hcellOf`, `hinfoOf`: they read
  only the heap).
* `Γ := HGlob`: the records with their lifecycle reduced (`normLive`), the global part of
  `Model.Instance` without the frames, `used`, `peak` and `copies`, which are the thread's.
* `Wf := Heap.Wf`, the heap clauses of `Mem.Wf` (`Mem.HWf`). The frame clauses join a heap and a
  stack: they are the joint invariant of the heap and the thread state (`Model.HeapLaws`, `HJ`).
* `GRel := HGRel`: the block count grows, the static fields of an existing block are fixed, and
  `escaped` stays set. `peak` grows on the thread's stack, not here; `unowned` concerns the frames,
  so it is the thread's too.
* `HOp`: the operations of `Model.Instance`, each **plain** or **threaded** as `Op.stackUse` says
  (LLVM's choice), with the threaded ones' stack an argument. A threaded one reads or writes the frames, `used` or `peak`: it takes the
  thread's stack `k` and answers the new one with its answer (`alloca`, `charge`, `pushFrame`,
  `popFrame`, `setFrameHidden`, `stacksave`, `stackrestore`, `lifetime`), the form of a family
  `Stack → HOp (β × Stack)` that `memOpT` runs. A plain one neither reads nor writes a stack
  (`Model.HeapPlain`, `stackFree`; `Model.HeapThread`, `run_toMem_of_plain`). `freeCopy` is plain:
  its guard reads the copy mark of the block's record (`Fixed.copy`), not the frames. `readGlob`
  answers the heap's global part.
* The instance is the Core's construction (`FVM/Core/Memory/Lowering.lean`) over the split
  `Mem.split`: every operation **lowers** to an operation of `Model.Instance` at a stack (`HOp.low`,
  the Core's `Low`): a plain one at the empty stack, a threaded one at its argument. `hrun` runs the
  lowered operation on the heap put on that stack and splits the result (`Low.run`), and `hfp` is
  the lowered operation's footprint there. The laws transfer from those of `Model.Instance`
  (`Model.HeapLaws`, `Lowering.lawful`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory

/-! ## The global part -/

/-- **The global part of the heap**: every record with its lifecycle state reduced to alive or not
(`normLive`): the static fields, the flags, the block count and the alive set. -/
structure HGlob where
  /-- every record, lifecycle reduced by `normLive` -/
  blocks : Array BlockMeta

/-- The global part of a heap. -/
def hglobOf (h : Heap) : HGlob := ⟨h.blocks.map normLive⟩

/-- The global part of a memory is the heap's with the stack's frames, `used`, `peak` and
copies. -/
theorem globOf_toMem (h : Heap) (k : Stack) :
    globOf (h.toMem k) = ⟨(hglobOf h).blocks, k.frames, k.used, k.peak, k.copies⟩ := rfl

/-- **The rely on the heap's global part**: the block count grows; an existing block keeps its
static fields and stays escaped once escaped. `GRel` (`Model.Instance`) restricted to the heap. -/
structure HGRel (g g' : HGlob) : Prop where
  count : g.blocks.size ≤ g'.blocks.size
  static : ∀ (b : BlockId) k, g.blocks[b]? = some k →
    ∃ k', g'.blocks[b]? = some k' ∧ stat k' = stat k ∧ (k.escaped = true → k'.escaped = true)

theorem HGRel.refl (g : HGlob) : HGRel g g := ⟨Nat.le_refl _, fun _ k h => ⟨k, h, rfl, id⟩⟩

theorem HGRel.trans {g₁ g₂ g₃ : HGlob} (h₁ : HGRel g₁ g₂) (h₂ : HGRel g₂ g₃) : HGRel g₁ g₃ where
  count := Nat.le_trans h₁.count h₂.count
  static b k h := by
    obtain ⟨k₂, h₂k, hs₂, he₂⟩ := h₁.static b k h
    obtain ⟨k₃, h₃k, hs₃, he₃⟩ := h₂.static b k₂ h₂k
    exact ⟨k₃, h₃k, hs₃.trans hs₂, fun he => he₃ (he₂ he)⟩

/-- `GRel` on two memories gives `HGRel` on their heaps. -/
theorem GRel.heap {m m' : Mem} (h : MemInst.GRel (globOf m) (globOf m')) :
    HGRel (hglobOf m.heap) (hglobOf m'.heap) := ⟨h.count, h.static⟩

/-! ## Cells and records -/

/-- The cell `l` of a heap (`cellOf` on any stack). -/
def hcellOf (h : Heap) (l : BlockId × Nat) : Option (Option Byte) := cellOf (h.toMem {}) l

/-- The record of block `b` of a heap (`infoOf` on any stack). -/
def hinfoOf (h : Heap) (b : BlockId) : Option Live := infoOf (h.toMem {}) b

/-- The cells of a memory are its heap's. -/
theorem cellOf_eq_hcellOf (m : Mem) : cellOf m = hcellOf m.heap := rfl

/-- The records of a memory are its heap's. -/
theorem infoOf_eq_hinfoOf (m : Mem) : infoOf m = hinfoOf m.heap := rfl

/-! ## Operations -/

/-- **The operations of `Model.Instance` that read or write the stack**: the eight threaded ones
(`alloca`, `charge`, `pushFrame`, `popFrame`, `setFrameHidden`, `stacksave`, `stackrestore`,
`lifetime`), and `readGlob`, whose answer holds the stack. This is LLVM's choice of plain and
threaded operations over the heap (`HOp`). -/
def Op.stackUse : {β : Type} → Op β → Bool
  | _, .alloca .. | _, .charge .. | _, .pushFrame | _, .popFrame | _, .setFrameHidden _
  | _, .stacksave _ | _, .stackrestore _ | _, .lifetime .. | _, .readGlob => true
  | _, _ => false

/-- **The operations over the heap**: the operations of `Model.Instance`, plain or threaded as
`Op.stackUse` says, and the read of the heap's global part. The oracle answers are arguments, as
in `Op`. A threaded operation takes the thread's stack first and answers the new stack with its
answer. (A constructor generic in the carried operation, `plain (o : Op β)`, would put `HOp` in
`Type 1`, which `MemModel`'s `Op : Type → Type` does not take: `FVM/Core/Memory/Thread.lean`.) -/
inductive HOp : Type → Type where
  | load (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) : HOp Val
  | store (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) : HOp Unit
  | rmw (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) : HOp Val
  | malloc (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) : HOp Ptr
  | free (fam : Fam) (p : PPtr) : HOp Unit
  | memcpy (dst src : PPtr) (len : Nat) : HOp Unit
  | alloc (size align : Nat) (kind : Kind) (live : Live) (c : Nat) (unnamed label : Bool := false)
      (space : AddrSpace := 0) (region : Region := .all) : HOp Ptr
  | memset (dst : PPtr) (v : PVal 8) (len : Nat) : HOp Unit
  | memmove (dst src : PPtr) (len : Nat) : HOp Unit
  | escape (b : BlockId) : HOp Unit
  | setHidden (b : BlockId) (h : Bool) : HOp Unit
  | setNoModRef (bs : List BlockId) (v : Bool) : HOp Unit
  | poisonRange (b : BlockId) (o n : Nat) : HOp Unit
  | poisonFrom (b : BlockId) (o : Nat) : HOp Unit
  | poisonArg (n : Option Nat) (v : Val) : HOp Unit
  | allocCopy (size align : Nat) (bs : List Byte) (c : Nat) : HOp Ptr
  | calloc (k n : Nat) (succeed : Bool) (c : Nat) : HOp Ptr
  | realloc (p : PPtr) (n : Nat) (succeed : Bool) (c : Nat) : HOp Ptr
  | check (p : Ptr) (n a : Nat) (acc : Mem.Access) : HOp BlockMeta
  | initGlobal (b : BlockId) (t : Ty) (v : Val) : HOp Unit
  | byvalBytes (src : PPtr) (n a : Nat) : HOp (List Byte)
  /-- The read of the heap's global part (`Op.readGlob` without the stack). -/
  | readGlob : HOp HGlob
  | cStr (p : PPtr) (max : Option Nat) : HOp (List UInt8)
  /-- The end of a `byval` copy, whose guard reads the copy mark (`freeCopyRun`), not a stack. -/
  | freeCopy (v : Val) : HOp Unit
  /-- The record reads and the activation mark: the heap's records and block count. -/
  | fixedOf (b : BlockId) : HOp (Option Fixed)
  | liveOf (b : BlockId) : HOp Mem.Liveness
  | actMark : HOp Nat
  /-- `alloca` on the thread's stack `k`: the block is the heap's, its owner the innermost frame. -/
  | alloca (k : Stack) (size align : Nat) (startsDead : Bool) (c : Nat) : HOp (Ptr × Stack)
  /-- Charge `n` stack bytes to the thread's stack under the budget `B` (one budget
  per thread; docs: memory, "The stack budget"). -/
  | charge (k : Stack) (B : Option Nat) (n : Nat) : HOp (Unit × Stack)
  | pushFrame (k : Stack) : HOp (Unit × Stack)
  | popFrame (k : Stack) : HOp (Unit × Stack)
  | setFrameHidden (k : Stack) (h : Bool) : HOp (Unit × Stack)
  | stacksave (k : Stack) (c : Nat) : HOp (Ptr × Stack)
  | stackrestore (k : Stack) (tok : PPtr) : HOp (Unit × Stack)
  /-- `lifetime.*`, whose guard reads the thread's innermost frame. -/
  | lifetime (k : Stack) (start : Bool) (p : PPtr) : HOp (Unit × Stack)

/-- **The lowering**: each operation over the heap is the operation of `Model.Instance` of the same
name at a stack (the Core's `Low`): a plain one at the empty stack (`Low.plain`), a threaded one at
its argument (`Low.thr`); `readGlob` drops the stack from the global part. -/
def HOp.low : {β : Type} → HOp β → Low Op Stack β
  | _, .load sp t p a => .plain {} (.load sp t p a)
  | _, .store sp t p v a => .plain {} (.store sp t p v a)
  | _, .rmw t p a f => .plain {} (.rmw t p a f)
  | _, .malloc fam size align s c => .plain {} (.malloc fam size align s c)
  | _, .free fam p => .plain {} (.free fam p)
  | _, .memcpy dst src len => .plain {} (.memcpy dst src len)
  | _, .alloc size align kind live c u l s r => .plain {} (.alloc size align kind live c u l s r)
  | _, .memset dst v len => .plain {} (.memset dst v len)
  | _, .memmove dst src len => .plain {} (.memmove dst src len)
  | _, .escape b => .plain {} (.escape b)
  | _, .setHidden b h => .plain {} (.setHidden b h)
  | _, .setNoModRef bs v => .plain {} (.setNoModRef bs v)
  | _, .poisonRange b o n => .plain {} (.poisonRange b o n)
  | _, .poisonFrom b o => .plain {} (.poisonFrom b o)
  | _, .poisonArg n v => .plain {} (.poisonArg n v)
  | _, .allocCopy size align bs c => .plain {} (.allocCopy size align bs c)
  | _, .calloc k n s c => .plain {} (.calloc k n s c)
  | _, .realloc p n s c => .plain {} (.realloc p n s c)
  | _, .check p n a acc => .plain {} (.check p n a acc)
  | _, .initGlobal b t v => .plain {} (.initGlobal b t v)
  | _, .byvalBytes src n a => .plain {} (.byvalBytes src n a)
  | _, .readGlob => ⟨Glob, .readGlob, {}, fun g _ => ⟨g.blocks⟩⟩
  | _, .cStr p max => .plain {} (.cStr p max)
  | _, .freeCopy v => .plain {} (.freeCopy v)
  | _, .fixedOf b => .plain {} (.fixedOf b)
  | _, .liveOf b => .plain {} (.liveOf b)
  | _, .actMark => .plain {} .actMark
  | _, .alloca k size align d c => .thr k (.alloca size align d c)
  | _, .charge k B n => .thr k (.charge B n)
  | _, .pushFrame k => .thr k .pushFrame
  | _, .popFrame k => .thr k .popFrame
  | _, .setFrameHidden k h => .thr k (.setFrameHidden h)
  | _, .stacksave k c => .thr k (.stacksave c)
  | _, .stackrestore k tok => .thr k (.stackrestore tok)
  | _, .lifetime k start p => .thr k (.lifetime start p)

/-- **The lowering of the heap's operations** to `Model.Instance`, over the split `Mem.split`
(the Core's `Lowering`): the observers at the empty stack; the shared global part is `HGlob`, the
shared invariant the heap clauses `Mem.HWf`, the rely `HGRel`. -/
def heapLowering : Lowering Mem Heap Stack Glob HGlob Op HOp where
  split := Mem.split
  nil := {}
  low := HOp.low
  gsh g := ⟨g.blocks⟩
  SWf := Mem.HWf
  GRelS := HGRel

/-- **The handler over the heap**: the lowered operation, run on the heap put on its stack
(`Low.run`). -/
protected def hrun {β : Type} (o : HOp β) (h : Heap) : Except Outcome (β × Heap) :=
  o.low.run Mem.split h

/-- **Footprints**: the lowered operation's, at the heap on its stack. A threaded operation's
footprint depends on the thread's stack, an argument (`popFrame` ends the records of the
innermost frame's blocks). -/
protected def hfp {β : Type} (o : HOp β) (h : Heap) : Footprint BlockId (BlockId × Nat) :=
  MemInst.fp o.low.op (h.toMem o.low.part)

/-- A lowered run on a heap: the lowered operation run on the heap put on its stack, the result
split. -/
theorem lowRun_eq {β : Type} (l : Low Op Stack β) (h : Heap) :
    l.run Mem.split h = match MemInst.run l.op (h.toMem l.part) with
      | .ok (v, m) => .ok (l.ans v m.stack, m.heap)
      | .error e => .error e := by
  unfold Low.run
  rw [show MemModel.run l.op (Mem.split.join h l.part) = MemInst.run l.op (h.toMem l.part) from rfl]
  cases MemInst.run l.op (h.toMem l.part) with
  | ok r => rfl
  | error e => rfl

/-- **The instance over the heap** (data): the Core's memory over the shared part
(`Lowering.model` of `heapLowering`), its fields stated with their LLVM names (each is the
model's, by definition), so that `MemModel.run` at `Heap` unfolds to `MemInst.hrun`. -/
instance instHeapModel :
    MemModel Heap BlockId (BlockId × Nat) (Option Byte) Live HGlob HOp Outcome where
  blkOf := Prod.fst
  run := MemInst.hrun
  init := Mem.empty.heap
  cell? := hcellOf
  info? := hinfoOf
  glob := hglobOf
  fp := MemInst.hfp
  Wf := Heap.Wf
  GRel := HGRel
  kind := MemInst.kind

/-- The instance is the Core's construction. -/
theorem instHeapModel_eq : instHeapModel = heapLowering.model := rfl

@[simp] theorem hcell?_eq (h : Heap) (l : BlockId × Nat) : MemModel.cell? h l = hcellOf h l := rfl

@[simp] theorem hinfo?_eq (h : Heap) (b : BlockId) : MemModel.info? h b = hinfoOf h b := rfl

@[simp] theorem hglob_eq (h : Heap) : MemModel.glob h = hglobOf h := rfl

end LLVM2Lean.IR.MemInst
