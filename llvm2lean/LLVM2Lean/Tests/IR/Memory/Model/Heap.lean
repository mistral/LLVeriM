import LLVM2Lean.IR.Memory.Model.HeapThread
import LLVM2Lean.IR.Spec.MemModel.Split

/-!
# Tests for LLVM's memory over the heap, with threaded stack operations

* the handler over the heap on concrete runs (`#guard`): an `alloca` on a thread's stack answers
  the block and the new stack, a store and a load go through the heap, `popFrame` ends the
  frame's block; two threads' stacks on one heap, the second thread's `alloca` leaving the first's
  block alone; a threaded operation at a stack that breaks the joint invariant still runs (the laws
  do not need it);
* **another thread's `freeCopy`** (docs: what LLVM2Lean takes from FVM, "The joint invariant of the
  shared part and a stack"): its guard reads the copy mark, so a thread's `freeCopy` of another
  thread's `alloca` is `illFormed`, of a copy ends it, and keeps every stack's joint invariant
  (`keepsJAll_freeCopy`): the contrary claim `freeCopy_breaks_other` is refuted
  (`freeCopy_breaks_other_fails`);
* two stacks on one heap: a threaded access keeps the joint invariant of a disjoint stack
  (`keepsJ_other`);
* the stack's rely on concrete runs: `grows_peak`, `keepsJ_unowned`, `hunowned_of_hgrel`,
  `allocCopy_hunowned`;
* the three law classes found by instance search;
* the semantics' steps through the two lenses: `alloca` as `memOpT heapL stackL`, `store` as
  `memOp heapL` (`liftMem_thr`, `liftMem_heap`);
* **the joint invariant through threaded code** (`ViaRunT.keepsJ` at `HJ`): a program that pushes
  a frame, allocates in it, charges its bytes, stores through the heap, starts the block's
  lifetime and pops the frame keeps `HJ` and the heap invariant, with every kind of step it
  allows (threaded accesses, a bare plain operation, a settled read of the global part).
-/

namespace LLVM2Lean.Tests.IR.Memory.Model.Heap

open Lean.Order Std.WP
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.Memory FVM.SemM MemModel

/-- A thread's stack with one empty frame. -/
def k₁ : Stack := { frames := [{ usedAt := 0 }] }

/-- The empty heap: only the null block. -/
def h₀ : Heap := Mem.empty.heap

/-- An `alloca` of 4 bytes on `k₁`. -/
def r₁ := MemInst.hrun (.alloca k₁ 4 4 false 0) h₀

#guard match r₁ with
  | .ok ((p, k), h) => p.blk == 1 && k.owned == [1] && h.blocks.size == 2
  | .error _ => false

/-- The heap and the stack after the `alloca`. -/
def h₁ : Heap := match r₁ with | .ok (_, h) => h | .error _ => h₀
def k₂ : Stack := match r₁ with | .ok ((_, k), _) => k | .error _ => k₁

/-- A store of `i32 7` into the new block, then a load, through the heap (plain operations). -/
def h₂ : Heap :=
  match MemInst.hrun (.store {} (.int 32) (.val ⟨1, 0, []⟩) (.int 32 (.val 7)) 4) h₁ with
  | .ok (_, h) => h | .error _ => h₁

#guard match MemInst.hrun (.load {} (.int 32) (.val ⟨1, 0, []⟩) 4) h₂ with
  | .ok (.int 32 (.val x), _) => x == 7
  | _ => false

-- `popFrame` on the thread's stack ends the frame's block (dead, not freed) and answers the stack
-- below.
#guard match MemInst.hrun (.popFrame k₂) h₂ with
  | .ok (((), k), h) => k.frames.isEmpty && hinfoOf h 1 == some .dead
  | .error _ => false

-- Two threads' stacks on one heap: the second thread's `alloca` takes the next block id, and
-- leaves the first thread's block 1 (owned by `k₂`) alive, a stack block, not a copy.
#guard match MemInst.hrun (.alloca k₁ 8 8 false 0) h₁ with
  | .ok ((p, k), h) => p.blk == 2 && k.owned == [2] && h.blocks.size == 3 && k₂.owned == [1] &&
      ((h.toMem k₂).meta? 1).any (fun b => b.live == .alive && b.kind == .stack && !b.copy)
  | .error _ => false

-- A stack whose frame owns a block that does not exist (it breaks `HJ`): `popFrame` still runs
-- and leaves the heap's blocks alone.
#guard match MemInst.hrun (.popFrame { frames := [{ blks := [7], usedAt := 0 }] }) h₁ with
  | .ok (((), k), h) => k.frames.isEmpty && h.blocks.size == 2
  | .error _ => false

-- `alloca` with no frame is ill-formed, as in the instance over the whole memory.
#guard match MemInst.hrun (.alloca {} 4 4 false 0) h₀ with
  | .error (.illFormed _) => true
  | _ => false

-- `charge` under a budget of 8 bytes: 4 fit, 12 overflow the thread's own stack.
#guard match MemInst.hrun (.charge k₁ (some 8) 4) h₀ with
  | .ok (((), k), _) => k.used == 4 && k.peak == 4
  | .error _ => false
#guard match MemInst.hrun (.charge k₁ (some 8) 12) h₀ with
  | .error .stackOverflow => true
  | _ => false

/-! ## Another thread's `freeCopy`

(docs: what LLVM2Lean takes from FVM, "The joint invariant of the shared part and a stack")

Thread B (`k₂`) owns block 1, its `alloca`; thread A runs on `k₁`, which owns nothing. `freeCopy`
is plain: its guard reads the copy mark of the block's record (`Fixed.copy`), not a stack. -/

-- A's `freeCopy` of B's `alloca`: `illFormed`, nothing freed.
#guard match MemInst.hrun (.freeCopy (.ptr (.val ⟨1, 0, []⟩))) h₁ with
  | .error (.illFormed _) => true
  | _ => false

-- A copy made over the heap is marked; its `freeCopy` ends it (dead) and leaves B's block 1 alive.
#guard match MemInst.hrun (.allocCopy 4 4 [] 0) h₁ with
  | .ok (p, h) => (h.toMem {}).copyAt p.blk && (h.toMem k₂).copyAt p.blk &&
      match MemInst.hrun (.freeCopy (.ptr (.val p))) h with
      | .ok ((), h') => hinfoOf h' p.blk == some .dead && hinfoOf h' 1 == some .alive
      | .error _ => false
  | .error _ => false

/-- The empty frame of `k₁` owns nothing: `HJ` holds on any heap. -/
theorem hj_k₁ (h : Heap) : HJ h k₁ := ⟨fun fr hfr b hb => by
    simp [Heap.toMem, k₁] at hfr; subst hfr; simp at hb,
  by simp [Mem.owned, Heap.toMem, k₁]⟩

/-- B's joint invariant after its `alloca` (`keepsJ_thr`). -/
theorem hj_B : HJ h₁ k₂ := by
  have hk := keepsJ_thr (o := .alloca 4 4 false 0) (f := fun k => HOp.alloca k 4 4 false 0)
    (fun _ => rfl)
  unfold h₁ k₂
  cases hr : r₁ with
  | error e => exact hj_k₁ h₀
  | ok r =>
    obtain ⟨⟨p, k⟩, h⟩ := r
    exact hk k₁ h₀ h (p, k) Heap.wf_empty (hj_k₁ h₀) hr

/-- **A `freeCopy` keeps every stack's joint invariant**, whichever thread runs it
(`keepsJAll_freeCopy`). -/
theorem freeCopy_keeps_other {h h' : Heap} {kB : Stack} {v : Val} (hw : h.Wf) (hj : HJ h kB)
    (hr : MemInst.hrun (.freeCopy v) h = .ok ((), h')) : HJ h' kB :=
  keepsJAll_freeCopy v kB h h' () hw hj hr

/-- **A claimed counterexample, `freeCopy_breaks_other`, is refuted**: from `HJ h kB`, no
`freeCopy`, of B's owned block or any other, succeeds with a heap that breaks `HJ _ kB`. -/
theorem freeCopy_breaks_other_fails (h : Heap) (hw : h.Wf) (kB : Stack) (q : Ptr)
    (hj : HJ h kB) :
    ¬ ∃ h', MemInst.hrun (.freeCopy (.ptr (.val q))) h = .ok ((), h') ∧ ¬ HJ h' kB :=
  fun ⟨_, hr, hn⟩ => hn (freeCopy_keeps_other hw hj hr)

/-- On the concrete pair: B's joint invariant survives any successful `freeCopy` of block 1. -/
example (h' : Heap) (hw : h₁.Wf)
    (hr : MemInst.hrun (.freeCopy (.ptr (.val ⟨1, 0, []⟩))) h₁ = .ok ((), h')) : HJ h' k₂ :=
  freeCopy_keeps_other hw hj_B hr

/-- **A threaded access keeps the joint invariant of a disjoint stack** (`keepsJ_other`): A's
`alloca` on `k₁`, which owns nothing, keeps B's `HJ` at `k₂`. -/
example (h' : Heap) (r : Ptr × Stack) (hw : h₁.Wf)
    (hr : MemInst.hrun (.alloca k₁ 8 8 false 0) h₁ = .ok (r, h')) : HJ h' k₂ :=
  keepsJ_other (o := .alloca 8 8 false 0) (f := fun k => HOp.alloca k 8 8 false 0) (fun _ => rfl)
    rfl hw hj_B (fun b hb => by simp [Stack.owned, k₁] at hb) hr

/-- And B's `popFrame` on `k₂` keeps A's `HJ` at `k₁`. -/
example (h' : Heap) (r : Unit × Stack) (hw : h₁.Wf)
    (hr : MemInst.hrun (.popFrame k₂) h₁ = .ok (r, h')) : HJ h' k₁ :=
  keepsJ_other (o := .popFrame) (f := fun k => HOp.popFrame k) (fun _ => rfl) rfl hw (hj_k₁ h₁)
    (fun b _ hb => by simp [Stack.owned, k₁] at hb) hr

/-! ## The stack's rely on concrete runs -/

/-- `charge` only grows the thread's `peak` (`grows_peak`). -/
example (k k' : Stack) (h h' : Heap) (hw : h.Wf)
    (hr : MemInst.hrun (.charge k (some 64) 4) h = .ok (((), k'), h')) : k.peak ≤ k'.peak :=
  grows_peak (o := .charge (some 64) 4) (f := fun k => HOp.charge k (some 64) 4) (fun _ => rfl)
    k h h' ((), k') hw hr

/-- B's block 1 is unowned at A's stack `k₁`, and stays so over A's `alloca` (`keepsJ_unowned`)
and over a plain store (`hunowned_of_hgrel`, from the rely). -/
example (h' h'' : Heap) (r : Ptr × Stack) (u : Unit) (hw : h₁.Wf)
    (hb : 1 < h₁.blocks.size)
    (ha : MemInst.hrun (.alloca k₁ 8 8 false 0) h₁ = .ok (r, h'))
    (hs : MemInst.hrun (.store {} (.int 32) (.val ⟨1, 0, []⟩) (.int 32 (.val 7)) 4) h' = .ok (u, h'')) :
    HUnowned 1 h'' r.2 := by
  have hu : HUnowned 1 h₁ k₁ := ⟨hb, by simp [Stack.owned, k₁]⟩
  have hu' := keepsJ_unowned (o := .alloca 8 8 false 0) (f := fun k => HOp.alloca k 8 8 false 0)
    (fun _ => rfl) 1 k₁ h₁ h' r hw hu ha
  have hw' : h'.Wf := LawfulMemModel.wf_run (μ := Heap) _ _ _ _ hw ha
  exact hunowned_of_hgrel (LawfulMemModel.glob_rel (μ := Heap) _ _ _ _ hw' hs) hu'

/-- A copy made over the heap is unowned at B's stack (`allocCopy_hunowned`). -/
example (h' : Heap) (p : Ptr) (hw : h₁.Wf)
    (hr : MemInst.hrun (.allocCopy 4 4 [] 0) h₁ = .ok (p, h')) : HUnowned p.blk h' k₂ :=
  allocCopy_hunowned hw hj_B hr

/-! ## The laws -/

example : LawfulMemModel Heap := inferInstance
example : ReadDetMemModel Heap := inferInstance
example : CoherentMemModel Heap := inferInstance

/-! ## The semantics' steps through the two lenses -/

/-- The semantics' `alloca` step is the threaded `alloca` through the heap and stack lenses. -/
example (size align c : Nat) (d : Bool) :
    (liftMem (MemInst.run (Op.alloca size align d c)) : M Ptr) =
      memOpT heapL stackL id (fun k => HOp.alloca k size align d c) :=
  liftMem_thr _ _ fun _ => rfl

/-- The semantics' `store` step is the plain `store` through the heap lens. -/
example (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    (liftMem (MemInst.run (Op.store {} t p v a)) : M Unit) = memOp heapL id (HOp.store {} t p v a) :=
  liftMem_heap _ _ rfl (stackFree _ rfl)

/-! ## The joint invariant through threaded code -/

/-- A function body over the heap: push a frame, allocate 4 bytes in it and charge them, store
through the heap (a bare plain operation), read the block's size (a settled read of the global
part), start the block's lifetime, pop the frame. -/
def body (c : Nat) : M Unit := do
  memOpT heapL stackL id fun k => HOp.pushFrame k
  let p ← memOpT heapL stackL id fun k => HOp.alloca k 4 4 false c
  memOpT heapL stackL id fun k => HOp.charge k (some 64) 4
  memOp heapL id (HOp.store {} (.int 32) (.val p) (.int 32 (.val 7)) 4)
  let _ ← readSettled heapL (fun g : HGlob => (g.blocks[p.blk]?).map (·.size))
    (.ub "no such block")
  memOpT heapL stackL id fun k => HOp.lifetime k true (.val p)
  memOpT heapL stackL id fun k => HOp.popFrame k

/-- A block's size is a settled read: the rely fixes the static fields of an existing block. -/
theorem settled_size (b : BlockId) : Settled Heap (fun g : HGlob => (g.blocks[b]?).map (·.size)) := by
  intro g g' a hg h
  have hg' : HGRel g g' := hg
  dsimp only at h ⊢
  cases hk : g.blocks[b]? with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    cases h
    obtain ⟨k', hk', hs, -⟩ := hg'.static b k hk
    rw [hk', Option.map_some, show k'.size = k.size from congrArg Fixed.size hs]

/-- `body` is threaded code over the heap: each threaded family keeps the joint invariant
(`keepsJ_thr`), the bare store keeps it at every stack (`keepsJAll_plain`), and the size read is
settled (`settled_size`). -/
theorem body_via (c : Nat) : ViaRunT heapL stackL id HJ (body c) := by
  unfold body
  refine .bind _ _ (.access (fun k => HOp.pushFrame k) (keepsJ_thr (o := .pushFrame) fun _ => rfl))
    fun _ => .bind _ _ (.access (fun k => HOp.alloca k 4 4 false c)
      (keepsJ_thr (o := .alloca 4 4 false c) fun _ => rfl)) fun p => ?_
  refine .bind _ _ (.access (fun k => HOp.charge k (some 64) 4)
    (keepsJ_thr (o := .charge (some 64) 4) fun _ => rfl)) fun _ => ?_
  refine .bind _ _ (.op _ (keepsJAll_plain (o := .store {} (.int 32) (.val p) (.int 32 (.val 7)) 4) rfl
    (stackFree _ rfl))) fun _ => ?_
  refine .bind _ _ (.settled _ _ (settled_size p.blk)) fun _ => ?_
  exact .bind _ _ (.access (fun k => HOp.lifetime k true (.val p))
    (keepsJ_thr (o := .lifetime true (.val p)) fun _ => rfl)) fun _ =>
      .access (fun k => HOp.popFrame k) (keepsJ_thr (o := .popFrame) fun _ => rfl)

/-- **`body` keeps the heap invariant and the joint invariant** of the heap and the thread's
stack, on return and on error (`ViaRunT.keepsJ` on `body_via`). -/
example (c : Nat) (D : DivPost Event) (hD : ∀ hi : List Event, admissible
      (fun t => D (Str.prepend hi t))) :
    Triple (body c)
      (fun _ s _ => (heapL.get s).Wf ∧ True ∧ HJ (heapL.get s) (stackL.get s))
      (fun _ _ s _ => (heapL.get s).Wf ∧ True ∧ HJ (heapL.get s) (stackL.get s))
      (fun _ s _ => (heapL.get s).Wf ∧ True ∧ HJ (heapL.get s) (stackL.get s), D) :=
  ViaRunT.keepsJ heapL_stackL_disjoint (body_via c) (fun _ => True) (fun _ _ _ _ => trivial) D
    (fun _ hi _ _ _ => hD hi)

end LLVM2Lean.Tests.IR.Memory.Model.Heap
