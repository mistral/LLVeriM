import FVM.Core.Memory.Thread
import LLVM2Lean.IR.Memory.Model.HeapLaws
import LLVM2Lean.IR.Memory.Model.HeapPlain
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# The thread's stack over the heap: the joint invariant, the stack's rely

(docs: what LLVM2Lean takes from FVM, "The joint invariant of the shared part and a stack")

The instance over the heap (`Model.Heap`) keeps the heap clauses of `Mem.Wf` as its
invariant; the frame clauses join a heap and a thread's stack, so they are a **joint invariant**
of the memory and the thread state, kept by a thread's accesses (`KeepsJ`,
`FVM/Core/Memory/Thread.lean`), as the rely's two stack clauses (`peak`, `unowned`) are:

1. `HJ h k`, the frame clauses of `h` on `k` (`Mem.FWf`): `Mem.Wf` of the memory made of a heap
   and a stack is the heap invariant and `HJ` (`wf_toMem_iff`). The empty stack satisfies it
   (`hj_empty`).
2. **Threaded families keep it** at the thread's own stack (`keepsJ_thr`, from `step_wf` of
   `Model.Instance`). **Every plain operation keeps it at every stack** (`hj_plain`,
   `keepsJAll_plain`, from `stackFree`), and so does `readGlob`, which leaves the heap as it was
   (`keepsJAll_readGlob`): another thread's plain access keeps a thread's joint invariant.
   `freeCopy` is one of them (`keepsJAll_freeCopy`): its guard reads the copy mark of the block's
   record (`Fixed.copy`), and `HJ` keeps every marked block out of the stack's frames
   (`Mem.FWf.not_owned_of_copy`), so a thread's `freeCopy` frees no block of any thread's frames.
3. **The stack's rely**: a threaded family only grows `peak` (`grows_peak`); a block that exists
   and that no frame of the stack owns stays so (`HUnowned`: `keepsJ_unowned` for a threaded
   family, `hunowned_of_hgrel` for an access that leaves the stack alone; `allocCopy_hunowned`
   for a fresh copy): frames register only fresh blocks. This is what `GRel` said of the frames
   when they were in the global part (`GRel.peak`, `GRel.unowned`).

4. **Two stacks on one heap.** A threaded operation writes only records of blocks its own stack's
   frames own, or leaves the memory as it is (`wrecs_owned`), so a threaded family at one stack
   keeps the joint invariant of any stack whose blocks are disjoint from it (`keepsJ_other`, from
   `hj_of_wrecs`). That the threads' stacks stay disjoint (a threaded family registers only fresh
   blocks) is not proved here (docs: what LLVM2Lean takes from FVM, "The joint invariant of the
   shared part and a stack").
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## The joint invariant -/

/-- **The joint invariant of a heap and a thread's stack**: every block a frame owns exists, is a
stack block, is not freed and is no `byval` copy, and no block is owned twice (the frame clauses
of `Mem.Wf`). -/
def HJ (h : Heap) (k : Stack) : Prop := (h.toMem k).FWf

/-- `Mem.Wf` of a heap on a stack is the heap invariant and the joint invariant. -/
theorem wf_toMem_iff {h : Heap} {k : Stack} : (h.toMem k).Wf ↔ h.Wf ∧ HJ h k :=
  Mem.wf_iff.trans (and_congr_left' hwf_toMem_iff)

/-- `Mem.Wf` of a memory is the heap invariant of its heap and the joint invariant. -/
theorem wf_iff_split {m : Mem} : m.Wf ↔ m.heap.Wf ∧ HJ m.heap m.stack :=
  wf_toMem_iff (h := m.heap) (k := m.stack)

theorem hj_empty (h : Heap) : HJ h {} := Mem.FWf.nil rfl

/-- A family of threaded operations that lowers to `o` at each stack (`HOp.low`). -/
def Lowers {β : Type} (f : Stack → HOp (β × Stack)) (o : Op β) : Prop := ∀ k, (f k).low = .thr k o

/-- A run of a threaded family is the lowered operation's run on the heap put on the stack. -/
theorem run_of_lowers {β : Type} {f : Stack → HOp (β × Stack)} {o : Op β} (hf : Lowers f o)
    {k k' : Stack} {h h' : Heap} {v : β} (hr : MemInst.hrun (f k) h = .ok ((v, k'), h')) :
    MemInst.run o (h.toMem k) = .ok (v, h'.toMem k') := by
  have hr' : (Low.thr k o).run Mem.split h = .ok ((v, k'), h') := by rw [← hf k]; exact hr
  obtain ⟨v₀, m, hm, he, rfl⟩ := Low.run_ok hr'
  cases he
  exact hm

/-- **A threaded family keeps the joint invariant**: `step_wf` at the heap on the thread's stack. -/
theorem keepsJ_thr {β : Type} {f : Stack → HOp (β × Stack)} {o : Op β} (hf : Lowers f o) :
    KeepsJ (μ := Heap) HJ f := by
  intro k h h' r hw hj hr
  obtain ⟨v, k'⟩ := r
  exact (wf_toMem_iff.mp (step_wf o _ _ _ (wf_toMem_iff.mpr ⟨hw, hj⟩) (run_of_lowers hf hr))).2

/-- A plain operation run on a heap is the same operation run on the heap put on any stack. -/
theorem run_toMem_of_plain {β : Type} {ho : HOp β} {o : Op β} (hl : ho.low = .plain {} o)
    (hsf : StackFree o) {h h' : Heap} {v : β} (hr : MemInst.hrun ho h = .ok (v, h')) (k : Stack) :
    MemInst.run o (h.toMem k) = .ok (v, h'.toMem k) := by
  have hr' : (Low.plain {} o).run Mem.split h = .ok (v, h') := by rw [← hl]; exact hr
  obtain ⟨v₀, m, hm, hv, rfl⟩ := Low.run_ok hr'
  have hm' : MemInst.run o (h.toMem {}) = .ok (v, m) := by rw [hv]; exact hm
  rw [toMem_eq_onStk, hsf, hm']
  rfl

/-- **An operation that leaves the stack alone keeps the joint invariant at any stack**: a
thread's plain access keeps its own joint invariant. -/
theorem hj_plain {β : Type} {ho : HOp β} {o : Op β} (hl : ho.low = .plain {} o) (hsf : StackFree o)
    {h h' : Heap} {v : β} {k : Stack} (hw : h.Wf) (hj : HJ h k)
    (hr : MemInst.hrun ho h = .ok (v, h')) : HJ h' k :=
  (wf_toMem_iff.mp (step_wf o _ _ _ (wf_toMem_iff.mpr ⟨hw, hj⟩) (run_toMem_of_plain hl hsf hr k))).2

/-- **A plain operation keeps the joint invariant at every stack** (`KeepsJAll`): threaded code
may run it bare (`ViaRunOk.op`). -/
theorem keepsJAll_plain {β : Type} {ho : HOp β} {o : Op β} (hl : ho.low = .plain {} o)
    (hsf : StackFree o) : KeepsJAll (μ := Heap) HJ ho :=
  fun _ _ _ _ hw hj hr => hj_plain hl hsf hw hj hr

/-- `readGlob` leaves the heap as it was. -/
theorem hrun_readGlob {h h' : Heap} {g : HGlob} (hr : MemInst.hrun .readGlob h = .ok (g, h')) :
    h' = h ∧ g = hglobOf h := by
  obtain ⟨v₀, m, hm, rfl, rfl⟩ := Low.run_ok hr
  cases hm
  exact ⟨rfl, rfl⟩

/-- **`readGlob` keeps the joint invariant at every stack**: it leaves the heap as it was (it is
not stack-free: its lowered answer is the whole global part, `Op.stackUse`). -/
theorem keepsJAll_readGlob : KeepsJAll (μ := Heap) HJ HOp.readGlob := by
  intro k h h' g _ hj hr
  obtain ⟨rfl, -⟩ := hrun_readGlob hr
  exact hj

/-- **`freeCopy` keeps the joint invariant at every stack** (docs: what LLVM2Lean takes from FVM,
"The joint invariant of the shared part and a stack"): it is plain, its guard reading the copy mark
and no stack (`stackFree`), so a thread's `freeCopy` keeps every thread's `HJ`; under `HJ` no frame
owns a marked block (`Mem.FWf.not_owned_of_copy`). -/
theorem keepsJAll_freeCopy (v : Val) : KeepsJAll (μ := Heap) HJ (HOp.freeCopy v) :=
  keepsJAll_plain rfl (stackFree _ rfl)

/-! ## The stack's rely -/

/-- **A threaded family only grows `peak`** (`GRel.peak` of `Model.Instance`, now on the thread's
stack). -/
theorem grows_peak {β : Type} {f : Stack → HOp (β × Stack)} {o : Op β} (hf : Lowers f o) :
    Grows (μ := Heap) (fun k k' : Stack => k.peak ≤ k'.peak) f := by
  intro k h h' r hw hr
  obtain ⟨v, k'⟩ := r
  exact (step_glob_rel o _ _ _ (hwf_toMem_iff.mpr hw) (run_of_lowers hf hr)).peak

/-- **Block `b` exists and no frame of the stack owns it.** Kept by every access of the thread:
the block count only grows, and frames register only fresh blocks (`GRel.unowned` of
`Model.Instance`, now joint). -/
def HUnowned (b : BlockId) (h : Heap) (k : Stack) : Prop := b < h.blocks.size ∧ b ∉ k.owned

theorem keepsJ_unowned {β : Type} {f : Stack → HOp (β × Stack)} {o : Op β} (hf : Lowers f o)
    (b : BlockId) : KeepsJ (μ := Heap) (HUnowned b) f := by
  intro k h h' r hw ⟨hb, ho⟩ hr
  obtain ⟨v, k'⟩ := r
  have hg := step_glob_rel o _ _ _ (hwf_toMem_iff.mpr hw) (run_of_lowers hf hr)
  have hc : h.blocks.size ≤ h'.blocks.size := by
    have := hg.count
    simp only [globOf, Array.size_map] at this
    exact this
  exact ⟨Nat.lt_of_lt_of_le hb hc,
    hg.unowned b (by simp only [globOf, Array.size_map]; exact hb) ho⟩

/-- An access that leaves the stack alone keeps `HUnowned` (the block count grows). -/
theorem hunowned_of_hgrel {b : BlockId} {h h' : Heap} {k : Stack} (hg : HGRel (hglobOf h) (hglobOf h'))
    (hu : HUnowned b h k) : HUnowned b h' k :=
  ⟨Nat.lt_of_lt_of_le hu.1 (by simpa [hglobOf] using hg.count), hu.2⟩

/-- **A `byval` copy made over the heap is unowned at the thread's stack** (`allocCopy_unowned`
at the heap on the stack): it exists, and no frame of a stack satisfying `HJ` owns it. -/
theorem allocCopy_hunowned {h h' : Heap} {k : Stack} {size align c : Nat} {bs : List Byte}
    {p : Ptr} (hw : h.Wf) (hj : HJ h k)
    (hr : MemInst.hrun (.allocCopy size align bs c) h = .ok (p, h')) : HUnowned p.blk h' k :=
  allocCopy_unowned (wf_toMem_iff.mpr ⟨hw, hj⟩) (run_toMem_of_plain rfl (stackFree _ rfl) hr k)

/-! ## Two stacks on one heap -/

/-- **A step at one stack keeps another stack's joint invariant** where its write footprint misses
that stack's blocks: each keeps its liveness (`step_unchangedRec`) and its static fields, the kind
and the copy mark included (`step_glob_rel`), and the other stack is the same. -/
theorem hj_of_wrecs {β : Type} {o : Op β} {kA kA' kB : Stack} {h h' : Heap} {v : β} (hw : h.Wf)
    (hj : HJ h kB) (hr : MemInst.run o (h.toMem kA) = .ok (v, h'.toMem kA'))
    (hd : ∀ b ∈ kB.owned, ¬ (MemInst.fp o (h.toMem kA)).wrecs b) : HJ h' kB := by
  have hw' : (h.toMem kA).HWf := hwf_toMem_iff.mpr hw
  have hg := step_glob_rel o _ _ _ hw' hr
  refine ⟨fun fr hfr b hb => ?_, hj.unique⟩
  obtain ⟨k, hk, hs, hl, hc⟩ := hj.owned fr hfr b hb
  have hk₀ : (h.toMem kA).meta? b = some k := hk
  have hi := step_unchangedRec o _ _ _ b hw' hr (hd b (Mem.mem_owned.mpr ⟨fr, hfr, hb⟩))
    (by simp [infoOf, hk₀])
  have hgk : (globOf (h.toMem kA)).blocks[b]? = some (normLive k) := by
    simp only [globOf, Array.getElem?_map]
    show ((h.toMem kA).meta? b).map normLive = _
    rw [hk₀]; rfl
  obtain ⟨k₁, hk₁, hst, -⟩ := hg.static b _ hgk
  cases e : (h'.toMem kA').meta? b with
  | none =>
    have hm := map_meta?_glob (h'.toMem kA') b (fun _ => ()) (fun _ => rfl)
    rw [e, hk₁] at hm
    simp at hm
  | some k₂ =>
    have hst' : stat k₂ = stat k := by
      have := map_meta?_glob (h'.toMem kA') b stat (fun _ => rfl)
      rw [e, hk₁] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact this.trans hst
    simp only [infoOf, hk₀, e, Option.map_some, Option.some.injEq] at hi
    exact ⟨k₂, e, (congrArg Fixed.kind hst').trans hs, hi ▸ hl,
      (congrArg Fixed.copy hst').trans hc⟩

/-- The blocks `stackrestore` frees are the innermost frame's. -/
theorem mem_restoreBlks {fs : List Frame} {t b : BlockId} (h : b ∈ restoreBlks fs t) :
    ∃ fr ∈ fs, b ∈ fr.blks := by
  unfold restoreBlks at h
  split at h
  · rename_i fr _
    split at h
    · exact ⟨fr, by simp, List.mem_of_mem_take h⟩
    · simp at h
  · simp at h

/-- **A threaded operation writes only records of blocks its stack's frames own**, or leaves the
memory as it is: `popFrame` and `stackrestore` those of the innermost frame, `lifetime` a block of
the innermost frame (its guard) or nothing (the end of a block an `llvm.stackrestore` popped, which
no frame owns); the others write no record. -/
theorem wrecs_owned {β : Type} (o : Op β) (m m' : Mem) (v : β) (hr : MemInst.run o m = .ok (v, m'))
    (ho : o.stackUse = true) (b : BlockId) (hb : (MemInst.fp o m).wrecs b) :
    b ∈ m.owned ∨ m' = m := by
  cases o
  case popFrame =>
    have hb' : (popFp (globOf m)).wrecs b := hb
    unfold popFp at hb'
    split at hb'
    · exact False.elim hb'
    · rename_i fr frs hf
      have hf' : m.frames = fr :: frs := hf
      exact .inl (Mem.mem_owned.mpr ⟨fr, by rw [hf']; simp,
        (show b ∈ fr.blks ∧ (globOf m).hasBlock b from hb').1⟩)
  case stackrestore tok =>
    cases tok with
    | val t =>
      have hb' : b ∈ restoreBlks m.frames t.blk ∧ (globOf m).hasBlock b := hb
      exact .inl (Mem.mem_owned.mpr (mem_restoreBlks hb'.1))
    | poison => exact False.elim hb
    | noprov _ => exact False.elim hb
  case lifetime start p =>
    cases p with
    | val q =>
      have hb' : b = q.blk ∧ (globOf m).hasBlock b := hb
      obtain ⟨rfl, -⟩ := hb'
      obtain ⟨fr, frs, k, hf, hk, hq, -, rfl⟩ := Mem.lifetime_eq_ok (unitAns_eq_ok hr)
      rcases hq with hq | ⟨rfl, hd⟩
      · exact .inl (Mem.mem_owned.mpr ⟨fr, by rw [hf]; simp, hq⟩)
      · exact .inr (Mem.setLive_eq_self hk hd)
    | poison => exact False.elim hb
    | noprov _ => exact False.elim hb
  all_goals first | exact False.elim hb | cases ho

/-- **A threaded family keeps the joint invariant of a disjoint stack** (docs: what LLVM2Lean takes
from FVM, "The joint invariant of the shared part and a stack"): a thread's threaded access keeps
every other thread's `HJ`, as long as the two stacks own disjoint blocks. -/
theorem keepsJ_other {β : Type} {f : Stack → HOp (β × Stack)} {o : Op β} (hf : Lowers f o)
    (ho : o.stackUse = true) {kA kB : Stack} {h h' : Heap} {r : β × Stack} (hw : h.Wf)
    (hj : HJ h kB) (hd : ∀ b ∈ kA.owned, b ∉ kB.owned)
    (hr : MemInst.hrun (f kA) h = .ok (r, h')) : HJ h' kB := by
  have hrun := run_of_lowers hf hr
  by_cases hs : h'.toMem r.2 = h.toMem kA
  · rw [show h' = h by simpa using congrArg Mem.heap hs]
    exact hj
  · exact hj_of_wrecs hw hj hrun fun b hb hwr =>
      (wrecs_owned o _ _ _ hrun ho b hwr).elim (hd b · hb) hs

/-! ## The copy mark over the heap -/

/-- **A `byval` copy made over the heap is marked as one** (`Mem.allocCopy_copyAt`), whatever the
stack it is read on. -/
theorem hrun_allocCopy_copyAt {h h' : Heap} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (hr : MemInst.hrun (.allocCopy size align bs c) h = .ok (p, h')) (k : Stack) :
    (h'.toMem k).copyAt p.blk = true :=
  run_allocCopy_copyAt (run_toMem_of_plain rfl (stackFree _ rfl) hr k)

/-- **`freeCopy`'s guard passes on a block marked as a copy**: the plain `freeCopy` frees it, with
no stack read. -/
theorem hrun_freeCopy {h : Heap} {q : Ptr} (hc : (h.toMem {}).copyAt q.blk = true) :
    MemInst.hrun (.freeCopy (.ptr (.val q))) h =
      .ok ((), ((h.toMem {}).freeCopy (.ptr (.val q))).heap) := by
  show (Low.plain {} (Op.freeCopy (.ptr (.val q)))).run Mem.split h = _
  rw [lowRun_eq]
  rw [run_freeCopy fun q' hq => by cases hq; exact hc]

end LLVM2Lean.IR.MemInst
