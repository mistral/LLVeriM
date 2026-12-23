import LLVM2Lean.IR.Memory.Model.Heap
import LLVM2Lean.IR.Memory.Model.Laws

/-!
# LLVM's memory over the heap is a lawful generic memory

`instHeapLawful : LawfulMemModel Heap`, `instHeapReadDet : ReadDetMemModel Heap` and
`instHeapCoherent : CoherentMemModel Heap` for the instance of `Model.Heap` (docs: what LLVM2Lean
takes from FVM, "A stack per thread beside the shared part"; what LLVM2Lean takes from FVM, "The
laws of LLVM's memory"), by the Core's transfer for a memory over the shared part of a split state
(`FVM/Core/Memory/Lowering.lean`: `Lowering.lawful`, `Lowering.readDet`, `Lowering.coherent`). What
the transfer asks of LLVM:

* **The base laws at the heap clauses** (`heapFrameLaws`, `heapReadDetLaws`, `heapCoherentLaws`):
  the laws of `Model.Instance` other than `wf_run` assume only the heap clauses of `Mem.Wf`
  (`Mem.HWf`), which hold of a heap on any stack (`hwf_toMem_iff`), so they hold of a threaded
  operation at whatever stack the thread passes.
* **The split fits** (`heapFits`): the observers and the heap clauses read only the heap; the
  global part is the heap's with the stack, so the new stack of a threaded answer is read off the
  new global part (`stack_eq_of_glob`); and every lowered operation keeps the heap clauses
  (`hwf_low`):
  - a plain operation runs on the empty stack, where the heap clauses are the whole of `Mem.Wf`
    (`Mem.FWf.nil`), so `step_wf` gives them back;
  - a threaded operation runs on a stack that need not satisfy the frame clauses (a stack is the
    thread's, `HJ` in `Model.HeapThread`), so its heap clauses are proved for any stack: `alloca`
    and `stacksave` append a block (`hwf_push`), `popFrame` and `stackrestore` end blocks (dead,
    `hwf_endAll`), `setFrameHidden` and `lifetime` change records in place (`hwf_modifyMeta`),
    `charge` and `pushFrame` leave the heap alone (`hwf_run_thr`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## The heap clauses under the stack operations -/

section HWf

variable {m m' : Mem}

/-- Appending a block that keeps the layout invariant (`Mem.Wf.push` without the frames). -/
theorem hwf_push (hw : m.HWf) (k : BlockMeta) {mk : Nat}
    (hp : ({ m with blocks := m.blocks.push k, mark := mk } : Mem).Placed) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).HWf where
  nonnull := by simp
  contents b o h := by
    obtain ⟨k', hk, ho⟩ := hw.contents b o h
    exact ⟨k', by simp [Mem.meta?, Array.getElem?_push, Nat.ne_of_lt (Mem.meta?_lt hk)]; exact hk, ho⟩
  placed := hp

/-- Changing a record without moving or resizing its block, making it alive only where it is
vacant (`Mem.Wf.modifyMeta` without the frames: the kind may change, and a block may be freed). -/
theorem hwf_modifyMeta (hw : m.HWf) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).size = k.size ∧ (f k).addr = k.addr ∧ (f k).align = k.align)
    (hrev : ∀ k, m.meta? b = some k → (f k).live = .alive → k.live = .alive ∨ m.Vacant k) :
    (m.modifyMeta b f).HWf where
  nonnull := by simp [hw.nonnull]
  contents b' o' h := by
    obtain ⟨k, hk, ho⟩ := hw.contents b' o' h
    rw [Mem.meta?_modifyMeta]
    split
    · exact ⟨f k, by simp [hk], by rw [(hf k).1]; exact ho⟩
    · exact ⟨k, hk, ho⟩
  placed := hw.placed.modifyMeta b hf hrev

/-- Moving a block to a lifecycle state other than alive. -/
theorem hwf_setLive (hw : m.HWf) (b : BlockId) {l : Live} (hl : l ≠ .alive) : (m.setLive b l).HWf :=
  hwf_modifyMeta hw b (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ h => absurd h hl)

theorem hwf_freeAll (hw : m.HWf) (bs : List BlockId) : (m.freeAll bs).HWf := by
  induction bs generalizing m with
  | nil => exact hw
  | cons b bs ih => exact ih (hwf_setLive hw b (by decide))

theorem hwf_endAll (hw : m.HWf) (bs : List BlockId) : (m.endAll bs).HWf := by
  induction bs generalizing m with
  | nil => exact hw
  | cons b bs ih => exact ih (hwf_setLive hw b (by decide))

theorem hwf_foldl_hidden (bs : List BlockId) (hid : Bool) : ∀ {m : Mem}, m.HWf →
    (bs.foldl (fun m b => m.modifyMeta b fun k => { k with hidden := hid }) m).HWf := by
  induction bs with
  | nil => exact id
  | cons b bs ih => exact fun hw => ih (hwf_modifyMeta hw b (fun _ => ⟨rfl, rfl, rfl⟩) fun _ _ h => .inl h)

/-- The heap clauses are kept by each threaded operation, at any stack: they do not need the frame
clauses. -/
theorem hwf_run_thr (hw : m.HWf) {v : Unit} :
    ∀ {o : Op Unit}, (o = .popFrame ∨ o = .pushFrame ∨ (∃ B n, o = .charge B n) ∨
      (∃ h, o = .setFrameHidden h) ∨ (∃ tok, o = .stackrestore tok) ∨
      (∃ s p, o = .lifetime s p)) →
      MemInst.run o m = .ok (v, m') → m'.HWf := by
  intro o ho h
  rcases ho with rfl | rfl | ⟨B, n, rfl⟩ | ⟨hd, rfl⟩ | ⟨tok, rfl⟩ | ⟨s, p, rfl⟩
  · obtain ⟨fr, frs, -, rfl⟩ := popFrame_ok (unitAns_eq_ok h)
    exact (hwf_endAll hw fr.blks).congr rfl rfl
  · cases h; exact hw.congr rfl rfl
  · obtain rfl := charge_ok (unitAns_eq_ok h); exact hw.congr rfl rfl
  · cases h
    unfold Mem.setFrameHidden
    split
    · exact hw
    · exact hwf_foldl_hidden _ hd hw
  · obtain ⟨t, F, u, -, rfl, -⟩ := stackrestore_ok (unitAns_eq_ok h)
    exact (hwf_endAll hw _).congr rfl rfl
  · have h' := unitAns_eq_ok h
    cases p with
    | poison => cases h'; exact hw
    | noprov _ => simp [Mem.lifetime, Mem.ub] at h'
    | val q =>
      obtain ⟨fr, frs, k, -, hk, -, ⟨-, hrev⟩, rfl⟩ := Mem.lifetime_eq_ok h'
      cases s
      · exact hwf_setLive hw q.blk (by decide)
      · have hm := hwf_modifyMeta hw q.blk (f := fun k => { k with live := .alive })
          (fun _ => ⟨rfl, rfl, rfl⟩) (fun k' hk' _ => by
            rw [hk] at hk'; cases hk'; exact (hw.placed.marked.revive_iff hk).mp (hrev rfl))
        exact ⟨hm.nonnull, fun b o hb => hm.contents b o (Mem.mem_eraseRange hb),
          hm.placed.of_blocks rfl⟩

/-- `alloca` keeps the heap clauses at any stack (a block appended). -/
theorem hwf_alloca {size align c : Nat} {d : Bool} {p : Ptr} (hw : m.HWf)
    (h : m.alloca size align d c = .ok (p, m')) : m'.HWf := by
  obtain ⟨fr, frs, x, -, -, hx, -, rfl⟩ := Mem.alloca_eq_ok h
  rw [Mem.place_eq_decode hw.placed.marked] at hx
  exact (hwf_push hw _
    (hw.placed.push (kind := .stack) (u := false) (l := false) (sp := 0) (r := .all) (cp := false)
      (sd := d) hw.nonnull hx)).congr
    rfl rfl

/-- `stacksave` keeps the heap clauses at any stack (a token block appended). -/
theorem hwf_stacksave {c : Nat} {p : Ptr} (hw : m.HWf) (h : m.stacksave c = .ok (p, m')) :
    m'.HWf := by
  rw [stacksave_eq] at h
  cases ha : m.alloca 0 1 false c with
  | error e => rw [ha] at h; cases h
  | ok r =>
    obtain ⟨q, m₁⟩ := r
    rw [ha] at h
    have hw₁ := hwf_alloca hw ha
    dsimp only at h
    split at h
    · cases h; exact hw₁.congr rfl rfl
    · cases h

end HWf

/-! ## The lowering fits, and the laws transfer -/

/-- Equal global parts give equal stacks: the stack is in the global part. -/
theorem stack_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) : m₁.stack = m₂.stack := by
  have h₁ := congrArg Glob.frames hg
  have h₂ := congrArg Glob.used hg
  have h₃ := congrArg Glob.peak hg
  have h₄ := congrArg Glob.copies hg
  simp only [globOf] at h₁ h₂ h₃ h₄
  simp only [Mem.stack, h₁, h₂, h₃, h₄]

/-- **A lowered operation keeps the heap clauses at its stack**: a plain one, and `readGlob`, at
the empty stack, where the heap clauses are the whole of `Mem.Wf` (`step_wf`); a threaded one at any
stack (`hwf_run_thr`, `hwf_alloca`, `hwf_stacksave`). -/
theorem hwf_low {β : Type} (o : HOp β) (h : Heap) (m : Mem) (v : o.low.α)
    (hw : (h.toMem o.low.part).HWf) (hm : MemInst.run o.low.op (h.toMem o.low.part) = .ok (v, m)) :
    m.HWf := by
  have plain : o.low.part = {} → m.HWf := fun hs => by
    rw [hs] at hw hm
    exact (step_wf _ _ _ _ (Mem.wf_iff.mpr ⟨hw, Mem.FWf.nil rfl⟩) hm).toHWf
  cases o with
  | alloca k size align d c => exact hwf_alloca hw hm
  | charge k B n => exact hwf_run_thr hw (.inr (.inr (.inl ⟨B, n, rfl⟩))) hm
  | pushFrame k => exact hwf_run_thr hw (.inr (.inl rfl)) hm
  | popFrame k => exact hwf_run_thr hw (.inl rfl) hm
  | setFrameHidden k hd => exact hwf_run_thr hw (.inr (.inr (.inr (.inl ⟨hd, rfl⟩)))) hm
  | stacksave k c => exact hwf_stacksave hw hm
  | stackrestore k tok => exact hwf_run_thr hw (.inr (.inr (.inr (.inr (.inl ⟨tok, rfl⟩))))) hm
  | lifetime k s p => exact hwf_run_thr hw (.inr (.inr (.inr (.inr (.inr ⟨s, p, rfl⟩))))) hm
  | _ => exact plain rfl

/-- **The lowering fits** (`Lowering.Fits`): the observers, the heap's global part and the heap
clauses read only the heap; the global part is the heap's with the stack (`globOf_toMem`), so the
stack is in it (`stack_eq_of_glob`); `GRel` restricted to the heap is `HGRel`; every lowered
operation keeps the heap clauses (`hwf_low`). -/
theorem heapFits : heapLowering.Fits where
  cell_join _ _ _ := rfl
  info_join _ _ _ := rfl
  gsh_join _ _ _ := rfl
  glob_join h₁ h₂ t hg := by
    have hb : (h₁.toMem t).blocks.map normLive = (h₂.toMem t).blocks.map normLive :=
      congrArg HGlob.blocks hg
    show globOf (h₁.toMem t) = globOf (h₂.toMem t)
    unfold globOf
    rw [hb]
    rfl
  thread_glob _ _ hg := stack_eq_of_glob hg
  swf_join _ _ _ hw := hw.congr rfl rfl
  swf_of_wf _ hw := Mem.Wf.toHWf hw
  grel _ _ hg := ⟨hg.count, hg.static⟩
  grelS_refl := HGRel.refl
  grelS_trans _ _ _ := HGRel.trans
  wf_low := hwf_low

/-- **The laws of `Model.Instance` other than `wf_run` at the heap clauses** (`Mem.HWf`): they do
not need the frame clauses, so they hold at a threaded operation's stack. -/
theorem heapFrameLaws : FrameLawsAt (μ := Mem) Mem.HWf :=
  ⟨step_unchanged, step_unchangedRec, step_glob_rel⟩

theorem heapReadDetLaws : ReadDetAt (μ := Mem) Mem.HWf := ⟨step_readDet⟩

theorem heapCoherentLaws : CoherentAt (μ := Mem) Mem.HWf := ⟨step_create_covered, cell_live'⟩

/-! ## The instances -/

/-- **LLVM's memory over the heap is a lawful generic memory** (the frame laws): the Core's
transfer (`Lowering.lawful`). -/
instance instHeapLawful : LawfulMemModel Heap := heapLowering.lawful heapFits heapFrameLaws

/-- **Read determinism** over the heap (`Lowering.readDet`). -/
instance instHeapReadDet : ReadDetMemModel Heap :=
  heapLowering.readDet heapFits heapFrameLaws heapReadDetLaws

/-- **Coherence of the view** over the heap (`Lowering.coherent`). -/
instance instHeapCoherent : CoherentMemModel Heap := heapLowering.coherent heapFits heapCoherentLaws

end LLVM2Lean.IR.MemInst
