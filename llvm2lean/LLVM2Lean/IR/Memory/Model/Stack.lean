import LLVM2Lean.IR.Memory.Model.Steps

/-!
# The stack bookkeeping in the generic view: `charge`, `pushFrame`, `popFrame`, `setFrameHidden`

Every call runs `pushFrameB` (= `pushFrame` then `charge`) and `popFrame`; every `alloca` runs
`charge` then `alloca`, as two steps (`allocaStep`; `Mem.allocaB`, `IR/Memory/Budget.lean`, is the
two in this order); a `tail` call hides the caller's frame (`setFrameHidden`). The step facts the
laws of `Model.Laws` need for these operations:

* `charge` changes `used` and `peak` only (both global); it fails with `stackOverflow`
  (`exhausted`) when the budget is exceeded, a decision read off `glob` (`used`);
* `pushFrame` changes the frames only (global);
* `popFrame` ends the innermost frame's blocks (dead, not freed: their records, the footprint
  `popFp`, read off the frames in `glob`) and restores the frames and `used`; cells are kept
  (`contents_endAll`);
* `setFrameHidden` changes the `hidden` flags of the innermost frame's blocks only (global).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Common facts -/

/-- `GRel` reads only the records, `peak` and the owned blocks. -/
theorem GRel.of_blocks {g g' : Glob} (hb : g'.blocks = g.blocks) (hp : g.peak ≤ g'.peak)
    (ho : ∀ b, b ∉ g.owned → b ∉ g'.owned) : MemInst.GRel g g' where
  count := by rw [hb]; exact Nat.le_refl _
  static b k h := ⟨k, by rw [hb]; exact h, rfl, id⟩
  peak := hp
  unowned b _ := ho b

/-! ## `charge` -/

/-- The memory after charging `n` bytes. -/
abbrev charged (m : Mem) (n : Nat) : Mem :=
  { m with used := m.used + n, peak := max m.peak (m.used + n) }

theorem charge_ok {B : Option Nat} {n : Nat} {m m' : Mem} (h : m.charge B n = .ok m') :
    m' = charged m n := by
  unfold Mem.charge at h
  split at h
  · cases h; rfl
  · cases h

theorem charge_wf {B : Option Nat} {n : Nat} {m m' : Mem} (hw : m.Wf)
    (h : m.charge B n = .ok m') : m'.Wf := by
  obtain rfl := charge_ok h
  exact ⟨hw.nonnull, hw.contents, hw.owned, hw.unique, hw.placed.of_blocks rfl⟩

theorem grel_charged (m : Mem) (n : Nat) : MemInst.GRel (globOf m) (globOf (charged m n)) :=
  GRel.of_blocks rfl (Nat.le_max_left _ _) fun _ h => h

/-- **`charge` agreement**: `used` is global, so both runs overflow alike or charge alike. -/
theorem charge_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (B : Option Nat) (n : Nat) :
    (m₁.charge B n = .error .stackOverflow ∧ m₂.charge B n = .error .stackOverflow) ∨
    (m₁.charge B n = .ok (charged m₁ n) ∧ m₂.charge B n = .ok (charged m₂ n)) := by
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  unfold Mem.charge
  by_cases hc : B.all (fun b => m₁.used + n ≤ b) = true
  · have hc₂ : B.all (fun b => m₂.used + n ≤ b) = true := hu ▸ hc
    rw [ite_eq_left hc, ite_eq_left hc₂]
    exact Or.inr ⟨rfl, rfl⟩
  · have hc₂ : ¬ B.all (fun b => m₂.used + n ≤ b) = true := hu ▸ hc
    rw [ite_eq_right hc, ite_eq_right hc₂]
    exact Or.inl ⟨rfl, rfl⟩

theorem globOf_charged {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (n : Nat) :
    globOf (charged m₁ n) = globOf (charged m₂ n) := by
  have hb := blocks_eq_of_glob hg
  have hf : m₁.frames = m₂.frames := congrArg Glob.frames hg
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
  have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
  simp only [globOf, hb, hf, hu, hp, hc]

/-! ## `pushFrame` -/

theorem grel_pushFrame (m : Mem) : MemInst.GRel (globOf m) (globOf m.pushFrame) :=
  GRel.of_blocks rfl (Nat.le_refl _) fun _ h => by
    simpa [Glob.owned, globOf, Mem.pushFrame] using h

theorem globOf_pushFrame {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    globOf m₁.pushFrame = globOf m₂.pushFrame := by
  have hb := blocks_eq_of_glob hg
  have hf : m₁.frames = m₂.frames := congrArg Glob.frames hg
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
  have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
  simp only [globOf, Mem.pushFrame, hb, hf, hu, hp, hc]

/-! ## `popFrame` -/

/-- The memory after popping frame `fr` (its blocks ended: dead) to `frs`. -/
abbrev popped (m : Mem) (fr : Frame) (frs : List Frame) : Mem :=
  { m.endAll fr.blks with frames := frs, used := fr.usedAt }

theorem popFrame_ok {m m' : Mem} (h : m.popFrame = .ok m') :
    ∃ fr frs, m.frames = fr :: frs ∧ m' = popped m fr frs := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · rename_i fr frs hf
    cases h
    exact ⟨fr, frs, hf, rfl⟩

theorem cellOf_endAll (m : Mem) (bs : List BlockId) : cellOf (m.endAll bs) = cellOf m := by
  refine cellOf_eq_of_sizes (fun b => ?_) (Mem.contents_endAll m bs)
  rw [Mem.meta?_endAll]
  cases m.meta? b with
  | none => rfl
  | some k => by_cases hb : b ∈ bs <;> simp [hb]

theorem infoOf_endAll (m : Mem) (bs : List BlockId) (b : BlockId) :
    infoOf (m.endAll bs) b = if b ∈ bs then (m.meta? b).map (fun _ => .dead) else infoOf m b := by
  simp only [infoOf, Mem.meta?_endAll]
  by_cases hb : b ∈ bs
  · simp [hb, Option.map_map, Function.comp_def]
  · simp [hb]

theorem infoOf_endAll_isSome (m : Mem) (bs : List BlockId) (b : BlockId) :
    (infoOf (m.endAll bs) b).isSome = (infoOf m b).isSome := by
  rw [infoOf_endAll]
  split
  · simp [infoOf]
  · rfl

theorem peak_endAll (m : Mem) (bs : List BlockId) : (m.endAll bs).peak = m.peak := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => rw [Mem.endAll_cons, ih]; rfl

theorem copies_endAll (m : Mem) (bs : List BlockId) : (m.endAll bs).copies = m.copies := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => rw [Mem.endAll_cons, ih]; rfl

theorem blocks_endAll_getElem? (m : Mem) (bs : List BlockId) (b : BlockId) :
    (m.endAll bs).blocks[b]? =
      (m.blocks[b]?).map fun k => if b ∈ bs then { k with live := .dead } else k :=
  Mem.meta?_endAll m bs b

theorem grel_popped (m : Mem) {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs) :
    MemInst.GRel (globOf m) (globOf (popped m fr frs)) where
  count := by simp [globOf, Mem.size_endAll]
  static b k h := by
    simp only [globOf, Array.getElem?_map] at h
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨normLive (if b ∈ fr.blks then { k₀ with live := .dead } else k₀), ?_, ?_, ?_⟩
    · show ((m.endAll fr.blks).blocks.map normLive)[b]? = _
      rw [Array.getElem?_map, blocks_endAll_getElem?, hk₀]; rfl
    · by_cases hb : b ∈ fr.blks <;> simp [hb, stat, normLive]
    · by_cases hb : b ∈ fr.blks <;> simp [hb, normLive]
  peak := by simp [globOf]
  unowned b _ h := by
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append, not_or] at h
    exact h.2

/-- **`popFrame` agreement**: the frames are global, so both fail alike or pop the same frame. -/
theorem popFrame_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    (m₁.popFrame = .error (.illFormed "return with no frame") ∧
      m₂.popFrame = .error (.illFormed "return with no frame")) ∨
    ∃ fr frs, m₁.frames = fr :: frs ∧ m₁.popFrame = .ok (popped m₁ fr frs) ∧
      m₂.popFrame = .ok (popped m₂ fr frs) := by
  unfold Mem.popFrame
  rw [← frames_eq_of_glob hg]
  cases m₁.frames with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons fr frs => exact Or.inr ⟨fr, frs, rfl, rfl, rfl⟩

/-- Effects of two pops of the same frame, from states that agree on its blocks' records. -/
theorem effect_popped {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) {fr : Frame} {frs : List Frame}
    (hk : ∀ b ∈ fr.blks, m₁.meta? b = m₂.meta? b) (hwc : ∀ l, ¬ f.wcells l)
    (hwr : ∀ b, f.wrecs b → b ∈ fr.blks) :
    EffectAgree (μ := Mem) f m₁ (popped m₁ fr frs) m₂ (popped m₂ fr frs) where
  glob := by
    show globOf (popped m₁ fr frs) = globOf (popped m₂ fr frs)
    have hb := blocks_eq_of_glob hg
    have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
    have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
    simp only [globOf, peak_endAll, copies_endAll, hp, hc, Glob.mk.injEq, and_true]
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_map, blocks_endAll_getElem?]
    by_cases hi : i ∈ fr.blks
    · have := hk i hi
      simp only [Mem.meta?] at this
      rw [this]
    · have := congrArg (·[i]?) hb
      simp only [Array.getElem?_map] at this
      simpa [hi] using this
  wcells l hl := (hwc l hl).elim
  wrecs b hb := by
    show infoOf (m₁.endAll fr.blks) b = infoOf (m₂.endAll fr.blks) b
    rw [infoOf_endAll, infoOf_endAll, ite_eq_left (hwr b hb), ite_eq_left (hwr b hb),
      hk b (hwr b hb)]
  created l h₁ h₂ := by
    exfalso
    have h : (cellOf (m₁.endAll fr.blks) l).isSome := h₂
    rw [cellOf_endAll, show cellOf m₁ l = none from h₁] at h
    simp at h
  createdRec b h₁ h₂ := by
    exfalso
    have h : (infoOf (m₁.endAll fr.blks) b).isSome := h₂
    rw [infoOf_endAll_isSome, show infoOf m₁ b = none from h₁] at h
    simp at h

theorem fp_popFrame {m : Mem} {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs) :
    MemInst.fp Op.popFrame m = ⟨fun _ => False, fun _ => False, fun b => b ∈ fr.blks ∧ (globOf m).hasBlock b,
      fun b => b ∈ fr.blks ∧ (globOf m).hasBlock b⟩ := by
  show popFp (globOf m) = _
  unfold popFp
  rw [show (globOf m).frames = fr :: frs from hf]

/-! ## `setFrameHidden` -/

/-- Set the `hidden` flag of a record. -/
abbrev hideOne (h : Bool) (k : BlockMeta) : BlockMeta := { k with hidden := h }

/-- Set the `hidden` flag of every block of a list (the body of `Mem.setFrameHidden`). -/
def hideAll (bs : List BlockId) (h : Bool) (m : Mem) : Mem :=
  bs.foldl (fun m b => m.modifyMeta b (hideOne h)) m

theorem setFrameHidden_eq (m : Mem) (h : Bool) :
    m.setFrameHidden h = match m.frames with
      | [] => m
      | fr :: _ => hideAll fr.blks h m := by
  unfold Mem.setFrameHidden hideAll
  rfl

theorem copies_hideAll (bs : List BlockId) (h : Bool) (m : Mem) :
    (hideAll bs h m).copies = m.copies := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => exact ih (m.modifyMeta x (hideOne h))

theorem hideAll_rest (bs : List BlockId) (h : Bool) (m : Mem) :
    (hideAll bs h m).contents = m.contents ∧ (hideAll bs h m).frames = m.frames ∧
      (hideAll bs h m).used = m.used ∧ (hideAll bs h m).peak = m.peak := by
  induction bs generalizing m with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x xs ih => exact ih (m.modifyMeta x (hideOne h))

theorem hideAll_size (bs : List BlockId) (h : Bool) (m : Mem) :
    (hideAll bs h m).blocks.size = m.blocks.size := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => exact (ih (m.modifyMeta x (hideOne h))).trans (Mem.size_modifyMeta _ _ _)

theorem meta?_hideAll (bs : List BlockId) (h : Bool) (m : Mem) (b : BlockId) :
    (hideAll bs h m).meta? b = (m.meta? b).map fun k => if b ∈ bs then hideOne h k else k := by
  induction bs generalizing m with
  | nil => simp [hideAll]
  | cons x xs ih =>
    show (hideAll xs h (m.modifyMeta x (hideOne h))).meta? b = _
    rw [ih, Mem.meta?_modifyMeta]
    by_cases hx : x = b
    · subst hx; cases m.meta? x <;> simp
    · have hx' : ¬ b = x := fun e => hx e.symm
      simp [hx, hx']

/-- Hiding keeps the copy marks. -/
@[simp] theorem copyAt_hideAll (bs : List BlockId) (h : Bool) (m : Mem) (b : BlockId) :
    (hideAll bs h m).copyAt b = m.copyAt b := by
  simp only [Mem.copyAt, meta?_hideAll]
  cases m.meta? b with
  | none => rfl
  | some k => by_cases hb : b ∈ bs <;> simp [hb]

theorem cellOf_hideAll (bs : List BlockId) (h : Bool) (m : Mem) :
    cellOf (hideAll bs h m) = cellOf m := by
  refine cellOf_eq_of_sizes (fun b => ?_) (hideAll_rest bs h m).1
  rw [meta?_hideAll]
  cases m.meta? b with
  | none => rfl
  | some k => by_cases hb : b ∈ bs <;> simp [hb]

theorem infoOf_hideAll (bs : List BlockId) (h : Bool) (m : Mem) :
    infoOf (hideAll bs h m) = infoOf m := by
  funext b
  simp only [infoOf, meta?_hideAll]
  cases m.meta? b with
  | none => rfl
  | some k => by_cases hb : b ∈ bs <;> simp [hb]

theorem blocks_hideAll_glob (bs : List BlockId) (h : Bool) (m : Mem) (i : BlockId) :
    ((globOf (hideAll bs h m)).blocks)[i]? =
      ((globOf m).blocks[i]?).map fun k => if i ∈ bs then hideOne h k else k := by
  simp only [globOf, Array.getElem?_map]
  show ((hideAll bs h m).meta? i).map normLive = _
  rw [meta?_hideAll]
  show _ = ((m.meta? i).map normLive).map _
  cases m.meta? i with
  | none => rfl
  | some k => by_cases hb : i ∈ bs <;> simp [hb, normLive]

theorem cellOf_setFrameHidden (m : Mem) (h : Bool) : cellOf (m.setFrameHidden h) = cellOf m := by
  rw [setFrameHidden_eq]; split
  · rfl
  · exact cellOf_hideAll _ _ _

theorem infoOf_setFrameHidden (m : Mem) (h : Bool) : infoOf (m.setFrameHidden h) = infoOf m := by
  rw [setFrameHidden_eq]; split
  · rfl
  · exact infoOf_hideAll _ _ _

theorem grel_setFrameHidden (m : Mem) (h : Bool) :
    MemInst.GRel (globOf m) (globOf (m.setFrameHidden h)) := by
  rw [setFrameHidden_eq]
  split
  · exact GRel.refl _
  · rename_i fr _ _
    refine ⟨by simp [globOf, hideAll_size], fun b k hk => ?_, ?_, ?_⟩
    · refine ⟨if b ∈ fr.blks then hideOne h k else k, ?_, ?_, ?_⟩
      · rw [blocks_hideAll_glob, hk]; rfl
      · by_cases hb : b ∈ fr.blks <;> simp [hb, stat]
      · by_cases hb : b ∈ fr.blks <;> simp [hb]
    · simp [globOf, (hideAll_rest fr.blks h m).2.2.2]
    · intro b _ hb
      simpa [Glob.owned, globOf, (hideAll_rest fr.blks h m).2.1] using hb

/-- `setFrameHidden` moves the global part as a function of the global part. -/
theorem globOf_setFrameHidden {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (h : Bool) :
    globOf (m₁.setFrameHidden h) = globOf (m₂.setFrameHidden h) := by
  rw [setFrameHidden_eq, setFrameHidden_eq, ← frames_eq_of_glob hg]
  split
  · exact hg
  · rename_i fr _ _
    have h₁ := hideAll_rest fr.blks h m₁
    have h₂ := hideAll_rest fr.blks h m₂
    have hf : m₁.frames = m₂.frames := congrArg Glob.frames hg
    have hu : m₁.used = m₂.used := congrArg Glob.used hg
    have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
    have hb : (globOf (hideAll fr.blks h m₁)).blocks = (globOf (hideAll fr.blks h m₂)).blocks := by
      apply Array.ext_getElem?
      intro i
      rw [blocks_hideAll_glob, blocks_hideAll_glob, hg]
    have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
    show Glob.mk _ _ _ _ _ = Glob.mk _ _ _ _ _
    rw [show (hideAll fr.blks h m₁).frames = _ from h₁.2.1, show (hideAll fr.blks h m₂).frames = _ from h₂.2.1,
      show (hideAll fr.blks h m₁).used = _ from h₁.2.2.1, show (hideAll fr.blks h m₂).used = _ from h₂.2.2.1,
      show (hideAll fr.blks h m₁).peak = _ from h₁.2.2.2, show (hideAll fr.blks h m₂).peak = _ from h₂.2.2.2,
      copies_hideAll, copies_hideAll, hf, hu, hp, hc]
    exact congrArg (fun bl => Glob.mk bl m₂.frames m₂.used m₂.peak m₂.copies) hb

end LLVM2Lean.IR.MemInst
