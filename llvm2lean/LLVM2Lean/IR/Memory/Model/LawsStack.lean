import LLVM2Lean.IR.Memory.Model.Effects

/-!
# `stacksave` and `stackrestore` in the generic view

The step facts and the per-law lemmas of the stack intrinsics (`LangRef c46feed:15557-15563`), which
the six law lemmas of `Model.Laws` dispatch to. The frame's saves are global (`Glob.frames`):

* `stacksave` is an `alloca` of a zero-size token block (`saved`: no cell, a new alive record)
  that also records the token and the bytes in use in the innermost frame; both runs from equal
  `glob` append the same block (`alloca_congr`, `effect_push`);
* `stackrestore tok` ends (dead, not freed) the blocks the frame registered after the token and
  replaces the frames and `used` (`restored`); what it does is read off the frames alone
  (`restorePlan`), so both runs fail alike or end the same blocks (`effect_restored`, the shape of
  `popFrame`'s `effect_popped`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## `stacksave` -/

/-- The memory after `stacksave`: the token's zero-size alive block appended (address `x`),
registered in the innermost frame `fr` (`frs` below it), with the bytes in use. -/
abbrev saved (m : Mem) (x : Nat) (fr : Frame) (frs : List Frame) : Mem :=
  { m with blocks := m.blocks.push (newMeta 0 1 x .stack .alive),
           frames := { fr with blks := m.blocks.size :: fr.blks,
                               saves := (m.blocks.size, m.used) :: fr.saves } :: frs,
           mark := m.hwm }

theorem stacksave_eq (m : Mem) (c : Nat) : m.stacksave c = match m.alloca 0 1 false c with
    | .ok (p, m') => match m'.frames with
      | fr :: frs => .ok (p, { m' with frames := { fr with saves := (p.blk, m.used) :: fr.saves } :: frs })
      | [] => .error (.illFormed "stacksave outside a function frame")
    | .error e => .error e := by
  unfold Mem.stacksave
  simp only [bind, Except.bind, pure, Except.pure]
  cases m.alloca 0 1 false c <;> rfl

/-- **`stacksave` agreement**: as `alloca` (`alloca_congr`); the saves record the global `used`. -/
theorem stacksave_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (hp : m₁.place = m₂.place)
    (c : Nat) :
    (∃ e, m₁.stacksave c = .error e ∧ m₂.stacksave c = .error e) ∨
    ∃ x fr frs, m₁.frames = fr :: frs ∧
      m₁.stacksave c = .ok (⟨m₁.blocks.size, 0, []⟩, saved m₁ x fr frs) ∧
      m₂.stacksave c = .ok (⟨m₂.blocks.size, 0, []⟩, saved m₂ x fr frs) := by
  rw [stacksave_eq, stacksave_eq]
  rcases alloca_congr hg hp (size := 0) (align := 1) (d := false) (c := c) with
    ⟨e, h₁, h₂⟩ | ⟨x, fr, frs, hf, h₁, h₂⟩
  · rw [h₁, h₂]; exact Or.inl ⟨e, rfl, rfl⟩
  · rw [h₁, h₂]; exact Or.inr ⟨x, fr, frs, hf, rfl, rfl⟩

theorem stacksave_ok {m m' : Mem} {c : Nat} {p : Ptr} (h : m.stacksave c = .ok (p, m')) :
    ∃ x fr frs, m.frames = fr :: frs ∧ m' = saved m x fr frs := by
  rcases stacksave_congr (m₁ := m) (m₂ := m) rfl rfl c with ⟨e, h₁, -⟩ | ⟨x, fr, frs, hf, h₁, -⟩
  · rw [h₁] at h; cases h
  · rw [h₁] at h; cases h; exact ⟨x, fr, frs, hf, rfl⟩

/-- **(7) for `stacksave`**: both runs append the same token block (`effect_push`). -/
theorem stacksave_readDet {c : Nat} {m₁ m₂ : Mem} (hw₁ : m₁.HWf) (hw₂ : m₂.HWf)
    (hg : globOf m₁ = globOf m₂) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.stacksave c) m₁) m₁ m₂
      (MemInst.run (Op.stacksave c) m₁) (MemInst.run (Op.stacksave c) m₂) := by
  show OutcomeAgree _ m₁ m₂ (m₁.stacksave c) (m₂.stacksave c)
  have hs := size_eq_of_glob hg
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  rcases stacksave_congr hg (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked) c with
    ⟨e, h₁, h₂⟩ | ⟨x, fr, frs, -, h₁, h₂⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    exact ⟨by rw [hs], effect_push hw₁ hw₂ hg rfl rfl rfl rfl
      ⟨by simp only [hs, hu], hu, congrArg Glob.peak hg, congrArg Glob.copies hg⟩ (fun _ h => h.elim)
      (fun _ h => h.elim)⟩

/-! ## `stackrestore` -/

/-- What `stackrestore tok` does, read off the frames: the blocks it frees, the new frames and the
new `used` (`Mem.stackrestore`), or its error. -/
def restorePlan (fs : List Frame) (tok : PPtr) :
    Except Outcome (List BlockId × List Frame × Nat) :=
  match tok with
  | .val t =>
    match fs with
    | [] => .error (.illFormed "stackrestore outside a function frame")
    | fr :: frs =>
      match fr.saves.find? (·.1 = t.blk), fr.blks.idxOf? t.blk with
      | some (_, u), some i =>
        .ok (fr.blks.take i, { fr with blks := fr.blks.drop i,
                                       saves := fr.saves.dropWhile (·.1 ≠ t.blk) } :: frs, u)
      | _, _ => .error Mem.restoreNotLive
  | _ => .error Mem.restoreNotToken

/-- The memory after ending `bs` (dead) and replacing the frames and `used` (`popFrame`'s `popped` is
the case of a whole frame). -/
abbrev restored (m : Mem) (bs : List BlockId) (F : List Frame) (u : Nat) : Mem :=
  { m.endAll bs with frames := F, used := u }

theorem stackrestore_eq (m : Mem) (tok : PPtr) :
    m.stackrestore tok = match restorePlan m.frames tok with
      | .ok (bs, F, u) => .ok (restored m bs F u)
      | .error e => .error e := by
  cases tok with
  | poison => rfl
  | noprov _ => rfl
  | val t =>
    unfold Mem.stackrestore restorePlan
    simp only [bind, Except.bind, pure, Except.pure]
    cases m.frames with
    | nil => rfl
    | cons fr frs =>
      dsimp only
      cases fr.saves.find? (·.1 = t.blk) with
      | none => rfl
      | some au =>
        obtain ⟨a, u⟩ := au
        cases fr.blks.idxOf? t.blk <;> rfl

theorem restorePlan_ok {fs : List Frame} {tok : PPtr} {bs : List BlockId} {F : List Frame}
    {u : Nat} (h : restorePlan fs tok = .ok (bs, F, u)) :
    ∃ t, tok = .val t ∧ bs = restoreBlks fs t.blk := by
  cases tok with
  | poison => cases h
  | noprov _ => cases h
  | val t =>
    refine ⟨t, rfl, ?_⟩
    unfold restorePlan at h
    cases fs with
    | nil => cases h
    | cons fr frs =>
      dsimp only at h
      cases hs : fr.saves.find? (·.1 = t.blk) with
      | none => rw [hs] at h; cases h
      | some au =>
        obtain ⟨a, u'⟩ := au
        cases hi : fr.blks.idxOf? t.blk with
        | none => rw [hs, hi] at h; cases h
        | some i =>
          rw [hs, hi] at h
          cases h
          simp [restoreBlks, hi]

/-- The frames `stackrestore` leaves own only blocks the old ones owned. -/
theorem restorePlan_frames {fs : List Frame} {tok : PPtr} {bs : List BlockId} {F : List Frame}
    {u : Nat} (h : restorePlan fs tok = .ok (bs, F, u)) :
    ∀ b ∈ F.flatMap (·.blks), b ∈ fs.flatMap (·.blks) := by
  cases tok with
  | poison => cases h
  | noprov _ => cases h
  | val t =>
    unfold restorePlan at h
    cases fs with
    | nil => cases h
    | cons fr frs =>
      dsimp only at h
      cases hs : fr.saves.find? (·.1 = t.blk) with
      | none => rw [hs] at h; cases h
      | some au =>
        obtain ⟨a, u'⟩ := au
        cases hi : fr.blks.idxOf? t.blk with
        | none => rw [hs, hi] at h; cases h
        | some i =>
          rw [hs, hi] at h
          cases h
          intro b hb
          simp only [List.flatMap_cons, List.mem_append] at hb ⊢
          exact hb.imp_left List.mem_of_mem_drop

/-- **`stackrestore` agreement**: the frames are global, so both runs fail alike or free the same
blocks and set the same frames and `used`. -/
theorem stackrestore_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (tok : PPtr) :
    (∃ e, m₁.stackrestore tok = .error e ∧ m₂.stackrestore tok = .error e) ∨
    ∃ bs F u, restorePlan m₁.frames tok = .ok (bs, F, u) ∧
      m₁.stackrestore tok = .ok (restored m₁ bs F u) ∧
      m₂.stackrestore tok = .ok (restored m₂ bs F u) := by
  rw [stackrestore_eq, stackrestore_eq, ← frames_eq_of_glob hg]
  cases hp : restorePlan m₁.frames tok with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok r => obtain ⟨bs, F, u⟩ := r; exact Or.inr ⟨bs, F, u, rfl, rfl, rfl⟩

theorem stackrestore_ok {m m' : Mem} {tok : PPtr} (h : m.stackrestore tok = .ok m') :
    ∃ t F u, tok = .val t ∧ m' = restored m (restoreBlks m.frames t.blk) F u ∧
      ∀ b ∈ F.flatMap (·.blks), b ∈ m.owned := by
  rcases stackrestore_congr (m₁ := m) (m₂ := m) rfl tok with ⟨e, h₁, -⟩ | ⟨bs, F, u, hp, h₁, -⟩
  · rw [h₁] at h; cases h
  · rw [h₁] at h; cases h
    have hF := restorePlan_frames hp
    obtain ⟨t, rfl, rfl⟩ := restorePlan_ok hp
    exact ⟨t, F, u, rfl, rfl, hF⟩

theorem fp_stackrestore (t : Ptr) (m : Mem) :
    MemInst.fp (Op.stackrestore (.val t)) m =
      ⟨fun _ => False, fun _ => False,
        fun b => b ∈ restoreBlks m.frames t.blk ∧ (globOf m).hasBlock b,
        fun b => b ∈ restoreBlks m.frames t.blk ∧ (globOf m).hasBlock b⟩ := rfl

/-- Ending blocks and replacing the frames and `used` moves `glob` within `GRel`. -/
theorem grel_restored (m : Mem) (bs : List BlockId) {F : List Frame} (u : Nat)
    (hF : ∀ b ∈ F.flatMap (·.blks), b ∈ m.owned) :
    MemInst.GRel (globOf m) (globOf (restored m bs F u)) where
  count := by simp [globOf, Mem.size_endAll]
  static b k h := by
    simp only [globOf, Array.getElem?_map] at h
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨normLive (if b ∈ bs then { k₀ with live := .dead } else k₀), ?_, ?_, ?_⟩
    · show ((m.endAll bs).blocks.map normLive)[b]? = _
      rw [Array.getElem?_map, blocks_endAll_getElem?, hk₀]; rfl
    · by_cases hb : b ∈ bs <;> simp [hb, stat, normLive]
    · by_cases hb : b ∈ bs <;> simp [hb, normLive]
  peak := by simp [globOf]
  unowned b _ h h' := h (hF b h')

/-- Effects of two runs that end the same blocks and set the same frames and `used`, from
states that agree on the ended blocks' records (`effect_popped` for any list). -/
theorem effect_restored {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) {bs : List BlockId} {F : List Frame} {u : Nat}
    (hk : ∀ b ∈ bs, m₁.meta? b = m₂.meta? b) (hwc : ∀ l, ¬ f.wcells l)
    (hwr : ∀ b, f.wrecs b → b ∈ bs) :
    EffectAgree (μ := Mem) f m₁ (restored m₁ bs F u) m₂ (restored m₂ bs F u) where
  glob := by
    show globOf (restored m₁ bs F u) = globOf (restored m₂ bs F u)
    have hb := blocks_eq_of_glob hg
    have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
    have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
    simp only [globOf, peak_endAll, copies_endAll, hp, hc, Glob.mk.injEq, and_true]
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_map, blocks_endAll_getElem?]
    by_cases hi : i ∈ bs
    · have := hk i hi
      simp only [Mem.meta?] at this
      rw [this]
    · have := congrArg (·[i]?) hb
      simp only [Array.getElem?_map] at this
      simpa [hi] using this
  wcells l hl := (hwc l hl).elim
  wrecs b hb := by
    show infoOf (m₁.endAll bs) b = infoOf (m₂.endAll bs) b
    rw [infoOf_endAll, infoOf_endAll, ite_eq_left (hwr b hb), ite_eq_left (hwr b hb),
      hk b (hwr b hb)]
  created l h₁ h₂ := by
    exfalso
    have h : (cellOf (m₁.endAll bs) l).isSome := h₂
    rw [cellOf_endAll, show cellOf m₁ l = none from h₁] at h
    simp at h
  createdRec b h₁ h₂ := by
    exfalso
    have h : (infoOf (m₁.endAll bs) b).isSome := h₂
    rw [infoOf_endAll_isSome, show infoOf m₁ b = none from h₁] at h
    simp at h

/-- **(7) for `stackrestore`**: `stackrestore_congr`, `effect_restored`. -/
theorem stackrestore_readDet {tok : PPtr} {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂)
    (hrr : ∀ b, (MemInst.fp (Op.stackrestore tok) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.stackrestore tok) m₁) m₁ m₂
      (MemInst.run (Op.stackrestore tok) m₁) (MemInst.run (Op.stackrestore tok) m₂) := by
  show OutcomeAgree _ m₁ m₂ (unitAns (m₁.stackrestore tok)) (unitAns (m₂.stackrestore tok))
  rcases stackrestore_congr hg tok with ⟨e, h₁, h₂⟩ | ⟨bs, F, u, hp, h₁, h₂⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    obtain ⟨t, rfl, rfl⟩ := restorePlan_ok hp
    rw [fp_stackrestore] at hrr ⊢
    refine ⟨rfl, effect_restored hg (fun b hb => ?_) (fun _ h => h) (fun b hb => hb.1)⟩
    exact meta?_eq_of_glob' hg fun hs => hrr b ⟨hb, (hasBlock_glob m₁ b).mpr hs⟩

end LLVM2Lean.IR.MemInst
