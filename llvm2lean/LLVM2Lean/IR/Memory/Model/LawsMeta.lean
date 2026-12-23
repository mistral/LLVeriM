import LLVM2Lean.IR.Memory.Model.Bulk

/-!
# The flags and the poison writes in the generic view

The step facts and the per-law lemmas of the operations that change a record's flags or forget
bytes, which the six law lemmas of `Model.Laws` dispatch to:

* **flags**: `escape b` (unknown code may access the block, docs: calls, "Escape: what the
  environment can reach") and `setHidden b h` (a `byval` copy hidden during a `tail` call, docs:
  calls, "Tail calls") update one record by `modifyMeta`, keeping its size, lifecycle and static
  fields: the cells and the separable records are unchanged, and the global part moves as a function
  of itself (`globOf_modifyMeta`), within `GRel` (`escaped` only grows, `hidden` is free);
* **poison writes**: `poisonRange`, `poisonFrom` and `poisonArg` (the memory a `dead_on_return` /
  `dead_on_unwind` argument leaves dead, docs: attributes and operand bundles, "dead_on_unwind and
  dead_on_return") forget the bytes of a set `W` of cells (`Mem.eraseRange`): `Erases m m' W` says
  that the existing cells of `W` now hold no byte and nothing else changed. `poisonArg` leaves a
  freed block alone, and freed is told from dead only by the record: it reads the record, and reads
  the cells it may write (`poisonArgFp`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Flags: `modifyMeta` by a map that keeps size, lifecycle and static fields -/

theorem cellOf_modifyMeta (m : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).size = k.size) : cellOf (m.modifyMeta b f) = cellOf m := by
  refine cellOf_eq_of_sizes (fun b' => ?_) rfl
  rw [Mem.meta?_modifyMeta]
  split <;> simp [Option.map_map, Function.comp_def, hf]

theorem infoOf_modifyMeta (m : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).live = k.live) : infoOf (m.modifyMeta b f) = infoOf m := by
  funext b'
  simp only [infoOf, Mem.meta?_modifyMeta]
  split <;> simp [Option.map_map, Function.comp_def, hf]

/-- A record update that commutes with `normLive` moves `glob` as a function of `glob`. -/
theorem globOf_modifyMeta (m : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, normLive (f k) = f (normLive k)) :
    globOf (m.modifyMeta b f) =
      ⟨(globOf m).blocks.modify b f, m.frames, m.used, m.peak, m.copies⟩ := by
  simp only [globOf, Mem.modifyMeta, Glob.mk.injEq, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split <;> cases m.blocks[i]? <;> simp [hf]

theorem globOf_modifyMeta_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (b : BlockId)
    {f : BlockMeta → BlockMeta} (hf : ∀ k, normLive (f k) = f (normLive k)) :
    globOf (m₁.modifyMeta b f) = globOf (m₂.modifyMeta b f) := by
  have hf' : m₁.frames = m₂.frames := frames_eq_of_glob hg
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
  have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
  rw [globOf_modifyMeta m₁ b hf, globOf_modifyMeta m₂ b hf, hg, hf', hu, hp, hc]

/-- A record update that keeps the static fields and never clears `escaped` moves `glob` within
`GRel`. -/
theorem grel_modifyMeta (m : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hs : ∀ k, stat (f k) = stat k) (he : ∀ k, k.escaped = true → (f k).escaped = true) :
    MemInst.GRel (globOf m) (globOf (m.modifyMeta b f)) where
  count := by simp [globOf, Mem.modifyMeta]
  static i k h := by
    simp only [globOf, Array.getElem?_map] at h
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [globOf, Mem.modifyMeta, Array.getElem?_map, Array.getElem?_modify]
    split
    · exact ⟨normLive (f k₀), by rw [hk₀]; rfl, hs k₀, fun h' => he k₀ h'⟩
    · exact ⟨normLive k₀, by rw [hk₀]; rfl, rfl, id⟩
  peak := Nat.le_refl _
  unowned _ _ h := h

/-- The update of `escape`. -/
abbrev escOne (k : BlockMeta) : BlockMeta := { k with escaped := true }

/-- The update of `setHidden`. -/
abbrev hidOne (h : Bool) (k : BlockMeta) : BlockMeta := { k with hidden := h }

/-- The update of `setNoModRef`. -/
abbrev nmrOne (v : Bool) (k : BlockMeta) : BlockMeta := { k with noModRef := v }

/-! ## `setNoModRef`: `nmrOne` over a list of blocks -/

theorem setNoModRef_cons (m : Mem) (b : BlockId) (bs : List BlockId) (v : Bool) :
    m.setNoModRef (b :: bs) v = (m.modifyMeta b (nmrOne v)).setNoModRef bs v := rfl

theorem cellOf_setNoModRef (m : Mem) (bs : List BlockId) (v : Bool) :
    cellOf (m.setNoModRef bs v) = cellOf m := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    rw [setNoModRef_cons, ih]; exact cellOf_modifyMeta m b (f := nmrOne v) fun _ => rfl

theorem infoOf_setNoModRef (m : Mem) (bs : List BlockId) (v : Bool) :
    infoOf (m.setNoModRef bs v) = infoOf m := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    rw [setNoModRef_cons, ih]; exact infoOf_modifyMeta m b (f := nmrOne v) fun _ => rfl

theorem globOf_setNoModRef_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (bs : List BlockId)
    (v : Bool) : globOf (m₁.setNoModRef bs v) = globOf (m₂.setNoModRef bs v) := by
  induction bs generalizing m₁ m₂ with
  | nil => exact hg
  | cons b bs ih =>
    rw [setNoModRef_cons, setNoModRef_cons]
    exact ih (globOf_modifyMeta_congr hg b (f := nmrOne v) fun _ => rfl)

theorem grel_setNoModRef (m : Mem) (bs : List BlockId) (v : Bool) :
    MemInst.GRel (globOf m) (globOf (m.setNoModRef bs v)) := by
  induction bs generalizing m with
  | nil => exact GRel.refl _
  | cons b bs ih =>
    rw [setNoModRef_cons]
    exact (grel_modifyMeta m b (f := nmrOne v) (fun _ => rfl) (fun _ h => h)).trans (ih _)

/-! ## Poison writes: forgetting the bytes of a set of cells -/

/-- **`m'` is `m` with the bytes of the existing cells of `W` forgotten** (they read as poison):
the records, frames, `used` and `peak` are unchanged; a cell of `W` holds no byte; every other
cell is unchanged. -/
structure Erases (m m' : Mem) (W : BlockId × Nat → Prop) : Prop where
  blocks : m'.blocks = m.blocks
  frames : m'.frames = m.frames
  used : m'.used = m.used
  peak : m'.peak = m.peak
  copies : m'.copies = m.copies
  cells_in : ∀ l, W l → (cellOf m l).isSome → cellOf m' l = some none
  cells_out : ∀ l, ¬ W l → cellOf m' l = cellOf m l

namespace Erases

variable {m m' m'' : Mem} {W W' : BlockId × Nat → Prop}

theorem glob (E : Erases m m' W) : globOf m' = globOf m := by
  simp only [globOf, E.blocks, E.frames, E.used, E.peak, E.copies]

theorem info (E : Erases m m' W) : infoOf m' = infoOf m := by
  funext b; simp only [infoOf, Mem.meta?, E.blocks]

theorem isSome (E : Erases m m' W) (l : BlockId × Nat) :
    (cellOf m' l).isSome = (cellOf m l).isSome := by
  rw [Bool.eq_iff_iff, cellOf_isSome, cellOf_isSome]
  simp only [Mem.meta?, E.blocks]

theorem refl (m : Mem) : Erases m m (fun _ => False) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h.elim, fun _ _ => rfl⟩

/-- `W` matters only at existing cells. -/
theorem congr (E : Erases m m' W) (h : ∀ l, (cellOf m l).isSome → (W l ↔ W' l)) :
    Erases m m' W' where
  blocks := E.blocks
  frames := E.frames
  used := E.used
  peak := E.peak
  copies := E.copies
  cells_in l hw hs := E.cells_in l ((h l hs).mpr hw) hs
  cells_out l hw := by
    by_cases hs : (cellOf m l).isSome
    · exact E.cells_out l (fun h' => hw ((h l hs).mp h'))
    · have hs' : (cellOf m' l).isSome = false := by rw [E.isSome l]; simpa using hs
      cases h₁ : cellOf m l with
      | some _ => rw [h₁] at hs; simp at hs
      | none => cases h₂ : cellOf m' l with
        | some _ => rw [h₂] at hs'; simp at hs'
        | none => rfl

theorem trans (E₁ : Erases m m' W) (E₂ : Erases m' m'' W') : Erases m m'' (fun l => W l ∨ W' l) where
  blocks := E₂.blocks.trans E₁.blocks
  frames := E₂.frames.trans E₁.frames
  used := E₂.used.trans E₁.used
  peak := E₂.peak.trans E₁.peak
  copies := E₂.copies.trans E₁.copies
  cells_in l hw hs := by
    by_cases h₂ : W' l
    · exact E₂.cells_in l h₂ (by rw [E₁.isSome l]; exact hs)
    · rw [E₂.cells_out l h₂]
      exact E₁.cells_in l (hw.resolve_right h₂) hs
  cells_out l hw := by
    rw [E₂.cells_out l (fun h => hw (Or.inr h)), E₁.cells_out l (fun h => hw (Or.inl h))]

/-- A cell outside the written footprint `W ∩ inBlock` keeps its value (law 2). -/
theorem unchanged (E : Erases m m' W) {l : BlockId × Nat} (hl : ¬ (W l ∧ (globOf m).inBlock l))
    (hs : (cellOf m l).isSome) : cellOf m' l = cellOf m l :=
  E.cells_out l fun hw => hl ⟨hw, (inBlock_glob m l).mpr hs⟩

end Erases

theorem cellOf_eraseRange_in {m : Mem} {b : BlockId} {o n : Nat} {l : BlockId × Nat}
    (hin : cellsIn b o n l) (hs : (cellOf m l).isSome) :
    cellOf { m with contents := Mem.eraseRange m.contents b o n } l = some none := by
  obtain ⟨k, hk, hlt⟩ := cellOf_isSome.mp hs
  have hm : ({ m with contents := Mem.eraseRange m.contents b o n } : Mem).meta? l.1 = some k := hk
  unfold cellOf
  rw [hm]
  dsimp only
  rw [ite_eq_left hlt, getElem?_eraseRange, ite_eq_left hin]

theorem erases_poisonRange (m : Mem) (b : BlockId) (o n : Nat) :
    Erases m (m.poisonRange b o n) (cellsIn b o n) where
  blocks := rfl
  frames := rfl
  used := rfl
  peak := rfl
  copies := rfl
  cells_in _ hin hs := cellOf_eraseRange_in hin hs
  cells_out l hin := cellOf_eq_at rfl (by
    show (Mem.eraseRange m.contents b o n)[l]? = m.contents[l]?
    rw [getElem?_eraseRange, ite_eq_right hin])

theorem erases_poisonFrom (m : Mem) (b : BlockId) (o : Nat) :
    Erases m (m.poisonFrom b o) (fun l => l.1 = b ∧ o ≤ l.2) := by
  unfold Mem.poisonFrom
  cases hk : m.meta? b with
  | none =>
    refine (Erases.refl m).congr fun l hs => ⟨False.elim, fun ⟨hb, _⟩ => ?_⟩
    obtain ⟨k, hk', -⟩ := cellOf_isSome.mp hs
    rw [hb, hk] at hk'; cases hk'
  | some k =>
    refine (erases_poisonRange m b o (k.size - o)).congr fun l hs => ?_
    obtain ⟨k', hk', hlt⟩ := cellOf_isSome.mp hs
    constructor
    · rintro ⟨hb, ho, -⟩; exact ⟨hb, ho⟩
    · rintro ⟨hb, ho⟩
      rw [hb, hk] at hk'; cases hk'
      exact ⟨hb, ho, by omega⟩

theorem erases_foldl_poisonRange (b : BlockId) : ∀ (rs : List (Nat × Nat)) (m : Mem),
    Erases m (rs.foldl (fun m (oc : Nat × Nat) => m.poisonRange b oc.1 oc.2) m)
      (fun l => ∃ r ∈ rs, cellsIn b r.1 r.2 l)
  | [], m => (Erases.refl m).congr fun _ _ => by simp
  | r :: rs, m => ((erases_poisonRange m b r.1 r.2).trans (erases_foldl_poisonRange b rs _)).congr
      fun _ _ => by simp

/-- The cells `poisonArg n` erases in the block `p` points into, read off the record: none of a
freed or read-only block (`Mem.poisonArg`). -/
def argErased (m : Mem) (n : Option Nat) (p : Ptr) (l : BlockId × Nat) : Prop :=
  ∃ k, m.meta? p.blk = some k ∧ k.live ≠ .freed ∧ k.readOnly = false ∧ l.1 = p.blk ∧
    match n with
    | none => True
    | some N => ∃ r ∈ initializesRuns k.size p.off.toNat N, r.1 ≤ l.2 ∧ l.2 < r.1 + r.2

theorem argErased_congr {m₁ m₂ : Mem} {p : Ptr} (hk : m₁.meta? p.blk = m₂.meta? p.blk)
    (n : Option Nat) : argErased m₁ n p = argErased m₂ n p := by
  funext l; simp only [argErased, hk]

theorem erases_poisonArg (m : Mem) (n : Option Nat) (p : Ptr) :
    Erases m (m.poisonArg n (.ptr (.val p))) (argErased m n p) := by
  unfold Mem.poisonArg
  dsimp only
  split
  · rename_i k hk
    by_cases hc : (k.live == .freed || k.readOnly) = true
    · rw [ite_eq_left hc]
      refine (Erases.refl m).congr fun l _ => ⟨False.elim, fun he => ?_⟩
      obtain ⟨k', hk', hf, hro, -⟩ := he
      rw [hk] at hk'; cases hk'
      simp [hf, hro] at hc
    · rw [ite_eq_right hc]
      have hf : k.live ≠ .freed := fun h => hc (by simp [h])
      have hro : k.readOnly = false := by
        cases h : k.readOnly
        · rfl
        · exact absurd (by simp [h]) hc
      cases n with
      | none =>
        refine (erases_poisonFrom m p.blk 0).congr fun l _ => ⟨fun hb => ?_, fun he => ?_⟩
        · exact ⟨k, hk, hf, hro, hb.1, trivial⟩
        · obtain ⟨k', -, -, -, hb, -⟩ := he; exact ⟨hb, Nat.zero_le _⟩
      | some N =>
        refine (erases_foldl_poisonRange p.blk _ m).congr fun l _ => ⟨fun hr => ?_, fun he => ?_⟩
        · obtain ⟨r, hr, hb, h1, h2⟩ := hr; exact ⟨k, hk, hf, hro, hb, r, hr, h1, h2⟩
        · obtain ⟨k', hk', -, -, hb, r, hr, h1, h2⟩ := he
          rw [hk] at hk'; cases hk'
          exact ⟨r, hr, hb, h1, h2⟩
  · rename_i hk
    refine (Erases.refl m).congr fun l _ => ⟨False.elim, fun he => ?_⟩
    obtain ⟨k, hk', -⟩ := he
    rw [hk] at hk'; cases hk'

/-- A cell `poisonArg` erases lies in its footprint (`poisonArgCells`, read off `glob`). -/
theorem poisonArgCells_of_erased {m : Mem} {n : Option Nat} {p : Ptr} {l : BlockId × Nat}
    (he : argErased m n p l) (hs : (cellOf m l).isSome) : poisonArgCells n p (globOf m) l := by
  obtain ⟨k, hk, -, hro, hb, hrun⟩ := he
  refine ⟨hb, (inBlock_glob m l).mpr hs, normLive k, ?_, hro, hrun⟩
  simp only [globOf, Array.getElem?_map]
  exact congrArg (Option.map normLive) hk

/-- The poison writes as one shape: `Erases` over a set read off the arguments and the block's
record, or nothing. -/
theorem poison_erases {o : Op Unit} {m m' : Mem} {v : Unit}
    (ho : (∃ b x n, o = Op.poisonRange b x n) ∨ (∃ b x, o = Op.poisonFrom b x) ∨
      ∃ n w, o = Op.poisonArg n w)
    (h : MemInst.run o m = .ok (v, m')) : ∃ W, Erases m m' W ∧
      ∀ l, W l → (cellOf m l).isSome → (MemInst.fp o m).wcells l := by
  rcases ho with ⟨b, x, n, rfl⟩ | ⟨b, x, rfl⟩ | ⟨n, w, rfl⟩
  · cases h
    exact ⟨_, erases_poisonRange m b x n, fun l hw hs => ⟨hw, (inBlock_glob m l).mpr hs⟩⟩
  · cases h
    exact ⟨_, erases_poisonFrom m b x, fun l hw hs => ⟨hw, (inBlock_glob m l).mpr hs⟩⟩
  · cases h
    match w with
    | .ptr (.val p) =>
      exact ⟨_, erases_poisonArg m n p, fun l hw hs => poisonArgCells_of_erased hw hs⟩
    | .ptr .poison => exact ⟨_, Erases.refl m, fun _ h => h.elim⟩
    | .ptr (.noprov _ ..) => exact ⟨_, Erases.refl m, fun _ h => h.elim⟩
    | .int .. | .byte _ | .vec .. | .agg .. | .unit => exact ⟨_, Erases.refl m, fun _ h => h.elim⟩

section poison
variable {o : Op Unit} {m m' : Mem} {v : Unit}
  (ho : (∃ b x n, o = Op.poisonRange b x n) ∨ (∃ b x, o = Op.poisonFrom b x) ∨
    ∃ n w, o = Op.poisonArg n w)
  (h : MemInst.run o m = .ok (v, m'))
include ho h

/-- (2) for the poison writes. -/
theorem poison_unchanged {l : BlockId × Nat} (hl : ¬ (MemInst.fp o m).wcells l)
    (hs : (cellOf m l).isSome) : cellOf m' l = cellOf m l := by
  obtain ⟨W, E, hW⟩ := poison_erases ho h
  exact E.cells_out l fun hw' => hl (hW l hw' hs)

/-- The poison writes keep the records, the global part and the existence of every cell. -/
theorem poison_view : infoOf m' = infoOf m ∧ globOf m' = globOf m ∧
    ∀ l, (cellOf m' l).isSome = (cellOf m l).isSome := by
  obtain ⟨W, E, -⟩ := poison_erases ho h
  exact ⟨E.info, E.glob, E.isSome⟩

end poison

/-- **Effects of two runs that forget the bytes of the same set `W`**: each written cell is in `W`
(both hold no byte) or agrees before (both unchanged). -/
theorem effect_erases {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ m₁' m₂' : Mem}
    {W : BlockId × Nat → Prop} (hg : globOf m₁ = globOf m₂) (E₁ : Erases m₁ m₁' W)
    (E₂ : Erases m₂ m₂' W)
    (hwc : ∀ l, f.wcells l → (cellOf m₁ l).isSome ∧ (W l ∨ cellOf m₁ l = cellOf m₂ l))
    (hwr : ∀ b, ¬ f.wrecs b) : EffectAgree (μ := Mem) f m₁ m₁' m₂ m₂' where
  glob := by show globOf m₁' = globOf m₂'; rw [E₁.glob, E₂.glob, hg]
  wcells l hl := by
    obtain ⟨hs, hw⟩ := hwc l hl
    have hs₂ : (cellOf m₂ l).isSome := (inBlock_glob m₂ l).mp (hg ▸ (inBlock_glob m₁ l).mpr hs)
    show cellOf m₁' l = cellOf m₂' l
    by_cases hW : W l
    · rw [E₁.cells_in l hW hs, E₂.cells_in l hW hs₂]
    · rw [E₁.cells_out l hW, E₂.cells_out l hW, hw.resolve_left hW]
  wrecs b hb := (hwr b hb).elim
  created l h₁ h₂ := (not_created (μ := Mem) E₁.isSome h₁ h₂).elim
  createdRec b h₁ h₂ := by
    exfalso
    have h : (infoOf m₁' b).isSome := h₂
    rw [E₁.info, show infoOf m₁ b = none from h₁] at h
    simp at h

/-- **(7) for the poison writes.** `poisonRange` and `poisonFrom` erase a set fixed by their
arguments; `poisonArg` one fixed by the block's record (read), and a written cell it does not
erase (a freed block) is read, so agrees. -/
theorem poison_readDet {o : Op Unit} {m₁ m₂ : Mem}
    (ho : (∃ b x n, o = Op.poisonRange b x n) ∨ (∃ b x, o = Op.poisonFrom b x) ∨
      ∃ n w, o = Op.poisonArg n w)
    (hg : globOf m₁ = globOf m₂)
    (hr : ∀ l, (MemInst.fp o m₁).reads l → cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemInst.fp o m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp o m₁) m₁ m₂ (MemInst.run o m₁) (MemInst.run o m₂) := by
  rcases ho with ⟨b, x, n, rfl⟩ | ⟨b, x, rfl⟩ | ⟨n, w, rfl⟩
  · exact ⟨rfl, effect_erases hg (erases_poisonRange m₁ b x n) (erases_poisonRange m₂ b x n)
      (fun l hl => ⟨(inBlock_glob m₁ l).mp hl.2, Or.inl hl.1⟩) (fun _ h => h)⟩
  · exact ⟨rfl, effect_erases hg (erases_poisonFrom m₁ b x) (erases_poisonFrom m₂ b x)
      (fun l hl => ⟨(inBlock_glob m₁ l).mp hl.2, Or.inl hl.1⟩) (fun _ h => h)⟩
  · refine ⟨rfl, ?_⟩
    match w with
    | .ptr (.val p) =>
      have hk : m₁.meta? p.blk = m₂.meta? p.blk := meta?_eq_of_glob' hg fun hs =>
        hrr p.blk ⟨rfl, (hasBlock_glob m₁ p.blk).mpr hs⟩
      have E₂ := erases_poisonArg m₂ n p
      rw [← argErased_congr hk] at E₂
      exact effect_erases hg (erases_poisonArg m₁ n p) E₂
        (fun l hl => ⟨(inBlock_glob m₁ l).mp hl.2.1, Or.inr (hr l hl)⟩) (fun _ h => h)
    | .ptr .poison => exact EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)
    | .ptr (.noprov _ ..) => exact EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)
    | .int .. | .byte _ | .vec .. | .agg .. | .unit =>
      exact EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)

end LLVM2Lean.IR.MemInst
