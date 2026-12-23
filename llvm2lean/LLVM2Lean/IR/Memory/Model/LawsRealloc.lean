import LLVM2Lean.IR.Memory.Model.LawsAlloc
import LLVM2Lean.IR.Memory.Model.Effects

/-!
# The laws of the allocating compositions and of `freeCopy`

The per-law lemmas the six law lemmas of `Model.Laws` dispatch to for `allocCopy`, `calloc`,
`realloc` and `freeCopy`, from the step facts of `Model.LawsAlloc`. Read determinism is where
their created cells matter: the new block's id and address are fixed by `glob` (`alloc_congr`,
`malloc_congr`; for `realloc`, on the memory with the old block freed, `globOf_setLive`), and its
contents by the arguments or by the old block's cells in the read footprint (`readBytes_congr`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Inversion helpers for `Model.Laws` -/

theorem allocCopyRun_eq_ok {m : Mem} {size align c : Nat} {bs : List Byte}
    {r : Ptr × Mem} (h : allocCopyRun m size align bs c = .ok r) :
    bs.length ≤ size ∧ m.allocCopy size align bs c = .ok r := by
  unfold allocCopyRun at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem infoOf_pushWrite_old {m : Mem} {K : BlockMeta} {bs : List Byte} {b : BlockId}
    (hm : (m.meta? b).isSome) : infoOf (pushWrite m K bs) b = infoOf m b := by
  rw [infoOf_pushWrite, ite_eq_right]
  intro e; rw [e, meta?_size_none] at hm; cases hm

/-! ## Footprints and the base of `realloc` -/

theorem fp_realloc_val {q : Ptr} {n c : Nat} {s : Bool} {m : Mem} (hq : q ≠ Ptr.null) :
    MemInst.fp (Op.realloc (.val q) n s c) m =
      ⟨fun l => l.1 = q.blk ∧ l.2 < n ∧ (globOf m).inBlock l, fun _ => False,
        fun b => b = q.blk ∧ (globOf m).hasBlock b, fun b => b = q.blk ∧ (globOf m).hasBlock b⟩ := by
  simp [MemInst.fp, fpG, reallocFp, hq]

theorem fp_realloc_null {p : PPtr} {n c : Nat} {s : Bool} {m : Mem}
    (hp : p = .val Ptr.null ∨ p = .noprov 0) : MemInst.fp (Op.realloc p n s c) m = Footprint.empty := by
  rcases hp with rfl | rfl <;> simp [MemInst.fp, fpG, reallocFp]

theorem size_setLive (m : Mem) (b : BlockId) (lv : Live) :
    (m.setLive b lv).blocks.size = m.blocks.size := Mem.size_modifyMeta _ _ _

theorem contents_size_none_setLive {m : Mem} (hw : m.HWf) (b : BlockId) (lv : Live) (o : Nat) :
    (m.setLive b lv).contents[((m.setLive b lv).blocks.size, o)]? = none := by
  rw [size_setLive]; exact contents_size_none hw o

/-- An existing cell after `realloc`'s new block: unchanged. -/
theorem cellOf_pushWrite_setLive {m : Mem} (hw : m.HWf) {b : BlockId} {lv : Live} {K : BlockMeta}
    {bs : List Byte} {l : BlockId × Nat} (hm : (m.meta? l.1).isSome) :
    cellOf (pushWrite (m.setLive b lv) K bs) l = cellOf m l := by
  rw [cellOf_pushWrite _ K bs (contents_size_none_setLive hw b lv), ite_eq_right, cellOf_setLive]
  intro e
  rw [size_setLive] at e
  rw [e, meta?_size_none] at hm
  cases hm

/-! ## `realloc`: laws (2)–(6) -/

section realloc
variable {p : PPtr} {n c : Nat} {s : Bool} {m m' : Mem} {r : Ptr}

theorem realloc_unchanged (hw : m.HWf) (h : MemInst.run (Op.realloc p n s c) m = .ok (r, m'))
    {l : BlockId × Nat} (hm : (m.meta? l.1).isSome) : cellOf m' l = cellOf m l := by
  rcases realloc_ok h with ⟨-, hmal⟩ | ⟨q, k, -, -, -, -, rfl | ⟨x, rfl⟩⟩
  · rcases malloc_ok hmal with rfl | ⟨x, rfl⟩
    · rfl
    · exact cellOf_push_old (m' := { m with blocks := _, mark := _ }) rfl rfl hm
  · rfl
  · exact cellOf_pushWrite_setLive hw hm

theorem realloc_unchangedRec (h : MemInst.run (Op.realloc p n s c) m = .ok (r, m')) {b : BlockId}
    (hb : ¬ (MemInst.fp (Op.realloc p n s c) m).wrecs b) (hm : (m.meta? b).isSome) :
    infoOf m' b = infoOf m b := by
  rcases realloc_ok h with ⟨-, hmal⟩ | ⟨q, k, rfl, hq, hn, -, rfl | ⟨x, rfl⟩⟩
  · rcases malloc_ok hmal with rfl | ⟨x, rfl⟩
    · rfl
    · simp only [infoOf]; rw [meta?_push_old rfl hm]
  · rfl
  · rw [infoOf_pushWrite, ite_eq_right, infoOf_setLive_ne]
    · intro e; subst e
      apply hb; rw [fp_realloc_val hq]; exact ⟨rfl, (hasBlock_glob m q.blk).mpr hm⟩
    · intro e
      rw [size_setLive] at e
      rw [e, meta?_size_none] at hm
      cases hm

theorem realloc_create_covered (hw : m.HWf) (h : MemInst.run (Op.realloc p n s c) m = .ok (r, m'))
    {l : BlockId × Nat} (h₁ : cellOf m l = none) (h₂ : (cellOf m' l).isSome) :
    infoOf m l.1 = none := by
  rcases realloc_ok h with ⟨-, hmal⟩ | ⟨q, k, -, -, -, -, rfl | ⟨x, rfl⟩⟩
  · rcases malloc_ok hmal with rfl | ⟨x, rfl⟩
    · rw [h₁] at h₂; cases h₂
    · have hc := created_push (m' := { m with blocks := _, mark := _ }) rfl rfl h₁ h₂
      simp [infoOf, hc.2]
  · rw [h₁] at h₂; cases h₂
  · have hc := created_pushWrite (contents_size_none_setLive hw q.blk .freed)
      (by rw [cellOf_setLive]; exact h₁) h₂
    rw [size_setLive] at hc
    simp [infoOf, hc.1, meta?_size_none]

theorem realloc_glob_rel (h : MemInst.run (Op.realloc p n s c) m = .ok (r, m')) :
    MemInst.GRel (globOf m) (globOf m') := by
  rcases realloc_ok h with ⟨-, hmal⟩ | ⟨q, k, -, -, -, -, rfl | ⟨x, rfl⟩⟩
  · rcases malloc_ok hmal with rfl | ⟨x, rfl⟩
    · exact GRel.refl _
    · exact grel_push rfl rfl fun _ _ h => h
  · exact GRel.refl _
  · exact GRel.trans (grel_setLive m q.blk .freed) (grel_push rfl rfl fun _ _ h => h)

end realloc

/-! ## (7) Read determinism -/

/-- **(7) for `allocCopy`**: `allocCopy_congr`, `effect_pushWrite`. -/
theorem allocCopy_readDet {size align c : Nat} {bs : List Byte} {m₁ m₂ : Mem} (hw₁ : m₁.HWf)
    (hw₂ : m₂.HWf) (hg : globOf m₁ = globOf m₂) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.allocCopy size align bs c) m₁) m₁ m₂
      (MemInst.run (Op.allocCopy size align bs c) m₁) (MemInst.run (Op.allocCopy size align bs c) m₂) := by
  show OutcomeAgree _ m₁ m₂ (allocCopyRun m₁ size align bs c) (allocCopyRun m₂ size align bs c)
  rcases allocCopy_congr (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked) size align bs c
    with ⟨e, h₁, h₂⟩ | ⟨x, -, h₁, h₂⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    exact ⟨by rw [size_eq_of_glob hg], effect_pushWrite (contents_size_none hw₁)
      (contents_size_none hw₂) hg (fun _ h => h.elim) (fun _ h => h.elim)⟩

/-- **(7) for `calloc`**: `calloc_congr`, `effect_pushWrite`. -/
theorem calloc_readDet {k n c : Nat} {s : Bool} {m₁ m₂ : Mem} (hw₁ : m₁.HWf) (hw₂ : m₂.HWf)
    (hg : globOf m₁ = globOf m₂) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.calloc k n s c) m₁) m₁ m₂
      (MemInst.run (Op.calloc k n s c) m₁) (MemInst.run (Op.calloc k n s c) m₂) := by
  show OutcomeAgree _ m₁ m₂ (m₁.calloc k n s c) (m₂.calloc k n s c)
  rcases calloc_congr hg (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked) hw₁.nonnull k n s c with ⟨e, h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
  · rw [h₁, h₂]
    exact ⟨by rw [size_eq_of_glob hg], effect_pushWrite (contents_size_none hw₁)
      (contents_size_none hw₂) hg (fun _ h => h.elim) (fun _ h => h.elim)⟩

/-- **(7) for `realloc`**: a null `p` is `malloc`'s branch; otherwise the checks read the old
block's record, the allocation the global part of the memory with the old block freed, and the
copy the old block's cells (all in the read footprint). -/
theorem realloc_readDet {p : PPtr} {n c : Nat} {s : Bool} {m₁ m₂ : Mem} (hw₁ : m₁.HWf)
    (hw₂ : m₂.HWf) (hg : globOf m₁ = globOf m₂)
    (hr : ∀ l, (MemInst.fp (Op.realloc p n s c) m₁).reads l → cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemInst.fp (Op.realloc p n s c) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.realloc p n s c) m₁) m₁ m₂
      (MemInst.run (Op.realloc p n s c) m₁) (MemInst.run (Op.realloc p n s c) m₂) := by
  show OutcomeAgree _ m₁ m₂ (m₁.realloc p n s c) (m₂.realloc p n s c)
  by_cases hp : p = .val Ptr.null ∨ p = .noprov 0
  · rw [realloc_null _ hp, realloc_null _ hp, fp_realloc_null hp]
    rcases malloc_congr (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked)
      (fam := .malloc) (size := n) (align := 16) (s := s) (c := c) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂]
      exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
    · rw [h₁, h₂, ← size_eq_of_glob hg]
      exact ⟨rfl, effect_push hw₁ hw₂ hg rfl rfl rfl rfl
        ⟨congrArg Glob.frames hg, congrArg Glob.used hg, congrArg Glob.peak hg,
          congrArg Glob.copies hg⟩
        (fun _ h => h) (fun _ h => h)⟩
  · rw [realloc_eq _ hp, realloc_eq _ hp]
    have hchk : reallocCheck p n m₁.meta? = reallocCheck p n m₂.meta? :=
      reallocCheck_congr fun q hq => by
        subst hq
        have hq0 : q ≠ Ptr.null := fun e => hp (Or.inl (by rw [e]))
        exact meta?_eq_of_glob' hg fun hs => hrr q.blk (by
          rw [fp_realloc_val hq0]; exact ⟨rfl, (hasBlock_glob m₁ q.blk).mpr hs⟩)
    rw [← hchk]
    cases hc : reallocCheck p n m₁.meta? with
    | error e => exact rfl
    | ok qk =>
      obtain ⟨q, k⟩ := qk
      obtain ⟨rfl, hn, hk₁⟩ := reallocCheck_ok hc
      have hq0 : q ≠ Ptr.null := fun e => hp (Or.inl (by rw [e]))
      have hfp := fp_realloc_val (m := m₁) (s := s) (c := c) (n := n) hq0
      rw [hfp] at hr hrr ⊢
      have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
        hrr q.blk ⟨rfl, (hasBlock_glob m₁ q.blk).mpr hs⟩
      have hg' := globOf_setLive hg hk .freed
      have hbs : m₁.readBytes q.blk 0 (min k.size n) = m₂.readBytes q.blk 0 (min k.size n) :=
        Mem.readBytes_congr fun i hi =>
          byteAt_eq_of_cellOf hk₁ (hk.symm.trans hk₁) (by omega)
            (hr _ ⟨rfl, by show 0 + i < n; omega,
              (inBlock_glob m₁ _).mpr (cellOf_isSome.mpr ⟨k, hk₁, by show 0 + i < k.size; omega⟩)⟩)
      dsimp only
      rcases malloc_congr (place_eq_of_glob hg' (hw₁.placed.marked.setLive _ _)
          (hw₂.placed.marked.setLive _ _)) (fam := .malloc) (size := n) (align := 16) (s := s) (c := c) with
        ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
      · rw [h₁, h₂]; exact rfl
      · rw [h₁, h₂]
        simp only [ite_true]
        exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun b h => hrr b h)⟩
      · rw [h₁, h₂]
        have hs₀ := size_eq_of_glob hg'
        have hne : (⟨(m₁.setLive q.blk .freed).blocks.size, 0, []⟩ : Ptr) ≠ Ptr.null := fun e => by
          have h0 : (m₁.setLive q.blk .freed).blocks.size = 0 := congrArg Ptr.blk e
          rw [size_setLive] at h0
          have := hw₁.nonnull
          omega
        have hne₂ : (⟨(m₂.setLive q.blk .freed).blocks.size, 0, []⟩ : Ptr) ≠ Ptr.null := by
          rw [← hs₀]; exact hne
        simp only [hne, hne₂, ite_false]
        rw [hbs]
        refine ⟨by rw [hs₀], EffectAgree.of_pre (effect_pushWrite
          (contents_size_none_setLive hw₁ q.blk .freed) (contents_size_none_setLive hw₂ q.blk .freed)
          hg' (fun _ h => h.elim) fun b hb => ⟨?_, ?_⟩) (cellOf_setLive m₁ q.blk .freed)
          (cellOf_setLive m₂ q.blk .freed) (infoOf_setLive_isSome m₁ q.blk .freed)
          (infoOf_setLive_isSome m₂ q.blk .freed)⟩
        · obtain ⟨rfl, hb'⟩ := hb
          rw [size_setLive]
          have := (hasBlock_glob m₁ _).mp hb'
          intro e; rw [e, meta?_size_none] at this; cases this
        · obtain ⟨rfl, -⟩ := hb
          simp only [infoOf, Mem.setLive, Mem.meta?_modifyMeta_self, hk]

/-- **(7) for `freeCopy`**: the guard reads the copy mark (static, so global), the step one
record. -/
theorem freeCopy_readDet {v : Val} {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂)
    (hrr : ∀ b, (MemInst.fp (Op.freeCopy v) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.freeCopy v) m₁) m₁ m₂
      (MemInst.run (Op.freeCopy v) m₁) (MemInst.run (Op.freeCopy v) m₂) := by
  show OutcomeAgree _ m₁ m₂ (freeCopyRun m₁ v) (freeCopyRun m₂ v)
  have hc : m₁.copyAt = m₂.copyAt := copyAt_eq_of_glob hg
  match v with
  | .ptr (.val q) =>
    unfold freeCopyRun
    dsimp only
    rw [hc]
    by_cases hq : m₂.copyAt q.blk = true
    · rw [ite_eq_left hq, ite_eq_left hq]
      have hk : m₁.meta? q.blk = m₂.meta? q.blk := meta?_eq_of_glob' hg fun hs =>
        hrr q.blk ⟨rfl, (hasBlock_glob m₁ q.blk).mpr hs⟩
      exact ⟨rfl, effect_setLive hg hk .dead (fun _ h => h.elim) (fun _ h => h.1)⟩
    · rw [ite_eq_right hq, ite_eq_right hq]; exact rfl
  | .ptr .poison => exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
  | .ptr (.noprov _ ..) => exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
  | .int .. | .byte _ | .vec .. | .agg .. | .unit =>
    exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩

/-! ## `freeCopy`'s guard, from the copy to its free -/

/-- A block that exists and no frame owns stays unowned along any move of the global part within
`GRel` (`GRel.unowned`), hence along any sequence of operations (`glob_rel`, `GRel.trans`). -/
theorem not_owned_of_grel {m m' : Mem} (hg : MemInst.GRel (globOf m) (globOf m')) {b : BlockId}
    (hb : b < m.blocks.size) (ho : b ∉ m.owned) : b ∉ m'.owned :=
  hg.unowned b (by simpa [globOf] using hb) ho

/-- A `byval` copy, just made, exists and no frame owns it (`Mem.Wf.allocCopy_not_owned`). -/
theorem allocCopy_unowned {m m' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (hw : m.Wf) (h : MemInst.run (Op.allocCopy size align bs c) m = .ok (p, m')) :
    p.blk < m'.blocks.size ∧ p.blk ∉ m'.owned := by
  refine ⟨?_, (hw.allocCopy_not_owned (allocCopyRun_eq_ok h).2)⟩
  rcases allocCopy_congr (m₁ := m) (m₂ := m) rfl size align bs c with ⟨e, h₁, -⟩ | ⟨x, -, h₁, -⟩
  · have h' : allocCopyRun m size align bs c = .ok (p, m') := h
    rw [h₁] at h'; cases h'
  · have h' : allocCopyRun m size align bs c = .ok (p, m') := h
    rw [h₁] at h'
    cases h'
    simp [pushWrite, Mem.writeBytes]

/-- **A `byval` copy, just made, is marked as one** (`Mem.allocCopy_copyAt`): what `freeCopy`'s
guard reads at its free. -/
theorem run_allocCopy_copyAt {m m' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : MemInst.run (Op.allocCopy size align bs c) m = .ok (p, m')) : m'.copyAt p.blk = true :=
  Mem.allocCopy_copyAt (allocCopyRun_eq_ok h).2

/-- **From the copy to its free**: a block marked as a copy at `m₀` (a `byval` copy when made,
`run_allocCopy_copyAt`), with the global part moved within `GRel` since, passes `freeCopy`'s guard
at `m` (`copyAt_of_grel`): the handler's `freeCopy` is `Mem.freeCopy` there. -/
theorem run_freeCopy_of_grel {m₀ m : Mem} {p : Ptr} (hc : m₀.copyAt p.blk = true)
    (hg : MemInst.GRel (globOf m₀) (globOf m)) :
    MemInst.run (Op.freeCopy (.ptr (.val p))) m = .ok ((), m.freeCopy (.ptr (.val p))) :=
  run_freeCopy fun q hq => by
    cases hq
    exact copyAt_of_grel hg hc

end LLVM2Lean.IR.MemInst
