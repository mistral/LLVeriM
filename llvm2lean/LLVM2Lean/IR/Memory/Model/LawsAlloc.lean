import LLVM2Lean.IR.Memory.Model.Steps

/-!
# The allocating compositions and `freeCopy` in the generic view

The step facts and the per-law lemmas of `allocCopy`, `calloc`, `realloc` and `freeCopy`, which the
six law lemmas of `Model.Laws` dispatch to. The first three append a block and write its first
bytes (`pushWrite`): the created cells hold values fixed by the arguments (`allocCopy`'s bytes,
`calloc`'s zeros) and by the cells read (`realloc`'s copy of the old block), so two runs from
equal `glob` that agree on the read footprint create the same cells (`effect_pushWrite`):

* `allocCopy size align bs` (a `byval` copy, docs: attributes and operand bundles, "byval copies"):
  `alloc`, the mark of the new block as a copy (`Mem.markCopy`), then the write of `bs`, behind the
  guard `bs.length ≤ size` (`allocCopyRun`);
* `calloc k n` (`Mem.calloc`): null (unchanged) or a heap block of zeros;
* `realloc p n` (docs: library functions, "Heap blocks and allocator families"): `malloc` for a null
  `p`; else, after checks on the old block's record (`reallocCheck`), the old block freed, then a
  new block placed as if it were (`malloc` on `m.setLive q.blk .freed`), holding the old block's
  first `min size n` bytes; a null answer leaves the memory unchanged;
* `freeCopy v`: ends the copy's block (`setLive … .dead`: dead, not freed) behind the guard that
  the block is marked as a copy (`freeCopyRun`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Appending a block and writing its first bytes -/

/-- The memory after appending `K` and writing `bs` from its start. -/
abbrev pushWrite (m : Mem) (K : BlockMeta) (bs : List Byte) : Mem :=
  (pushed m K).writeBytes m.blocks.size 0 bs

/-- The cells after `pushWrite`: the new block's cells hold `bs` (no byte past it); the others are
unchanged. -/
theorem cellOf_pushWrite (m : Mem) (K : BlockMeta) (bs : List Byte)
    (hn : ∀ o : Nat, m.contents[(m.blocks.size, o)]? = none) (l : BlockId × Nat) :
    cellOf (pushWrite m K bs) l =
      if l.1 = m.blocks.size then (if l.2 < K.size then some bs[l.2]? else none)
      else cellOf m l := by
  have hb : (pushed m K).blocks = m.blocks.push K := rfl
  rw [cellOf_writeBytes, meta?_of_push hb]
  by_cases hl : l.1 = m.blocks.size
  · rw [ite_eq_left hl, ite_eq_left hl]
    dsimp only
    by_cases ho : l.2 < K.size
    · rw [ite_eq_left ho, ite_eq_left ho]
      by_cases hin : cellsIn m.blocks.size 0 bs.length l
      · rw [ite_eq_left hin, Nat.sub_zero]
      · rw [ite_eq_right hin]
        have hle : bs.length ≤ l.2 := by
          simp only [cellsIn, Nat.zero_le, Nat.zero_add, true_and, not_and, Nat.not_lt] at hin
          exact hin hl
        rw [List.getElem?_eq_none hle]
        have := hn l.2
        rw [show (m.blocks.size, l.2) = l from Prod.ext hl.symm rfl] at this
        exact congrArg some this
    · rw [ite_eq_right ho, ite_eq_right ho]
  · rw [ite_eq_right hl, ite_eq_right hl]
    unfold cellOf
    cases m.meta? l.1 with
    | none => rfl
    | some k =>
      dsimp only
      have hin : ¬ cellsIn m.blocks.size 0 bs.length l := fun h => hl h.1
      by_cases ho : l.2 < k.size
      · rw [ite_eq_left ho, ite_eq_left ho, ite_eq_right hin]
      · rw [ite_eq_right ho, ite_eq_right ho]

theorem infoOf_pushWrite (m : Mem) (K : BlockMeta) (bs : List Byte) (b : BlockId) :
    infoOf (pushWrite m K bs) b = if b = m.blocks.size then some K.live else infoOf m b := by
  have hb : (pushWrite m K bs).blocks = m.blocks.push K := rfl
  simp only [infoOf, meta?_of_push hb]
  split <;> rfl

theorem globOf_pushWrite (m : Mem) (K : BlockMeta) (bs : List Byte) :
    globOf (pushWrite m K bs) =
      ⟨(m.blocks.push K).map normLive, m.frames, m.used, m.peak, m.copies⟩ := rfl

/-- No stray byte lies past the existing blocks of a `Wf` memory (`Wf.contents`). -/
theorem contents_size_none {m : Mem} (hw : m.HWf) (o : Nat) :
    m.contents[(m.blocks.size, o)]? = none :=
  getElem?_eq_none_of_meta?_none hw (meta?_size_none m)

/-- An existing cell is not in the appended block. -/
theorem cellOf_pushWrite_old {m : Mem} {K : BlockMeta} {bs : List Byte}
    (hn : ∀ o : Nat, m.contents[(m.blocks.size, o)]? = none) {l : BlockId × Nat}
    (hm : (m.meta? l.1).isSome) : cellOf (pushWrite m K bs) l = cellOf m l := by
  rw [cellOf_pushWrite m K bs hn, ite_eq_right]
  intro e
  rw [e, meta?_size_none] at hm
  cases hm

/-- A cell `pushWrite` creates lies in the new block, which had no record. -/
theorem created_pushWrite {m : Mem} {K : BlockMeta} {bs : List Byte}
    (hn : ∀ o : Nat, m.contents[(m.blocks.size, o)]? = none) {l : BlockId × Nat}
    (h₁ : cellOf m l = none) (h₂ : (cellOf (pushWrite m K bs) l).isSome) :
    l.1 = m.blocks.size ∧ infoOf m l.1 = none := by
  rw [cellOf_pushWrite m K bs hn] at h₂
  by_cases hl : l.1 = m.blocks.size
  · exact ⟨hl, by simp [infoOf, hl, meta?_size_none]⟩
  · rw [ite_eq_right hl, h₁] at h₂; cases h₂

/-- **Effects of two runs appending the same block with the same first bytes**, from memories with
equal `glob`; the written records (old blocks) agree after. -/
theorem effect_pushWrite {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem} {K : BlockMeta}
    {bs : List Byte} (hn₁ : ∀ o : Nat, m₁.contents[(m₁.blocks.size, o)]? = none)
    (hn₂ : ∀ o : Nat, m₂.contents[(m₂.blocks.size, o)]? = none) (hg : globOf m₁ = globOf m₂)
    (hwc : ∀ l, ¬ f.wcells l)
    (hwr : ∀ b, f.wrecs b → b ≠ m₁.blocks.size ∧ infoOf m₁ b = infoOf m₂ b) :
    EffectAgree (μ := Mem) f m₁ (pushWrite m₁ K bs) m₂ (pushWrite m₂ K bs) where
  glob := by
    show globOf (pushWrite m₁ K bs) = globOf (pushWrite m₂ K bs)
    have hu : m₁.used = m₂.used := congrArg Glob.used hg
    have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
    have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
    rw [globOf_pushWrite, globOf_pushWrite, Array.map_push, Array.map_push, blocks_eq_of_glob hg, hc,
      frames_eq_of_glob hg, hu, hp]
  wcells l hl := (hwc l hl).elim
  wrecs b hb := by
    obtain ⟨hne, hi⟩ := hwr b hb
    show infoOf (pushWrite m₁ K bs) b = infoOf (pushWrite m₂ K bs) b
    rw [infoOf_pushWrite, infoOf_pushWrite, ite_eq_right hne,
      ite_eq_right (by rw [← size_eq_of_glob hg]; exact hne), hi]
  created l h₁ h₂ := by
    have hs := size_eq_of_glob hg
    obtain ⟨hl, -⟩ := created_pushWrite hn₁ h₁ h₂
    refine ⟨?_, ?_⟩
    · show cellOf m₂ l = none
      unfold cellOf
      rw [hl, hs, meta?_size_none]
    · show cellOf (pushWrite m₂ K bs) l = cellOf (pushWrite m₁ K bs) l
      rw [cellOf_pushWrite m₂ K bs hn₂, cellOf_pushWrite m₁ K bs hn₁, ite_eq_left (hl.trans hs),
        ite_eq_left hl]
  createdRec b h₁ h₂ := by
    have hs := size_eq_of_glob hg
    have hb : b = m₁.blocks.size := by
      have h : (infoOf (pushWrite m₁ K bs) b).isSome := h₂
      rw [infoOf_pushWrite] at h
      by_cases hb : b = m₁.blocks.size
      · exact hb
      · rw [ite_eq_right hb, show infoOf m₁ b = none from h₁] at h; cases h
    refine ⟨?_, ?_⟩
    · show infoOf m₂ b = none
      simp only [infoOf, hb, hs, meta?_size_none, Option.map_none]
    · show infoOf (pushWrite m₂ K bs) b = infoOf (pushWrite m₁ K bs) b
      rw [infoOf_pushWrite, infoOf_pushWrite, ite_eq_left (hb.trans hs), ite_eq_left hb]

/-! ## `allocCopy` -/

/-- The record of a `byval` copy: `alloc`'s, marked as a copy. -/
abbrev copyMeta (size align x : Nat) : BlockMeta :=
  { newMeta size align x .stack .alive with copy := true }

theorem allocCopy_eq (m : Mem) (size align : Nat) (bs : List Byte) (c : Nat) :
    m.allocCopy size align bs c = match m.alloc size align .stack .alive c with
      | .ok (p, m') => .ok (p, (m'.markCopy p.blk).writeBytes p.blk 0 bs)
      | .error e => .error e := by
  unfold Mem.allocCopy
  simp only [bind, Except.bind, pure, Except.pure]
  cases m.alloc size align .stack .alive c <;> rfl

/-- **`allocCopy` agreement**: the guard reads the arguments, the allocation the global part
(`alloc_congr`), so both runs fail alike or append the same block holding `bs`. -/
theorem allocCopy_congr {m₁ m₂ : Mem} (hp : m₁.place = m₂.place) (size align : Nat)
    (bs : List Byte) (c : Nat) :
    (∃ e, allocCopyRun m₁ size align bs c = .error e ∧ allocCopyRun m₂ size align bs c = .error e) ∨
    ∃ x, bs.length ≤ size ∧
      allocCopyRun m₁ size align bs c =
        .ok (⟨m₁.blocks.size, 0, []⟩, pushWrite m₁ (copyMeta size align x) bs) ∧
      allocCopyRun m₂ size align bs c =
        .ok (⟨m₂.blocks.size, 0, []⟩, pushWrite m₂ (copyMeta size align x) bs) := by
  unfold allocCopyRun
  by_cases hl : bs.length ≤ size
  · rw [ite_eq_left hl, ite_eq_left hl, allocCopy_eq, allocCopy_eq]
    rcases alloc_congr hp (size := size) (align := align) (c := c) (kind := .stack)
      (live := .alive) with ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
    · rw [h₁, h₂]; exact Or.inl ⟨_, rfl, rfl⟩
    · rw [h₁, h₂]
      refine Or.inr ⟨x, hl, ?_, ?_⟩ <;> dsimp only <;> rw [Mem.markCopy_push]
  · rw [ite_eq_right hl, ite_eq_right hl]
    exact Or.inl ⟨_, rfl, rfl⟩

theorem allocCopy_ok {m m' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : allocCopyRun m size align bs c = .ok (p, m')) :
    ∃ x, bs.length ≤ size ∧ m' = pushWrite m (copyMeta size align x) bs := by
  rcases allocCopy_congr (m₁ := m) (m₂ := m) rfl size align bs c with ⟨e, h₁, -⟩ | ⟨x, hl, h₁, -⟩
  · rw [h₁] at h; cases h
  · rw [h₁] at h; cases h; exact ⟨x, hl, rfl⟩

/-- The handler's `allocCopy` is `Mem.allocCopy` when the bytes fit (the semantics' one call,
`makeCopies`, copies exactly `size` bytes). -/
theorem run_allocCopy {m : Mem} {size align c : Nat} {bs : List Byte} (hl : bs.length ≤ size) :
    MemInst.run (Op.allocCopy size align bs c) m = m.allocCopy size align bs c := by
  show allocCopyRun m size align bs c = _
  unfold allocCopyRun
  rw [ite_eq_left hl]

/-! ## `calloc` -/

theorem calloc_eq (m : Mem) (k n : Nat) (s : Bool) (c : Nat) :
    m.calloc k n s c = if 2 ^ 64 ≤ k * n then .ok (Ptr.null, m) else
      match m.malloc .malloc (k * n) 16 s c with
      | .ok (p, m') => if p = Ptr.null then .ok (p, m')
          else .ok (p, m'.writeBytes p.blk 0 (List.replicate (k * n) (.ofBits 0)))
      | .error e => .error e := by
  unfold Mem.calloc
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rfl
  · cases m.malloc .malloc (k * n) 16 s c with
    | error e => rfl
    | ok r => obtain ⟨p, m'⟩ := r; rfl

/-- The zeroed heap block of `calloc k n` at address `x`. -/
abbrev callocBlock (k n x : Nat) : BlockMeta := newMeta (k * n) 16 x (.heap .malloc) .alive

/-- **`calloc` agreement**: the overflow test reads the arguments, `malloc` the global part
(`malloc_congr`); the new block's id is not null (`Wf.nonnull`). -/
theorem calloc_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (hp : m₁.place = m₂.place)
    (hw : 0 < m₁.blocks.size)
    (k n : Nat) (s : Bool) (c : Nat) :
    (∃ e, m₁.calloc k n s c = .error e ∧ m₂.calloc k n s c = .error e) ∨
    (m₁.calloc k n s c = .ok (Ptr.null, m₁) ∧ m₂.calloc k n s c = .ok (Ptr.null, m₂)) ∨
    ∃ x, m₁.calloc k n s c = .ok (⟨m₁.blocks.size, 0, []⟩,
          pushWrite m₁ (callocBlock k n x) (List.replicate (k * n) (.ofBits 0))) ∧
      m₂.calloc k n s c = .ok (⟨m₂.blocks.size, 0, []⟩,
          pushWrite m₂ (callocBlock k n x) (List.replicate (k * n) (.ofBits 0))) := by
  have hs := size_eq_of_glob hg
  rw [calloc_eq, calloc_eq]
  by_cases ho : 2 ^ 64 ≤ k * n
  · rw [ite_eq_left ho, ite_eq_left ho]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [ite_eq_right ho, ite_eq_right ho]
    rcases malloc_congr hp (fam := .malloc) (size := k * n) (align := 16) (s := s) (c := c) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
    · rw [h₁, h₂]; exact Or.inl ⟨_, rfl, rfl⟩
    · rw [h₁, h₂]; exact Or.inr (Or.inl ⟨by simp, by simp⟩)
    · rw [h₁, h₂]
      have hn₁ : (⟨m₁.blocks.size, 0, []⟩ : Ptr) ≠ Ptr.null := fun h => by
        have : m₁.blocks.size = 0 := congrArg Ptr.blk h
        omega
      have hn₂ : (⟨m₂.blocks.size, 0, []⟩ : Ptr) ≠ Ptr.null := by rw [← hs]; exact hn₁
      exact Or.inr (Or.inr ⟨x, by simp only [hn₁, ite_false], by simp only [hn₂, ite_false]⟩)

theorem calloc_ok {m m' : Mem} {k n c : Nat} {s : Bool} {p : Ptr} (hw : 0 < m.blocks.size)
    (h : m.calloc k n s c = .ok (p, m')) :
    m' = m ∨ ∃ x, m' = pushWrite m (callocBlock k n x) (List.replicate (k * n) (.ofBits 0)) := by
  rcases calloc_congr (m₁ := m) (m₂ := m) rfl rfl hw k n s c with
    ⟨e, h₁, -⟩ | ⟨h₁, -⟩ | ⟨x, h₁, -⟩
  · rw [h₁] at h; cases h
  · rw [h₁] at h; cases h; exact Or.inl rfl
  · rw [h₁] at h; cases h; exact Or.inr ⟨x, rfl⟩

/-! ## `realloc` -/

/-- `realloc`'s checks on a non-null `p` and on `n`, from the old block's record: the pointer and
the record when the realloc goes ahead, or the UB, then `n = 0`'s refusal (`Mem.reallocZero`). -/
def reallocCheck (p : PPtr) (n : Nat) (mk : BlockId → Option BlockMeta) :
    Except Outcome (Ptr × BlockMeta) :=
  match p with
  | .val q =>
    match mk q.blk with
    | some k =>
      if q.off = 0 ∧ k.kind = .heap .malloc ∧ k.live = .alive then
        if n = 0 then .error Mem.reallocZero else .ok (q, k)
      else .error (.ub "realloc of a pointer not returned by malloc")
    | none => .error (.ub "realloc of a block that does not exist")
  | .noprov _ .. => .error Mem.noprovFree
  | .poison => .error (.ub "realloc of a poison pointer")

theorem reallocCheck_ok {p : PPtr} {n : Nat} {mk : BlockId → Option BlockMeta} {q : Ptr}
    {k : BlockMeta} (h : reallocCheck p n mk = .ok (q, k)) : p = .val q ∧ n ≠ 0 ∧ mk q.blk = some k := by
  cases p with
  | poison => cases h
  | noprov _ => cases h
  | val q' =>
    dsimp only [reallocCheck] at h
    cases hk : mk q'.blk with
    | none => rw [hk] at h; cases h
    | some k' =>
      rw [hk] at h
      dsimp only at h
      split at h
      · by_cases hn : n = 0
        · rw [ite_eq_left hn] at h; cases h
        · rw [ite_eq_right hn] at h; cases h; exact ⟨rfl, hn, hk⟩
      · cases h

theorem reallocCheck_congr {p : PPtr} {n : Nat} {mk₁ mk₂ : BlockId → Option BlockMeta}
    (h : ∀ q, p = .val q → mk₁ q.blk = mk₂ q.blk) :
    reallocCheck p n mk₁ = reallocCheck p n mk₂ := by
  cases p with
  | val q => dsimp only [reallocCheck]; rw [h q rfl]
  | noprov _ => rfl
  | poison => rfl

/-- `realloc` of a non-null pointer: the checks, then `malloc` on the memory with the old block
freed, then the copy (`Mem.realloc`). -/
theorem realloc_eq (m : Mem) {p : PPtr} (hp : ¬ (p = .val Ptr.null ∨ p = .noprov 0)) (n : Nat)
    (s : Bool) (c : Nat) :
    m.realloc p n s c = match reallocCheck p n m.meta? with
      | .ok (q, k) =>
        match (m.setLive q.blk .freed).malloc .malloc n 16 s c with
        | .ok (r, m') => if r = Ptr.null then .ok (r, m)
            else .ok (r, m'.writeBytes r.blk 0 (m.readBytes q.blk 0 (min k.size n)))
        | .error e => .error e
      | .error e => .error e := by
  unfold Mem.realloc
  simp only [hp, ite_false, bind, Except.bind, pure, Except.pure]
  cases p with
  | poison => rfl
  | noprov _ => rfl
  | val q =>
    dsimp only [reallocCheck]
    cases hk : m.meta? q.blk with
    | none => rfl
    | some k =>
      dsimp only
      by_cases hc : q.off = 0 ∧ k.kind = .heap .malloc ∧ k.live = .alive
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases hn : n = 0
        · simp [hn]
        · simp only [hn, ite_false]
          cases (m.setLive q.blk .freed).malloc .malloc n 16 s c with
          | error e => rfl
          | ok r => obtain ⟨r, m'⟩ := r; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]

theorem realloc_null (m : Mem) {p : PPtr} (hp : p = .val Ptr.null ∨ p = .noprov 0) (n : Nat)
    (s : Bool) (c : Nat) : m.realloc p n s c = m.malloc .malloc n 16 s c := by
  unfold Mem.realloc
  simp only [hp, ite_true, bind, Except.bind, pure, Except.pure]

/-- The heap block of a successful `realloc p n` at address `x`. -/
abbrev reallocBlock (n x : Nat) : BlockMeta := newMeta n 16 x (.heap .malloc) .alive

/-- What a successful `realloc` did: `malloc` (null `p`), or, past the checks on the old block `q`
(record `k`), nothing (null answer) or the old block freed and the new one appended holding its
first `min size n` bytes. -/
theorem realloc_ok {m m' : Mem} {p : PPtr} {n c : Nat} {s : Bool} {r : Ptr}
    (h : m.realloc p n s c = .ok (r, m')) :
    ((p = .val Ptr.null ∨ p = .noprov 0) ∧ m.malloc .malloc n 16 s c = .ok (r, m')) ∨
    ∃ q k, p = .val q ∧ q ≠ Ptr.null ∧ n ≠ 0 ∧ m.meta? q.blk = some k ∧
      (m' = m ∨ ∃ x, m' = pushWrite (m.setLive q.blk .freed) (reallocBlock n x)
        (m.readBytes q.blk 0 (min k.size n))) := by
  by_cases hp : p = .val Ptr.null ∨ p = .noprov 0
  · rw [realloc_null _ hp] at h; exact Or.inl ⟨hp, h⟩
  · rw [realloc_eq _ hp] at h
    right
    cases hc : reallocCheck p n m.meta? with
    | error e => rw [hc] at h; cases h
    | ok qk =>
      obtain ⟨q, k⟩ := qk
      obtain ⟨rfl, hn, hk⟩ := reallocCheck_ok hc
      refine ⟨q, k, rfl, fun e => hp (Or.inl (by rw [e])), hn, hk, ?_⟩
      rw [hc] at h
      dsimp only at h
      rcases malloc_congr (m₁ := m.setLive q.blk .freed) (m₂ := m.setLive q.blk .freed) rfl
        (fam := .malloc) (size := n) (align := 16) (s := s) (c := c) with
        ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨x, h₁, -⟩
      · rw [h₁] at h; cases h
      · rw [h₁] at h; cases h; exact Or.inl rfl
      · rw [h₁] at h
        dsimp only at h
        split at h
        · cases h; exact Or.inl rfl
        · cases h; exact Or.inr ⟨x, rfl⟩

/-! ## `freeCopy` -/

theorem freeCopy_ok {m m' : Mem} {v : Val} {u : Unit} (h : freeCopyRun m v = .ok (u, m')) :
    m' = m ∨ ∃ q, v = .ptr (.val q) ∧ m.copyAt q.blk = true ∧ m' = m.setLive q.blk .dead := by
  unfold freeCopyRun at h
  match v with
  | .ptr (.val q) =>
    dsimp only at h
    split at h
    · rename_i hc; cases h; exact Or.inr ⟨q, rfl, hc, rfl⟩
    · cases h
  | .ptr .poison => cases h; exact Or.inl rfl
  | .ptr (.noprov _ ..) => cases h; exact Or.inl rfl
  | .int .. | .byte _ | .vec .. | .agg .. | .unit => cases h; exact Or.inl rfl

/-- The handler's `freeCopy` is `Mem.freeCopy` on a block marked as a copy (every copy the
semantics frees: `Mem.allocCopy_copyAt`, and the mark is static). -/
theorem run_freeCopy {m : Mem} {v : Val} (hv : ∀ q : Ptr, v = .ptr (.val q) → m.copyAt q.blk = true) :
    MemInst.run (Op.freeCopy v) m = .ok ((), m.freeCopy v) := by
  show freeCopyRun m v = _
  unfold freeCopyRun
  split
  · rename_i q; rw [ite_eq_left (hv q rfl)]
  · rfl

end LLVM2Lean.IR.MemInst
