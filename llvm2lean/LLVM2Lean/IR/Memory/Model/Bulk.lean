import LLVM2Lean.IR.Memory.Model.Steps

/-!
# `lifetime` and `memcpy` in the generic view

The step facts for `lifetime` and `memcpy`, as `Model.Steps` for the single-block operations:

* `lifetime.start` erases the block's cells (`Mem.eraseRange`) and makes it alive, guarded by
  `Vacant` against the alive ranges (global); `lifetime.end` makes it dead
  (`lifetime_eq_ok`, `Mem.Vacant`, `occupied_glob`);
* `memcpy` copies the source bytes (`bytesOf`) over the destination (`memcpy_eq_ok`,
  `check_congr`, `readBytes_congr`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Erasing a range, as a map lookup -/

theorem getElem?_eraseRange (c : Mem.Contents) (b : BlockId) (o n : Nat)
    (l : BlockId × Nat) :
    (Mem.eraseRange c b o n)[l]? = if l.1 = b ∧ o ≤ l.2 ∧ l.2 < o + n then none else c[l]? := by
  induction n generalizing c o with
  | zero => simp only [Mem.eraseRange]; rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [Mem.eraseRange, ih, ExtTreeMap.getElem?_erase]
    obtain ⟨lb, lo⟩ := l
    simp only [LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq]
    by_cases hb : b = lb
    · subst hb
      by_cases h1 : o = lo
      · subst h1; simp
      · simp only [true_and, h1, ite_false]
        by_cases h2 : o + 1 ≤ lo ∧ lo < o + 1 + n
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · have hb' : ¬ lb = b := fun h => hb h.symm
      simp [hb, hb']

/-! ## `lifetime` -/

/-- The memory after a successful `lifetime` on block `b` with record `k`. -/
def lifeStep (m : Mem) (start : Bool) (b : BlockId) (k : BlockMeta) : Mem :=
  if start then { m.setLive b .alive with contents := Mem.eraseRange m.contents b 0 k.size }
  else m.setLive b .dead

theorem globOf_lifeStep (m : Mem) (start : Bool) (b : BlockId) (k : BlockMeta) :
    globOf (lifeStep m start b k) = globOf (m.setLive b (if start then .alive else .dead)) := by
  cases start <;> rfl

theorem infoOf_lifeStep (m : Mem) (start : Bool) (b : BlockId) (k : BlockMeta) :
    infoOf (lifeStep m start b k) = infoOf (m.setLive b (if start then .alive else .dead)) := by
  cases start <;> rfl

theorem meta?_lifeStep (m : Mem) (start : Bool) (b : BlockId) (k : BlockMeta) :
    (lifeStep m start b k).meta? = (m.setLive b (if start then .alive else .dead)).meta? := by
  cases start <;> rfl

/-- A cell is determined pointwise by its block's size and the byte store at it. -/
theorem cellOf_eq_at {m m' : Mem} {l : BlockId × Nat}
    (hs : (m'.meta? l.1).map (·.size) = (m.meta? l.1).map (·.size))
    (hc : m'.contents[l]? = m.contents[l]?) : cellOf m' l = cellOf m l := by
  unfold cellOf
  rw [hc]
  cases h₁ : m'.meta? l.1 <;> cases h₂ : m.meta? l.1 <;> simp_all

/-- `lifetime` keeps every cell outside its block. -/
theorem cellOf_lifeStep_ne (m : Mem) (start : Bool) (b : BlockId) (k : BlockMeta)
    {l : BlockId × Nat} (hl : l.1 ≠ b) : cellOf (lifeStep m start b k) l = cellOf m l := by
  cases start with
  | false => exact congrFun (cellOf_setLive m b .dead) l
  | true =>
    refine cellOf_eq_at (sizes_setLive m b .alive l.1) ?_
    show (Mem.eraseRange m.contents b 0 k.size)[l]? = m.contents[l]?
    rw [getElem?_eraseRange, ite_eq_right (fun h => hl h.1)]

/-- `lifetime.start` leaves every cell of its block empty (poison). -/
theorem cellOf_lifeStart_in {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k)
    {l : BlockId × Nat} (hl : l.1 = b) (ho : l.2 < k.size) :
    cellOf (lifeStep m true b k) l = some none := by
  have hc : (Mem.eraseRange m.contents b 0 k.size)[l]? = none := by
    rw [getElem?_eraseRange, ite_eq_left ⟨hl, Nat.zero_le _, by omega⟩]
  have hm : (lifeStep m true b k).meta? l.1 = some { k with live := .alive } := by
    rw [meta?_lifeStep, hl]
    simp [Mem.setLive, hk]
  unfold cellOf
  rw [hm]
  simp only [ho, ite_true]
  exact congrArg some hc

theorem cellOf_lifeStep_isSome (m : Mem) (start : Bool) (b : BlockId) (k : BlockMeta)
    (l : BlockId × Nat) : (cellOf (lifeStep m start b k) l).isSome = (cellOf m l).isSome := by
  have hs := sizes_setLive m b (if start then .alive else .dead) l.1
  rw [Bool.eq_iff_iff, cellOf_isSome, cellOf_isSome, meta?_lifeStep]
  cases h₁ : (m.setLive b (if start then .alive else .dead)).meta? l.1 <;>
    cases h₂ : m.meta? l.1 <;> simp_all

/-- The guard of `lifetime` on block `b`: an alloca of the innermost frame, not freed. -/
def lifeGuard (fs : List Frame) (mk : Option BlockMeta) (b : BlockId) : Prop :=
  ∃ fr frs k, fs = fr :: frs ∧ mk = some k ∧ b ∈ fr.blks ∧ k.live ≠ .freed

/-- Block `b` is dead and outside the innermost frame: one an `llvm.stackrestore` popped, whose
start `lifetime` refuses (`Mem.startRestored`) and whose end leaves the memory as it is. -/
def lifePopped (fs : List Frame) (mk : Option BlockMeta) (b : BlockId) : Prop :=
  ∃ fr frs k, fs = fr :: frs ∧ mk = some k ∧ b ∉ fr.blks ∧ k.live = .dead

open Classical in
/-- A failing `lifetime` fails with `oom` when its guard holds, with `Mem.startRestored` on a block
an `llvm.stackrestore` popped, with the guard's UB otherwise. -/
theorem lifetime_error_eq {m : Mem} {start : Bool} {q : Ptr} {e : Outcome}
    (h : m.lifetime start (.val q) = .error e) :
    e = if lifeGuard m.frames (m.meta? q.blk) q.blk then .oom
        else if lifePopped m.frames (m.meta? q.blk) q.blk then Mem.startRestored
        else .ub "lifetime marker on an object that is not a live alloca of this frame" := by
  unfold Mem.lifetime at h
  cases hfr : m.frames with
  | nil =>
    simp only [hfr] at h
    cases h
    rw [ite_eq_right (by rintro ⟨fr, frs, k, hf, -⟩; cases hf),
      ite_eq_right (by rintro ⟨fr, frs, k, hf, -⟩; cases hf)]
  | cons fr frs =>
    cases hk : m.meta? q.blk with
    | none =>
      simp only [hfr, hk] at h
      cases h
      rw [ite_eq_right (by rintro ⟨fr', frs', k, -, hk', -⟩; cases hk'),
        ite_eq_right (by rintro ⟨fr', frs', k, -, hk', -⟩; cases hk')]
    | some k =>
      simp only [hfr, hk] at h
      by_cases hc : q.blk ∈ fr.blks ∧ k.live ≠ .freed
      · rw [ite_eq_left hc] at h
        rw [ite_eq_left ⟨fr, frs, k, rfl, rfl, hc⟩]
        cases start
        · simp only [Bool.false_eq_true, ite_false] at h; cases h
        · simp only [ite_true] at h
          by_cases hv : k.live = .alive ∨ m.NewestVacant q.blk k ∨ m.Vacant k
          · rw [ite_eq_left hv] at h; cases h
          · rw [ite_eq_right hv] at h; cases h; rfl
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right (by
          rintro ⟨fr', frs', k', hf', hk', hc'⟩
          cases hf'; cases hk'; exact hc hc')]
        by_cases hd : k.live = .dead
        · rw [ite_eq_left hd] at h
          rw [ite_eq_left ⟨fr, frs, k, rfl, rfl, fun hin => hc ⟨hin, by simp [hd]⟩, hd⟩]
          cases start
          · simp only [Bool.false_eq_true, ite_false] at h; cases h
          · simp only [ite_true] at h; cases h; rfl
        · rw [ite_eq_right hd] at h
          cases h
          rw [ite_eq_right]
          rintro ⟨fr', frs', k', hf', hk', -, hd'⟩
          cases hf'; cases hk'; exact hd hd'

/-- **`lifetime` agreement**: the guard reads the frames and the alive ranges (both global) and
the block's record, so both runs fail alike or make the same step (`lifetime_eq_ok`). -/
theorem lifetime_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (hm₁ : m₁.Marked)
    (hm₂ : m₂.Marked) {q : Ptr} {start : Bool} (hk : m₁.meta? q.blk = m₂.meta? q.blk) :
    (∃ e, m₁.lifetime start (.val q) = .error e ∧ m₂.lifetime start (.val q) = .error e) ∨
    ∃ k, m₁.meta? q.blk = some k ∧
      m₁.lifetime start (.val q) = .ok (lifeStep m₁ start q.blk k) ∧
      m₂.lifetime start (.val q) = .ok (lifeStep m₂ start q.blk k) := by
  have hf := frames_eq_of_glob hg
  have hv : ∀ k, m₁.Vacant k ↔ m₂.Vacant k := fun k => by
    simp only [Mem.Vacant, occupied_glob, hg]
  -- a successful run on either side, transported to the other
  have transfer : ∀ (ma mb : Mem), ma.Marked → ma.frames = mb.frames →
      ma.meta? q.blk = mb.meta? q.blk →
      (∀ k, ma.Vacant k → mb.Vacant k) → ∀ ma', ma.lifetime start (.val q) = .ok ma' →
      ∃ k, ma.meta? q.blk = some k ∧ ma' = lifeStep ma start q.blk k ∧
        mb.lifetime start (.val q) = .ok (lifeStep mb start q.blk k) := by
    intro ma mb hma hfr hm hvac ma' h
    obtain ⟨fr, frs, k, hfa, hka, hin, ⟨hfree, hst⟩, rfl⟩ := Mem.lifetime_eq_ok h
    refine ⟨k, hka, by cases start <;> rfl, ?_⟩
    have hfb : mb.frames = fr :: frs := hfr ▸ hfa
    have hkb : mb.meta? q.blk = some k := hm ▸ hka
    unfold Mem.lifetime
    simp only [hfb, hkb]
    by_cases hin' : q.blk ∈ fr.blks
    · rw [ite_eq_left ⟨hin', hfree⟩]
      cases start with
      | false => rfl
      | true =>
        simp only [ite_true]
        rw [ite_eq_left (((hma.revive_iff hka).mp (hst rfl)).imp id
          fun hv => Or.inr (hvac k hv))]
        rfl
    · -- the end of a block an `llvm.stackrestore` popped leaves `mb` as it is, as `lifeStep` does
      obtain ⟨rfl, hd⟩ := hin.resolve_left hin'
      rw [ite_eq_right (fun hc => hin' hc.1), ite_eq_left hd]
      simp only [Bool.false_eq_true, ite_false]
      exact congrArg Except.ok (Mem.setLive_eq_self hkb hd).symm
  cases h₁ : m₁.lifetime start (.val q) with
  | ok m₁' =>
    obtain ⟨k, hk₁, rfl, h₂⟩ := transfer m₁ m₂ hm₁ hf hk (fun k => (hv k).mp) m₁' h₁
    exact Or.inr ⟨k, hk₁, rfl, h₂⟩
  | error e =>
    cases h₂ : m₂.lifetime start (.val q) with
    | ok m₂' =>
      obtain ⟨k, -, -, h₁'⟩ := transfer m₂ m₁ hm₂ hf.symm hk.symm (fun k => (hv k).mpr) m₂' h₂
      rw [h₁] at h₁'
      cases h₁'
    | error e' =>
      refine Or.inl ⟨e, rfl, ?_⟩
      rw [lifetime_error_eq h₂, lifetime_error_eq h₁]
      rw [hf, hk]


/-- What a successful `lifetime` did: nothing (poison pointer) or `lifeStep` (`lifetime_eq_ok`). -/
theorem lifetime_ok {m m' : Mem} {start : Bool} {p : PPtr} (h : m.lifetime start p = .ok m') :
    m' = m ∨ ∃ q k, p = .val q ∧ m.meta? q.blk = some k ∧ m' = lifeStep m start q.blk k := by
  cases p with
  | poison => cases h; exact Or.inl rfl
  | noprov _ => simp [Mem.lifetime, Mem.ub] at h
  | val q =>
    obtain ⟨fr, frs, k, -, hk, -, -, rfl⟩ := Mem.lifetime_eq_ok h
    exact Or.inr ⟨q, k, rfl, hk, by cases start <;> rfl⟩

/-- Effects of two `lifetime` steps on the same block. -/
theorem effect_lifeStep {f : Footprint BlockId (BlockId × Nat)} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) {b : BlockId} {k : BlockMeta} (hk₁ : m₁.meta? b = some k)
    (hk : m₁.meta? b = m₂.meta? b) (start : Bool)
    (hwc : ∀ l, f.wcells l → start = true ∧ l.1 = b ∧ (cellOf m₁ l).isSome)
    (hwr : ∀ b', f.wrecs b' → b' = b) :
    EffectAgree (μ := Mem) f m₁ (lifeStep m₁ start b k) m₂ (lifeStep m₂ start b k) where
  glob := by
    show globOf (lifeStep m₁ start b k) = globOf (lifeStep m₂ start b k)
    rw [globOf_lifeStep, globOf_lifeStep]
    exact globOf_setLive hg hk _
  wcells l hl := by
    obtain ⟨rfl, hlb, hs⟩ := hwc l hl
    obtain ⟨k', hk', ho⟩ := cellOf_isSome.mp hs
    rw [hlb, hk₁] at hk'
    cases hk'
    show cellOf (lifeStep m₁ true b k) l = cellOf (lifeStep m₂ true b k) l
    rw [cellOf_lifeStart_in hk₁ hlb ho, cellOf_lifeStart_in (hk.symm.trans hk₁) hlb ho]
  wrecs b' hb' := by
    obtain rfl := hwr b' hb'
    show infoOf (lifeStep m₁ start b' k) b' = infoOf (lifeStep m₂ start b' k) b'
    rw [infoOf_lifeStep, infoOf_lifeStep]
    simp only [infoOf, Mem.setLive, Mem.meta?_modifyMeta_self, hk]
  created l h₁ h₂ := by
    exfalso
    have h : (cellOf (lifeStep m₁ start b k) l).isSome := h₂
    rw [cellOf_lifeStep_isSome, show cellOf m₁ l = none from h₁] at h
    simp at h
  createdRec b' h₁ h₂ := by
    exfalso
    have h : (infoOf (lifeStep m₁ start b k) b').isSome := h₂
    rw [infoOf_lifeStep, infoOf_setLive_isSome, show infoOf m₁ b' = none from h₁] at h
    simp at h

/-! ## `memcpy` -/

/-- The bytes an access reads are determined by the record and the accessed cells. -/
theorem bytesOf_congr {m₁ m₂ : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hck : m₁.check p n a acc = .ok k) (hk : m₁.meta? p.blk = m₂.meta? p.blk)
    (hc : ∀ l, cellsIn p.blk p.off.toNat n l → (cellOf m₁ l).isSome → cellOf m₁ l = cellOf m₂ l) :
    m₁.bytesOf k p n = m₂.bytesOf k p n := by
  obtain ⟨-, hk₁, -, -, -, hsz, -, -⟩ := Mem.check_eq_ok_iff.mp hck
  simp only [Mem.bytesOf]
  split
  · rfl
  · exact Mem.readBytes_congr fun i hi =>
      byteAt_eq_of_cellOf (o := p.off.toNat + i) hk₁ (hk.symm.trans hk₁) (by omega)
        (hc (p.blk, p.off.toNat + i)
          ⟨rfl, Nat.le_add_right _ _, by show p.off.toNat + i < p.off.toNat + n; omega⟩
          (cellOf_isSome.mpr ⟨k, hk₁, by show p.off.toNat + i < k.size; omega⟩))

theorem memcpy_zero (m : Mem) (dst src : PPtr) : m.memcpy dst src 0 = .ok m := rfl

/-- **`memcpy` off its main case agrees** on two memories with the same records for the operands
with provenance: an empty copy, or a refusal or UB of one operand, read only the other operand's
record (`bulkRefusal`). -/
theorem memcpy_eq_of_meta {m₁ m₂ : Mem} {dst src : PPtr} {len : Nat}
    (hnot : ¬ ∃ d s, dst = .val d ∧ src = .val s ∧ len ≠ 0)
    (hd : ∀ d, dst = .val d → m₁.meta? d.blk = m₂.meta? d.blk)
    (hs : ∀ s, src = .val s → m₁.meta? s.blk = m₂.meta? s.blk) (hl : len ≠ 0)
    (ho : m₁.occupied = m₂.occupied) :
    m₁.memcpy dst src len = m₂.memcpy dst src len := by
  unfold Mem.memcpy
  rw [ite_eq_right hl, ite_eq_right hl]
  cases hdd : Mem.deref dst len 1 with
  | ok d =>
    cases hss : Mem.deref src len 1 with
    | ok s => exact absurd ⟨d, s, Mem.deref_ok hdd, Mem.deref_ok hss, hl⟩ hnot
    | error e => simp only [Mem.check_congr_write _ _ (hd d (Mem.deref_ok hdd))]
  | error e₁ =>
    cases hss : Mem.deref src len 1 with
    | ok s => simp only [Mem.check_congr _ _ _ (hs s (Mem.deref_ok hss)) ho]
    | error e₂ => rfl

/-- **`memcpy` agreement**: both checks read only the two records, and the copied bytes only the
source cells, so both runs fail alike or write the same bytes (`check_congr`, `bytesOf_congr`). -/
theorem memcpy_congr {m₁ m₂ : Mem} {d s : Ptr} {len : Nat}
    (hks : m₁.meta? s.blk = m₂.meta? s.blk) (hkd : m₁.meta? d.blk = m₂.meta? d.blk)
    (hl : len ≠ 0) (ho : m₁.occupied = m₂.occupied) :
    (∃ e, m₁.memcpy (.val d) (.val s) len = .error e ∧ m₂.memcpy (.val d) (.val s) len = .error e) ∨
    ∃ ks, m₁.check s len 1 .read = .ok ks ∧
      m₁.memcpy (.val d) (.val s) len = .ok (m₁.writeBytes d.blk d.off.toNat (m₁.bytesOf ks s len)) ∧
      m₂.memcpy (.val d) (.val s) len =
        .ok (m₂.writeBytes d.blk d.off.toNat (m₂.bytesOf ks s len)) := by
  have hcd : m₂.check d len 1 .write = m₁.check d len 1 .write := Mem.check_congr_write _ _ hkd.symm
  have hcc : ∀ kd, m₂.copySrc kd d s len = m₁.copySrc kd d s len := fun _ =>
    Mem.copySrc_congr hks.symm ho.symm
  unfold Mem.memcpy
  simp only [hl, ite_false, Mem.deref_val, bind, Except.bind, pure, Except.pure, hcd, hcc]
  cases hd : m₁.check d len 1 .write with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok kd =>
    dsimp only
    cases hs' : m₁.copySrc kd d s len with
    | error e => exact Or.inl ⟨e, rfl, rfl⟩
    | ok ks =>
      have hs := Mem.copySrc_eq_ok.mp hs'
      dsimp only
      by_cases ho : d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
          s.off.toNat < d.off.toNat + len
      · simp only [ite_eq_left ho]
        exact Or.inl ⟨_, rfl, rfl⟩
      · simp only [ite_eq_right ho]
        by_cases ha : Mem.addrOverlap ks kd d s len
        · simp only [ite_eq_left ha]
          exact Or.inl ⟨_, rfl, rfl⟩
        · simp only [ite_eq_right ha]
          exact Or.inr ⟨ks, hs, rfl, rfl⟩

/-- What a successful `memcpy` did: nothing (empty copy), or write the source bytes over the
destination range (`memcpy_eq_ok`). -/
theorem memcpy_ok {m m' : Mem} {dst src : PPtr} {len : Nat} (h : m.memcpy dst src len = .ok m') :
    m' = m ∨ ∃ d s ks kd, dst = .val d ∧ src = .val s ∧ len ≠ 0 ∧
      m.check s len 1 .read = .ok ks ∧ m.check d len 1 .write = .ok kd ∧
      m' = m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len) := by
  by_cases hl : len = 0
  · subst hl; rw [memcpy_zero] at h; cases h; exact Or.inl rfl
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memcpy_ok_val h hl
    obtain ⟨ks, kd, hs, hd, -, -, rfl⟩ := Mem.memcpy_eq_ok h hl
    exact Or.inr ⟨d, s, ks, kd, rfl, rfl, hl, hs, hd, rfl⟩

end LLVM2Lean.IR.MemInst
