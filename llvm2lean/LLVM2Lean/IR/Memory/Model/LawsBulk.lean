import LLVM2Lean.IR.Memory.Model.Bulk
import LLVM2Lean.IR.Memory.Model.Effects

/-!
# `memset` and `memmove` in the generic view

The step facts and the per-law lemmas of the two bulk intrinsics after `memcpy` (`Model.Bulk`),
which the six law lemmas of `Model.Laws` dispatch to (`-O1` code uses all three):

* `memset dst v len` is a store of `len` copies of one byte (`setBytes`): it reads the
  destination's record (`check`, `check_congr`) and writes its cells (`Mem.Wf.memset`);
* `memmove dst src len` is `memcpy` without the overlap checks: the same footprint (`memcpyFp`),
  the bytes read before any is written (`bytesOf_congr`, `Mem.Wf.memmove`).

An empty operation (`len = 0`) is a no-op whatever the pointers; a poison pointer or one without
provenance fails before anything is read, after the other operand's checks when its refusal is not
UB (`Mem.noprovAccess`, `Mem.bulkRefusal`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## `memset` -/

/-- The byte `memset` writes: `v`'s bits, poison if `v` is poison (`Mem.memset`). -/
def setByte : PVal 8 → Byte
  | .val x => Byte.ofBits x
  | .poison => Byte.poison

/-- The bytes `memset dst v len` writes. -/
abbrev setBytes (v : PVal 8) (len : Nat) : List Byte := List.replicate len (setByte v)

theorem memset_zero (m : Mem) (dst : PPtr) (v : PVal 8) : m.memset dst v 0 = .ok m := rfl

theorem memset_poison (m : Mem) (v : PVal 8) {len : Nat} (hl : len ≠ 0) :
    m.memset .poison v len = .error (.ub "memory access through a poison pointer") := by
  simp [Mem.memset, hl, Mem.deref, Mem.ub, bind, Except.bind]

theorem memset_noprov (m : Mem) (a : BitVec 64) {r : Option Ptr} {s : Bool} {st : Option I2PStamp}
    (v : PVal 8) {len : Nat} (hl : len ≠ 0) :
    m.memset (.noprov a r s st) v len =
      .error (Mem.noprovAccess a len 1) := by
  simp [Mem.memset, hl, Mem.deref, bind, Except.bind]

/-- A nonempty `memset` through a pointer with provenance: the write check, then the write. -/
theorem memset_val (m : Mem) (d : Ptr) (v : PVal 8) {len : Nat} (hl : len ≠ 0) :
    m.memset (.val d) v len = match m.check d len 1 .write with
      | .ok _ => .ok (m.writeBytes d.blk d.off.toNat (setBytes v len))
      | .error e => .error e := by
  simp only [Mem.memset, hl, ite_false, Mem.deref_val, bind, Except.bind, pure, Except.pure]
  cases m.check d len 1 .write <;> cases v <;> rfl

/-- What a successful `memset` did: nothing (empty), or write `setBytes` over the destination. -/
theorem memset_ok {m m' : Mem} {dst : PPtr} {v : PVal 8} {len : Nat}
    (h : m.memset dst v len = .ok m') :
    m' = m ∨ ∃ d k, dst = .val d ∧ len ≠ 0 ∧ m.check d len 1 .write = .ok k ∧
      m' = m.writeBytes d.blk d.off.toNat (setBytes v len) := by
  by_cases hl : len = 0
  · subst hl; rw [memset_zero] at h; cases h; exact Or.inl rfl
  · cases dst with
    | poison => rw [memset_poison _ _ hl] at h; cases h
    | noprov a => rw [memset_noprov _ _ _ hl] at h; cases h
    | val d =>
      rw [memset_val _ _ _ hl] at h
      cases hc : m.check d len 1 .write with
      | error e => rw [hc] at h; cases h
      | ok k => rw [hc] at h; cases h; exact Or.inr ⟨d, k, rfl, hl, hc, rfl⟩

/-- **`memset` agreement**: the check reads only the destination's record, so both runs fail alike
or write the same bytes. -/
theorem memset_congr {m₁ m₂ : Mem} {d : Ptr} {v : PVal 8} {len : Nat}
    (hk : m₁.meta? d.blk = m₂.meta? d.blk) (hl : len ≠ 0) :
    (∃ e, m₁.memset (.val d) v len = .error e ∧ m₂.memset (.val d) v len = .error e) ∨
    (m₁.memset (.val d) v len = .ok (m₁.writeBytes d.blk d.off.toNat (setBytes v len)) ∧
     m₂.memset (.val d) v len = .ok (m₂.writeBytes d.blk d.off.toNat (setBytes v len))) := by
  have hc : m₂.check d len 1 .write = m₁.check d len 1 .write := Mem.check_congr_write _ _ hk.symm
  rw [memset_val _ _ _ hl, memset_val _ _ _ hl, hc]
  cases m₁.check d len 1 .write with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok k => exact Or.inr ⟨rfl, rfl⟩

theorem fp_memset_val {d : Ptr} {v : PVal 8} {len : Nat} {m : Mem} (hl : len ≠ 0) :
    MemInst.fp (Op.memset (.val d) v len) m =
      ⟨fun _ => False, fun l => cellsIn d.blk d.off.toNat len l ∧ (globOf m).inBlock l,
        fun b => b = d.blk ∧ (globOf m).hasBlock b, fun _ => False⟩ := by
  simp [MemInst.fp, fpG, memsetFp, hl]

theorem fp_memset_of_not {dst : PPtr} {v : PVal 8} {len : Nat} {m : Mem}
    (h : ¬ ∃ d, dst = .val d ∧ len ≠ 0) : MemInst.fp (Op.memset dst v len) m = Footprint.empty := by
  cases dst <;> simp_all [MemInst.fp, fpG, memsetFp]

section memset
variable {dst : PPtr} {v : PVal 8} {len : Nat} {m m' : Mem} {u : Unit}

theorem memset_wf (hw : m.Wf) (h : MemInst.run (Op.memset dst v len) m = .ok (u, m')) : m'.Wf :=
  hw.memset (unitAns_eq_ok h)

theorem memset_unchanged {l : BlockId × Nat} (h : MemInst.run (Op.memset dst v len) m = .ok (u, m'))
    (hl : ¬ (MemInst.fp (Op.memset dst v len) m).wcells l) (hs : (cellOf m l).isSome) :
    cellOf m' l = cellOf m l := by
  rcases memset_ok (unitAns_eq_ok h) with rfl | ⟨d, k, rfl, hl0, -, rfl⟩
  · rfl
  · apply cellOf_writeBytes_of_not
    rw [List.length_replicate]
    intro hc
    apply hl
    rw [fp_memset_val hl0]
    exact And.intro hc ((inBlock_glob m l).mpr hs)

theorem memset_view (h : MemInst.run (Op.memset dst v len) m = .ok (u, m')) :
    infoOf m' = infoOf m ∧ globOf m' = globOf m ∧
      ∀ l, (cellOf m' l).isSome = (cellOf m l).isSome := by
  rcases memset_ok (unitAns_eq_ok h) with rfl | ⟨d, k, rfl, -, -, rfl⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, fun l => cellOf_writeBytes_isSome _ _ _ _ l⟩

end memset

/-- **(7) for `memset`**: as a store of `setBytes`. -/
theorem memset_readDet {dst : PPtr} {v : PVal 8} {len : Nat} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂)
    (hrr : ∀ b, (MemInst.fp (Op.memset dst v len) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.memset dst v len) m₁) m₁ m₂
      (MemInst.run (Op.memset dst v len) m₁) (MemInst.run (Op.memset dst v len) m₂) := by
  show OutcomeAgree _ m₁ m₂ (unitAns (m₁.memset dst v len)) (unitAns (m₂.memset dst v len))
  by_cases hmain : ∃ d, dst = .val d ∧ len ≠ 0
  · obtain ⟨d, rfl, hl0⟩ := hmain
    have hk : m₁.meta? d.blk = m₂.meta? d.blk := meta?_eq_of_glob' hg fun hs =>
      hrr d.blk (by rw [fp_memset_val hl0]; exact ⟨rfl, (hasBlock_glob m₁ d.blk).mpr hs⟩)
    rcases memset_congr (v := v) hk hl0 with ⟨e, h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · rw [h₁, h₂]
      refine ⟨rfl, effect_write hg _ _ _ (fun l hl => ?_) (fun _ h => ?_)⟩
      · rw [fp_memset_val hl0] at hl; rw [List.length_replicate]; exact hl.1
      · rw [fp_memset_val hl0] at h; exact h
  · rw [fp_memset_of_not hmain]
    by_cases hl0 : len = 0
    · subst hl0
      rw [memset_zero, memset_zero]
      exact ⟨rfl, EffectAgree.of_id hg (fun _ h => h.elim) (fun _ h => h.elim)⟩
    · cases dst with
      | poison => rw [memset_poison _ _ hl0, memset_poison _ _ hl0]; exact rfl
      | noprov a => rw [memset_noprov _ _ _ hl0, memset_noprov _ _ _ hl0]; exact rfl
      | val d => exact absurd ⟨d, rfl, hl0⟩ hmain

/-! ## `memmove` -/

theorem memmove_zero (m : Mem) (dst src : PPtr) : m.memmove dst src 0 = .ok m := rfl

/-- **`memmove` off its main case agrees** on two memories with the same records for the operands
with provenance (`memcpy_eq_of_meta`). -/
theorem memmove_eq_of_meta {m₁ m₂ : Mem} {dst src : PPtr} {len : Nat}
    (hnot : ¬ ∃ d s, dst = .val d ∧ src = .val s ∧ len ≠ 0)
    (hd : ∀ d, dst = .val d → m₁.meta? d.blk = m₂.meta? d.blk)
    (hs : ∀ s, src = .val s → m₁.meta? s.blk = m₂.meta? s.blk) (hl : len ≠ 0)
    (ho : m₁.occupied = m₂.occupied) :
    m₁.memmove dst src len = m₂.memmove dst src len := by
  unfold Mem.memmove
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

/-- **`memmove` agreement**: both checks read only the two records, the copied bytes only the
source cells (`memcpy_congr` without the overlap checks). -/
theorem memmove_congr {m₁ m₂ : Mem} {d s : Ptr} {len : Nat}
    (hks : m₁.meta? s.blk = m₂.meta? s.blk) (hkd : m₁.meta? d.blk = m₂.meta? d.blk)
    (hl : len ≠ 0) (ho : m₁.occupied = m₂.occupied) :
    (∃ e, m₁.memmove (.val d) (.val s) len = .error e ∧
      m₂.memmove (.val d) (.val s) len = .error e) ∨
    ∃ ks, m₁.check s len 1 .read = .ok ks ∧
      m₁.memmove (.val d) (.val s) len =
        .ok (m₁.writeBytes d.blk d.off.toNat (m₁.bytesOf ks s len)) ∧
      m₂.memmove (.val d) (.val s) len =
        .ok (m₂.writeBytes d.blk d.off.toNat (m₂.bytesOf ks s len)) := by
  have hcs : m₂.check s len 1 .read = m₁.check s len 1 .read :=
    Mem.check_congr _ _ _ hks.symm ho.symm
  have hcd : m₂.check d len 1 .write = m₁.check d len 1 .write := Mem.check_congr_write _ _ hkd.symm
  unfold Mem.memmove
  simp only [hl, ite_false, Mem.deref_val, bind, Except.bind, pure, Except.pure, hcs, hcd]
  cases hd : m₁.check d len 1 .write with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok kd =>
    cases hs : m₁.check s len 1 .read with
    | error e => exact Or.inl ⟨e, rfl, rfl⟩
    | ok ks => exact Or.inr ⟨ks, rfl, rfl, rfl⟩

/-- What a successful `memmove` did: nothing (empty copy), or write the source bytes over the
destination range. -/
theorem memmove_ok {m m' : Mem} {dst src : PPtr} {len : Nat} (h : m.memmove dst src len = .ok m') :
    m' = m ∨ ∃ d s ks kd, dst = .val d ∧ src = .val s ∧ len ≠ 0 ∧
      m.check s len 1 .read = .ok ks ∧ m.check d len 1 .write = .ok kd ∧
      m' = m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len) := by
  by_cases hl : len = 0
  · subst hl; rw [memmove_zero] at h; cases h; exact Or.inl rfl
  · obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h hl
    obtain ⟨ks, kd, hs, hd, rfl⟩ := Mem.memmove_eq_ok h hl
    exact Or.inr ⟨d, s, ks, kd, rfl, rfl, hl, hs, hd, rfl⟩

/-- `memmove`'s footprint is `memcpy`'s. -/
theorem fp_memmove (dst src : PPtr) (len : Nat) (m : Mem) :
    MemInst.fp (Op.memmove dst src len) m = MemInst.fp (Op.memcpy dst src len) m := rfl

section memmove
variable {dst src : PPtr} {len : Nat} {m m' : Mem} {u : Unit}

theorem memmove_wf (hw : m.Wf) (h : MemInst.run (Op.memmove dst src len) m = .ok (u, m')) : m'.Wf :=
  hw.memmove (unitAns_eq_ok h)

theorem memmove_unchanged {l : BlockId × Nat} (h : MemInst.run (Op.memmove dst src len) m = .ok (u, m'))
    (hl : ¬ (MemInst.fp (Op.memmove dst src len) m).wcells l) (hs : (cellOf m l).isSome) :
    cellOf m' l = cellOf m l := by
  rcases memmove_ok (unitAns_eq_ok h) with rfl | ⟨d, s, ks, kd, rfl, rfl, hl0, -, -, rfl⟩
  · rfl
  · apply cellOf_writeBytes_of_not
    rw [Mem.Wf.length_bytesOf]
    intro hc
    apply hl
    rw [fp_memmove, fp_memcpy_val hl0]
    exact And.intro hc ((inBlock_glob m l).mpr hs)

theorem memmove_view (h : MemInst.run (Op.memmove dst src len) m = .ok (u, m')) :
    infoOf m' = infoOf m ∧ globOf m' = globOf m ∧
      ∀ l, (cellOf m' l).isSome = (cellOf m l).isSome := by
  rcases memmove_ok (unitAns_eq_ok h) with rfl | ⟨d, s, ks, kd, rfl, rfl, -, -, -, rfl⟩
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact ⟨rfl, rfl, fun l => cellOf_writeBytes_isSome _ _ _ _ l⟩

end memmove

/-- **(7) for `memmove`**: as `memcpy`'s branch (`memmove_congr`, `bytesOf_congr`). -/
theorem memmove_readDet {dst src : PPtr} {len : Nat} {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂)
    (hr : ∀ l, (MemInst.fp (Op.memmove dst src len) m₁).reads l → cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemInst.fp (Op.memmove dst src len) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.memmove dst src len) m₁) m₁ m₂
      (MemInst.run (Op.memmove dst src len) m₁) (MemInst.run (Op.memmove dst src len) m₂) := by
  show OutcomeAgree _ m₁ m₂ (unitAns (m₁.memmove dst src len)) (unitAns (m₂.memmove dst src len))
  rw [fp_memmove] at hr hrr ⊢
  by_cases hmain : ∃ d s, dst = .val d ∧ src = .val s ∧ len ≠ 0
  · obtain ⟨d, s, rfl, rfl, hl0⟩ := hmain
    have hks : m₁.meta? s.blk = m₂.meta? s.blk := meta?_eq_of_glob' hg fun hs =>
      hrr s.blk (by
        rw [fp_memcpy_val hl0]; exact And.intro (Or.inl rfl) ((hasBlock_glob m₁ s.blk).mpr hs))
    have hkd : m₁.meta? d.blk = m₂.meta? d.blk := meta?_eq_of_glob' hg fun hs =>
      hrr d.blk (by
        rw [fp_memcpy_val hl0]; exact And.intro (Or.inr rfl) ((hasBlock_glob m₁ d.blk).mpr hs))
    rcases memmove_congr hks hkd hl0 (occupied_eq_of_glob hg) with ⟨e, h₁, h₂⟩ | ⟨ks, hck, h₁, h₂⟩
    · rw [h₁, h₂]; exact rfl
    · have hb : m₁.bytesOf ks s len = m₂.bytesOf ks s len := bytesOf_congr hck hks
        fun l hl hs => hr l (by
          rw [fp_memcpy_val hl0]; exact And.intro hl ((inBlock_glob m₁ l).mpr hs))
      rw [h₁, h₂, ← hb]
      refine ⟨rfl, effect_write hg _ _ _ ?_ ?_⟩
      · intro l hl
        simp only [fp_memcpy_val hl0] at hl
        rw [Mem.Wf.length_bytesOf]
        exact hl.1
      · intro b hb'
        simp only [fp_memcpy_val hl0] at hb'
  · obtain ⟨-, hnw, hnr, hrq⟩ := fp_memcpy_of_not (m := m₁) hmain
    by_cases hl0 : len = 0
    · subst hl0
      rw [memmove_zero, memmove_zero]
      exact ⟨rfl, EffectAgree.of_id hg (fun l h => (hnw l h).elim) (fun b h => (hnr b h).elim)⟩
    · have hk : ∀ q, (dst = .val q ∨ src = .val q) → m₁.meta? q.blk = m₂.meta? q.blk :=
        fun q hq => meta?_eq_of_glob' hg fun hs =>
          hrr q.blk (hrq q hl0 hq ((hasBlock_glob m₁ q.blk).mpr hs))
      rw [memmove_eq_of_meta hmain (fun d hd => hk d (Or.inl hd)) (fun s hs => hk s (Or.inr hs)) hl0 (occupied_eq_of_glob hg)]
      cases h₂ : m₂.memmove dst src len with
      | error e => exact rfl
      | ok m' =>
        obtain ⟨d, s, rfl, rfl⟩ := Mem.memmove_ok_val h₂ hl0
        exact absurd ⟨d, s, rfl, rfl, hl0⟩ hmain

/-! ## The observers `check` and `byvalBytes` -/

theorem fp_byvalBytes_val {q : Ptr} {n a : Nat} {m : Mem} (hn : n ≠ 0) :
    MemInst.fp (Op.byvalBytes (.val q) n a) m =
      ⟨fun l => cellsIn q.blk q.off.toNat n l ∧ (globOf m).inBlock l, fun _ => False,
        fun b => b = q.blk ∧ (globOf m).hasBlock b, fun _ => False⟩ := by
  simp [MemInst.fp, fpG, viaPtr, hn]

/-- The bytes `byvalBytes` reads are as many as asked: a `byval` copy's bytes fit the copy
(`allocCopyRun`'s guard holds at `makeCopies`). -/
theorem byvalBytes_length {m : Mem} {src : PPtr} {n a : Nat} {bs : List Byte}
    (h : m.byvalBytes src n a = .ok bs) : bs.length = n := by
  unfold Mem.byvalBytes at h
  by_cases hn : n = 0
  · subst hn; simp [pure, Except.pure] at h; subst h; rfl
  · simp only [hn, ite_false, bind, Except.bind] at h
    cases hd : Mem.deref src n a with
    | error e => rw [hd] at h; cases h
    | ok s =>
      rw [hd] at h
      simp only at h
      cases hc : m.check s n a .read with
      | error e => rw [hc] at h; cases h
      | ok k =>
        rw [hc] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact Mem.Wf.length_bytesOf m k s n

/-- **`byvalBytes` agreement**: the check reads the record, the bytes the accessed cells. -/
theorem byvalBytes_congr {m₁ m₂ : Mem} {src : PPtr} {n a : Nat}
    (hk : ∀ q, src = .val q → n ≠ 0 → m₁.meta? q.blk = m₂.meta? q.blk)
    (hc : ∀ q, src = .val q → n ≠ 0 → ∀ l, cellsIn q.blk q.off.toNat n l → (cellOf m₁ l).isSome →
      cellOf m₁ l = cellOf m₂ l) (ho : m₁.occupied = m₂.occupied) :
    m₁.byvalBytes src n a = m₂.byvalBytes src n a := by
  by_cases hn : n = 0
  · subst hn; rfl
  cases src with
  | poison => simp [Mem.byvalBytes, hn, Mem.deref, Mem.ub, bind, Except.bind]
  | noprov _ => simp [Mem.byvalBytes, hn, Mem.deref, bind, Except.bind]
  | val q =>
    have hk' := hk q rfl hn
    have hck : m₂.check q n a .read = m₁.check q n a .read := Mem.check_congr _ _ _ hk'.symm ho.symm
    simp only [Mem.byvalBytes, hn, ite_false, Mem.deref_val, bind, Except.bind, pure, Except.pure,
      hck]
    cases h₁ : m₁.check q n a .read with
    | error e => rfl
    | ok k => dsimp only; rw [bytesOf_congr h₁ hk' (hc q rfl hn)]

/-- **(7) for `check`**: it reads the record (`check_congr`). -/
theorem check_readDet {p : Ptr} {n a : Nat} {acc : Mem.Access} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂)
    (hrr : ∀ b, (MemInst.fp (Op.check p n a acc) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.check p n a acc) m₁) m₁ m₂
      (MemInst.run (Op.check p n a acc) m₁) (MemInst.run (Op.check p n a acc) m₂) := by
  show OutcomeAgree _ m₁ m₂ (withMem m₁ (m₁.check p n a acc)) (withMem m₂ (m₂.check p n a acc))
  have hk : m₁.meta? p.blk = m₂.meta? p.blk := meta?_eq_of_glob' hg fun hs =>
    hrr p.blk ⟨rfl, (hasBlock_glob m₁ p.blk).mpr hs⟩
  rw [Mem.check_congr _ _ _ hk.symm (occupied_eq_of_glob hg).symm]
  exact agree_withMem hg (fun _ h => h) (fun _ h => h) _

/-- **(7) for `byvalBytes`**: the record and the accessed cells (`byvalBytes_congr`). -/
theorem byvalBytes_readDet {src : PPtr} {n a : Nat} {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂)
    (hr : ∀ l, (MemInst.fp (Op.byvalBytes src n a) m₁).reads l → cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemInst.fp (Op.byvalBytes src n a) m₁).rrecs b → infoOf m₁ b = infoOf m₂ b) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.byvalBytes src n a) m₁) m₁ m₂
      (MemInst.run (Op.byvalBytes src n a) m₁) (MemInst.run (Op.byvalBytes src n a) m₂) := by
  show OutcomeAgree _ m₁ m₂ (withMem m₁ (m₁.byvalBytes src n a))
    (withMem m₂ (m₂.byvalBytes src n a))
  rw [byvalBytes_congr (fun q hq hn => ?_) (fun q hq hn l hl hs => ?_) (occupied_eq_of_glob hg)]
  · refine agree_withMem hg (fun l h => ?_) (fun b h => ?_) _
    · cases src with
      | val q => by_cases hn : n = 0 <;> simp_all [MemInst.fp, fpG, viaPtr, Footprint.empty]
      | _ => exact h
    · cases src with
      | val q => by_cases hn : n = 0 <;> simp_all [MemInst.fp, fpG, viaPtr, Footprint.empty]
      | _ => exact h
  · subst hq
    exact meta?_eq_of_glob' hg fun hs =>
      hrr q.blk (by rw [fp_byvalBytes_val hn]; exact ⟨rfl, (hasBlock_glob m₁ q.blk).mpr hs⟩)
  · subst hq
    exact hr l (by rw [fp_byvalBytes_val hn]; exact ⟨hl, (inBlock_glob m₁ l).mpr hs⟩)

end LLVM2Lean.IR.MemInst
