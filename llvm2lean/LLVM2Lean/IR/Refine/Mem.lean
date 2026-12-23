import LLVM2Lean.IR.Refine.Val
import LLVM2Lean.IR.Memory

/-!
# The memory relation of refinement

(docs: refinement, "Block injections"; refinement, "The memory relation")

`MemRel j ms mt`: the source memory `ms` is refined by the target memory `mt` through the block
injection `j` (CompCert's `Mem.inject`, `common/Memory.v:3147`, without offset shifts), with the
facts of this model that CompCert does not have:

* **metadata equal on mapped pairs** (`meta_eq`): size, alignment, *base address*, kind, lifecycle,
  `hidden` and `escaped` coincide. Addresses are drawn by the internal oracle when a block is
  allocated (docs: refinement, "The memory relation"), so the source can always draw the target's
  address (`alloc` below); equal addresses keep `ptrtoint`, pointer comparison and `addrOf` equal on
  both sides.
* **bytes refined bit by bit** (`bytes`, `Byte.InjRefines`): a poison bit of the source may be
  anything in the target, a defined bit stays; a fully poison byte may become a pointer fragment;
  a fragment is refined by the fragment of the injected pointer.
* **every alive source block is mapped** (`alive`) and **every target block has a preimage**
  (`surj`): the alive blocks of the two sides then occupy the same address ranges
  (`occupied_iff`), which is what makes a new block's address choice simulable (`alloc`, the
  layout-choice law). A source block absent from the injection is therefore never alive: it was
  freed, or is a dead stack block. An *alive* elided block would let the target allocate over its
  addresses, where the source, which must use the same address, cannot follow.
* **frames correspond** (`FrameRel`): the same stack blocks through `j`, the same stack charge.

The simulation laws are stated with `ExRefines` (`IR.Value.Refine`): a source operation that is UB
admits any target result; otherwise the two sides end with the same outcome, or both succeed with
related results. Each law is per memory operation: `check`, `load`, `store` (scalars), `memset`,
`memcpy`, `free`, `pushFrame`/`popFrame`, and allocation (`alloc`, `alloca`, `malloc`). Allocation
comes in the *predicted* form: the injection already maps the next source block to the next target
block (`j ms.blocks.size = some mt.blocks.size`), the form a fixed state relation needs (the
generic `SemM.RefinedBy` has one `Rs` for the whole run, so the injection cannot grow).
-/

namespace LLVM2Lean.IR
open FVM

open PVal

/-! ## Bytes

Byte refinement (`Byte.InjRefines`) is in `LLVM2Lean.IR.Refine.Val`, with the values of a byte type
it relates. -/

/-- Pointer injection: the target pointer is the source pointer's image, at the same offset, with
the same "based on" roots. -/
def PtrInj (j : Inj) (p q : Ptr) : Prop := j p.blk = some q.blk ∧ p.off = q.off ∧ p.tags = q.tags

theorem PtrInj.null {j : Inj} (h : j 0 = some 0) : PtrInj j Ptr.null Ptr.null := ⟨h, rfl, rfl⟩

theorem PtrInj.id_iff {p q : Ptr} : PtrInj Inj.id p q ↔ p = q := by
  constructor
  · rintro ⟨hb, ho, ht⟩
    simp only [Inj.id_apply, Option.some.injEq] at hb
    cases p; cases q; simp_all
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩

/-- `PPtr.InjRefines` on two provenance pointers is `PtrInj`. -/
theorem PPtr.injRefines_val_iff {j : Inj} {p q : Ptr} :
    PPtr.InjRefines j (.val p) (.val q) ↔ PtrInj j p q :=
  ⟨fun h => by cases h with | val hb ho ht => exact ⟨hb, ho, ht⟩, fun h => .val h.1 h.2.1 h.2.2⟩

/-! ## Frames -/

/-- Corresponding frames: the same blocks through `j`, in order (every frame block is mapped), the
same stack mark, the same `stacksave` tokens through `j`. -/
structure FrameRel (j : Inj) (fr fr' : Frame) : Prop where
  blks : fr.blks.map j = fr'.blks.map some
  usedAt : fr.usedAt = fr'.usedAt
  saves : fr.saves.map (fun x => (j x.1, x.2)) = fr'.saves.map (fun x => (some x.1, x.2))

theorem FrameRel.refl_id (fr : Frame) : FrameRel Inj.id fr fr := ⟨rfl, rfl, rfl⟩

/-! ## The memory relation -/

/-- **The memory relation** (module docstring). -/
structure MemRel (j : Inj) (ms mt : Mem) : Prop where
  /-- The null block is the null block. -/
  null : j 0 = some 0
  inj : j.Injective
  /-- Mapped pairs have equal metadata (both absent, or the same `BlockMeta`). -/
  meta_eq : ∀ b b', j b = some b' → ms.meta? b = mt.meta? b'
  /-- Mapped pairs have refined bytes. -/
  bytes : ∀ b b' o, j b = some b' → Byte.InjRefines j (ms.byteAt b o) (mt.byteAt b' o)
  /-- Every target block is an image. -/
  surj : ∀ b', b' < mt.blocks.size → ∃ b, j b = some b'
  /-- Every alive source block is mapped. -/
  alive : ∀ b k, ms.meta? b = some k → k.live = .alive → ∃ b', j b = some b'
  frames : ListRel (FrameRel j) ms.frames mt.frames
  used : ms.used = mt.used
  peak : ms.peak = mt.peak

/-- A memory refines itself under the identity injection. -/
theorem MemRel.refl_id (m : Mem) : MemRel Inj.id m m where
  null := rfl
  inj := Inj.id_injective
  meta_eq b b' h := by simp only [Inj.id_apply, Option.some.injEq] at h; rw [h]
  bytes b b' o h := by
    simp only [Inj.id_apply, Option.some.injEq] at h; subst h; exact Byte.InjRefines.refl_id _
  surj b' _ := ⟨b', rfl⟩
  alive b _ _ _ := ⟨b, rfl⟩
  frames := ListRel.refl FrameRel.refl_id _
  used := rfl
  peak := rfl

namespace MemRel

variable {j : Inj} {ms mt : Mem}

theorem blk_zero_iff (h : MemRel j ms mt) {b b' : BlockId} (hb : j b = some b') : b = 0 ↔ b' = 0 := by
  constructor
  · rintro rfl; rw [h.null] at hb; exact (Option.some.inj hb).symm
  · rintro rfl; exact h.inj _ _ _ hb h.null

/-- `j` is a function: the image of a block is unique. -/
theorem img_eq {b b₁ b₂ : BlockId} (h₁ : j b = some b₁) (h₂ : j b = some b₂) : b₁ = b₂ :=
  Option.some.inj (h₁.symm.trans h₂)

theorem PtrInj.null_iff (h : MemRel j ms mt) {p q : Ptr} (hp : PtrInj j p q) :
    p = Ptr.null ↔ q = Ptr.null := by
  obtain ⟨pb, po, pt⟩ := p; obtain ⟨qb, qo, qt⟩ := q
  obtain ⟨hb, ho, ht⟩ := hp
  simp only at hb ho ht; subst ho; subst ht
  have := h.blk_zero_iff hb
  simp only [Ptr.null, Ptr.mk.injEq]
  exact and_congr_left fun _ => this

/-! ### Access checks and reads -/

/-- **The same alive ranges**: an alive source block is mapped to a block with its record, and
every target block is the image of one with its record. -/
theorem occupied_mem (h : MemRel j ms mt) (r : Layout.Range) : r ∈ ms.occupied ↔ r ∈ mt.occupied := by
  simp only [Mem.occupied, List.mem_map, List.mem_filter, decide_eq_true_eq, Array.mem_toList_iff]
  constructor
  · rintro ⟨k, ⟨hk, hl⟩, rfl⟩
    obtain ⟨b, hb⟩ := Array.mem_iff_getElem?.mp hk
    obtain ⟨b', hb'⟩ := h.alive b k hb hl
    have hk' : mt.blocks[b']? = some k := (h.meta_eq b b' hb').symm.trans hb
    exact ⟨k, ⟨Array.mem_of_getElem? hk', hl⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hl⟩, rfl⟩
    obtain ⟨b', hb'⟩ := Array.mem_iff_getElem?.mp hk
    obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp hb'
    obtain ⟨b, hb⟩ := h.surj b' hlt
    have hk' : ms.blocks[b]? = some k := (h.meta_eq b b' hb).trans hb'
    exact ⟨k, ⟨Array.mem_of_getElem? hk', hl⟩, rfl⟩

/-- **The reuse rule agrees** (`Mem.reused`): it reads the record and the alive ranges, the same on
both sides (`occupied_mem`). -/
theorem reused_eq (h : MemRel j ms mt) (k : BlockMeta) : ms.reused k = mt.reused k := by
  unfold Mem.reused
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hd⟩; exact ⟨r, (h.occupied_mem r).mp hr, hd⟩
  · rintro ⟨r, hr, hd⟩; exact ⟨r, (h.occupied_mem r).mpr hr, hd⟩

/-- **Access checks agree** on injected pointers: the same block metadata, the same alive ranges
(`reused_eq`), the same offset and anchors (`Ptr.maskAligns`, `Fixed.alignsFor`), the same verdict. -/
theorem check_eq (h : MemRel j ms mt) {p q : Ptr} (hp : PtrInj j p q) (n a : Nat) (acc : Mem.Access) :
    ms.check p n a acc = mt.check q n a acc := by
  have hz := h.blk_zero_iff hp.1
  have hm := h.meta_eq _ _ hp.1
  have hmis : ∀ k, p.maskAligns k = q.maskAligns k := fun _ => by
    unfold Ptr.maskAligns; rw [hp.2.1, hp.2.2]
  unfold Mem.check
  rw [hm]
  by_cases h0 : q.blk = 0
  · simp [h0, hz.mpr h0]
  · have h0' : p.blk ≠ 0 := fun e => h0 (hz.mp e)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [h0, h0', h.reused_eq, Mem.checkZero, Mem.zeroRefused, Mem.zeroRefusal, Fixed.alignsFor,
        hp.2.1, hmis]
    · simp [h0, h0', h.reused_eq, Nat.pos_iff_ne_zero.mp hn, BlockMeta.alignsFor, hp.2.1, hmis]

/-- **A `memcpy`'s source checks agree** on injected pointers (`check_eq`, `meta_eq`,
`reused_eq`; the offsets, hence the address overlap, are the same). -/
theorem copySrc_eq (h : MemRel j ms mt) {p p' q q' : Ptr} (hp : PtrInj j p p') (hq : PtrInj j q q')
    (kd : BlockMeta) (len : Nat) : ms.copySrc kd p q len = mt.copySrc kd p' q' len := by
  unfold Mem.copySrc
  rw [h.check_eq hq, h.meta_eq _ _ hq.1]
  split
  · rfl
  · split
    · rename_i ks _
      have hov : Mem.addrOverlap ks kd p q len ↔ Mem.addrOverlap ks kd p' q' len := by
        simp only [Mem.addrOverlap, hp.2.1, hq.2.1]
      simp only [h.reused_eq, show Mem.addrOverlap ks kd p q len = Mem.addrOverlap ks kd p' q' len
        from propext hov]
    · rfl

theorem byteAt (h : MemRel j ms mt) {b b' : BlockId} (hb : j b = some b') (o : Nat) :
    Byte.InjRefines j (ms.byteAt b o) (mt.byteAt b' o) := h.bytes b b' o hb

theorem listRel_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ x ∈ l, R (f x) (g x)) → ListRel R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, hx => .cons (hx x (by simp)) (listRel_map fun y hy => hx y (by simp [hy]))

theorem readBytes (h : MemRel j ms mt) {b b' : BlockId} (hb : j b = some b') (o n : Nat) :
    ListRel (Byte.InjRefines j) (ms.readBytes b o n) (mt.readBytes b' o n) :=
  listRel_map fun _ _ => h.bytes _ _ _ hb

theorem listRel_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    ∀ n, ListRel R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (listRel_replicate h n)

theorem poisons_left {j : Inj} : ∀ {bs : List Byte}, ListRel (Byte.InjRefines j) (Byte.poisons bs.length) bs
  | [] => .nil
  | b :: _ => .cons (Byte.InjRefines.poison_left b) poisons_left

theorem poisons_left' {j : Inj} {n : Nat} {bs : List Byte} (hn : bs.length = n) :
    ListRel (Byte.InjRefines j) (Byte.poisons n) bs := hn ▸ poisons_left

theorem bytesOf (h : MemRel j ms mt) {p q : Ptr} (hp : PtrInj j p q) (k : BlockMeta) (n : Nat) :
    ListRel (Byte.InjRefines j) (ms.bytesOf k p n) (mt.bytesOf k q n) := by
  unfold Mem.bytesOf
  split
  · exact poisons_left' (by simp)
  · rw [hp.2.1]; exact h.readBytes hp.1 _ _

/-! ### Writes and metadata updates -/

theorem ListRel.getElem {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} (_ : ListRel R as bs) (i : Nat) (hi : i < as.length)
      (hi' : i < bs.length), R as[i] bs[i]
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ hs, i + 1, hi, hi' => ListRel.getElem hs i (by simpa using hi) (by simpa using hi')

/-- **Writes**: refined bytes into a mapped pair keep the relation. -/
theorem writeBytes (h : MemRel j ms mt) {b b' : BlockId} (hb : j b = some b') (o : Nat)
    {bs bs' : List Byte} (hbs : ListRel (Byte.InjRefines j) bs bs') :
    MemRel j (ms.writeBytes b o bs) (mt.writeBytes b' o bs') where
  null := h.null
  inj := h.inj
  meta_eq x x' hx := by simp only [Mem.meta?_writeBytes]; exact h.meta_eq x x' hx
  bytes x x' o' hx := by
    have hl := hbs.length_eq
    simp only [Mem.byteAt_writeBytes]
    by_cases hxb : x = b
    · subst hxb
      have hx' : x' = b' := img_eq hx hb
      subst hx'
      by_cases hin : o ≤ o' ∧ o' < o + bs.length
      · rw [dite_eq_left ⟨rfl, hin⟩, dite_eq_left ⟨rfl, hl ▸ hin⟩]
        exact ListRel.getElem hbs _ _ _
      · rw [dite_eq_right (fun e => hin e.2), dite_eq_right (fun e => hin (hl ▸ e.2))]
        exact h.bytes _ _ _ hx
    · have hx' : b' ≠ x' := fun e => hxb (h.inj _ _ _ hx (e ▸ hb))
      rw [dite_eq_right (fun e => hxb e.1.symm), dite_eq_right (fun e => hx' e.1)]
      exact h.bytes _ _ _ hx
  surj := by simpa using h.surj
  alive x k hk := by simp only [Mem.meta?_writeBytes] at hk; exact h.alive x k hk
  frames := by simpa using h.frames
  used := h.used
  peak := h.peak

/-- **Metadata updates** of a mapped pair by the same function keep the relation. -/
theorem modifyMeta (h : MemRel j ms mt) {b b' : BlockId} (hb : j b = some b')
    (f : BlockMeta → BlockMeta) : MemRel j (ms.modifyMeta b f) (mt.modifyMeta b' f) where
  null := h.null
  inj := h.inj
  meta_eq x x' hx := by
    simp only [Mem.meta?_modifyMeta]
    by_cases hxb : b = x
    · subst hxb
      have hx' : b' = x' := img_eq hb hx
      subst hx'
      simp [h.meta_eq _ _ hx]
    · have hx' : b' ≠ x' := fun e => hxb (h.inj _ _ _ hb (e ▸ hx))
      simp [hxb, hx', h.meta_eq _ _ hx]
  bytes x x' o hx := by
    simp only [Mem.byteAt, Mem.contents_modifyMeta]; exact h.bytes x x' o hx
  surj := by simpa using h.surj
  alive x k hk hl := by
    simp only [Mem.meta?_modifyMeta] at hk
    by_cases hxb : b = x
    · subst hxb; exact ⟨b', hb⟩
    · simp only [hxb, ite_false] at hk; exact h.alive x k hk hl
  frames := by simpa using h.frames
  used := h.used
  peak := h.peak

theorem setLive (h : MemRel j ms mt) {b b' : BlockId} (hb : j b = some b') (l : Live) :
    MemRel j (ms.setLive b l) (mt.setLive b' l) := h.modifyMeta hb _

theorem freeAll : ∀ {bs bs' : List BlockId} {ms mt : Mem}, MemRel j ms mt → bs.map j = bs'.map some →
    MemRel j (ms.freeAll bs) (mt.freeAll bs')
  | [], [], _, _, h, _ => h
  | b :: bs, b' :: bs', _, _, h, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    rw [Mem.freeAll_cons, Mem.freeAll_cons]
    exact freeAll (h.setLive e.1 _) e.2

theorem endAll : ∀ {bs bs' : List BlockId} {ms mt : Mem}, MemRel j ms mt → bs.map j = bs'.map some →
    MemRel j (ms.endAll bs) (mt.endAll bs')
  | [], [], _, _, h, _ => h
  | b :: bs, b' :: bs', _, _, h, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    rw [Mem.endAll_cons, Mem.endAll_cons]
    exact endAll (h.setLive e.1 _) e.2

/-! ### Frames -/

theorem pushFrame (h : MemRel j ms mt) : MemRel j ms.pushFrame mt.pushFrame where
  null := h.null
  inj := h.inj
  meta_eq := h.meta_eq
  bytes := h.bytes
  surj := h.surj
  alive := h.alive
  frames := .cons ⟨rfl, h.used, rfl⟩ h.frames
  used := h.used
  peak := h.peak

/-- Stack charges agree: the same counters, the same verdict. -/
theorem charge (h : MemRel j ms mt) (B : Option Nat) (n : Nat) :
    ExRefines (MemRel j) (ms.charge B n) (mt.charge B n) := by
  unfold Mem.charge
  rw [h.used, h.peak]
  split
  · exact .ok { h with used := rfl, peak := rfl }
  · exact .err _

theorem pushFrameB (h : MemRel j ms mt) (cfg : SemCfg) (f : Nat) :
    ExRefines (MemRel j) (ms.pushFrameB cfg f) (mt.pushFrameB cfg f) :=
  h.pushFrame.charge _ _

/-- **`popFrame`**: the corresponding frames are ended (dead) on both sides. -/
theorem popFrame (h : MemRel j ms mt) : ExRefines (MemRel j) ms.popFrame mt.popFrame := by
  obtain ⟨bs, cs, fs, u, pk, mk⟩ := ms
  obtain ⟨bs', cs', fs', u', pk', mk'⟩ := mt
  have hf := h.frames
  simp only at hf
  simp only [Mem.popFrame]
  cases hf with
  | nil => exact .err _
  | @cons fr fr' frs frs' hfr hfrs =>
    have h' := h.endAll hfr.blks
    exact .ok
      { null := h'.null, inj := h'.inj, meta_eq := h'.meta_eq, bytes := h'.bytes, surj := h'.surj,
        alive := h'.alive, frames := hfrs, used := hfr.usedAt, peak := h'.peak }

/-! ### Dereference, `free`, `memset`, `memcpy` -/

theorem deref {p q : PPtr} {n al : Nat} (hp : PPtr.InjRefines j p q) :
    ExRefines (PtrInj j) (Mem.deref p n al) (Mem.deref q n al) := by
  cases hp with
  | poison => exact .ub _ _
  | val hb ho ht => exact .ok ⟨hb, ho, ht⟩
  | noprov => exact .err _

/-- **`free`**: the same verdict, the corresponding blocks freed. -/
theorem free (h : MemRel j ms mt) (fam : Fam) {p q : PPtr} (hp : PPtr.InjRefines j p q) :
    ExRefines (MemRel j) (ms.free fam p) (mt.free fam q) := by
  cases hp with
  | poison => exact .ub _ _
  | noprov a =>
    simp only [Mem.free]
    split
    · exact .ok h
    · exact .err _
  | @val p q hb ho ht =>
    have hpq : PtrInj j p q := ⟨hb, ho, ht⟩
    simp only [Mem.free]
    by_cases hn : q = Ptr.null
    · rw [ite_eq_left ((PtrInj.null_iff h hpq).mpr hn), ite_eq_left hn]; exact .ok h
    · rw [ite_eq_right (fun e => hn ((PtrInj.null_iff h hpq).mp e)), ite_eq_right hn, h.meta_eq _ _ hb, ho]
      split
      · exact .err _
      · split
        · exact .err _
        · split
          · exact .err _
          · split
            · exact .err _
            · exact .ok (h.setLive hb _)

/-- **`memset`**: the same checks, the same data bytes written. -/
theorem memset (h : MemRel j ms mt) {p q : PPtr} (hp : PPtr.InjRefines j p q) (v : PVal 8)
    (len : Nat) : ExRefines (MemRel j) (ms.memset p v len) (mt.memset q v len) := by
  unfold Mem.memset
  split
  · exact .ok h
  · refine (deref hp).bind fun d d' hd => ?_
    rw [h.check_eq hd]
    refine (ExRefines.refl (R := Eq) (fun _ => rfl)).bind fun _ _ _ => ?_
    refine .ok (hd.2.1 ▸ h.writeBytes hd.1 _ (listRel_replicate ?_ _))
    split
    · exact Byte.InjRefines.refl_bits _ _
    · exact Byte.InjRefines.refl_bits _ _

/-- A refusal of one operand of a bulk operation (`Mem.bulkRefusal`) refines itself: an error. -/
theorem bulkRefusal_refl {α β : Type} {R : β → β → Prop} (e : Outcome) (x : Except Outcome α) :
    ExRefines R (Mem.bulkRefusal e x : Except Outcome β) (Mem.bulkRefusal e x) := by
  cases hb : (Mem.bulkRefusal e x : Except Outcome β) with
  | error e' => exact .err e'
  | ok v => exact absurd hb Mem.bulkRefusal_ne_ok

/-- **`memcpy`**: the same checks and overlap verdict, refined bytes copied; a poison operand is
UB whatever the other answers (`Mem.bulkRefusal`, `Mem.firstUB`). -/
theorem memcpy (h : MemRel j ms mt) {d d' s s' : PPtr} (hd : PPtr.InjRefines j d d')
    (hs : PPtr.InjRefines j s s') (len : Nat) :
    ExRefines (MemRel j) (ms.memcpy d s len) (mt.memcpy d' s' len) := by
  unfold Mem.memcpy
  split
  · exact .ok h
  have hD := deref (n := len) (al := 1) hd
  have hS := deref (n := len) (al := 1) hs
  generalize Mem.deref d len 1 = xd at hD ⊢
  generalize Mem.deref d' len 1 = xd' at hD ⊢
  generalize Mem.deref s len 1 = xs at hS ⊢
  generalize Mem.deref s' len 1 = xs' at hS ⊢
  cases hD with
  | ub w t => cases xs <;> exact .ub _ _
  | err e₁ =>
    cases hS with
    | ub w t => cases e₁ <;> exact .ub _ _
    | err e₂ => exact .err _
    | @ok q q' hq => dsimp only; rw [h.check_eq hq]; exact bulkRefusal_refl _ _
  | @ok p p' hp =>
    cases hS with
    | ub w t => exact .ub _ _
    | err e₂ => dsimp only; rw [h.check_eq hp]; exact bulkRefusal_refl _ _
    | @ok q q' hq =>
    dsimp only
    rw [h.check_eq hp]
    refine (ExRefines.refl (R := Eq) (fun _ => rfl)).bind fun kd _ hkd => ?_
    subst hkd
    rw [h.copySrc_eq hp hq]
    refine (ExRefines.refl (R := Eq) (fun _ => rfl)).bind fun k _ hk => ?_
    subst hk
    have hblk : (p.blk = q.blk) ↔ (p'.blk = q'.blk) := by
      constructor
      · intro e; have hp1 := hp.1; rw [e] at hp1; exact img_eq hp1 hq.1
      · intro e; exact h.inj _ _ _ hp.1 (e ▸ hq.1)
    have hov : Mem.addrOverlap k kd p q len ↔ Mem.addrOverlap k kd p' q' len := by
      simp only [Mem.addrOverlap, hp.2.1, hq.2.1]
    rw [hp.2.1, hq.2.1]
    simp only [show (p.blk = q.blk) = (p'.blk = q'.blk) from propext hblk,
      show Mem.addrOverlap k kd p q len = Mem.addrOverlap k kd p' q' len from propext hov]
    split
    · exact .err _
    · split
      · exact .err _
      · exact .ok (h.writeBytes hp.1 _ (h.bytesOf hq k len))

end MemRel


namespace MemRel

variable {j : Inj} {ms mt : Mem}

/-! ### Allocation and the layout choice -/

theorem lt_size_of_meta {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k) :
    b < m.blocks.size := by
  have := congrArg Option.isSome hk
  simpa [Mem.meta?] using this

theorem mem_blocks_iff {m : Mem} {k : BlockMeta} : k ∈ m.blocks.toList ↔ ∃ b, m.meta? b = some k := by
  simp only [Array.mem_toList_iff, Mem.meta?, Array.mem_iff_getElem?]

/-- The alive blocks of related memories occupy the same address ranges. -/
theorem occupied_iff (h : MemRel j ms mt) (r : Layout.Range) : r ∈ ms.occupied ↔ r ∈ mt.occupied := by
  simp only [Mem.occupied, List.mem_map, List.mem_filter, mem_blocks_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨⟨b, hb⟩, hl⟩, rfl⟩
    obtain ⟨b', hb'⟩ := h.alive b k hb hl
    exact ⟨k, ⟨⟨b', (h.meta_eq _ _ hb').symm.trans hb⟩, hl⟩, rfl⟩
  · rintro ⟨k, ⟨⟨b', hb'⟩, hl⟩, rfl⟩
    obtain ⟨b, hb⟩ := h.surj b' (lt_size_of_meta hb')
    exact ⟨k, ⟨⟨b, (h.meta_eq _ _ hb).trans hb'⟩, hl⟩, rfl⟩

theorem rivals_iff (h : MemRel j ms mt) (l : Live) (r : Layout.Range) :
    r ∈ ms.rivals l ↔ r ∈ mt.rivals l := by
  unfold Mem.rivals; split
  · exact h.occupied_iff r
  · exact Iff.rfl

theorem admissible_iff (h : MemRel j ms mt) (l : Live) (size align x : Nat) :
    Layout.Admissible Mem.layout (ms.rivals l) size align x ↔
      Layout.Admissible Mem.layout (mt.rivals l) size align x :=
  ⟨fun a => ⟨a.toStatic, fun r hr => a.disjoint r ((h.rivals_iff l r).mpr hr)⟩,
   fun a => ⟨a.toStatic, fun r hr => a.disjoint r ((h.rivals_iff l r).mp hr)⟩⟩

/-- **The layout choice**: the source's oracle answer for an allocation is the address the target's
answer decodes to (`Layout.decode_complete`: every admissible address is its own answer). -/
def allocAns (mt : Mem) (size align : Nat) (live : Live) (c : Nat) : Nat :=
  (Layout.decode Mem.layout (mt.rivals live) mt.floor size (max align 1) c).getD c

/-- A new block on both sides, the injection predicting the pair (the address marks are free). -/
theorem push (h : MemRel j ms mt) (hn : j ms.blocks.size = some mt.blocks.size) (k : BlockMeta)
    {a b : Nat} :
    MemRel j { ms with blocks := ms.blocks.push k, mark := a }
      { mt with blocks := mt.blocks.push k, mark := b } where
  null := h.null
  inj := h.inj
  meta_eq x x' hx := by
    rw [Mem.meta?_push, Mem.meta?_push]
    by_cases hxs : x = ms.blocks.size
    · subst hxs; rw [img_eq hx hn]; simp
    · have hxt : x' ≠ mt.blocks.size := fun e => hxs (h.inj _ _ _ hx (e ▸ hn))
      rw [ite_eq_right hxs, ite_eq_right hxt]; exact h.meta_eq _ _ hx
  bytes := h.bytes
  surj b' hb' := by
    simp only [Array.size_push] at hb'
    by_cases e : b' = mt.blocks.size
    · exact ⟨_, e ▸ hn⟩
    · exact h.surj b' (by omega)
  alive x k' hk hl := by
    rw [Mem.meta?_push] at hk
    split at hk
    · subst_vars; exact ⟨_, hn⟩
    · exact h.alive x k' hk hl
  frames := h.frames
  used := h.used
  peak := h.peak

/-- **`alloc`**: the source, answering `allocAns`, allocates at the target's address (or both run
out of addresses), and the new blocks are the predicted pair. Each memory's address mark bounds its
blocks (`Mem.Marked`), so both place blocks by `Layout.decode` (`Mem.place_eq_decode`). -/
theorem alloc (h : MemRel j ms mt) (hn : j ms.blocks.size = some mt.blocks.size)
    (hms : ms.Marked) (hmt : mt.Marked)
    (size align : Nat) (kind : Kind) (live : Live) (c : Nat) {u l : Bool} {sp : AddrSpace} :
    ExRefines (fun r r' => PtrInj j r.1 r'.1 ∧ MemRel j r.2 r'.2)
      (ms.alloc size align kind live (allocAns mt size align live c) u l sp)
      (mt.alloc size align kind live c u l sp) := by
  unfold allocAns Mem.alloc
  rw [Mem.place_eq_decode hms, Mem.place_eq_decode hmt]
  cases hd : Layout.decode Mem.layout (mt.rivals live) mt.floor size (max align 1) c with
  | none =>
    have hs : Layout.decode Mem.layout (ms.rivals live) ms.floor size (max align 1) c = none := by
      cases hs : Layout.decode Mem.layout (ms.rivals live) ms.floor size (max align 1) c with
      | none => rfl
      | some x =>
        exact absurd ((h.admissible_iff live _ _ x).mp (Layout.decode_spec hs))
          (Layout.decode_eq_none hd x)
    simp only [Option.getD_none, hs]
    exact .err _
  | some x =>
    have hs : Layout.decode Mem.layout (ms.rivals live) ms.floor size (max align 1) x = some x :=
      Layout.decode_complete ((h.admissible_iff live _ _ x).mpr (Layout.decode_spec hd))
    simp only [Option.getD_some, hs, Mem.newBlock_eq]
    exact .ok ⟨⟨hn, rfl, rfl⟩, h.push hn _⟩

theorem setFrames (h : MemRel j ms mt) {fs fs' : List Frame} (hf : ListRel (FrameRel j) fs fs') :
    MemRel j { ms with frames := fs } { mt with frames := fs' } :=
  { h with frames := hf }

/-- **`alloca`**: `alloc` plus the new block in the innermost frames. -/
theorem alloca (h : MemRel j ms mt) (hn : j ms.blocks.size = some mt.blocks.size)
    (hms : ms.Marked) (hmt : mt.Marked) (size align : Nat) (d : Bool) (c : Nat) :
    ExRefines (fun r r' => PtrInj j r.1 r'.1 ∧ MemRel j r.2 r'.2)
      (ms.alloca size align d (allocAns mt size align (if d then .dead else .alive) c))
      (mt.alloca size align d c) := by
  obtain ⟨bs, cs, fs, u, pk, mk⟩ := ms
  obtain ⟨bs', cs', fs', u', pk', mk'⟩ := mt
  have hf := h.frames
  simp only at hf
  cases hf with
  | nil => exact .err _
  | @cons fr fr' frs frs' hfr hfrs =>
    simp only [Mem.alloca]
    split
    · exact .ub _ _
    · refine (h.alloc hn hms hmt _ _ _ _ c).bind fun r r' hr => ?_
      obtain ⟨p, m⟩ := r; obtain ⟨p', m'⟩ := r'
      refine .ok ⟨hr.1, hr.2.setFrames (.cons ⟨?_, hfr.usedAt, hfr.saves⟩ hfrs)⟩
      simp only [List.map_cons, hfr.blks, hr.1.1]

/-- **`malloc`**: the same failure verdict (an internal answer of the caller, shared here), else
`alloc`. -/
theorem malloc (h : MemRel j ms mt) (hn : j ms.blocks.size = some mt.blocks.size)
    (hms : ms.Marked) (hmt : mt.Marked) (fam : Fam) (size align : Nat) (succeed : Bool) (c : Nat) :
    ExRefines (fun r r' => PtrInj j r.1 r'.1 ∧ MemRel j r.2 r'.2)
      (ms.malloc fam size align succeed (allocAns mt size align .alive c))
      (mt.malloc fam size align succeed c) := by
  unfold Mem.malloc
  split
  · exact .ok ⟨PtrInj.null h.null, h⟩
  · exact h.alloc hn hms hmt _ _ _ _ c

end MemRel

/-! ## Scalar loads and stores -/

/-- The scalar types: an integer, floating-point or pointer leaf. -/
def Ty.scalar : Ty → Bool
  | .int _ | .fp _ | .ptr _ => true
  | _ => false

namespace MemRel

variable {j : Inj} {ms mt : Mem}

/-- A fully defined source byte string is kept as is by refinement. -/
theorem eq_of_raw {bs bs' : List Byte} (h : ListRel (Byte.InjRefines j) bs bs') :
    ∀ {v : Nat}, Bytes.raw bs = some (v, 0) → bs' = bs := by
  induction h with
  | nil => intro _ _; rfl
  | @cons b b' rest rest' hb _ ih =>
    intro v hr
    cases b with
    | frag p i => simp at hr
    | unspec => simp at hr
    | bits x pm =>
      simp only [Bytes.raw_bits, Option.map_eq_some_iff, Prod.mk.injEq] at hr
      obtain ⟨⟨r1, r2⟩, hrest, _, hpm⟩ := hr
      have hr2 : r2 = 0 := by omega
      have hpm' : pm = 0 := BitVec.eq_of_toNat_eq (by have : (0 : BitVec 8).toNat = 0 := rfl; omega)
      subst hpm' hr2
      rw [hb.eq_of_defined, ih hrest]

theorem pval_decode {bs bs' : List Byte} (h : ListRel (Byte.InjRefines j) bs bs') (w : Nat) :
    PVal.decode w bs ⊑ PVal.decode w bs' := by
  rcases hr : Bytes.raw bs with _ | ⟨v, _ | m⟩
  · simp only [PVal.decode, hr]; exact Or.inl rfl
  · rw [eq_of_raw h hr]
  · simp only [PVal.decode, hr]; exact Or.inl rfl

theorem decode_cons_frag (p : Ptr) (i : Fin 8) (a : AddrSpace) (rest : List Byte) (s : AddrSpace) :
    PPtr.decode (.frag p i a :: rest) s =
      if (.frag p i a :: rest) = p.frags s then .val p else .poison :=
  rfl

theorem frags_eq (p : Ptr) (s : AddrSpace) : p.frags s = .frag p 0 s :: (p.frags s).tail := rfl

theorem decode_frags (p : Ptr) (s : AddrSpace) : PPtr.decode (p.frags s) s = .val p := by
  rw [frags_eq, decode_cons_frag, ← frags_eq, ite_eq_left rfl]

theorem map_frag {p q : Ptr} {s : AddrSpace} (hpq : PtrInj j p q) :
    ∀ {l : List (Fin 8)} {bs' : List Byte},
      ListRel (Byte.InjRefines j) (l.map fun i => Byte.frag p i s) bs' →
      bs' = l.map fun i => Byte.frag q i s
  | [], _, .nil => rfl
  | i :: l, _, .cons hb hs => by
    cases hb with
    | @frag _ q' _ _ hb' ho ht =>
      have hq : q' = q := by
        obtain ⟨qb, qo, qt⟩ := q; obtain ⟨qb', qo', qt'⟩ := q'
        obtain ⟨h1, h2, h3⟩ := hpq
        simp only at hb' ho ht h1 h2 h3 ⊢
        rw [img_eq hb' h1, ← ho, h2, ← ht, h3]
      rw [hq, map_frag hpq hs]; rfl

theorem pptr_decode {bs bs' : List Byte} (h : ListRel (Byte.InjRefines j) bs bs') (s : AddrSpace) :
    PPtr.InjRefines j (PPtr.decode bs s) (PPtr.decode bs' s) := by
  by_cases hf : ∃ p : Ptr, bs = p.frags s
  · obtain ⟨p, rfl⟩ := hf
    have h0 := h
    rw [frags_eq] at h0
    cases h0 with
    | cons hb _ =>
      cases hb with
      | @frag _ q _ _ hb' ho ht =>
        have hq : PtrInj j p q := ⟨hb', ho, ht⟩
        rw [map_frag (l := List.finRange 8) hq h, decode_frags,
          show ((List.finRange 8).map fun i => Byte.frag q i s) = q.frags s from rfl, decode_frags]
        exact .val hb' ho ht
  · have hd : PPtr.decode bs s = match Bytes.raw bs with
        | some (a, 0) => .noprov (BitVec.ofNat 64 a)
        | _ => .poison := by
      unfold PPtr.decode
      split
      · rename_i p i _ rest
        rw [ite_eq_right]
        · simp [Bytes.raw_frag]
        · rintro e; exact hf ⟨p, e⟩
      · rfl
    rw [hd]
    rcases hr : Bytes.raw bs with _ | ⟨v, _ | m⟩
    · exact .poison _
    · rw [eq_of_raw h hr, hd, hr]; exact .noprov _ _ .none .none
    · exact .poison _

/-- Resolving pointer fragments to address bytes (`Mem.resolveByte`) keeps byte refinement:
mapped blocks have equal metadata, so equal addresses, `unnamed_addr` and label flags. -/
theorem resolveByte (h : MemRel j ms mt) {b b' : Byte} (hb : Byte.InjRefines j b b') :
    Byte.InjRefines j (ms.resolveByte b) (mt.resolveByte b') := by
  cases hb with
  | poison v b' =>
    cases b' <;> exact .poison v _
  | bits h₁ h₂ => exact .bits h₁ h₂
  | unspec => exact .unspec
  | @frag p q i _ hb ho ht =>
    have hm := h.meta_eq _ _ hb
    have hi : p.inrFree = q.inrFree := by simp only [Ptr.inrFree, ht]
    simp only [Mem.resolveByte_frag, Mem.unnamedAt, Mem.labelAt, Mem.addrOf, hm, ho, hi]
    have key : ∀ x : Byte, (∃ v pm, x = .bits v pm) → Byte.InjRefines j x x := by
      rintro _ ⟨v, pm, rfl⟩; exact Byte.InjRefines.refl_bits v pm
    refine key _ ?_
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩

theorem loadBytes (h : MemRel j ms mt) (t : Ty) (ht : ∀ s, t ≠ .ptr s) {bs bs' : List Byte}
    (hbs : ListRel (Byte.InjRefines j) bs bs') :
    ListRel (Byte.InjRefines j) (ms.loadBytes t bs) (mt.loadBytes t bs') := by
  have hmap : ∀ {bs bs' : List Byte}, ListRel (Byte.InjRefines j) bs bs' →
      ListRel (Byte.InjRefines j) (bs.map ms.resolveByte) (bs'.map mt.resolveByte) := by
    intro bs bs' hr
    induction hr with
    | nil => exact .nil
    | cons hb _ ih => exact .cons (h.resolveByte hb) ih
  have hmask : ∀ (ks : List Bool) {bs bs' : List Byte}, ListRel (Byte.InjRefines j) bs bs' →
      ListRel (Byte.InjRefines j) (resolveMask ms.resolveByte ks bs)
        (resolveMask mt.resolveByte ks bs') := by
    intro ks bs bs' hr
    induction hr generalizing ks with
    | nil => cases ks <;> exact .nil
    | cons hb htl ih =>
      cases ks with
      | nil => simpa using ListRel.cons hb htl
      | cons k ks =>
        simp only [resolveMask]
        refine .cons ?_ (ih ks)
        split
        · exact h.resolveByte hb
        · exact hb
  unfold Mem.loadBytes loadBytesBy
  split
  · exact hmap hbs
  · exact hmap hbs
  all_goals first | exact hmask _ hbs | exact hbs | exact absurd rfl (ht _)

/-- **Bytes refining one pointer's fragments in order are another pointer's in order, or hold a
poison byte**: a fragment refines only a fragment of the same index and space, and `j` is
injective, so fragments of two pointers cannot refine one pointer's. -/
theorem frags_of_rel_frags (h : MemRel j ms mt) {q : Ptr} {s : AddrSpace} :
    ∀ {l : List (Fin 8)} {bs : List Byte},
      ListRel (Byte.InjRefines j) bs (l.map fun i => Byte.frag q i s) →
      (∃ v, Byte.bits v 0xFF ∈ bs) ∨
        ∀ p, PtrInj j p q → bs = l.map fun i => Byte.frag p i s
  | [], _, .nil => .inr fun _ _ => rfl
  | _ :: _, _, .cons hb hs => by
    rcases frags_of_rel_frags h hs with ⟨v, hv⟩ | hr
    · exact .inl ⟨v, List.mem_cons_of_mem _ hv⟩
    · cases hb with
      | poison v _ => exact .inl ⟨v, List.mem_cons_self ..⟩
      | @frag p' _ _ _ hb' ho ht =>
        refine .inr fun p hp => ?_
        obtain ⟨h1, h2, h3⟩ := hp
        have hbk := h.inj _ _ _ hb' h1
        have e : p' = p := by
          obtain ⟨pb, po, pt⟩ := p
          obtain ⟨pb', po', pt'⟩ := p'
          simp_all
        rw [e, hr p ⟨h1, h2, h3⟩]
        rfl

/-- A byte string holding a poison byte decodes to a poison pointer (`PPtr.decode`). -/
theorem decode_poison_mem {bs : List Byte} {v : BitVec 8} (hm : Byte.bits v 0xFF ∈ bs)
    (s : AddrSpace) : PPtr.decode bs s = .poison := by
  unfold PPtr.decode
  split
  · split
    · rename_i he
      rw [he, Ptr.frags_eq] at hm
      simp at hm
    · rfl
  · split
    · rename_i hr
      obtain ⟨y, hy⟩ := Bytes.raw_zero_mem hr _ hm
      simp at hy
    · rfl

/-- **A pointer load's answer is monotone in its bytes** (`Mem.loadBytes` at `ptr`, then
`PPtr.decode`): one pointer's fragments in order refine another pointer's in order; other bytes
give their addresses alike (`resolveByte`), the fragments of a pointer based on a parameter poison
alike (`Byte.argFrag`, kept by refinement); and source bytes that are not one pointer's in order
under target bytes that are hold a poison byte (`frags_of_rel_frags`), so the source is poison. -/
theorem pptr_decode_load (h : MemRel j ms mt) (s : AddrSpace) {bs bs' : List Byte}
    (hbs : ListRel (Byte.InjRefines j) bs bs') :
    PPtr.InjRefines j (PPtr.decode (ms.loadBytes (.ptr s) bs) s)
      (PPtr.decode (mt.loadBytes (.ptr s) bs') s) := by
  have hmap : ∀ {bs bs' : List Byte}, ListRel (Byte.InjRefines j) bs bs' →
      ListRel (Byte.InjRefines j)
        (bs.map fun b => if b.argFrag then Byte.poison else ms.resolveByte b)
        (bs'.map fun b => if b.argFrag then Byte.poison else mt.resolveByte b) := by
    intro bs bs' hr
    induction hr with
    | nil => exact .nil
    | @cons b b' _ _ hb _ ih =>
      refine .cons ?_ ih
      cases hb with
      | poison v b' => exact .poison v _
      | @frag p q i as hb' ho ht =>
        have ha : (Byte.frag q i as).argFrag = (Byte.frag p i as).argFrag := by
          simp only [Byte.argFrag, ht]
        dsimp only
        rw [ha]
        by_cases hc : (Byte.frag p i as).argFrag = true
        · simp only [hc, ↓reduceIte]; exact .poison _ _
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact h.resolveByte (.frag i as hb' ho ht)
      | bits h₁ h₂ => exact h.resolveByte (.bits h₁ h₂)
      | unspec => exact .unspec
  simp only [Mem.loadBytes, loadBytesBy]
  by_cases hi : Bytes.ptrInOrder s bs = true
  · obtain ⟨p, rfl⟩ := Bytes.ptrInOrder_iff.mp hi
    have h0 := hbs
    rw [frags_eq] at h0
    cases h0 with
    | cons hb _ =>
      cases hb with
      | @frag _ q _ _ hb' ho ht =>
        have e : _ = q.frags s := map_frag (l := List.finRange 8) ⟨hb', ho, ht⟩ hbs
        rw [e] at hbs ⊢
        simp only [Bytes.ptrInOrder_frags, ↓reduceIte]
        exact pptr_decode hbs s
  · by_cases hi' : Bytes.ptrInOrder s bs' = true
    · obtain ⟨q, rfl⟩ := Bytes.ptrInOrder_iff.mp hi'
      have hpz : (∃ v, Byte.bits v 0xFF ∈ bs) ∨ ∃ p : Ptr, bs = p.frags s := by
        rcases h.frags_of_rel_frags (l := List.finRange 8) hbs with hv | hr
        · exact .inl hv
        · have h0 := hbs
          rw [frags_eq] at h0
          cases h0 with
          | cons hb _ =>
            cases hb with
            | poison v _ => exact .inl ⟨v, List.mem_cons_self ..⟩
            | @frag p' _ _ _ hb' ho ht => exact .inr ⟨p', hr p' ⟨hb', ho, ht⟩⟩
      rcases hpz with ⟨v, hv⟩ | ⟨p, rfl⟩
      · simp only [hi, Bool.false_eq_true, ↓reduceIte, Bytes.ptrInOrder_frags]
        rw [decode_poison_mem (List.mem_map.mpr ⟨_, hv, rfl⟩)]
        exact .poison _
      · exact absurd (Bytes.ptrInOrder_frags p s) hi
    · simp only [hi, hi', Bool.false_eq_true, ↓reduceIte]
      exact pptr_decode (hmap hbs) s

/-- Decoding a scalar is monotone in the bytes. -/
theorem decode_scalar {t : Ty} (ht : t.scalar = true) {bs bs' : List Byte}
    (h : ListRel (Byte.InjRefines j) bs bs') : Val.InjRefines j (decode t bs) (decode t bs') := by
  cases t <;> simp only [Ty.scalar, Bool.false_eq_true] at ht
  · exact .int (pval_decode h _)
  · exact .int (pval_decode h _)
  · exact .ptr (pptr_decode h _)

theorem ofRaw_rel (k v pm : Nat) :
    ListRel (Byte.InjRefines j) (Bytes.ofRaw k v pm) (Bytes.ofRaw k v pm) := by
  induction k generalizing v pm with
  | zero => exact .nil
  | succ k ih => exact .cons (Byte.InjRefines.refl_bits _ _) (ih _ _)

theorem poisons_rel (n : Nat) : ListRel (Byte.InjRefines j) (Byte.poisons n) (Byte.poisons n) :=
  listRel_replicate (Byte.InjRefines.poison_left _) n

theorem pval_encode {w : Nat} {a b : PVal w} (h : a ⊑ b) :
    ListRel (Byte.InjRefines j) a.encode b.encode := by
  rcases h with rfl | rfl
  · exact poisons_left' (by cases b <;> simp [PVal.encode])
  · cases a
    · exact ofRaw_rel _ _ _
    · exact poisons_rel _

theorem pptr_encode {p q : PPtr} (h : PPtr.InjRefines j p q) (s : AddrSpace) :
    ListRel (Byte.InjRefines j) (p.encode s) (q.encode s) := by
  cases h with
  | poison q => exact poisons_left' (by cases q <;> simp [PPtr.encode, Ptr.frags])
  | val hb ho ht => exact listRel_map fun i _ => Byte.InjRefines.frag i s hb ho ht
  | noprov a => exact ofRaw_rel _ _ _

/-- Encoding at a scalar type is monotone in the value. -/
theorem encode_scalar {t : Ty} (ht : t.scalar = true) {v v' : Val} (h : Val.InjRefines j v v') :
    ListRel (Byte.InjRefines j) (encode t v) (encode t v') := by
  cases t <;> simp only [Ty.scalar, Bool.false_eq_true] at ht <;> cases h <;>
    simp only [encode] <;> first
      | exact poisons_rel _
      | (split <;> first | exact pval_encode ‹_› | exact poisons_rel _)
      | exact pptr_encode ‹_› _

theorem admits_scalar {t : Ty} (ht : t.scalar = true) {v v' : Val} (h : Val.InjRefines j v v') :
    t.admits v' = t.admits v := by
  cases t <;> simp only [Ty.scalar, Bool.false_eq_true] at ht <;> cases h <;> rfl

/-- **`load`** at a scalar type: the same checks, refined bytes decoded to a refined value. -/
theorem load (h : MemRel j ms mt) {t : Ty} (ht : t.scalar = true) {p q : PPtr}
    (hp : PPtr.InjRefines j p q) (a : Nat) :
    ExRefines (Val.InjRefines j) (ms.load t p a) (mt.load t q a) := by
  cases hp with
  | poison => exact .ub _ _
  | noprov => exact .err _
  | @val p q hb ho htg =>
    have hr : PtrInj j p q := ⟨hb, ho, htg⟩
    by_cases hs : t.storable = true
    · cases hc : mt.check q t.storeSize a .read with
      | error e =>
        have hc' : ms.check p t.storeSize a .read = .error e := (h.check_eq hr _ _ _).trans hc
        simp only [Mem.load, hs, hc, hc', bind, Except.bind, Mem.deref_val]
        exact .err _
      | ok k =>
        have hc' : ms.check p t.storeSize a .read = .ok k := (h.check_eq hr _ _ _).trans hc
        rw [Mem.load_eq hs hc, Mem.load_eq hs hc']
        cases t with
        | ptr s => exact .ok (.ptr (h.pptr_decode_load s (h.bytesOf hr k _)))
        | _ =>
          exact .ok (decode_scalar ht (h.loadBytes _ (fun _ e => by cases e) (h.bytesOf hr k _)))
    · simp only [Mem.load, hs, bind, Except.bind, Mem.deref_val, throw, throwThe,
        MonadExceptOf.throw]
      exact .err _

/-- **`store`** at a scalar type: the same checks, refined bytes written. -/
theorem store (h : MemRel j ms mt) {t : Ty} (ht : t.scalar = true) {p q : PPtr}
    (hp : PPtr.InjRefines j p q) {v v' : Val} (hv : Val.InjRefines j v v') (a : Nat) :
    ExRefines (MemRel j) (ms.store t p v a) (mt.store t q v' a) := by
  cases hp with
  | poison => exact .ub _ _
  | noprov => exact .err _
  | @val p q hb ho htg =>
    have hr : PtrInj j p q := ⟨hb, ho, htg⟩
    have hadm := admits_scalar ht hv
    by_cases hs : t.storable = true
    · by_cases hadv : t.admits v = true
      · have hadv' : t.admits v' = true := hadm ▸ hadv
        cases hc : mt.check q t.storeSize a .write with
        | error e =>
          have hc' : ms.check p t.storeSize a .write = .error e := (h.check_eq hr _ _ _).trans hc
          simp only [Mem.store, hs, hadv, hadv', hc, hc', bind, Except.bind, Mem.deref_val]
          exact .err _
        | ok k =>
          have hc' : ms.check p t.storeSize a .write = .ok k := (h.check_eq hr _ _ _).trans hc
          simp only [Mem.store, hs, hadv, hadv', hc, hc', bind, Except.bind, Mem.deref_val, pure,
            Except.pure]
          exact .ok (ho ▸ h.writeBytes hb _ (encode_scalar ht hv))
      · have hadv' : ¬ t.admits v' = true := hadm ▸ hadv
        simp only [Mem.store, hs, hadv, hadv', bind, Except.bind, Mem.deref_val, throw, throwThe,
          MonadExceptOf.throw]
        exact .err _
    · simp only [Mem.store, hs, bind, Except.bind, Mem.deref_val, throw, throwThe,
        MonadExceptOf.throw]
      exact .err _

end MemRel

end LLVM2Lean.IR
