import LLVM2Lean.IR.Memory.Mem

/-!
# The memory laws (docs: memory, "Memory laws for proofs")

The algebra a proof about a program uses instead of unfolding the memory: each law is an equation
or an inversion about one operation, stated on the plain `Except Outcome` functions of
`Memory.Mem`, and some are `@[simp]` normal forms.

* **Contents** (`readBytes_writeBytes_same`, `…_other`): the byte store behaves as a function.
* **Access** (`check_eq_ok_iff`): the access rules as one inversion lemma (docs: memory access and
  addressing operations, "load and store").
* **Load/store** (`load_store_same`, `load_store_disjoint`, `store_store_comm`): a load after a store
  at the same place and type gives the value when it keeps no integer provenance (by
  `decode_encode`); stores do not disturb disjoint locations; stores to disjoint locations commute.
* **Allocation** (`alloca_fresh`, `malloc_fresh`, `load_alloca`): a new block is distinct from
  every existing one; after an `alloca`, a load of another block that is not dead does not change,
  when the bytes read hold no fragment of a pointer into the new block.
* **Lifecycle** (`popFrame_eq_ok`, `free_then_load_ub`, `free_twice_ub`, `load_dead`,
  `store_dead_ub`): returning ends exactly the frame's blocks (dead, not freed); freed memory is UB
  to access and a dead stack object UB to write, by an access of at least one byte (a zero-size one
  too, `zeroUB`, but in a block a `tail` call hides, `unsupported`, `zeroSizeAccess`); a dead stack object reads as poison (docs: memory,
  "Lifetime").
* **Bulk** (`memcpy_readBytes`): `memcpy` copies the source bytes, fragments and poison included.
-/

namespace LLVM2Lean.IR
open FVM
namespace Mem
open Std

/-! ## The byte store -/

section Contents
variable (c : Contents)

theorem getD_writeList_other_blk {b b' : BlockId} (o o' : Nat) (bs : List Byte) (h : b ≠ b') :
    (writeList c b o bs).getD (b', o') Byte.poison = c.getD (b', o') Byte.poison := by
  induction bs generalizing c o with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeList, ih, ExtTreeMap.getD_insert]
    simp [h]

theorem getD_writeList_outside (b : BlockId) (o o' : Nat) (bs : List Byte)
    (h : o' < o ∨ o + bs.length ≤ o') :
    (writeList c b o bs).getD (b, o') Byte.poison = c.getD (b, o') Byte.poison := by
  induction bs generalizing c o with
  | nil => rfl
  | cons x xs ih =>
    simp only [writeList]
    rw [ih _ _ (by simp at h; omega)]
    simp only [List.length_cons] at h
    have : ¬ keyCmp (b, o) (b, o') = .eq := by
      simp only [LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq, true_and]; omega
    simp only [ExtTreeMap.getD_insert, this, ite_false]

theorem getD_writeList_inside (b : BlockId) (o : Nat) (bs : List Byte) (i : Nat)
    (hi : i < bs.length) : (writeList c b o bs).getD (b, o + i) Byte.poison = bs[i] := by
  induction bs generalizing c o i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [writeList, Nat.add_zero, List.getElem_cons_zero]
      rw [getD_writeList_outside _ _ _ _ _ (by omega)]
      simp
    | succ i =>
      simp only [writeList, List.getElem_cons_succ]
      rw [show o + (i + 1) = (o + 1) + i by omega]
      exact ih _ _ _ (by simpa using hi)

theorem getD_eraseRange (b : BlockId) (o n : Nat) (b' : BlockId) (o' : Nat) :
    (eraseRange c b o n).getD (b', o') Byte.poison =
      if b = b' ∧ o ≤ o' ∧ o' < o + n then Byte.poison else c.getD (b', o') Byte.poison := by
  induction n generalizing c o with
  | zero => simp [eraseRange]; omega
  | succ n ih =>
    simp only [eraseRange, ih, ExtTreeMap.getD_erase, LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq]
    by_cases hb : b = b'
    · subst hb
      by_cases h1 : o = o'
      · subst h1; simp
      · by_cases h2 : o + 1 ≤ o' ∧ o' < o + 1 + n
        · simp [h2, show o ≤ o' ∧ o' < o + (n + 1) from by omega]
        · simp only [h1, and_false, ite_false, true_and, h2]
          rw [ite_eq_right (by omega)]
    · simp [hb]

end Contents

@[simp] theorem byteAt_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte)
    (b' : BlockId) (o' : Nat) :
    (m.writeBytes b o bs).byteAt b' o' =
      if h : b = b' ∧ o ≤ o' ∧ o' < o + bs.length then bs[o' - o]'(by omega) else m.byteAt b' o' := by
  simp only [byteAt, writeBytes]
  split
  · rename_i h
    obtain ⟨rfl, h1, h2⟩ := h
    have := getD_writeList_inside m.contents b o bs (o' - o) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  · rename_i h
    by_cases hb : b = b'
    · subst hb
      simp only [true_and, Classical.not_and_iff_not_or_not, Nat.not_le, Nat.not_lt] at h
      exact getD_writeList_outside _ _ _ _ _ h
    · exact getD_writeList_other_blk _ _ _ _ hb

theorem readBytes_congr {m m' : Mem} {b : BlockId} {o n : Nat}
    (h : ∀ i < n, m'.byteAt b (o + i) = m.byteAt b (o + i)) :
    m'.readBytes b o n = m.readBytes b o n := by
  simp only [readBytes]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

@[simp] theorem length_readBytes (m : Mem) (b : BlockId) (o n : Nat) :
    (m.readBytes b o n).length = n := by simp [readBytes]

/-- Reading back what was just written. -/
@[simp] theorem readBytes_writeBytes_same (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).readBytes b o bs.length = bs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [readBytes, List.getElem_map, List.getElem_range]
  rw [byteAt_writeBytes, dite_eq_left ⟨rfl, by omega, by omega⟩]
  simp

/-- A write does not change the bytes of another block or of a disjoint range. -/
theorem readBytes_writeBytes_disjoint (m : Mem) {b b' : BlockId} {o o' n : Nat} (bs : List Byte)
    (h : b ≠ b' ∨ o' + n ≤ o ∨ o + bs.length ≤ o') :
    (m.writeBytes b o bs).readBytes b' o' n = m.readBytes b' o' n := by
  apply readBytes_congr
  intro i hi
  rw [byteAt_writeBytes, dite_eq_right]
  rintro ⟨rfl, h1, h2⟩
  rcases h with h | h | h
  · exact h rfl
  · omega
  · omega

/-! ## Metadata -/

@[simp] theorem meta?_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) (b' : BlockId) :
    (m.writeBytes b o bs).meta? b' = m.meta? b' := rfl
@[simp] theorem frames_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).frames = m.frames := rfl
@[simp] theorem blocks_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).blocks = m.blocks := rfl
@[simp] theorem liveOf_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) (b' : BlockId) :
    (m.writeBytes b o bs).liveOf b' = m.liveOf b' := rfl

theorem meta?_modifyMeta (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) (b' : BlockId) :
    (m.modifyMeta b f).meta? b' = if b = b' then (m.meta? b').map f else m.meta? b' := by
  simp [modifyMeta, meta?, Array.getElem?_modify]

@[simp] theorem meta?_modifyMeta_self (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) :
    (m.modifyMeta b f).meta? b = (m.meta? b).map f := by simp [meta?_modifyMeta]

theorem meta?_modifyMeta_ne (m : Mem) {b b' : BlockId} (f : BlockMeta → BlockMeta) (h : b ≠ b') :
    (m.modifyMeta b f).meta? b' = m.meta? b' := by simp [meta?_modifyMeta, h]

@[simp] theorem size_modifyMeta (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) :
    (m.modifyMeta b f).blocks.size = m.blocks.size := by simp [modifyMeta]
@[simp] theorem frames_modifyMeta (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) :
    (m.modifyMeta b f).frames = m.frames := rfl
@[simp] theorem contents_modifyMeta (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) :
    (m.modifyMeta b f).contents = m.contents := rfl

@[simp] theorem frames_markCopy (m : Mem) (b : BlockId) : (m.markCopy b).frames = m.frames := rfl
@[simp] theorem contents_markCopy (m : Mem) (b : BlockId) : (m.markCopy b).contents = m.contents :=
  rfl
@[simp] theorem size_markCopy (m : Mem) (b : BlockId) : (m.markCopy b).blocks.size = m.blocks.size :=
  size_modifyMeta m b _

/-- Marking the block just pushed is pushing it marked. -/
theorem markCopy_push (m : Mem) (k : BlockMeta) (mk : Nat) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).markCopy m.blocks.size =
      { m with blocks := m.blocks.push { k with copy := true }, mark := mk } := by
  simp only [markCopy, modifyMeta, Mem.mk.injEq, and_true]
  apply Array.ext (by simp)
  intro i h₁ h₂
  simp only [Array.getElem_modify, Array.getElem_push]
  by_cases hi : i < m.blocks.size
  · simp [hi, Nat.ne_of_gt hi]
  · have : i = m.blocks.size := by simp at h₂; omega
    subst this; simp

theorem liveOf_setLive (m : Mem) (b : BlockId) (l : Live) (b' : BlockId) :
    (m.setLive b l).liveOf b' = if b = b' ∧ (m.meta? b').isSome then l else m.liveOf b' := by
  simp only [setLive, liveOf, meta?_modifyMeta]
  by_cases h : b = b'
  · subst h; cases m.meta? b <;> simp
  · simp [h]

@[simp] theorem liveOf_setLive_self (m : Mem) (b : BlockId) (l : Live) (h : (m.meta? b).isSome) :
    (m.setLive b l).liveOf b = l := by simp [liveOf_setLive, h]

/-- Giving a block the lifecycle state it has changes nothing. -/
theorem setLive_eq_self {m : Mem} {b : BlockId} {k : BlockMeta} {l : Live}
    (hk : m.meta? b = some k) (hl : k.live = l) : m.setLive b l = m := by
  have hb : m.blocks.modify b (fun k => { k with live := l }) = m.blocks := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_modify]
    split
    · rename_i h
      subst h hl
      simp only [meta?] at hk
      rw [hk]
      rfl
    · rfl
  simp only [setLive, modifyMeta, hb]

theorem kind_setLive (m : Mem) (b : BlockId) (l : Live) (b' : BlockId) :
    ((m.setLive b l).meta? b').map (·.kind) = (m.meta? b').map (·.kind) := by
  simp only [setLive, meta?_modifyMeta]
  split <;> simp [Option.map_map, Function.comp_def]

/-- Freeing a list of blocks frees exactly those blocks (a block that does not exist already
counts as freed). -/
@[simp] theorem freeAll_nil (m : Mem) : m.freeAll [] = m := rfl
theorem freeAll_cons (m : Mem) (b : BlockId) (bs : List BlockId) :
    m.freeAll (b :: bs) = (m.setLive b .freed).freeAll bs := rfl

theorem liveOf_freeAll (m : Mem) (bs : List BlockId) (b : BlockId) :
    (m.freeAll bs).liveOf b = if b ∈ bs then .freed else m.liveOf b := by
  induction bs generalizing m with
  | nil => simp [freeAll]
  | cons x xs ih =>
    rw [freeAll_cons, ih, liveOf_setLive]
    by_cases h1 : b ∈ xs
    · simp [h1]
    · by_cases h2 : x = b
      · subst h2
        cases hk : m.meta? x <;> simp [hk, liveOf]
      · simp [h1, h2, Ne.symm h2]

@[simp] theorem frames_freeAll (m : Mem) (bs : List BlockId) : (m.freeAll bs).frames = m.frames := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [freeAll_cons, ih]; rfl

@[simp] theorem contents_freeAll (m : Mem) (bs : List BlockId) :
    (m.freeAll bs).contents = m.contents := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [freeAll_cons, ih]; rfl

@[simp] theorem size_freeAll (m : Mem) (bs : List BlockId) :
    (m.freeAll bs).blocks.size = m.blocks.size := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [freeAll_cons, ih]; simp [setLive]

theorem meta?_freeAll (m : Mem) (bs : List BlockId) (b : BlockId) :
    (m.freeAll bs).meta? b = (m.meta? b).map fun k => if b ∈ bs then { k with live := .freed } else k := by
  induction bs generalizing m with
  | nil => simp [freeAll]
  | cons x xs ih =>
    rw [freeAll_cons, ih, setLive, meta?_modifyMeta]
    by_cases h2 : x = b
    · subst h2; cases m.meta? x <;> simp
    · simp [h2, Ne.symm h2]

/-- Ending a list of blocks makes exactly those blocks dead (a stack end, `endAll`); a block that
does not exist still counts as freed. -/
@[simp] theorem endAll_nil (m : Mem) : m.endAll [] = m := rfl
theorem endAll_cons (m : Mem) (b : BlockId) (bs : List BlockId) :
    m.endAll (b :: bs) = (m.setLive b .dead).endAll bs := rfl

theorem meta?_endAll (m : Mem) (bs : List BlockId) (b : BlockId) :
    (m.endAll bs).meta? b = (m.meta? b).map fun k => if b ∈ bs then { k with live := .dead } else k := by
  induction bs generalizing m with
  | nil => simp [endAll]
  | cons x xs ih =>
    rw [endAll_cons, ih, setLive, meta?_modifyMeta]
    by_cases h2 : x = b
    · subst h2; cases m.meta? x <;> simp
    · simp [h2, Ne.symm h2]

theorem liveOf_endAll (m : Mem) (bs : List BlockId) (b : BlockId) :
    (m.endAll bs).liveOf b = if b ∈ bs ∧ (m.meta? b).isSome then .dead else m.liveOf b := by
  unfold liveOf; rw [meta?_endAll]
  cases m.meta? b with
  | none => simp
  | some k => by_cases h : b ∈ bs <;> simp [h]

@[simp] theorem frames_endAll (m : Mem) (bs : List BlockId) : (m.endAll bs).frames = m.frames := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [endAll_cons, ih]; rfl

@[simp] theorem contents_endAll (m : Mem) (bs : List BlockId) :
    (m.endAll bs).contents = m.contents := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [endAll_cons, ih]; rfl

@[simp] theorem size_endAll (m : Mem) (bs : List BlockId) :
    (m.endAll bs).blocks.size = m.blocks.size := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [endAll_cons, ih]; simp [setLive]

@[simp] theorem used_endAll (m : Mem) (bs : List BlockId) : (m.endAll bs).used = m.used := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [endAll_cons, ih]; rfl

@[simp] theorem mark_endAll (m : Mem) (bs : List BlockId) : (m.endAll bs).mark = m.mark := by
  induction bs generalizing m with
  | nil => rfl
  | cons x xs ih => rw [endAll_cons, ih]; rfl

/-! ## Access -/

/-- **A zero-size access's UB rules imply its refusal** (`zeroUB`, `zeroRefused`). -/
theorem zeroRefused_of_zeroUB {k : Fixed} {l : Liveness} {p : Ptr} {acc : Access}
    (h : zeroUB k l p acc) : zeroRefused k l p acc := by
  unfold zeroUB at h; unfold zeroRefused
  rcases h with h | ⟨hw, hd⟩ | ⟨hw, hr⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨hw, .inr (.inl hd)⟩)
  · exact .inr (.inl ⟨hw, .inr (.inr (Fixed.readOnly_of_constant hr))⟩)
  · exact .inr (.inr (.inl h))

/-- **A refusal of no byte that no UB rule makes is a hide, or a store to a code block** (read-only,
not `Fixed.constant`; `zeroRefused`, `zeroUB`). -/
theorem hidden_of_zeroRefused {k : Fixed} {l : Liveness} {p : Ptr} {acc : Access}
    (h : zeroRefused k l p acc) (hu : ¬ zeroUB k l p acc) :
    l.hidden = true ∨ (acc = .write ∧ k.readOnly = true) := by
  unfold zeroRefused at h; unfold zeroUB at hu
  rcases h with h | ⟨hw, hh | hd | hr⟩ | h | h
  · exact absurd (.inl h) hu
  · exact .inl hh
  · exact absurd (.inr (.inl ⟨hw, hd⟩)) hu
  · exact .inr ⟨hw, hr⟩
  · exact absurd (.inr (.inr (.inr h))) hu
  · exact .inl h

/-- **`zeroRefusal` is UB exactly where `zeroUB` holds**, else `zeroSizeAccess`. -/
theorem zeroRefusal_cases (k : Fixed) (l : Liveness) (p : Ptr) (acc : Access) :
    (zeroUB k l p acc ∧ ∃ why, zeroRefusal k l p acc = .ub why) ∨
      (¬ zeroUB k l p acc ∧ zeroRefusal k l p acc = zeroSizeAccess) := by
  unfold zeroRefusal zeroUB
  by_cases h1 : l.live = .freed
  · exact .inl ⟨.inl h1, _, ite_eq_left h1⟩
  rw [ite_eq_right h1]
  by_cases h2 : acc = .write ∧ l.live = .dead
  · exact .inl ⟨.inr (.inl h2), _, ite_eq_left h2⟩
  rw [ite_eq_right h2]
  by_cases h3 : acc = .write ∧ k.constant = true
  · exact .inl ⟨.inr (.inr (.inl h3)), _, ite_eq_left h3⟩
  rw [ite_eq_right h3]
  by_cases h4 : k.size < p.off.toNat
  · exact .inl ⟨.inr (.inr (.inr h4)), _, ite_eq_left h4⟩
  rw [ite_eq_right h4]
  exact .inr ⟨by rintro (h | h | h | h) <;> contradiction, rfl⟩

/-- **A zero-size access's UB rule holds at any liveness at most as alive** (freed before dead
before alive): its clauses read the liveness only through freed and dead. -/
theorem zeroUB_of_below {k : Fixed} {l l' : Liveness} {p : Ptr} {acc : Access}
    (h : zeroUB k l p acc) (hf : l.live = .freed → l'.live = .freed)
    (hd : l.live = .dead → l'.live ≠ .alive) : zeroUB k l' p acc := by
  unfold zeroUB at h ⊢
  rcases h with h | ⟨hw, hd'⟩ | h | h
  · exact .inl (hf h)
  · have hna := hd hd'
    cases hl : l'.live with
    | alive => exact absurd hl hna
    | dead => exact .inr (.inl ⟨hw, rfl⟩)
    | freed => exact .inl rfl
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **`checkZero` fails with UB on a misaligned access (`Fixed.alignsFor`) or where a zero-size
access's UB rule holds** (`zeroUB`, llubi's reading), with `zeroSizeAccess` on a block a `tail` call
hides or a store to a code block, or with `reusedRead` on a read of a reused block. -/
theorem checkZero_error {k : Fixed} {l : Liveness} {p : Ptr} {a : Nat} {acc : Access} {e : Outcome}
    (h : checkZero k l p a acc = .error e) :
    (¬ k.alignsFor p a ∧ ∃ why, e = .ub why) ∨
      (k.alignsFor p a ∧ zeroUB k l p acc ∧ ∃ why, e = .ub why) ∨
      (e = zeroSizeAccess ∧ (l.hidden = true ∨ (acc = .write ∧ k.readOnly = true))) ∨
      (acc = .read ∧ e = reusedRead ∧ l.reused = true) := by
  unfold checkZero at h
  split at h
  · rename_i hna; cases h; exact .inl ⟨hna, _, rfl⟩
  rename_i ha
  split at h
  · rename_i hz
    cases h
    rcases zeroRefusal_cases k l p acc with ⟨hu, w, hw⟩ | ⟨hu, hw⟩
    · exact .inr (.inl ⟨Classical.not_not.mp ha, hu, w, hw⟩)
    · exact .inr (.inr (.inl ⟨hw, hidden_of_zeroRefused hz hu⟩))
  split at h
  · rename_i hr; cases h; exact .inr (.inr (.inr ⟨hr.1, rfl, hr.2⟩))
  · cases h

/-- `checkZero` passes exactly on an aligned access that no sized rule refuses (`zeroRefused`) and
that is not a read of a reused block. -/
theorem checkZero_eq_ok {k : Fixed} {l : Liveness} {p : Ptr} {a : Nat} {acc : Access} :
    checkZero k l p a acc = .ok () ↔
      k.alignsFor p a ∧ ¬ zeroRefused k l p acc ∧ ¬ (acc = .read ∧ l.reused = true) := by
  unfold checkZero
  split
  · rename_i ha; exact iff_of_false (fun h => by cases h) fun h => ha h.1
  · split
    · simp_all
    · split
      · rename_i hr; simp [hr]
      · rename_i ha hz hr; exact iff_of_true rfl ⟨Classical.not_not.mp ha, hz, hr⟩

/-- **`checkLive` at size 0 passes exactly where each rule of a sized access passes at size 0**
(`zeroRefused` holds those rules but the alignment and the reuse rule): the block is neither freed
nor hidden, a store's block is not dead and not read-only, the offset is at most the size (one past
the end is in bounds), the alignment holds, and a read's block is not reused. -/
theorem checkLive_zero_ok_iff {k : Fixed} {l : Liveness} {p : Ptr} {a : Nat} {acc : Access} :
    checkLive k l p 0 a acc = .ok () ↔
      l.live ≠ .freed ∧ l.hidden = false ∧ (acc = .write → l.live ≠ .dead ∧ k.readOnly = false) ∧
      p.off.toNat ≤ k.size ∧ k.alignsFor p a ∧ (acc = .read → l.reused = false) := by
  obtain ⟨lv, lh, lr, ln⟩ := l
  simp only [checkLive, ↓reduceIte, checkZero_eq_ok, zeroRefused]
  cases acc <;> cases lv <;> cases lh <;> cases lr <;> cases hro : k.readOnly <;>
    simp [Nat.not_lt] <;> exact And.comm

/-- The access rules (docs: memory access and addressing operations, "load and store") as one
inversion: an access succeeds exactly when the block exists, is not null, freed or hidden, is
writable for a write (alive, not read-only), the access is in bounds and aligned for every base
address of the block (`BlockMeta.alignsFor`: each divisibility fact of the block's alignment, or the
pointer's `llvm.ptrmask` anchor in its place), and the block is not a dead one an alive block has
reused (`reused`). -/
theorem check_eq_ok_iff {m : Mem} {p : Ptr} {n a : Nat} {acc : Access} {k : BlockMeta} :
    m.check p n a acc = .ok k ↔
      p.blk ≠ 0 ∧ m.meta? p.blk = some k ∧ k.live ≠ .freed ∧ k.hidden = false ∧
      (acc = .write → k.live = .alive ∧ k.readOnly = false) ∧
      p.off.toNat + n ≤ k.size ∧ (0 < k.align ∧ (k.align % a = 0 ∨ p.maskAligns a = true)) ∧
      (p.off.toNat % a = 0 ∨ p.maskAligns a = true) ∧
      (acc = .read → m.reused k = false) := by
  unfold check
  by_cases h0 : p.blk = 0
  · simp [h0, ub]
  cases hk : m.meta? p.blk with
  | none => simp [h0, ub]
  | some k' =>
    simp only [h0, ite_false, ub, ne_eq, not_false_eq_true, true_and, Option.some.injEq]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte, Nat.add_zero]
      have hmap : ∀ r : Except Outcome Unit, (r.map fun _ => k') = .ok k ↔ r = .ok () ∧ k' = k := by
        intro r; cases r <;> simp [Except.map]
      have hz : ∀ L : Liveness, checkZero k'.fixed L p a acc = checkLive k'.fixed L p 0 a acc :=
        fun _ => by simp [checkLive]
      rw [hmap, hz, checkLive_zero_ok_iff]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
        refine ⟨rfl, h1, h2, fun hw => ⟨?_, by simpa [BlockMeta.readOnly_eq] using (h3 hw).2⟩, h4,
          ⟨h5.1, h5.2.1⟩, h5.2.2, h6⟩
        have := (h3 hw).1
        cases hl : k'.live <;> simp_all
      · rintro ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨⟨h1, h2, fun hw => ⟨by simp [(h3 hw).1], by simpa [BlockMeta.readOnly_eq] using
          (h3 hw).2⟩, h4, ⟨h5.1, h5.2, h6⟩, h7⟩, rfl⟩
    simp only [hn, ↓reduceIte]
    constructor
    · intro h
      split at h; · cases h
      rename_i e1
      split at h; · cases h
      split at h; · cases h
      rename_i e3
      split at h; · cases h
      rename_i e4
      split at h; · cases h
      rename_i e5
      split at h; · cases h
      rename_i e6
      split at h; · cases h
      split at h; · cases h
      rename_i e7
      split at h; · cases h
      rename_i e8
      cases h
      refine ⟨rfl, e1, by simpa using e7, fun hw => ⟨?_, by simpa [hw] using e4⟩, by omega,
        ⟨(Classical.not_not.mp e6).1, (Classical.not_not.mp e6).2.1⟩, (Classical.not_not.mp e6).2.2,
        fun hr => by simpa [hr] using e8⟩
      cases hl : k.live <;> simp_all
    · rintro ⟨rfl, h1, h2, h3, h4, h5, h6, h7⟩
      have e2 : ¬ (acc = .write ∧ k'.hidden = true) := by simp [h2]
      have e3 : ¬ (acc = .write ∧ k'.live = .dead) := by
        rintro ⟨hw, hd⟩; have := (h3 hw).1; rw [hd] at this; cases this
      have e4 : ¬ (acc = .write ∧ k'.readOnly = true) := by
        rintro ⟨hw, hr⟩; have := (h3 hw).2; rw [hr] at this; cases this
      rw [ite_eq_right h1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4,
        ite_eq_right (by omega), ite_eq_right (by simp [h5.1, h5.2, h6]),
        ite_eq_right (by simp [h2]), ite_eq_right (by simp [h2]),
        ite_eq_right (by rintro ⟨hr, hu⟩; rw [h7 hr] at hu; cases hu)]

/-- `check` reads only the metadata of the accessed block, and whether the block is reused
(`reused`). -/
theorem check_congr_reused {m m' : Mem} {p : Ptr} (n a : Nat) (acc : Access)
    (h : m'.meta? p.blk = m.meta? p.blk)
    (hr : ∀ k, m.meta? p.blk = some k → m'.reused k = m.reused k) :
    m'.check p n a acc = m.check p n a acc := by
  unfold check
  rw [h]
  cases hk : m.meta? p.blk with
  | none => rfl
  | some k => simp only [hr k hk]

/-- `check` reads only the metadata of the accessed block and, for the reuse rule, the alive
ranges (`occupied`). -/
theorem check_congr {m m' : Mem} {p : Ptr} (n a : Nat) (acc : Access)
    (h : m'.meta? p.blk = m.meta? p.blk) (ho : m'.occupied = m.occupied) :
    m'.check p n a acc = m.check p n a acc :=
  check_congr_reused n a acc h fun _ _ => by simp only [reused, ho]

/-- A `memcpy`'s source check reads the source's record and the alive ranges only. -/
theorem copySrc_congr {m m' : Mem} {kd : BlockMeta} {d s : Ptr} {len : Nat}
    (h : m'.meta? s.blk = m.meta? s.blk) (ho : m'.occupied = m.occupied) :
    m'.copySrc kd d s len = m.copySrc kd d s len := by
  unfold copySrc reused
  rw [check_congr len 1 .read h ho, h, ho]

/-- A write's `check` reads only the metadata of the accessed block (the reuse rule is a load's). -/
theorem check_congr_write {m m' : Mem} {p : Ptr} (n a : Nat)
    (h : m'.meta? p.blk = m.meta? p.blk) : m'.check p n a .write = m.check p n a .write := by
  rw [check_write_eq_checkIn, check_write_eq_checkIn]
  simp only [checkIn, h]

/-- Two memories with the same records have the same alive ranges. -/
theorem occupied_congr {m m' : Mem} (h : ∀ b, m'.meta? b = m.meta? b) :
    m'.occupied = m.occupied := by
  have hb : m'.blocks = m.blocks := Array.ext_getElem? fun b => h b
  simp only [occupied, hb]

/-- A write that may happen may also be a read. -/
theorem check_read_of_write {m : Mem} {p : Ptr} {n a : Nat} {k : BlockMeta}
    (h : m.check p n a .write = .ok k) : m.check p n a .read = .ok k ∧ k.live = .alive := by
  rw [check_eq_ok_iff] at h ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  have hal := (h4 rfl).1
  exact ⟨⟨h0, h1, h2, h3, (fun h => nomatch h), h5, h6, h7, fun _ => by simp [reused, hal]⟩, hal⟩

/-- A successful access touches an existing block. -/
theorem lt_size_of_check {m : Mem} {p : Ptr} {n a : Nat} {acc : Access} {k : BlockMeta}
    (h : m.check p n a acc = .ok k) : p.blk < m.blocks.size := by
  rw [check_eq_ok_iff] at h
  have := h.2.1
  simp only [meta?] at this
  rcases Nat.lt_or_ge p.blk m.blocks.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at this; cases this

/-! ## Commuting writes -/

theorem getElem?_writeList (c : Contents) (b : BlockId) (o : Nat)
    (bs : List Byte) (k : BlockId × Nat) :
    (writeList c b o bs)[k]? =
      if k.1 = b ∧ o ≤ k.2 ∧ k.2 < o + bs.length then bs[k.2 - o]? else c[k]? := by
  induction bs generalizing c o with
  | nil => simp [writeList]; omega
  | cons x xs ih =>
    obtain ⟨kb, ko⟩ := k
    simp only [writeList, ih, ExtTreeMap.getElem?_insert, LawfulEqCmp.compare_eq_iff_eq, Prod.mk.injEq,
      List.length_cons]
    by_cases hb : kb = b
    · subst hb
      by_cases h1 : o + 1 ≤ ko ∧ ko < o + 1 + xs.length
      · rw [ite_eq_left ⟨rfl, h1⟩, ite_eq_left ⟨rfl, by omega, by omega⟩,
          show ko - o = (ko - (o + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right (by omega)]
        by_cases h2 : o = ko
        · subst h2; simp
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp [hb, Ne.symm hb]

/-- Writes to disjoint ranges commute. -/
theorem writeBytes_comm (m : Mem) {b b' : BlockId} {o o' : Nat} (bs bs' : List Byte)
    (h : b ≠ b' ∨ o + bs.length ≤ o' ∨ o' + bs'.length ≤ o) :
    (m.writeBytes b o bs).writeBytes b' o' bs' = (m.writeBytes b' o' bs').writeBytes b o bs := by
  simp only [writeBytes]
  congr 1
  apply ExtTreeMap.ext_getElem?
  intro k
  simp only [getElem?_writeList]
  by_cases h1 : k.1 = b' ∧ o' ≤ k.2 ∧ k.2 < o' + bs'.length <;>
    by_cases h2 : k.1 = b ∧ o ≤ k.2 ∧ k.2 < o + bs.length
  · exfalso; rcases h with h | h | h
    · exact h (h2.1.symm.trans h1.1)
    · omega
    · omega
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]


/-! ## Load and store -/

@[simp] theorem deref_val (p : Ptr) (n : Nat := 0) (al : Nat := 1) : deref (.val p) n al = .ok p := rfl

/-- A load through a defined pointer to an accessible block reads its bytes, as its type sees
them (`loadBytes`: pointer fragments read at an integer type give address bytes). -/
theorem load_eq {m : Mem} {t : Ty} {p : Ptr} {a : Nat} {k : BlockMeta} (ht : t.storable = true)
    (hc : m.check p t.storeSize a .read = .ok k) :
    m.load t (.val p) a = .ok (decode t (m.loadBytes t (m.bytesOf k p t.storeSize))) := by
  simp [load, ht, hc, bind, Except.bind, pure, Except.pure]

/-! ### The load the semantics runs (`loadU`) -/

/-- **`loadU` through a defined pointer to an accessible block**: the refusal of the bytes it reads
(`Fixed.loadRefusal`), else `load`'s answer. -/
theorem loadU_eq {m : Mem} {t : Ty} {p : Ptr} {a : Nat} {k : BlockMeta} (ht : t.storable = true)
    (hc : m.check p t.storeSize a .read = .ok k) :
    m.loadU t (.val p) a =
      match Fixed.loadRefusal m.fixedOf t (m.bytesOf k p t.storeSize) with
      | some e => .error e
      | none => .ok (decode t (m.loadBytes t (m.bytesOf k p t.storeSize))) := by
  cases hr : Fixed.loadRefusal m.fixedOf t (m.bytesOf k p t.storeSize) <;>
    simp [loadU, ht, hc, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

/-- `loadU` answers `load`'s value where the bytes it reads need no refusal. -/
theorem loadU_eq_load {m : Mem} {t : Ty} {p : Ptr} {a : Nat} {k : BlockMeta} (ht : t.storable = true)
    (hc : m.check p t.storeSize a .read = .ok k)
    (hr : Fixed.loadRefusal m.fixedOf t (m.bytesOf k p t.storeSize) = none) :
    m.loadU t (.val p) a = m.load t (.val p) a := by
  rw [loadU_eq ht hc, hr, load_eq ht hc]

/-- **`loadU` is `load` or its refusal**: the same answer, or an `unsupported` one where `load`
succeeds (`Fixed.loadRefusal`'s outcomes, `unspecRead` and `addrRead`). -/
theorem loadU_cases (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadU t p a = m.load t p a ∨
      ((m.loadU t p a = .error unspecRead ∨ m.loadU t p a = .error addrRead) ∧
        ∃ v, m.load t p a = .ok v) := by
  cases p with
  | noprov _ => exact Or.inl rfl
  | poison => exact Or.inl rfl
  | val q =>
    by_cases ht : t.storable = true
    · cases hc : m.check q t.storeSize a .read with
      | error e =>
        left; simp [loadU, load, ht, hc, bind, Except.bind]
      | ok k =>
        rw [loadU_eq ht hc, load_eq ht hc]
        unfold Fixed.loadRefusal
        by_cases h1 : Bytes.unspecHit t (m.bytesOf k q t.storeSize) = true
        · simp [h1]
        · by_cases h2 : Fixed.loadHidesAddr m.fixedOf t (m.bytesOf k q t.storeSize) = true
          · simp [h1, h2]
          · simp [h1, h2]
    · left
      simp [loadU, load, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **Where `loadU` succeeds, `load` gives the same value**: `load`'s laws hold of `loadU`'s answers. -/
theorem load_of_loadU {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadU t p a = .ok v) : m.load t p a = .ok v := by
  rcases loadU_cases m t p a with e | ⟨he | he, -⟩
  · rw [← e]; exact h
  · rw [he] at h; cases h
  · rw [he] at h; cases h

/-- **`load`'s errors are `loadU`'s**: the decided UB comes before the refusal. -/
theorem loadU_error_of_load {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {e : Outcome}
    (h : m.load t p a = .error e) : m.loadU t p a = .error e := by
  rcases loadU_cases m t p a with e' | ⟨-, v, hv⟩
  · rw [e']; exact h
  · rw [hv] at h; cases h

/-- Data bytes are read as stored. -/
@[simp] theorem resolveByte_bits (m : Mem) (v pm : BitVec 8) :
    m.resolveByte (.bits v pm) = .bits v pm := rfl

@[simp] theorem resolveByte_poison (m : Mem) : m.resolveByte Byte.poison = Byte.poison := rfl

theorem map_resolveByte_ofRaw (m : Mem) :
    ∀ (k v pm : Nat), (Bytes.ofRaw k v pm).map m.resolveByte = Bytes.ofRaw k v pm
  | 0, _, _ => rfl
  | k + 1, v, pm => by simp [Bytes.ofRaw, map_resolveByte_ofRaw m k]

@[simp] theorem map_resolveByte_poisons (m : Mem) (n : Nat) :
    (Byte.poisons n).map m.resolveByte = Byte.poisons n := by
  simp [Byte.poisons, List.map_replicate]

theorem map_resolveByte_pencode (m : Mem) {w : Nat} (x : PVal w) :
    x.encode.map m.resolveByte = x.encode := by
  cases x <;> simp [PVal.encode, map_resolveByte_ofRaw]

/-! ### `loadBytesBy`, for any map that fixes data bytes -/

theorem _root_.LLVM2Lean.IR.resolveMask_congr {r₁ r₂ : Byte → Byte} :
    ∀ (ks : List Bool) {bs : List Byte}, (∀ b ∈ bs, r₁ b = r₂ b) →
      resolveMask r₁ ks bs = resolveMask r₂ ks bs
  | _ :: ks, b :: bs, h => by
    have ih : resolveMask r₁ ks bs = resolveMask r₂ ks bs :=
      resolveMask_congr ks fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [resolveMask, h b List.mem_cons_self, ih]
  | [], bs, _ => by simp
  | _ :: _, [], _ => rfl

/-- `loadBytesBy` reads the map only at the bytes it is given. -/
theorem _root_.LLVM2Lean.IR.loadBytesBy_congr {r₁ r₂ : Byte → Byte} (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, r₁ b = r₂ b) : loadBytesBy r₁ t bs = loadBytesBy r₂ t bs := by
  unfold loadBytesBy
  split
  · exact List.map_congr_left h
  · exact List.map_congr_left h
  all_goals first
    | exact resolveMask_congr _ h
    | rfl
    | (split
       · rfl
       · exact List.map_congr_left fun b hb => by simp only [h b hb])

/-- A string whose bytes the map fixes, with no fragment of a pointer based on a parameter
(`Byte.argFrag`, which a pointer leaf reads as poison), is read as it is. -/
theorem _root_.LLVM2Lean.IR.loadBytesBy_fixed {r : Byte → Byte} (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, r b = b) (ha : ∀ b ∈ bs, b.argFrag = false) :
    loadBytesBy r t bs = bs := by
  unfold loadBytesBy
  split
  · exact (List.map_congr_left h).trans (List.map_id _)
  · exact (List.map_congr_left h).trans (List.map_id _)
  all_goals first
    | exact resolveMask_of_fixed _ _ _ h
    | rfl
    | (split
       · rfl
       · exact (List.map_congr_left fun b hb => by simp only [ha b hb, h b hb,
           Bool.false_eq_true, ↓reduceIte, id]).trans (List.map_id _))

/-- One pointer's fragments, in order at their space, are a pointer's in order. -/
@[simp] theorem _root_.LLVM2Lean.IR.Bytes.ptrInOrder_frags (p : Ptr) (as : AddrSpace) :
    Bytes.ptrInOrder as (p.frags as) = true := by
  simp [Bytes.ptrInOrder, Ptr.frags_eq]

/-- **Bytes a pointer's in order are its fragments.** -/
theorem _root_.LLVM2Lean.IR.Bytes.ptrInOrder_iff {as : AddrSpace} {bs : List Byte} :
    Bytes.ptrInOrder as bs = true ↔ ∃ p : Ptr, bs = p.frags as := by
  constructor
  · intro h
    unfold Bytes.ptrInOrder at h
    split at h
    · exact ⟨_, of_decide_eq_true h⟩
    · cases h
  · rintro ⟨p, rfl⟩; exact Bytes.ptrInOrder_frags p as

/-- **The bytes a store writes are read back as written**: a fragment sits only at a pointer leaf
(`resolveMask_encode`). -/
theorem _root_.LLVM2Lean.IR.loadBytesBy_encode {r : Byte → Byte}
    (hr : ∀ v pm, r (.bits v pm) = .bits v pm) (t : Ty) (v : Val) :
    loadBytesBy r t (encode t v) = encode t v := by
  cases t with
  | int w => exact (List.map_congr_left (encode_fixed_intLike hr rfl v)).trans (List.map_id _)
  | fp f => exact (List.map_congr_left (encode_fixed_intLike hr rfl v)).trans (List.map_id _)
  | ptr as =>
    -- A map that fixes data bytes alone: the bytes it fixes are data.
    let r₀ : Byte → Byte := fun b => match b with
      | .frag .. => Byte.unspec
      | .unspec => Byte.bits 0 0
      | b => b
    have r0 : ∀ x pm, r₀ (.bits x pm) = .bits x pm := fun _ _ => rfl
    have bits : ∀ b : Byte, r₀ b = b → r b = b ∧ b.argFrag = false := by
      intro b h
      cases b with
      | bits x pm => exact ⟨hr x pm, rfl⟩
      | frag => cases h
      | unspec => cases h
    have hb : (∀ b ∈ encode (.ptr as) v, r b = b ∧ b.argFrag = false) ∨
        Bytes.ptrInOrder as (encode (.ptr as) v) = true := by
      cases v with
      | ptr p =>
        cases p with
        | val q => exact .inr (Bytes.ptrInOrder_frags q as)
        | noprov a =>
          exact .inl fun b hb =>
            bits b (ofRaw_fixed r0 _ _ _ b (by simpa only [encode, PPtr.encode] using hb))
        | poison =>
          exact .inl fun b hb =>
            bits b (poisons_fixed r0 _ b (by simpa only [encode, PPtr.encode] using hb))
      | _ => exact .inl fun b hb => bits b (poisons_fixed r0 _ b (by simpa only [encode] using hb))
    rcases hb with hb | hi
    · exact loadBytesBy_fixed _ (fun b h => (hb b h).1) (fun b h => (hb b h).2)
    · simp only [loadBytesBy, hi, ↓reduceIte]
  | vec n e => exact resolveMask_encode hr _ v
  | arr n e => exact resolveMask_encode hr _ v
  | struct p fs => exact resolveMask_encode hr _ v
  | byte w => rfl
  | void => rfl

/-- The bytes a store writes are read back as written. -/
theorem loadBytes_encode (m : Mem) (t : Ty) (v : Val) : m.loadBytes t (encode t v) = encode t v :=
  loadBytesBy_encode (resolveByte_bits m) t v

@[simp] theorem loadBytes_poisons (m : Mem) (t : Ty) (n : Nat) :
    m.loadBytes t (Byte.poisons n) = Byte.poisons n :=
  loadBytesBy_fixed t (poisons_fixed (resolveByte_bits m) n) fun b hb => by
    rw [(List.mem_replicate.mp hb).2]; rfl

/-- `resolveByte` reads only block addresses, which writing bytes leaves alone. -/
@[simp] theorem resolveByte_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).resolveByte = m.resolveByte := rfl

@[simp] theorem loadBytes_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (m.writeBytes b o bs).loadBytes = m.loadBytes := rfl

/-- What a successful store did. -/
theorem store_eq_ok {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.store t p v a = .ok m') :
    ∃ q k, p = .val q ∧ t.storable = true ∧ t.admits v = true ∧
      m.check q t.storeSize a .write = .ok k ∧ m' = m.writeBytes q.blk q.off.toNat (encode t v) := by
  cases p with
  | poison => simp [store, deref, ub, bind, Except.bind] at h
  | noprov _ => simp [store, deref, bind, Except.bind] at h
  | val q =>
    by_cases ht : t.storable = true
    · by_cases hv : t.admits v = true
      · cases hc : m.check q t.storeSize a .write with
        | error e => simp [store, ht, hv, hc, bind, Except.bind] at h
        | ok k =>
          simp [store, ht, hv, hc, bind, Except.bind, pure, Except.pure] at h
          exact ⟨q, k, rfl, ht, hv, hc, h.symm⟩
      · simp [store, ht, hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · simp [store, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

@[simp] theorem check_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) (p : Ptr)
    (n a : Nat) (acc : Access) : (m.writeBytes b o bs).check p n a acc = m.check p n a acc := rfl

@[simp] theorem hiddenAt_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte)
    (b' : BlockId) : (m.writeBytes b o bs).hiddenAt b' = m.hiddenAt b' := rfl

/-- A passed access check is on a block no `tail` call hides (`check`'s last rule). -/
theorem hiddenAt_of_check_ok {m : Mem} {p : Ptr} {n a : Nat} {acc : Access} {k : BlockMeta}
    (h : m.check p n a acc = .ok k) : m.hiddenAt p.blk = false := by
  unfold check at h
  unfold hiddenAt
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i k' hk
      simp only [hk, Option.map_some, Option.getD_some]
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte] at h
        cases hz : checkZero k'.fixed ⟨k'.live, k'.hidden, m.reused k', k'.noModRef⟩ p a acc with
        | error e => simp [hz, Except.map] at h
        | ok u =>
          have := (checkZero_eq_ok.mp hz).2.1
          simp only [zeroRefused, not_or] at this
          simpa using this.2.2.2
      simp only [hn, ↓reduceIte] at h
      repeat' split at h
      all_goals first | (cases h; done) | simp_all

/-- **Load after store.** Loading at the place and type just stored gives the stored value back,
for any value the type admits that keeps no integer provenance (`decode_encode`, `Val.resFree`:
a store writes an address without provenance as data bytes, docs: pointers, "inttoptr: an address
without provenance"). -/
theorem load_store_same {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.store t p v a = .ok m')
    (hrf : v.resFree = true := by first | rfl | simp [Val.resFree, Val.resFreeList, PPtr.resFree]) :
    m'.load t p a = .ok v := by
  obtain ⟨q, k, rfl, ht, hv, hc, rfl⟩ := store_eq_ok h
  obtain ⟨hr, hl⟩ := check_read_of_write hc
  rw [load_eq ht (by rw [check_writeBytes]; exact hr), bytesOf, ite_eq_right (by rw [hl]; simp),
    ← length_encode t v, readBytes_writeBytes_same, loadBytes_writeBytes, loadBytes_encode,
    decode_encode t v ht hv hrf]

/-- Two accesses are disjoint: different blocks, or non-overlapping byte ranges. -/
def Disjoint (p : Ptr) (n : Nat) (q : Ptr) (n' : Nat) : Prop :=
  p.blk ≠ q.blk ∨ p.off.toNat + n ≤ q.off.toNat ∨ q.off.toNat + n' ≤ p.off.toNat

/-- **Frame law for loads.** A store does not change a load from a disjoint location. -/
theorem load_store_disjoint {m m' : Mem} {t t' : Ty} {p q : Ptr} {v : Val} {a a' : Nat}
    (h : m.store t (.val p) v a = .ok m') (hd : Disjoint p t.storeSize q t'.storeSize) :
    m'.load t' (.val q) a' = m.load t' (.val q) a' := by
  obtain ⟨q', k, hq, -, -, -, rfl⟩ := store_eq_ok h
  cases hq
  have hr : (m.writeBytes p.blk p.off.toNat (encode t v)).readBytes q.blk q.off.toNat t'.storeSize
      = m.readBytes q.blk q.off.toNat t'.storeSize :=
    readBytes_writeBytes_disjoint _ _ (by
      rw [length_encode]; rcases hd with hd | hd | hd
      · exact Or.inl hd
      · exact Or.inr (Or.inr hd)
      · exact Or.inr (Or.inl hd))
  simp only [load, deref_val, bind, Except.bind, check_writeBytes, bytesOf, hr, loadBytes_writeBytes]

/-- Stores to another block commute with every load of this block. -/
theorem load_store_other_blk {m m' : Mem} {t t' : Ty} {p q : Ptr} {v : Val} {a a' : Nat}
    (h : m.store t (.val p) v a = .ok m') (hb : p.blk ≠ q.blk) :
    m'.load t' (.val q) a' = m.load t' (.val q) a' :=
  load_store_disjoint h (Or.inl hb)

/-- A store changes only the contents. -/
theorem store_meta {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.store t p v a = .ok m') : m'.blocks = m.blocks ∧ m'.frames = m.frames := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := store_eq_ok h
  exact ⟨rfl, rfl⟩

/-- **Stores to disjoint locations commute.** -/
theorem store_store_comm {m m₁ m₂ m₁₂ : Mem} {t t' : Ty} {p q : Ptr} {v v' : Val} {a a' : Nat}
    (h₁ : m.store t (.val p) v a = .ok m₁) (h₁₂ : m₁.store t' (.val q) v' a' = .ok m₁₂)
    (hd : Disjoint p t.storeSize q t'.storeSize) (h₂ : m.store t' (.val q) v' a' = .ok m₂) :
    m₂.store t (.val p) v a = .ok m₁₂ := by
  obtain ⟨_, k₁, hp, ht, hv, hc, rfl⟩ := store_eq_ok h₁
  cases hp
  obtain ⟨_, _, hq, -, -, -, rfl⟩ := store_eq_ok h₁₂
  cases hq
  obtain ⟨_, _, hq, -, -, -, rfl⟩ := store_eq_ok h₂
  cases hq
  rw [writeBytes_comm _ _ _ (by
    rw [length_encode, length_encode]; rcases hd with hd | hd | hd
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr hd))]
  simp [store, ht, hv, hc, bind, Except.bind, pure, Except.pure]

/-! ## Allocation -/

theorem newBlock_eq (m : Mem) (k : BlockMeta) :
    m.newBlock k = (⟨m.blocks.size, 0, []⟩, { m with blocks := m.blocks.push k, mark := m.hwm }) :=
  rfl

theorem meta?_push (m : Mem) (k : BlockMeta) (b : BlockId) {mk : Nat} :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).meta? b =
      if b = m.blocks.size then some k else m.meta? b := by
  simp [meta?, Array.getElem?_push]

/-- What a successful `alloc` did: a new block at the end, at the address `place` gives for `c`
(`Layout.decode`'s under `Marked`, `place_eq_decode`), with the fields it was given; the mark
below the new block is the old high-water mark. -/
theorem alloc_eq_ok {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {s : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (h : m.alloc size align kind live c u l s r cp = .ok (p, m')) :
    ∃ x, m.place live size (max align 1) c = some x ∧
      p = ⟨m.blocks.size, 0, []⟩ ∧
      m' = { m with blocks := (m.blocks.push
        { size, align, addr := BitVec.ofNat 64 x, kind, space := s, region := r, unnamed := u,
          label := l, copy := cp, startsDead := live == .dead, live }), mark := m.hwm } := by
  unfold alloc at h
  split at h
  · rename_i x hx
    simp only [newBlock_eq, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨x, hx, rfl, rfl⟩
  · cases h

/-- **`place` fails only where the decoder does**: its fast paths always answer. -/
theorem decode_eq_none_of_place {m : Mem} {live : Live} {size align c : Nat}
    (h : m.place live size align c = none) :
    Layout.decode layout (m.rivals live) m.floor size align c = none := by
  unfold place at h
  split at h
  · split at h
    · cases h
    · exact h
  · dsimp only at h
    split at h
    · cases h
    · exact h

/-- What a successful `allocCopy` did: a new block at the end, alive, at the address decoded from
`c`, marked as a copy, holding `bs` from its start. -/
theorem allocCopy_eq_ok {m m' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : m.allocCopy size align bs c = .ok (p, m')) :
    ∃ x, m.place .alive size (max align 1) c = some x ∧
      p = ⟨m.blocks.size, 0, []⟩ ∧
      m' = ({ m with
              blocks := m.blocks.push
                { size, align, addr := BitVec.ofNat 64 x, kind := .stack, live := .alive, copy := true },
              mark := m.hwm } : Mem).writeBytes m.blocks.size 0 bs := by
  unfold allocCopy at h
  cases h1 : m.alloc size align .stack .alive c with
  | error e => simp [h1, bind, Except.bind] at h
  | ok pm =>
    obtain ⟨p₁, m₁⟩ := pm
    simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨x, hx, rfl, rfl⟩ := alloc_eq_ok h1
    exact ⟨x, hx, rfl, by rw [markCopy_push] <;> rfl⟩

/-- **A `byval` copy is the allocation with the copy mark given** (`Fixed.copy`), then the write
of its bytes: the mark is set before anything else sees the block. -/
theorem allocCopy_eq_alloc (m : Mem) (size align : Nat) (bs : List Byte) (c : Nat) :
    m.allocCopy size align bs c =
      (m.alloc size align .stack .alive c (copy := true)).map
        fun (p, m') => (p, m'.writeBytes p.blk 0 bs) := by
  unfold allocCopy alloc
  split
  · simp only [newBlock_eq, bind, Except.bind, pure, Except.pure, Except.map]
    rw [markCopy_push]
  · rfl

/-- **A fresh `byval` copy is marked as one** (`Fixed.copy`). -/
theorem allocCopy_copyAt {m m' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : m.allocCopy size align bs c = .ok (p, m')) : m'.copyAt p.blk = true := by
  obtain ⟨x, -, rfl, rfl⟩ := allocCopy_eq_ok h
  simp [copyAt, meta?]

/-- What a successful `alloca` did: a new block at the end, registered in the innermost frame. -/
theorem alloca_eq_ok {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) :
    ∃ fr frs x, m.frames = fr :: frs ∧ size < maxAlloc ∧
      m.place (if d then .dead else .alive) size (max align 1) c = some x ∧
      p = ⟨m.blocks.size, 0, []⟩ ∧
      m' = { m with blocks := m.blocks.push { size, align, addr := BitVec.ofNat 64 x, kind := .stack,
                                               startsDead := d, live := if d then .dead else .alive },
                    frames := { fr with blks := m.blocks.size :: fr.blks } :: frs,
                    mark := m.hwm } := by
  unfold alloca at h
  split at h
  · cases h
  · rename_i fr frs hf
    split at h
    · cases h
    · rename_i hs
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r hr
        obtain ⟨p₀, m₀⟩ := r
        obtain ⟨x, hx, rfl, rfl⟩ := alloc_eq_ok hr
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨fr, frs, x, hf, by omega, hx, rfl, by cases d <;> rfl⟩

/-- **`alloca` is fresh**: its block is new, distinct from every block that existed, so from the
block of every pointer that could be accessed before. -/
theorem alloca_fresh {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) :
    p.off = 0 ∧ m.meta? p.blk = none ∧
      (∃ a, m'.meta? p.blk =
        some { size, align, addr := a, kind := .stack, startsDead := d,
               live := if d then .dead else .alive }) ∧
      p.blk ∈ (m'.frames.head?.map (·.blks)).getD [] := by
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := alloca_eq_ok h
  refine ⟨rfl, ?_, ⟨BitVec.ofNat 64 x, ?_⟩, ?_⟩
  · simp [meta?]
  · simp [meta?]
  · simp

/-- An access that succeeded before an `alloca` is not to its block. -/
theorem ne_of_check_of_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p q : Ptr} {n a : Nat}
    {acc : Access} {k : BlockMeta} (h : m.alloca size align d c = .ok (p, m'))
    (hq : m.check q n a acc = .ok k) : q.blk ≠ p.blk := by
  intro he
  rw [check_eq_ok_iff, he] at hq
  rw [(alloca_fresh h).2.1] at hq
  exact absurd hq.2.1 (by simp)

/-- `alloca` changes no other block's metadata. -/
theorem meta?_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) {b : BlockId} (hb : b ≠ p.blk) :
    m'.meta? b = m.meta? b := by
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := alloca_eq_ok h
  simp [meta?, Array.getElem?_push, hb]

/-- **Loads of other blocks are unchanged by `alloca`**, when the bytes read hold no fragment of a
pointer into the new block (which a memory built by the semantics never holds: no pointer to a
block exists before it) and the block read is not dead (the new block may take a dead block's
addresses, which makes a load from it `unsupported`, `reused`). An integer load reads a fragment's address (`resolveByte`), which the new
block's id did not have. -/
theorem load_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p q : Ptr} {t : Ty} {a : Nat}
    (h : m.alloca size align d c = .ok (p, m')) (hq : q.blk ≠ p.blk)
    (hd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead)
    (hfr : ∀ r j s, Byte.frag r j s ∈ m.readBytes q.blk q.off.toNat t.storeSize → r.blk ≠ p.blk) :
    m'.load t (.val q) a = m.load t (.val q) a := by
  have hm := meta?_alloca h hq
  have hres : ∀ b ∈ m.readBytes q.blk q.off.toNat t.storeSize, m'.resolveByte b = m.resolveByte b := by
    intro b hb
    cases b with
    | bits | unspec => rfl
    | frag r j s =>
      have hr := meta?_alloca h (hfr r j s hb)
      have hu : m'.unnamedAt r.blk = m.unnamedAt r.blk := by simp only [unnamedAt, hr]
      have hl : m'.labelAt r.blk = m.labelAt r.blk := by simp only [labelAt, hr]
      have ha : m'.addrOf r = m.addrOf r := by simp only [addrOf, hr]
      simp only [resolveByte_frag, hu, hl, ha]
  have hrb : ∀ b o n, m'.readBytes b o n = m.readBytes b o n := by
    obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := alloca_eq_ok h
    intro b o n; rfl
  have hlb : ∀ k, m'.loadBytes t (m'.bytesOf k q t.storeSize) =
      m.loadBytes t (m.bytesOf k q t.storeSize) := by
    intro k
    unfold bytesOf
    split
    · simp only [loadBytes_poisons]
    · rw [hrb]
      exact loadBytesBy_congr t hres
  have hck := check_congr_reused (m := m) (m' := m') (p := q) t.storeSize a .read hm fun k hk => by
    have hnd := hd k hk
    simp only [reused]
    cases hkl : k.live <;> first | rfl | simp_all
  simp only [load, deref_val, bind, Except.bind, hck, hlb]

/-- A failing `malloc` (null) changes nothing. -/
theorem malloc_null {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool}
    (h : m.malloc fam size align s c = .ok (Ptr.null, m')) (hw : 0 < m.blocks.size) : m' = m := by
  unfold malloc at h
  split at h
  · cases h; rfl
  · obtain ⟨x, -, hp, -⟩ := alloc_eq_ok h
    have : (0 : Nat) = m.blocks.size := congrArg Ptr.blk hp
    omega

/-- `malloc` succeeding gives a fresh alive heap block; failing changes nothing. -/
theorem malloc_fresh {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : m.malloc fam size align s c = .ok (p, m')) (hp : p ≠ Ptr.null) :
    p = ⟨m.blocks.size, 0, []⟩ ∧ m.meta? p.blk = none ∧
      (∃ a, m'.meta? p.blk = some { size, align, addr := a, kind := .heap fam, live := .alive }) ∧
      (∀ b, b ≠ p.blk → m'.meta? b = m.meta? b) ∧ m'.frames = m.frames ∧ m'.contents = m.contents := by
  unfold malloc at h
  split at h
  · cases h; exact absurd rfl hp
  · obtain ⟨x, -, rfl, rfl⟩ := alloc_eq_ok h
    refine ⟨rfl, by simp [meta?], ⟨BitVec.ofNat 64 x, by simp [meta?]⟩,
      fun b hb => by simp [meta?, Array.getElem?_push, hb], rfl, rfl⟩

/-! ## Frames -/

@[simp] theorem frames_pushFrame (m : Mem) : m.pushFrame.frames = { usedAt := m.used } :: m.frames :=
  rfl
@[simp] theorem blocks_pushFrame (m : Mem) : m.pushFrame.blocks = m.blocks := rfl
@[simp] theorem contents_pushFrame (m : Mem) : m.pushFrame.contents = m.contents := rfl
@[simp] theorem meta?_pushFrame (m : Mem) (b : BlockId) : m.pushFrame.meta? b = m.meta? b := rfl

/-- **`popFrame` ends exactly the frame's blocks**: those that exist become dead (not freed), every
other block keeps its lifecycle state, kind and contents, and the frame list loses its head. -/
theorem popFrame_eq_ok {m m' : Mem} (h : m.popFrame = .ok m') :
    ∃ fr frs, m.frames = fr :: frs ∧ m'.frames = frs ∧
      (∀ b, m'.liveOf b = if b ∈ fr.blks ∧ (m.meta? b).isSome then .dead else m.liveOf b) ∧
      (∀ b, (m'.meta? b).map (·.kind) = (m.meta? b).map (·.kind)) ∧
      m'.contents = m.contents ∧ m'.blocks.size = m.blocks.size := by
  unfold popFrame at h
  split at h
  · cases h
  · rename_i fr frs hf
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨fr, frs, hf, rfl, fun b => liveOf_endAll m fr.blks b, fun b => ?_, by simp, by simp⟩
    show ((m.endAll fr.blks).meta? b).map (·.kind) = _
    rw [meta?_endAll]; cases m.meta? b <;> simp; split <;> rfl

/-- The block records after a pop: the frame's blocks dead, every other one as before. -/
theorem meta?_popFrame {m m' : Mem} {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (h : m.popFrame = .ok m') (b : BlockId) :
    m'.meta? b = (m.meta? b).map fun k => if b ∈ fr.blks then { k with live := .dead } else k := by
  unfold popFrame at h; rw [hf] at h
  simp only [Except.ok.injEq] at h; subst h
  exact meta?_endAll m fr.blks b

/-- After a pop, a store of at least one byte to a block the frame owned is UB (a stack object
outside its lifetime, `LangRef c46feed:3830-3832`; a zero-size store can be `unsupported`,
`zeroSizeAccess`). Only that clause needs the byte: an access to a block that does not exist is
UB at any size (`check`). A load from an existing block the frame owned reads poison
(`popFrame_bytesOf`). -/
theorem popFrame_check_ub {m m' : Mem} {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (h : m.popFrame = .ok m') {p : Ptr} (hp : p.blk ∈ fr.blks) (n a : Nat) (hn : n ≠ 0) :
    ∃ why, m'.check p n a .write = .error (.ub why) := by
  have hmeta := meta?_popFrame hf h p.blk
  simp only [hp, ↓reduceIte] at hmeta
  unfold check
  split; · exact ⟨_, rfl⟩
  rw [hmeta]
  cases m.meta? p.blk with
  | none => exact ⟨_, rfl⟩
  | some k => by_cases hh : k.hidden <;> simp [hh, ub]

/-- After a pop, a load from a block the frame owned reads poison: the block is dead (`bytesOf`,
`LangRef c46feed:3830-3832`). -/
theorem popFrame_bytesOf {m m' : Mem} {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (h : m.popFrame = .ok m') {p : Ptr} (hp : p.blk ∈ fr.blks) {k : BlockMeta}
    (hk : m'.meta? p.blk = some k) (n : Nat) :
    m'.bytesOf k p n = Byte.poisons n := by
  have hmeta := meta?_popFrame hf h p.blk
  simp only [hp, ↓reduceIte] at hmeta
  rw [hmeta] at hk
  cases hm : m.meta? p.blk <;> simp [hm] at hk
  subst hk; simp [bytesOf]

/-! ## Heap -/

/-- What a successful `free` of a non-null pointer did: the block was an alive-or-dead heap block of
this family at offset 0, and is now freed. -/
theorem free_eq_ok {m m' : Mem} {fam : Fam} {p : Ptr} (h : m.free fam (.val p) = .ok m')
    (hp : p ≠ Ptr.null) :
    ∃ k, m.meta? p.blk = some k ∧ p.off = 0 ∧ k.live ≠ .freed ∧ k.kind = .heap fam ∧
      m' = m.setLive p.blk .freed := by
  unfold free at h
  simp only [hp, ite_false] at h
  split at h
  · cases h
  · rename_i k hk
    split at h; · cases h
    rename_i h1
    split at h; · cases h
    rename_i h2
    split at h; · cases h
    rename_i h3
    cases h
    exact ⟨k, hk, Classical.not_not.mp h1, h2, Classical.not_not.mp h3, rfl⟩

/-- **Use after free is UB**: every access of at least one byte to a freed block (a zero-size one
can be `unsupported`, `zeroSizeAccess`). -/
theorem check_freed {m : Mem} {p : Ptr} (n a : Nat) (acc : Access) (h : m.liveOf p.blk = .freed)
    (hn : n ≠ 0) :
    ∃ why, m.check p n a acc = .error (.ub why) := by
  unfold check
  split; · exact ⟨_, rfl⟩
  cases hk : m.meta? p.blk with
  | none => exact ⟨_, rfl⟩
  | some k =>
    have : k.live = .freed := by simpa [liveOf, hk] using h
    simp [this, ub]

theorem load_freed {m : Mem} {t : Ty} {p : Ptr} {a : Nat} (ht : t.storable = true)
    (h : m.liveOf p.blk = .freed) (hn : t.storeSize ≠ 0) :
    ∃ why, m.load t (.val p) a = .error (.ub why) := by
  obtain ⟨why, hw⟩ := check_freed t.storeSize a .read h hn
  exact ⟨why, by simp [load, ht, hw, bind, Except.bind]⟩

theorem store_freed {m : Mem} {t : Ty} {p : Ptr} {v : Val} {a : Nat} (ht : t.storable = true)
    (hv : t.admits v = true) (h : m.liveOf p.blk = .freed) (hn : t.storeSize ≠ 0) :
    ∃ why, m.store t (.val p) v a = .error (.ub why) := by
  obtain ⟨why, hw⟩ := check_freed t.storeSize a .write h hn
  exact ⟨why, by simp [store, ht, hv, hw, bind, Except.bind]⟩

/-- **`free` then load is UB**, of a type with a byte to load (a zero-size load can be
`unsupported`, `zeroSizeAccess`). -/
theorem free_then_load_ub {m m' : Mem} {fam : Fam} {p q : Ptr} {t : Ty} {a : Nat}
    (h : m.free fam (.val p) = .ok m') (hp : p ≠ Ptr.null) (hq : q.blk = p.blk)
    (ht : t.storable = true) (hn : t.storeSize ≠ 0 := by decide) :
    ∃ why, m'.load t (.val q) a = .error (.ub why) := by
  obtain ⟨k, hk, -, -, -, rfl⟩ := free_eq_ok h hp
  exact load_freed ht (by rw [hq]; exact liveOf_setLive_self _ _ _ (by simp [hk])) hn

/-- **Double free is UB**, whatever the family of the second `free`. -/
theorem free_twice_ub {m m' : Mem} {fam fam' : Fam} {p : Ptr}
    (h : m.free fam (.val p) = .ok m') (hp : p ≠ Ptr.null) :
    ∃ why, m'.free fam' (.val p) = .error (.ub why) := by
  obtain ⟨k, hk, hoff, -, -, rfl⟩ := free_eq_ok h hp
  refine ⟨"double free", ?_⟩
  simp [free, hp, setLive, hk, hoff, ub]

@[simp] theorem free_null (m : Mem) (fam : Fam) : m.free fam (.val Ptr.null) = .ok m := by
  simp [free]

/-- Freeing a stack, global, constant or function block is UB. -/
theorem free_not_heap_ub {m : Mem} {fam : Fam} {p : Ptr} {k : BlockMeta} (hp : p ≠ Ptr.null)
    (hk : m.meta? p.blk = some k) (hkind : ∀ f, k.kind ≠ .heap f) :
    ∃ why, m.free fam (.val p) = .error (.ub why) := by
  unfold free
  simp only [hp, ite_false, hk]
  split; · exact ⟨_, rfl⟩
  split; · exact ⟨_, rfl⟩
  rw [ite_eq_left (hkind fam)]; exact ⟨_, rfl⟩

/-! ## Lifetime (docs: memory, "Lifetime") -/

/-- **A dead stack object reads as poison** (`LangRef c46feed:3830-3832`): a load from a block after
`lifetime.end` is the all-poison bytes of its type. -/
theorem load_dead {m : Mem} {t : Ty} {p : Ptr} {a : Nat} {k : BlockMeta} (ht : t.storable = true)
    (hc : m.check p t.storeSize a .read = .ok k) (hd : k.live = .dead) :
    m.load t (.val p) a = .ok (decode t (Byte.poisons t.storeSize)) := by
  rw [load_eq ht hc, bytesOf, ite_eq_left hd, loadBytes_poisons]

/-- **`check` fails with UB, or with `hiddenRead` or `reusedRead`** (`unsupported`: a load from a
block a `tail` call hides, or from a dead block an alive one has reused, which passes the other
rules), **or at size 0 with `zeroSizeAccess`** (`unsupported`: an access of no byte to a block a
`tail` call hides). -/
theorem check_error_ub_or {m : Mem} {p : Ptr} {n a : Nat} {acc : Access} {e : Outcome}
    (h : m.check p n a acc = .error e) :
    (∃ why, e = .ub why) ∨ (acc = .read ∧ e = hiddenRead ∧
      ∃ k, m.meta? p.blk = some k ∧ k.hidden = true) ∨ (acc = .read ∧ e = reusedRead ∧
      ∃ k, m.meta? p.blk = some k ∧ m.reused k = true) ∨ (n = 0 ∧ e = zeroSizeAccess) := by
  unfold check at h
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  rename_i k hk
  split at h
  · rename_i hn
    cases hz : checkZero k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ p a acc with
    | ok u => simp [hz, Except.map] at h
    | error e' =>
      simp only [hz, Except.map, Except.error.injEq] at h
      subst h
      rcases checkZero_error hz with ⟨-, w, rfl⟩ | ⟨-, -, w, rfl⟩ | ⟨rfl, -⟩ | ⟨hr, rfl, hu⟩
      · exact .inl ⟨w, rfl⟩
      · exact .inl ⟨w, rfl⟩
      · exact .inr (.inr (.inr ⟨hn, rfl⟩))
      · exact .inr (.inr (.inl ⟨hr, rfl, k, hk, hu⟩))
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h
  · rename_i hh
    cases h
    refine .inr (.inl ⟨?_, rfl, k, hk, hh⟩)
    cases acc
    · rfl
    · exfalso; simp_all
  · split at h
    · rename_i hr
      cases h
      exact .inr (.inr (.inl ⟨hr.1, rfl, k, hk, hr.2⟩))
    · cases h

/-- **`check` fails only with UB**, but on a load from a block a `tail` call hides or a dead block
an alive one has reused (`check_error_ub_or`): on a store, or on a block that is neither, of at
least one byte (a zero-size access can be `unsupported`, `zeroSizeAccess`). -/
theorem check_error_ub {m : Mem} {p : Ptr} {n a : Nat} {acc : Access} {e : Outcome}
    (h : m.check p n a acc = .error e)
    (hv : acc = .write ∨ ∀ k, m.meta? p.blk = some k → k.hidden = false ∧ m.reused k = false)
    (hn : n ≠ 0) : ∃ why, e = .ub why := by
  rcases check_error_ub_or h with h' | ⟨hr, -, k, hk, hh⟩ | ⟨hr, -, k, hk, hu⟩ | ⟨hn0, -⟩
  · exact h'
  · rcases hv with hw | hv
    · rw [hr] at hw; cases hw
    · rw [(hv k hk).1] at hh; cases hh
  · rcases hv with hw | hv
    · rw [hr] at hw; cases hw
    · rw [(hv k hk).2] at hu; cases hu
  · exact absurd hn0 hn

/-- **`checkIn` fails with UB, or with `hiddenRead`, or at size 0 with `zeroSizeAccess`**
(`check_error_ub_or` through any reader of the records). -/
theorem checkIn_error_ub_or {rd : Rd} {p : Ptr} {n a : Nat} {acc : Access} {e : Outcome}
    (h : checkIn rd p n a acc = .error e) :
    (∃ why, e = .ub why) ∨ (acc = .read ∧ e = hiddenRead ∧
      ∃ k, rd p.blk = some k ∧ k.hidden = true) ∨ (n = 0 ∧ e = zeroSizeAccess) := by
  unfold checkIn at h
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  rename_i k hk
  split at h
  · rename_i hn
    cases hz : checkZero k.fixed ⟨k.live, k.hidden, false, k.noModRef⟩ p a acc with
    | ok u => simp [hz, Except.map] at h
    | error e' =>
      simp only [hz, Except.map, Except.error.injEq] at h
      subst h
      rcases checkZero_error hz with ⟨-, w, rfl⟩ | ⟨-, -, w, rfl⟩ | ⟨rfl, -⟩ | ⟨-, -, hu⟩
      · exact .inl ⟨w, rfl⟩
      · exact .inl ⟨w, rfl⟩
      · exact .inr (.inr ⟨hn, rfl⟩)
      · cases hu
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h
  · rename_i hh
    cases h
    refine .inr (.inl ⟨?_, rfl, k, hk, hh⟩)
    cases acc
    · rfl
    · exfalso; simp_all
  · cases h

/-- **At a nonzero length `checkRecC` is `checkRec`.** -/
theorem checkRecC_of_ne_zero {k? : Option Fixed} {l : Liveness} {p : Ptr} {n a : Nat}
    {acc : Access} (hn : n ≠ 0) : checkRecC k? l p n a acc = checkRec k? l p n a acc := by
  simp [checkRecC, hn]

/-- **`checkRecC` passes exactly where `checkRec` does**: it only turns a refusal at length 0 into UB. -/
theorem checkRecC_eq_ok {k? : Option Fixed} {l : Liveness} {p : Ptr} {n a : Nat} {acc : Access}
    {r : Fixed × Liveness} : checkRecC k? l p n a acc = .ok r ↔ checkRec k? l p n a acc = .ok r := by
  unfold checkRecC
  split
  · rename_i h
    obtain ⟨rfl, h0, hk⟩ := h
    cases k? with
    | none => simp at hk
    | some k =>
      simp only [Option.any_some, decide_eq_true_eq] at hk
      by_cases ha : k.alignsFor p a <;>
        simp [ub, checkRec, h0, checkLive, checkZero, hk, ha, Except.map]
  · exact Iff.rfl

/-- **The record check fails with UB, or with `hiddenRead` or `reusedRead`, or at size 0 with
`zeroSizeAccess`** (`checkRec`, from the record requests' answers; `check_error_ub_or`). -/
theorem checkRec_error_ub_or {k? : Option Fixed} {l : Liveness} {p : Ptr} {n a : Nat}
    {acc : Access} {e : Outcome} (h : checkRec k? l p n a acc = .error e) :
    (∃ why, e = .ub why) ∨ (acc = .read ∧ e = hiddenRead ∧ l.hidden = true) ∨
      (acc = .read ∧ e = reusedRead ∧ l.reused = true) ∨ (n = 0 ∧ e = zeroSizeAccess) := by
  unfold checkRec at h
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  cases k? with
  | none => cases h; exact .inl ⟨_, rfl⟩
  | some k =>
  dsimp only at h
  unfold checkLive at h
  split at h
  · rename_i hn
    unfold Except.map at h
    split at h
    · rename_i e' hz
      cases h
      rcases checkZero_error hz with ⟨-, w, rfl⟩ | ⟨-, -, w, rfl⟩ | ⟨rfl, -⟩ | ⟨hr, rfl, hu⟩
      · exact .inl ⟨w, rfl⟩
      · exact .inl ⟨w, rfl⟩
      · exact .inr (.inr (.inr ⟨hn, rfl⟩))
      · exact .inr (.inr (.inl ⟨hr, rfl, hu⟩))
    · cases h
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h; · cases h; exact .inl ⟨_, rfl⟩
  split at h
  · rename_i hh
    cases h
    refine .inr (.inl ⟨?_, rfl, hh⟩)
    cases acc
    · rfl
    · exfalso; simp_all
  · split at h
    · rename_i hr
      cases h
      exact .inr (.inr (.inl ⟨hr.1, rfl, hr.2⟩))
    · cases h

/-- The record check (`checkRec`) fails only with UB on a store or a block that is neither hidden
nor reused, of at least one byte, as `check` does (`check_error_ub`; a zero-size access can be
`unsupported`, `zeroSizeAccess`). -/
theorem checkRec_error_ub {k? : Option Fixed} {l : Liveness} {p : Ptr} {n a : Nat} {acc : Access}
    {e : Outcome} (h : checkRec k? l p n a acc = .error e)
    (hv : acc = .write ∨ (l.hidden = false ∧ l.reused = false)) (hn : n ≠ 0) :
    ∃ why, e = .ub why := by
  rcases checkRec_error_ub_or h with h' | ⟨hr, -, hh⟩ | ⟨hr, -, hu⟩ | ⟨hn0, -⟩
  · exact h'
  · rcases hv with hw | hv
    · rw [hr] at hw; cases hw
    · rw [hv.1] at hh; cases hh
  · rcases hv with hw | hv
    · rw [hr] at hw; cases hw
    · rw [hv.2] at hu; cases hu
  · exact absurd hn0 hn

/-- **A liveness check that refuses with UB refuses with UB at any liveness at most as alive**
(freed before dead before alive, hidden if either is, the hide LLVM exploits if it is): its reason is
the null block, a block that does not exist, a freed block, a store's liveness rule, a fixed field
(read-only, bounds, alignment), each of which the less alive answer also breaks first, or a load
from a block whose hide LLVM exploits (`noModRef`), which it hides so too. -/
theorem checkLive_ub_of_below {k : Fixed} {l l' : Liveness} {p : Ptr} {n a : Nat} {acc : Access}
    {w : String} (h : checkLive k l p n a acc = .error (.ub w))
    (hf : l.live = .freed → l'.live = .freed) (hd : l.live = .dead → l'.live ≠ .alive)
    (hh : l.hidden = true → l'.hidden = true) (hn : l.noModRef = true → l'.noModRef = true) :
    ∃ w', checkLive k l' p n a acc = .error (.ub w') := by
  by_cases h0 : n = 0
  · subst h0
    simp only [checkLive, ↓reduceIte] at h ⊢
    rcases checkZero_error h with ⟨hna, -⟩ | ⟨ha, hz, -⟩ | ⟨he, -⟩ | ⟨-, he, -⟩
    · exact ⟨w, by rw [← h]; simp [checkZero, hna]⟩
    · have hz' := zeroUB_of_below hz hf hd
      rcases zeroRefusal_cases k l' p acc with ⟨-, w', hw'⟩ | ⟨hn', -⟩
      · exact ⟨w', by simp [checkZero, ha, zeroRefused_of_zeroUB hz', hw']⟩
      · exact absurd hz' hn'
    · simp [zeroSizeAccess] at he
    · simp [reusedRead] at he
  obtain ⟨lv, lh, lr, ln⟩ := l
  obtain ⟨lv', lh', _, ln'⟩ := l'
  unfold checkLive at h ⊢
  by_cases hsz : k.size < p.off.toNat + n <;>
    by_cases hal : k.alignsFor p a <;>
    simp only [h0, hsz, hal, not_false_eq_true, ↓reduceIte] at h ⊢ <;>
    cases lv <;> cases lv' <;> cases lh <;> cases lh' <;> cases lr <;> cases acc <;>
    first
    | (simp_all [ub, reusedRead, hiddenRead]; done)
    | (cases ln <;> cases ln' <;> simp_all [ub, hiddenRead])

/-- A store of a well-typed value fails exactly when its access check fails, with its error: UB,
or for a zero-size store `unsupported`, `zeroSizeAccess`. -/
theorem store_eq_ub {m : Mem} {t : Ty} {p : Ptr} {v : Val} {a : Nat} {e : Outcome}
    (ht : t.storable = true) (hv : t.admits v = true) (hc : m.check p t.storeSize a .write = .error e) :
    m.store t (.val p) v a = .error e := by
  simp [store, ht, hv, hc, bind, Except.bind]

/-- **Storing to a dead stack object is UB**, of a type with a byte to store (a zero-size store can
be `unsupported`, `zeroSizeAccess`). -/
theorem store_dead_ub {m : Mem} {t : Ty} {p : Ptr} {v : Val} {a : Nat} (ht : t.storable = true)
    (hv : t.admits v = true) (hd : m.liveOf p.blk = .dead) (hn : t.storeSize ≠ 0) :
    ∃ why, m.store t (.val p) v a = .error (.ub why) := by
  cases hc : m.check p t.storeSize a .write with
  | ok k =>
    have hl := (check_read_of_write hc).2
    rw [check_eq_ok_iff] at hc
    simp [liveOf, hc.2.1, hl] at hd
  | error e =>
    rcases check_error_ub_or hc with ⟨why, rfl⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hn0, -⟩
    · exact ⟨why, store_eq_ub ht hv hc⟩
    · cases hr
    · cases hr
    · exact absurd hn0 hn

/-- What `lifetime` did: on an alloca of the current frame, its step; on a dead block outside it
(one an `llvm.stackrestore` popped), an end, which leaves the memory as it is
(`setLive_eq_self`). -/
theorem lifetime_eq_ok {m m' : Mem} {start : Bool} {p : Ptr} (h : m.lifetime start (.val p) = .ok m') :
    ∃ fr frs k, m.frames = fr :: frs ∧ m.meta? p.blk = some k ∧
      (p.blk ∈ fr.blks ∨ start = false ∧ k.live = .dead) ∧
      (k.live ≠ .freed ∧
        (start = true → k.live = .alive ∨ m.NewestVacant p.blk k ∨ m.Vacant k)) ∧
      m' = if start then { m.setLive p.blk .alive with contents := eraseRange m.contents p.blk 0 k.size }
           else m.setLive p.blk .dead := by
  simp only [lifetime] at h
  split at h
  · rename_i fr frs k hf hk
    split at h
    · rename_i hc
      cases start
      · simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
        exact ⟨fr, frs, k, hf, hk, .inl hc.1, ⟨hc.2, by simp⟩, by simp [h]⟩
      · simp only [ite_true] at h
        by_cases hv : k.live = .alive ∨ m.NewestVacant p.blk k ∨ m.Vacant k
        · simp only [hv, ite_true, Except.ok.injEq] at h
          exact ⟨fr, frs, k, hf, hk, .inl hc.1, ⟨hc.2, fun _ => hv⟩, by simp [h]⟩
        · simp only [hv, ite_false] at h; cases h
    · split at h
      · rename_i hd
        cases start
        · simp only [Bool.false_eq_true, ite_false, Except.ok.injEq] at h
          subst h
          exact ⟨fr, frs, k, hf, hk, .inr ⟨rfl, hd⟩, ⟨by simp [hd], by simp⟩,
            by simp [setLive_eq_self hk hd]⟩
        · cases h
      · cases h
  · cases h

/-- **After `lifetime.end`, a load reads poison** (when the access is otherwise valid; a block a
`tail` call hides is `unsupported`, `hiddenRead`, and so is one an alive block has reused since,
`reusedRead`), of a type with a byte to load (a zero-size load can also be `unsupported`,
`zeroSizeAccess`). -/
theorem load_lifetime_end {m m' : Mem} {p q : Ptr} {t : Ty} {a : Nat}
    (h : m.lifetime false (.val p) = .ok m') (hq : q.blk = p.blk) (ht : t.storable = true)
    (hn : t.storeSize ≠ 0) :
    m'.load t (.val q) a = .ok (decode t (Byte.poisons t.storeSize)) ∨
      (∃ why, m'.load t (.val q) a = .error (.ub why)) ∨
      m'.load t (.val q) a = .error hiddenRead ∨ m'.load t (.val q) a = .error reusedRead := by
  obtain ⟨fr, frs, k, -, hk, -, -, rfl⟩ := lifetime_eq_ok h
  simp only [Bool.false_eq_true, ite_false]
  cases hc : (m.setLive p.blk .dead).check q t.storeSize a .read with
  | ok k' =>
    left
    apply load_dead ht hc
    rw [check_eq_ok_iff, hq] at hc
    have := hc.2.1
    simp [setLive, hk] at this
    rw [← this]
  | error e =>
    right
    rcases check_error_ub_or hc with ⟨why, rfl⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨hn0, -⟩
    · exact .inl ⟨why, by simp [load, ht, hc, bind, Except.bind]⟩
    · exact .inr (.inl (by simp [load, ht, hc, bind, Except.bind]))
    · exact .inr (.inr (by simp [load, ht, hc, bind, Except.bind]))
    · exact absurd hn0 hn

/-- **After `lifetime.end`, a store is UB**, of a type with a byte to store (a zero-size store can
be `unsupported`, `zeroSizeAccess`). -/
theorem store_lifetime_end {m m' : Mem} {p q : Ptr} {t : Ty} {v : Val} {a : Nat}
    (h : m.lifetime false (.val p) = .ok m') (hq : q.blk = p.blk) (ht : t.storable = true)
    (hv : t.admits v = true) (hn : t.storeSize ≠ 0 := by decide) :
    ∃ why, m'.store t (.val q) v a = .error (.ub why) := by
  obtain ⟨fr, frs, k, -, hk, -, -, rfl⟩ := lifetime_eq_ok h
  exact store_dead_ub ht hv (by rw [hq]; exact liveOf_setLive_self _ _ _ (by simp [hk])) hn

/-- After `lifetime.start`, the object is alive and its contents are poison. -/
theorem lifetime_start_contents {m m' : Mem} {p : Ptr} (h : m.lifetime true (.val p) = .ok m') :
    m'.liveOf p.blk = .alive ∧
      ∀ o, o < ((m.meta? p.blk).map (·.size)).getD 0 → m'.byteAt p.blk o = Byte.poison := by
  obtain ⟨fr, frs, k, -, hk, -, -, rfl⟩ := lifetime_eq_ok h
  refine ⟨liveOf_setLive_self _ _ _ (by simp [hk]), fun o ho => ?_⟩
  simp only [hk, Option.map_some, Option.getD_some] at ho
  simp only [ite_true, byteAt, getD_eraseRange]
  rw [ite_eq_left ⟨trivial, Nat.zero_le _, by omega⟩]

/-! ## Bulk operations -/

theorem deref_ok {p : PPtr} {n al : Nat} {q : Ptr} (h : deref p n al = .ok q) : p = .val q := by
  cases p with
  | val => cases h; rfl
  | noprov => cases h
  | poison => cases h

theorem bulkRefusal_ne_ok {α β : Type} {e : Outcome} {o : Except Outcome α} {x : β} :
    bulkRefusal e o ≠ .ok x := by
  unfold bulkRefusal; split <;> nofun

theorem map_bulkRefusal {α β γ : Type} (f : β → γ) (e : Outcome) (o : Except Outcome α) :
    (bulkRefusal e o : Except Outcome β).map f = bulkRefusal e o := by
  unfold bulkRefusal; split <;> rfl

/-- A successful nonempty `memcpy` has two pointers with provenance. -/
theorem memcpy_ok_val {m m' : Mem} {dst src : PPtr} {len : Nat} (h : m.memcpy dst src len = .ok m')
    (hl : len ≠ 0) : ∃ d s, dst = .val d ∧ src = .val s := by
  unfold memcpy at h
  rw [ite_eq_right hl] at h
  split at h
  · rename_i d s hd hs; exact ⟨d, s, deref_ok hd, deref_ok hs⟩
  · exact absurd h bulkRefusal_ne_ok
  · exact absurd h bulkRefusal_ne_ok
  · cases h

/-- A successful nonempty `memmove` has two pointers with provenance. -/
theorem memmove_ok_val {m m' : Mem} {dst src : PPtr} {len : Nat}
    (h : m.memmove dst src len = .ok m') (hl : len ≠ 0) : ∃ d s, dst = .val d ∧ src = .val s := by
  unfold memmove at h
  rw [ite_eq_right hl] at h
  split at h
  · rename_i d s hd hs; exact ⟨d, s, deref_ok hd, deref_ok hs⟩
  · exact absurd h bulkRefusal_ne_ok
  · exact absurd h bulkRefusal_ne_ok
  · cases h

/-- What a successful nonempty `memmove` did. -/
theorem memmove_eq_ok {m m' : Mem} {d s : Ptr} {len : Nat}
    (h : m.memmove (.val d) (.val s) len = .ok m') (hl : len ≠ 0) :
    ∃ ks kd, m.check s len 1 .read = .ok ks ∧ m.check d len 1 .write = .ok kd ∧
      m' = m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len) := by
  unfold memmove at h
  simp only [hl, ite_false, deref_val, bind, Except.bind, pure, Except.pure] at h
  cases hd : m.check d len 1 .write with
  | error e => simp [hd] at h
  | ok kd =>
    cases hs : m.check s len 1 .read with
    | error e => simp [hs, hd] at h
    | ok ks =>
      simp only [hs, hd, Except.ok.injEq] at h
      exact ⟨ks, kd, rfl, rfl, h.symm⟩

/-- A `memcpy`'s source check succeeds exactly when the read check does. -/
theorem copySrc_eq_ok {m : Mem} {kd k : BlockMeta} {d s : Ptr} {len : Nat} :
    m.copySrc kd d s len = .ok k ↔ m.check s len 1 .read = .ok k := by
  unfold copySrc
  split
  · rename_i ks hc; rw [hc]
  · rename_i e hc
    rw [hc]
    constructor
    · intro h
      split at h
      · split at h <;> cases h
      · cases h
    · nofun

theorem copySrc_of_ok {m : Mem} {kd k : BlockMeta} {d s : Ptr} {len : Nat}
    (h : m.check s len 1 .read = .ok k) : m.copySrc kd d s len = .ok k :=
  copySrc_eq_ok.mpr h

/-- A `memcpy`'s source check fails with the read check's error, or with UB. -/
theorem copySrc_error {m : Mem} {kd : BlockMeta} {d s : Ptr} {len : Nat} {e : Outcome}
    (h : m.copySrc kd d s len = .error e) :
    m.check s len 1 .read = .error e ∨ ∃ why, e = .ub why := by
  unfold copySrc at h
  split at h
  · cases h
  · rename_i e' hc
    split at h
    · split at h
      · cases h; exact .inr ⟨_, rfl⟩
      · cases h; exact .inl hc
    · cases h; exact .inl hc

/-- A `memcpy`'s source check fails with the read check's error when that error is UB. -/
theorem copySrc_of_error_ub {m : Mem} {kd : BlockMeta} {d s : Ptr} {len : Nat} {why : String}
    (h : m.check s len 1 .read = .error (.ub why)) :
    ∃ why', m.copySrc kd d s len = .error (.ub why') := by
  unfold copySrc
  rw [h]
  dsimp only
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- What a successful nonempty `memcpy` did. -/
theorem memcpy_eq_ok {m m' : Mem} {d s : Ptr} {len : Nat} (h : m.memcpy (.val d) (.val s) len = .ok m')
    (hl : len ≠ 0) : ∃ ks kd, m.check s len 1 .read = .ok ks ∧ m.check d len 1 .write = .ok kd ∧
      ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
          s.off.toNat < d.off.toNat + len) ∧ ¬ addrOverlap ks kd d s len ∧
      m' = m.writeBytes d.blk d.off.toNat (m.bytesOf ks s len) := by
  unfold memcpy at h
  simp only [hl, ite_false, deref_val, bind, Except.bind, pure, Except.pure] at h
  cases hd : m.check d len 1 .write with
  | error e => simp [hd] at h
  | ok kd =>
    cases hs : m.copySrc kd d s len with
    | error e => simp [hs, hd] at h
    | ok ks =>
      simp only [hs, hd] at h
      split at h
      · cases h
      · rename_i ho
        split at h
        · cases h
        · rename_i ha
          cases h
          exact ⟨ks, kd, copySrc_eq_ok.mp hs, rfl, ho, ha, rfl⟩

/-- **`memcpy` semantics**: the destination range then holds the source bytes (pointer fragments
and poison bits included; poison if the source is a dead stack object). -/
theorem memcpy_readBytes {m m' : Mem} {d s : Ptr} {len : Nat}
    (h : m.memcpy (.val d) (.val s) len = .ok m') (hl : len ≠ 0) :
    ∃ ks, m'.readBytes d.blk d.off.toNat len = m.bytesOf ks s len ∧
      m.check s len 1 .read = .ok ks := by
  obtain ⟨ks, kd, hs, -, -, -, rfl⟩ := memcpy_eq_ok h hl
  refine ⟨ks, ?_, hs⟩
  have : (m.bytesOf ks s len).length = len := by
    unfold bytesOf; split <;> simp
  have := readBytes_writeBytes_same m d.blk d.off.toNat (m.bytesOf ks s len)
  rwa [‹(m.bytesOf ks s len).length = len›] at this

/-- **Overlapping `memcpy` is UB** (`LangRef c46feed:16699-16701`): the destination's write check
runs first, and passes only on a block no `tail` call hides, so the source's read check, on the
same block, cannot refuse. -/
theorem memcpy_overlap_ub {m : Mem} {d s : Ptr} {len : Nat} (hl : len ≠ 0)
    (hb : d.blk = s.blk) (hne : d.off ≠ s.off) (h1 : d.off.toNat < s.off.toNat + len)
    (h2 : s.off.toNat < d.off.toNat + len) :
    ∃ why, m.memcpy (.val d) (.val s) len = .error (.ub why) := by
  unfold memcpy
  simp only [hl, ite_false, deref_val, bind, Except.bind, pure, Except.pure]
  cases hd : m.check d len 1 .write with
  | error e => obtain ⟨why, rfl⟩ := check_error_ub hd (.inl rfl) hl; exact ⟨why, rfl⟩
  | ok kd =>
    have hv : ∀ k, m.meta? s.blk = some k → k.hidden = false ∧ m.reused k = false := fun k hk => by
      obtain ⟨-, hkd, -, hh, hw, -⟩ := check_eq_ok_iff.mp hd
      rw [hb, hk] at hkd; cases hkd
      exact ⟨hh, by simp [reused, (hw rfl).1]⟩
    cases hs : m.check s len 1 .read with
    | error e =>
      obtain ⟨why, rfl⟩ := check_error_ub hs (.inr hv) hl
      obtain ⟨why', hc⟩ := copySrc_of_error_ub (kd := kd) (d := d) hs
      dsimp only; rw [hc]; exact ⟨why', rfl⟩
    | ok ks =>
      dsimp only
      rw [copySrc_of_ok hs]
      simp only
      rw [ite_eq_left ⟨hb, hne, h1, h2⟩]
      exact ⟨_, rfl⟩

/-- **A `memcpy` between ranges at different, overlapping addresses is UB**, whatever the blocks
(`LangRef c46feed:16699-16701`): a dead source whose addresses the destination took included,
which the read alone would refuse (`reusedRead`). -/
theorem memcpy_addrOverlap_ub {m : Mem} {d s : Ptr} {len : Nat} {ks kd : BlockMeta} (hl : len ≠ 0)
    (hs : m.check s len 1 .read = .ok ks ∨
      (m.check s len 1 .read = .error reusedRead ∧ m.meta? s.blk = some ks ∧ m.reused ks = true))
    (hd : m.check d len 1 .write = .ok kd) (ho : addrOverlap ks kd d s len) :
    ∃ why, m.memcpy (.val d) (.val s) len = .error (.ub why) := by
  unfold memcpy
  simp only [hl, ite_false, deref_val, bind, Except.bind, pure, Except.pure, hd]
  rcases hs with hs | ⟨hs, hk, hr⟩
  · rw [copySrc_of_ok hs]
    simp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · have : m.copySrc kd d s len = ub "memcpy with ranges overlapping in the address space" := by
      unfold copySrc
      rw [hs]
      simp only [hk]
      rw [ite_eq_left ⟨hr, ho⟩]
    rw [this]
    exact ⟨_, rfl⟩

end Mem

/-! ## When a load needs no refusal -/

/-- The bytes are data bytes, each with any poison mask: no fragment, no unspecified byte. -/
def Bytes.AllBits (bs : List Byte) : Prop := ∀ b ∈ bs, ∃ v pm, b = .bits v pm

theorem Bytes.AllBits.slice {bs : List Byte} (h : Bytes.AllBits bs) (o n : Nat) :
    Bytes.AllBits ((bs.drop o).take n) :=
  fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))

/-- A raw view without poison is data bytes without poison. -/
theorem Bytes.raw_zero_mem : ∀ {bs : List Byte} {v : Nat}, Bytes.raw bs = some (v, 0) →
    ∀ b ∈ bs, ∃ x, b = .bits x 0
  | [], _, _, b, hb => by cases hb
  | .bits x pm :: bs, v, h, b, hb => by
    simp only [Bytes.raw_bits, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨r1, r2⟩, hr, -, hpm⟩ := h
    have h0 : pm.toNat = 0 := by omega
    have h2 : r2 = 0 := by omega
    subst h2
    rcases List.mem_cons.mp hb with rfl | hb
    · have : pm = 0 := BitVec.eq_of_toNat_eq (by simp [h0])
      exact ⟨x, by rw [this]⟩
    · exact Bytes.raw_zero_mem hr b hb
  | .frag .. :: _, _, h, _, _ => by simp at h
  | .unspec :: _, _, h, _, _ => by simp at h

theorem Bytes.unspecHit_of_allBits {t : Ty} {bs : List Byte} (h : Bytes.AllBits bs) :
    Bytes.unspecHit t bs = false := by
  unfold Bytes.unspecHit
  rw [List.any_eq_false]
  rintro ⟨o, lt⟩ -
  have hs := h.slice o lt.storeSize
  have hu : ((bs.drop o).take lt.storeSize).any Byte.isUnspec = false := by
    rw [List.any_eq_false]
    intro b hb
    obtain ⟨v, pm, rfl⟩ := hs b hb
    simp [Byte.isUnspec]
  simp [Bytes.leafUnspec, hu]

theorem Fixed.leafHidesAddr_of_allBits {fx : BlockId → Option Fixed} {lt : Ty} {lb : List Byte}
    (h : Bytes.AllBits lb) : Fixed.leafHidesAddr fx lt lb = false := by
  have hl : lb.any (fun b => match b with
      | .frag .. => Fixed.resolveByte fx b == Byte.poison
      | .bits .. | .unspec => false) = false := by
    rw [List.any_eq_false]; intro b hb; obtain ⟨v, pm, rfl⟩ := h b hb; simp
  have hf : lb.any (fun b => match b with
      | .frag .. => true
      | .bits .. | .unspec => false) = false := by
    rw [List.any_eq_false]; intro b hb; obtain ⟨v, pm, rfl⟩ := h b hb; simp
  unfold Fixed.leafHidesAddr
  dsimp only
  split
  · exact hl
  · exact hl
  · split
    · rfl
    · split
      · exact Bool.and_eq_false_iff.mpr (Or.inl hl)
      · exact hl
      · cases lb with
        | nil => rfl
        | cons b rest =>
          obtain ⟨v, pm, rfl⟩ := h b (List.mem_cons_self ..)
          exact hf
      · rfl

theorem Fixed.loadHidesAddr_of_allBits {fx : BlockId → Option Fixed} {t : Ty} {bs : List Byte}
    (h : Bytes.AllBits bs) : Fixed.loadHidesAddr fx t bs = false := by
  unfold Fixed.loadHidesAddr
  split
  · unfold Fixed.ptrHidesAddr
    rw [Bool.and_eq_false_iff]; right
    rw [List.any_eq_false]; intro b hb; obtain ⟨v, pm, rfl⟩ := h b hb; simp
  rw [List.any_eq_false]
  rintro ⟨o, lt⟩ -
  simpa using Fixed.leafHidesAddr_of_allBits (fx := fx) (lt := lt) (h.slice o lt.storeSize)

/-- **Data bytes need no refusal**, at any type. -/
theorem Fixed.loadRefusal_of_allBits {fx : BlockId → Option Fixed} {t : Ty} {bs : List Byte}
    (h : Bytes.AllBits bs) : Fixed.loadRefusal fx t bs = none := by
  simp [Fixed.loadRefusal, Bytes.unspecHit_of_allBits h, Fixed.loadHidesAddr_of_allBits h]

theorem Ty.leaves_int (w off : Nat) : Ty.leaves (.int w) off = [(off, .int w)] := by
  simp [Ty.leaves]

theorem Ty.leaves_ptr (as : AddrSpace) (off : Nat) : Ty.leaves (.ptr as) off = [(off, .ptr as)] := by
  simp [Ty.leaves]

/-- **No leaf needs a refusal, so the load needs none** (`Fixed.loadRefusal` leaf by leaf). -/
theorem Fixed.loadRefusal_of_leaves {fx : BlockId → Option Fixed} {t : Ty} {bs : List Byte}
    (ht : ∀ as, t ≠ .ptr as) (h : ∀ ol ∈ Ty.leaves t 0,
      Bytes.leafUnspec ol.2 ((bs.drop ol.1).take ol.2.storeSize) = false ∧
        Fixed.leafHidesAddr fx ol.2 ((bs.drop ol.1).take ol.2.storeSize) = false) :
    Fixed.loadRefusal fx t bs = none := by
  have h1 : Bytes.unspecHit t bs = false := by
    unfold Bytes.unspecHit; rw [List.any_eq_false]; rintro ⟨o, lt⟩ hm; simp [(h _ hm).1]
  have h2 : Fixed.loadHidesAddr fx t bs = false := by
    unfold Fixed.loadHidesAddr
    split
    · exact absurd rfl (ht _)
    rw [List.any_eq_false]; rintro ⟨o, lt⟩ hm; simp [(h _ hm).2]
  simp [Fixed.loadRefusal, h1, h2]

/-- **An integer load whose answer is defined needs no refusal**: each byte it read is data without
poison, or a pointer fragment whose address byte the model gives (`Fixed.resolveByte`), never an
unspecified byte (which `decode` reads as poison). -/
theorem Fixed.loadRefusal_int_of_val {fx : BlockId → Option Fixed} {w : Nat} {bs : List Byte}
    {x : BitVec w} (h : PVal.decode w (bs.map (Fixed.resolveByte fx)) = .val x) :
    Fixed.loadRefusal fx (.int w) bs = none := by
  obtain ⟨v, hv⟩ : ∃ v, Bytes.raw (bs.map (Fixed.resolveByte fx)) = some (v, 0) := by
    cases hr : Bytes.raw (bs.map (Fixed.resolveByte fx)) with
    | none => rw [PVal.decode_of_raw_none hr] at h; cases h
    | some r =>
      obtain ⟨v, m⟩ := r
      by_cases hm : m = 0
      · exact ⟨v, by rw [hm]⟩
      · rw [PVal.decode_of_raw hr hm] at h; cases h
  have hb : ∀ b ∈ bs, (∃ y, b = .bits y 0) ∨
      (∃ p i as, b = .frag p i as ∧ Fixed.resolveByte fx b ≠ Byte.poison) := by
    intro b hb'
    obtain ⟨y, hy⟩ := Bytes.raw_zero_mem hv _ (List.mem_map_of_mem hb')
    cases b with
    | bits u pm =>
      simp only [Fixed.resolveByte] at hy
      exact Or.inl ⟨y, hy⟩
    | frag p i as =>
      refine Or.inr ⟨p, i, as, rfl, fun he => ?_⟩
      rw [he, Byte.poison] at hy
      simp at hy
    | unspec => simp [Fixed.resolveByte] at hy
  apply Fixed.loadRefusal_of_leaves (fun _ h => by cases h)
  intro ol hm
  rw [Ty.leaves_int, List.mem_singleton] at hm
  subst hm
  dsimp only
  generalize hlbd : (bs.drop 0).take (Ty.int w).storeSize = lb
  have hlb : ∀ b ∈ lb, (∃ y, b = .bits y 0) ∨
      (∃ p i as, b = .frag p i as ∧ Fixed.resolveByte fx b ≠ Byte.poison) :=
    fun b h' => hb b (List.mem_of_mem_drop (List.mem_of_mem_take (hlbd ▸ h')))
  have hu : lb.any Byte.isUnspec = false := by
    rw [List.any_eq_false]; intro b h'
    rcases hlb b h' with ⟨y, rfl⟩ | ⟨p, i, as, rfl, -⟩ <;> simp [Byte.isUnspec]
  have hl : (lb.any fun b => match b with
      | .frag .. => Fixed.resolveByte fx b == Byte.poison
      | .bits .. | .unspec => false) = false := by
    rw [List.any_eq_false]; intro b h'
    rcases hlb b h' with ⟨y, rfl⟩ | ⟨p, i, as, rfl, hne⟩
    · simp
    · simpa using hne
  refine ⟨by simp [Bytes.leafUnspec, hu], ?_⟩
  unfold Fixed.leafHidesAddr
  dsimp only
  split
  · rfl
  · exact Bool.and_eq_false_iff.mpr (Or.inl hl)

/-- **One pointer's eight fragments, read at its space, need no refusal.** -/
theorem Fixed.loadRefusal_frags (fx : BlockId → Option Fixed) (p : Ptr) (as : AddrSpace) :
    Fixed.loadRefusal fx (.ptr as) (p.frags as) = none := by
  have hu : Bytes.unspecHit (.ptr as) (p.frags as) = false := by
    rw [Ptr.frags_eq]; simp [Bytes.unspecHit, Ty.leaves, Bytes.leafUnspec, Byte.isUnspec]
  simp [Fixed.loadRefusal, hu, Fixed.loadHidesAddr, Fixed.ptrHidesAddr]

/-- `Fixed.resolveByte` gives no fragment: a fragment's address byte or poison, any other byte as
it is. -/
theorem Fixed.resolveByte_ne_frag (fx : BlockId → Option Fixed) (b : Byte) (p : Ptr) (i : Fin 8)
    (s : AddrSpace) : Fixed.resolveByte fx b ≠ .frag p i s := by
  cases b with
  | frag q k a =>
    simp only [Fixed.resolveByte]
    split
    · simp [Byte.poison]
    · split <;> simp [Byte.ofBits, Byte.poison]
  | bits => simp [Fixed.resolveByte]
  | unspec => simp [Fixed.resolveByte]

/-- The bytes a pointer load reads in place of fragments that are not one pointer's in order hold
no fragment (`loadBytesBy`): each is an address byte, poison or the byte itself. -/
theorem Fixed.mem_ptrMap_ne_frag {fx : BlockId → Option Fixed} {bs : List Byte} {p : Ptr}
    {i : Fin 8} {s : AddrSpace} :
    Byte.frag p i s ∉
      bs.map fun b => if b.argFrag then Byte.poison else Fixed.resolveByte fx b := by
  intro hm
  obtain ⟨b, -, hb⟩ := List.mem_map.mp hm
  split at hb
  · exact absurd hb (by simp [Byte.poison])
  · exact Fixed.resolveByte_ne_frag fx b p i s hb

/-- **A pointer load from bytes that are not one pointer's in order** decodes the data its bytes
give (`loadBytesBy`, then `PPtr.decode`'s data arm): an address without provenance, or poison. -/
theorem Fixed.decode_ptrLoad {fx : BlockId → Option Fixed} {as : AddrSpace} {bs : List Byte}
    (hi : ¬ Bytes.ptrInOrder as bs = true) :
    PPtr.decode (loadBytesBy (Fixed.resolveByte fx) (.ptr as) bs) as =
      match Bytes.raw
          (bs.map fun b => if b.argFrag then Byte.poison else Fixed.resolveByte fx b) with
      | some (a, 0) => .noprov (BitVec.ofNat 64 a)
      | _ => .poison := by
  simp only [loadBytesBy, hi, Bool.false_eq_true, ↓reduceIte]
  unfold PPtr.decode
  split
  · rename_i p i s rest he
    have hm : Byte.frag p i s ∈ bs.map fun b =>
        if b.argFrag then Byte.poison else Fixed.resolveByte fx b := by
      rw [he]; exact List.mem_cons_self ..
    exact absurd hm Fixed.mem_ptrMap_ne_frag
  · rfl

/-- **A pointer load that gives a pointer with provenance read one pointer's fragments in
order.** -/
theorem Fixed.ptrInOrder_of_decode_val {fx : BlockId → Option Fixed} {as : AddrSpace}
    {bs : List Byte} {p : Ptr}
    (h : PPtr.decode (loadBytesBy (Fixed.resolveByte fx) (.ptr as) bs) as = .val p) :
    Bytes.ptrInOrder as bs = true := by
  by_cases hi : Bytes.ptrInOrder as bs = true
  · exact hi
  · rw [Fixed.decode_ptrLoad hi] at h
    split at h <;> cases h

/-- **A pointer load that is not poison, from bytes not one pointer's in order, read each byte as
data without poison** (`loadBytesBy`): a fragment as its address byte, of a pointer based on no
parameter. -/
theorem Fixed.ptrLoad_bits {fx : BlockId → Option Fixed} {as : AddrSpace} {bs : List Byte}
    (hi : ¬ Bytes.ptrInOrder as bs = true)
    (h : PPtr.decode (loadBytesBy (Fixed.resolveByte fx) (.ptr as) bs) as ≠ .poison) :
    ∀ b ∈ bs, ∃ y,
      (if b.argFrag then Byte.poison else Fixed.resolveByte fx b) = .bits y 0 := by
  rw [Fixed.decode_ptrLoad hi] at h
  split at h
  · rename_i a hr
    intro b hb
    exact Bytes.raw_zero_mem hr _ (List.mem_map_of_mem hb)
  · exact absurd rfl h

/-- **A pointer load whose answer is not poison needs no refusal**: it read one pointer's eight
fragments at its space, or bytes each of which is data without poison or a fragment whose address
byte the model gives, of a pointer based on no parameter (`loadBytesBy`, `PPtr.decode`). -/
theorem Fixed.loadRefusal_ptr {fx : BlockId → Option Fixed} {as : AddrSpace} {bs : List Byte}
    (h : PPtr.decode (loadBytesBy (Fixed.resolveByte fx) (.ptr as) bs) as ≠ .poison) :
    Fixed.loadRefusal fx (.ptr as) bs = none := by
  by_cases hi : Bytes.ptrInOrder as bs = true
  · obtain ⟨p, rfl⟩ := Bytes.ptrInOrder_iff.mp hi
    exact Fixed.loadRefusal_frags fx p as
  simp only [loadBytesBy, hi, Bool.false_eq_true, ↓reduceIte] at h
  -- The mapped bytes hold no fragment, so they decode as data without poison.
  obtain ⟨a, hr⟩ : ∃ a, Bytes.raw (bs.map fun b =>
      if b.argFrag then Byte.poison else Fixed.resolveByte fx b) = some (a, 0) := by
    unfold PPtr.decode at h
    split at h
    · rename_i p i s rest he
      exfalso
      have hm : Byte.frag p i s ∈ bs.map fun b =>
          if b.argFrag then Byte.poison else Fixed.resolveByte fx b := by
        rw [he]; exact List.mem_cons_self ..
      obtain ⟨b, -, hb⟩ := List.mem_map.mp hm
      split at hb
      · exact absurd hb (by simp [Byte.poison])
      · exact Fixed.resolveByte_ne_frag fx b p i s hb
    · split at h
      · exact ⟨_, ‹_›⟩
      · exact absurd rfl h
  have hd : ∀ b ∈ bs, (∃ y, b = .bits y 0) ∨
      (b.argFrag = false ∧ (b matches .frag ..) ∧ Fixed.resolveByte fx b ≠ Byte.poison) := by
    intro b hb
    obtain ⟨y, hy⟩ := Bytes.raw_zero_mem hr _ (List.mem_map_of_mem hb)
    cases b with
    | bits u pm =>
      simp only [Byte.argFrag, Fixed.resolveByte, Bool.false_eq_true, ↓reduceIte] at hy
      exact .inl ⟨y, hy⟩
    | frag p i s =>
      by_cases ha : (Byte.frag p i s).argFrag = true
      · simp [ha, Byte.poison] at hy
      · refine .inr ⟨by simpa using ha, rfl, fun he => ?_⟩
        simp only [ha, Bool.false_eq_true, ↓reduceIte, he, Byte.poison] at hy
        simp at hy
    | unspec => simp [Byte.argFrag, Fixed.resolveByte] at hy
  have hu : Bytes.unspecHit (.ptr as) bs = false := by
    simp only [Bytes.unspecHit, Ty.leaves, List.any_cons, List.any_nil, Bool.or_false,
      Bytes.leafUnspec, Bool.and_eq_false_iff]
    left
    rw [List.any_eq_false]
    intro b hb
    rcases hd b (List.mem_of_mem_drop (List.mem_of_mem_take hb)) with ⟨y, rfl⟩ | ⟨-, hf, -⟩
    · simp [Byte.isUnspec]
    · cases b <;> simp_all [Byte.isUnspec]
  have hh : Fixed.loadHidesAddr fx (.ptr as) bs = false := by
    simp only [Fixed.loadHidesAddr, Fixed.ptrHidesAddr, Bool.and_eq_false_iff]
    right
    rw [List.any_eq_false]
    intro b hb
    rcases hd b hb with ⟨y, rfl⟩ | ⟨ha, hf, hne⟩
    · simp
    · cases b with
      | frag p i s => simpa [ha] using hne
      | _ => simp at hf
  simp [Fixed.loadRefusal, hu, hh]

namespace Mem

/-- What a successful `load` through a defined pointer checked and read. -/
theorem load_ok_inv {m : Mem} {t : Ty} {q : Ptr} {a : Nat} {v : Val}
    (h : m.load t (.val q) a = .ok v) :
    t.storable = true ∧ ∃ k, m.check q t.storeSize a .read = .ok k ∧
      v = decode t (m.loadBytes t (m.bytesOf k q t.storeSize)) := by
  unfold load at h
  cases ht : t.storable <;> cases hc : m.check q t.storeSize a .read <;>
    simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- **A defined integer answer of `load` is `loadU`'s**: a leaf whose value is defined read no
unspecified byte and no address bits the model does not give (`Fixed.loadRefusal_int_of_val`). So
facts on `load` (the memory laws, the arrays of integers) reach the VCs of the load the semantics
runs. -/
theorem loadU_of_load_int {m : Mem} {w : Nat} {p : PPtr} {a : Nat} {x : BitVec w}
    (h : m.load (.int w) p a = .ok (.int w (.val x))) : m.loadU (.int w) p a = .ok (.int w (.val x)) := by
  cases p with
  | noprov _ => exact h
  | poison => exact h
  | val q =>
    obtain ⟨ht, k, hc, hv⟩ := load_ok_inv h
    have hR : Fixed.loadRefusal m.fixedOf (.int w) (m.bytesOf k q (Ty.int w).storeSize) = none := by
      simp only [decode, Val.int.injEq, heq_eq_eq, true_and] at hv
      exact Fixed.loadRefusal_int_of_val hv.symm
    rw [loadU_eq_load ht hc hR, h]

/-- **A pointer answer of `load` that is not poison is `loadU`'s** (`Fixed.loadRefusal_ptr`). -/
theorem loadU_of_load_ptr {m : Mem} {as : AddrSpace} {p : PPtr} {a : Nat} {r : PPtr}
    (h : m.load (.ptr as) p a = .ok (.ptr r)) (hr : r ≠ .poison) :
    m.loadU (.ptr as) p a = .ok (.ptr r) := by
  cases p with
  | noprov _ => exact h
  | poison => exact h
  | val q =>
    obtain ⟨ht, k, hc, hv⟩ := load_ok_inv h
    have hR : Fixed.loadRefusal m.fixedOf (.ptr as) (m.bytesOf k q (Ty.ptr as).storeSize) = none := by
      simp only [decode, Val.ptr.injEq] at hv
      exact Fixed.loadRefusal_ptr fun he => hr (hv.trans he)
    rw [loadU_eq_load ht hc hR, h]

end Mem

end LLVM2Lean.IR
