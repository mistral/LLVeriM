import FVM.Core.Memory.Model

/-!
# Resources, separation and the view over any memory model

The resources and assertions of the separation logic (docs: memory layer, "Separation over any
memory model"). This module holds:

1. Permissions `Perm`: fractions in `(0, 1]`, `Perm.full = 1`.
2. Fragments `Frag K V := K → Option (Perm × V)` with the pointwise composition relation
   `Frag.Join` (permissions add, values agree), which is commutative, associative and has the
   empty fragment as unit (`Frag.Join.comm`, `Frag.Join.assoc`, `Frag.Join.emp_left_iff`); a full
   entry excludes any other (`EJoin.full_excl`), and two entries have at most one composite
   (`EJoin.unique`) (docs: memory layer, "Permissions and resources").
3. Resources `Res` (cells and records), two of which have at most one composite
   (`Res.Join.unique`), and assertions `MProp` with `∗`, commutative and associative with unit
   `MProp.emp` (`MProp.sep_comm`, `MProp.sep_assoc`, `MProp.emp_sep`, `MProp.sep_emp`); as
   instances of `Std.Associative` and `Std.Commutative`, so that `ac_rfl` rearranges a separating
   conjunction.
4. The view `view m`: full permission on every existing cell and record of `m`, the whole memory
   owned in full. The context `c` and an owned part `b` compose to it, `InView c b m`
   (`Res.Join c b (view m)`), and `b` reads the state's values (`Res.cell_of_join`,
   `Res.info_of_join`); a resource that some context completes to the view is a part of it,
   `ViewPart a m`. Both parts of a part are parts (`ViewPart.split`, `ViewPart.of_join`), so
   entailments on the parts of the view combine across `∗` (`sep_conv`). Ownership (`own`,
   `ProgBare`), guarded locality and frame preservation (`Bridge`) are stated through `InView` and
   `ViewPart`, so a finer view changes these definitions and the lemmas about them only (docs:
   memory layer, "The view and its parts").
5. Coverage `Covers b f`: `b` holds the read footprint at some permission and the write footprint in
   full. The new owned part after a step, `Res.after b m m'`: `b` re-read in `m'`, plus the created
   cells and records at full permission (docs: memory layer, "Coverage and the new owned part").
   `Bridge` builds on two facts: `Frag.join_after_join` (`after` distributes over a composition,
   for one kind of item; hence frame preservation) and `Frag.after_congr` (the new owned part
   depends only on the effects; hence `transport` and `LocalG.of_rep`). `Frag.after_some`,
   `Frag.after_none_some`, `Frag.after_none_none` compute the new owned part item by item.
   Coverage is monotone: a part that covers a footprint makes the whole cover it
   (`Covers.of_join`).
6. Points-to assertions: one cell `cellPt`, one record `recPt`, and the cells of a set `ownPt`
   (`cellPt_eq_ownPt`: one cell is the singleton case); owning two disjoint sets apart is owning
   their union (`ownPt_union`), and two half owners of the same cells or record, with the same
   values, are one full owner (`ownPt_halves`, `recPt_halves`).
7. More separation facts: monotonicity on either side (`sep_mono`, `MProp.sep_mono_l`), swapping
   and rearranging the sides (`MProp.sep_swap`, `MProp.sep_ac`), an existential out of the left
   side (`MProp.sep_exists_l`); the separating conjunction over a list, `MProp.sepAll`, with its
   lemmas and `sepAll_conv`.

The global part never enters a resource: global facts are stated on `glob` and travel through
`GRel` and the requests' modifies relations (`Bridge`).

The resource algebra is fixed: one fractional permission per cell and per record, with agreement
on the value (docs: memory layer, "The fixed resource algebra"). Finer ownership is not expressible
here and would need a view specific to the model. A read that also writes metadata of the item it
reads (a tag, a mark that the item's address was exposed) must put that metadata in the write
footprint, so its owner needs full permission; a tag shared by several cells makes every store to
one of them write the tag, so the owner of one cell needs all of them.

**Credits.** The separating conjunction and its unit come from separation logic (O'Hearn, Reynolds
and Yang, 2001; Reynolds, 2002); fractional permissions, which add up to at most the full one, from
Boyland (2003), with the agreement on the value of separation logic's permission accounting
(Bornat et al., 2005) (docs: credits, "The memory layer").
-/

namespace FVM.Memory

/-! ## Permissions -/

/-- A fractional permission in `(0, 1]`. -/
structure Perm where
  /-- the fraction held -/
  val : Rat
  /-- a permission is never empty: holding nothing is holding no entry -/
  pos : 0 < val
  /-- at most the full permission: permissions add up to at most `1` (`EJoin`), so a full one
  excludes every other holder -/
  le_one : val ≤ 1

namespace Perm

theorem ext {p q : Perm} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

/-- The full permission: write access, excludes any other holder. -/
def full : Perm := ⟨1, by decide, by decide⟩

/-- Half permission, for read-only sharing. -/
def half : Perm := ⟨1 / 2, by grind, by grind⟩

/-- Two halves make the full permission. -/
theorem half_add_half : full.val = half.val + half.val := by
  show (1 : Rat) = 1 / 2 + 1 / 2
  grind

end Perm

/-! ## Fragment entries and their composition -/

/-- `EJoin a b r`: the entries `a` and `b` compose to `r`; permissions add up (to at most 1) and
values agree. -/
def EJoin {V : Type} : Option (Perm × V) → Option (Perm × V) → Option (Perm × V) → Prop
  | none, e, r => r = e
  | some a, none, r => r = some a
  | some (p, v), some (q, w), r => w = v ∧ ∃ s : Perm, s.val = p.val + q.val ∧ r = some (s, v)

/-- An entry held at the full permission: its holder may write the item, and no other holder
exists (`EJoin.full_excl`). -/
def Full {V : Type} (e : Option (Perm × V)) : Prop := ∃ v, e = some (Perm.full, v)

namespace EJoin

variable {V : Type}

theorem none_left {e r : Option (Perm × V)} : EJoin none e r ↔ r = e := Iff.rfl

theorem none_right {e r : Option (Perm × V)} : EJoin e none r ↔ r = e := by
  cases e <;> exact Iff.rfl

theorem comm {a b r : Option (Perm × V)} (h : EJoin a b r) : EJoin b a r := by
  match a, b, h with
  | none, none, h => exact h
  | none, some _, h => exact h
  | some _, none, h => exact h
  | some (p, v), some (q, w), ⟨hw, s, hs, hr⟩ =>
    subst hw
    exact ⟨rfl, s, by rw [hs, Rat.add_comm], hr⟩

/-- Composition is a function: two composites of the same entries are equal. -/
theorem unique {a b r r' : Option (Perm × V)} (h : EJoin a b r) (h' : EJoin a b r') : r = r' := by
  match a, b, h, h' with
  | none, _, h, h' => exact h.trans h'.symm
  | some _, none, h, h' => exact h.trans h'.symm
  | some (_, _), some (_, _), ⟨_, s, hs, h⟩, ⟨_, s', hs', h'⟩ =>
    rw [h, h', Perm.ext (hs.trans hs'.symm)]

theorem assoc {a b c ab r : Option (Perm × V)} (h₁ : EJoin a b ab) (h₂ : EJoin ab c r) :
    ∃ bc, EJoin b c bc ∧ EJoin a bc r := by
  match a, b, h₁ with
  | none, b, h₁ => cases h₁; exact ⟨r, h₂, rfl⟩
  | some a, none, h₁ => cases h₁; exact ⟨c, (none_left).2 rfl, h₂⟩
  | some (p, v), some (q, w), ⟨hw, s, hs, hab⟩ =>
    subst hw; subst hab
    match c, h₂ with
    | none, h₂ => exact ⟨some (q, _), (none_right).2 rfl, ⟨rfl, s, hs, h₂⟩⟩
    | some (t, u), ⟨hu, s₂, hs₂, hr⟩ =>
      subst hu
      have := s₂.le_one; have := p.pos; have := q.pos; have := t.pos
      have hle : q.val + t.val ≤ 1 := by grind
      exact ⟨some (⟨q.val + t.val, by grind, hle⟩, _), ⟨rfl, _, rfl, rfl⟩,
        ⟨rfl, s₂, by rw [hs₂, hs, Rat.add_assoc], hr⟩⟩

/-- A full entry excludes any other. -/
theorem full_excl {v w : V} {q : Perm} {r : Option (Perm × V)}
    (h : EJoin (some (Perm.full, v)) (some (q, w)) r) : False := by
  obtain ⟨-, s, hs, -⟩ := h
  have := s.le_one; have := q.pos
  simp only [Perm.full] at hs
  grind

/-- An entry that composes with a full entry is empty. -/
theorem left_none_of_full {c : Option (Perm × V)} {v : V} {r : Option (Perm × V)}
    (h : EJoin c (some (Perm.full, v)) r) : c = none := by
  cases c with
  | none => rfl
  | some a => obtain ⟨p, w⟩ := a; exact (full_excl h.comm).elim

/-- A composite of a present entry is present, with that entry's value. -/
theorem val_right {c : Option (Perm × V)} {p : Perm} {x : V} {r : Option (Perm × V)}
    (h : EJoin c (some (p, x)) r) : ∃ s, r = some (s, x) := by
  cases c with
  | none => exact ⟨p, h⟩
  | some a => obtain ⟨q, w⟩ := a; obtain ⟨hw, s, -, hr⟩ := h; subst hw; exact ⟨s, hr⟩

/-- **Half + half = full**, at any value. -/
theorem half_half {v : V} :
    EJoin (some (Perm.half, v)) (some (Perm.half, v)) (some (Perm.full, v)) :=
  ⟨rfl, Perm.full, Perm.half_add_half, rfl⟩

end EJoin

/-! ## Fragments -/

/-- A fragment: partial map from items to a permission and a value. -/
def Frag (K V : Type) : Type := K → Option (Perm × V)

namespace Frag

variable {K V : Type}

/-- The fragment that holds no item: the unit of `Join` (`Join.emp_left_iff`). -/
def emp : Frag K V := fun _ => none

/-- `Join a b r`: the fragments `a` and `b` compose to `r`, item by item (`EJoin`): permissions
add up, values agree. -/
def Join (a b r : Frag K V) : Prop := ∀ k, EJoin (a k) (b k) (r k)

/-- The full view of an observer: full permission on every present item. -/
def view (o : K → Option V) : Frag K V := fun k => (o k).map (Perm.full, ·)

/-- The owned part after a step from observer `o` to `o'`: owned items re-read in `o'` at their
permission, items absent in `o` and present in `o'` (created) owned in full, nothing else. -/
def after (a : Frag K V) (o o' : K → Option V) : Frag K V := fun k =>
  match a k with
  | some (p, _) => (o' k).map (p, ·)
  | none =>
    match o k with
    | none => (o' k).map (Perm.full, ·)
    | some _ => none

/-- `after` at an owned item: re-read at the same permission. -/
theorem after_some {a : Frag K V} {o o' : K → Option V} {k : K} {p : Perm} {x : V}
    (h : a k = some (p, x)) : a.after o o' k = (o' k).map (p, ·) := by
  simp only [after, h]

/-- `after` at an unowned item that existed: nothing. -/
theorem after_none_some {a : Frag K V} {o o' : K → Option V} {k : K} {x : V}
    (h : a k = none) (ho : o k = some x) : a.after o o' k = none := by
  simp only [after, h, ho]

/-- `after` at an unowned item that did not exist: owned in full if created. -/
theorem after_none_none {a : Frag K V} {o o' : K → Option V} {k : K}
    (h : a k = none) (ho : o k = none) : a.after o o' k = (o' k).map (Perm.full, ·) := by
  simp only [after, h, ho]

theorem Join.comm {a b r : Frag K V} (h : Join a b r) : Join b a r := fun k => (h k).comm

theorem Join.assoc {a b c ab r : Frag K V} (h₁ : Join a b ab) (h₂ : Join ab c r) :
    ∃ bc, Join b c bc ∧ Join a bc r := by
  have := fun k => EJoin.assoc (h₁ k) (h₂ k)
  exact ⟨fun k => (this k).choose, fun k => (this k).choose_spec.1,
    fun k => (this k).choose_spec.2⟩

theorem Join.emp_left_iff {a r : Frag K V} : Join emp a r ↔ r = a :=
  ⟨fun h => funext fun k => h k, fun h k => by subst h; rfl⟩

/-- An owned entry reads the observer's value. -/
theorem val_of_join {c a : Frag K V} {o : K → Option V} (h : Join c a (view o)) {k : K}
    {p : Perm} {x : V} (ha : a k = some (p, x)) : o k = some x := by
  have hk := h k
  rw [ha] at hk
  obtain ⟨s, hs⟩ := hk.val_right
  simp only [view] at hs
  cases ho : o k with
  | none => rw [ho] at hs; cases hs
  | some y => rw [ho] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
              rw [hs.2]

/-- The context holds nothing where the owned part is full. -/
theorem frame_none_of_full {c a : Frag K V} {o : K → Option V} (h : Join c a (view o)) {k : K}
    (hf : Full (a k)) : c k = none := by
  obtain ⟨v, hv⟩ := hf
  have hk := h k; rw [hv] at hk; exact hk.left_none_of_full

/-- The context holds nothing where the observer has nothing. -/
theorem frame_none_of_absent {c a : Frag K V} {o : K → Option V} (h : Join c a (view o)) {k : K}
    (ho : o k = none) : c k = none := by
  have hk := h k
  simp only [view, ho, Option.map_none] at hk
  cases hc : c k with
  | none => rfl
  | some e => rw [hc] at hk; cases ha : a k with
    | none => rw [ha] at hk; cases hk
    | some e' => rw [ha] at hk; obtain ⟨p, x⟩ := e; obtain ⟨q, y⟩ := e'
                 obtain ⟨-, _, -, h'⟩ := hk; cases h'

/-- A step that changes nothing leaves an owned part as it is. -/
theorem after_self {c a : Frag K V} {o : K → Option V} (hj : Join c a (view o)) :
    a.after o o = a := by
  funext k
  cases ha : a k with
  | some e => obtain ⟨p, x⟩ := e; rw [after_some ha, val_of_join hj ha]; rfl
  | none =>
    cases ho : o k with
    | none => rw [after_none_none ha ho, ho]; rfl
    | some x => exact after_none_some ha ho

/-- **The new owned part depends only on the effects.** Two steps (`o₁ → o₁'`, `o₂ → o₂'`)
whose pre-observers agree with `a`'s values, that keep unwritten present items, agree on the
written items, and create the same items with the same values, give the same new owned part. -/
theorem after_congr {a : Frag K V} {o₁ o₁' o₂ o₂' : K → Option V} {W : K → Prop}
    (hv₁ : ∀ k p x, a k = some (p, x) → o₁ k = some x)
    (hv₂ : ∀ k p x, a k = some (p, x) → o₂ k = some x)
    (hun₁ : ∀ k, ¬ W k → (o₁ k).isSome → o₁' k = o₁ k)
    (hun₂ : ∀ k, ¬ W k → (o₂ k).isSome → o₂' k = o₂ k)
    (hw : ∀ k, W k → o₁' k = o₂' k)
    (hc₁ : ∀ k, o₁ k = none → (o₁' k).isSome → o₂ k = none ∧ o₂' k = o₁' k)
    (hc₂ : ∀ k, o₂ k = none → (o₂' k).isSome → o₁ k = none ∧ o₁' k = o₂' k) :
    a.after o₁ o₁' = a.after o₂ o₂' := by
  funext k
  simp only [after]
  cases ha : a k with
  | some e =>
    obtain ⟨p, x⟩ := e
    by_cases hW : W k
    · rw [hw k hW]
    · have h₁ := hv₁ k p x ha; have h₂ := hv₂ k p x ha
      rw [hun₁ k hW (by rw [h₁]; rfl), hun₂ k hW (by rw [h₂]; rfl), h₁, h₂]
  | none =>
    cases h₁ : o₁ k with
    | none =>
      cases h₂ : o₂ k with
      | none =>
        cases h₁' : o₁' k with
        | some y => rw [(hc₁ k h₁ (by rw [h₁']; rfl)).2, h₁']
        | none =>
          cases h₂' : o₂' k with
          | none => rfl
          | some y => have := (hc₂ k h₂ (by rw [h₂']; rfl)).2; rw [h₁', h₂'] at this; cases this
      | some y =>
        cases h₁' : o₁' k with
        | none => rfl
        | some z => have := (hc₁ k h₁ (by rw [h₁']; rfl)).1; rw [h₂] at this; cases this
    | some x =>
      cases h₂ : o₂ k with
      | some y => rfl
      | none =>
        cases h₂' : o₂' k with
        | none => rfl
        | some z => have := (hc₂ k h₂ (by rw [h₂']; rfl)).1; rw [h₁] at this; cases this

/-- The full view, after a step, is the full view of the new observer. -/
theorem after_view {o o' : K → Option V} : (view o).after o o' = view o' := by
  funext k
  cases ho : o k with
  | none => rw [after_none_none (by simp [view, ho]) ho]; rfl
  | some x => rw [after_some (show view o k = some (Perm.full, x) by simp [view, ho])]; rfl

/-- **`after` distributes over composition.** If `r = c · a` is part of the view (context `d`),
`a` is full on the written items `W` and the step keeps present unwritten items, then
`r.after = c · a.after`: the part `c` is kept as it is, and the created items go to `a`. With
`r := view o` (and `d` empty), `r.after o o' = view o'` (`after_view`): frame preservation for one
kind of item. -/
theorem join_after_join {c a r d : Frag K V} {o o' : K → Option V} {W : K → Prop}
    (hj : Join c a r) (hr : Join d r (view o)) (hcov : ∀ k, W k → Full (a k))
    (hun : ∀ k, ¬ W k → (o k).isSome → o' k = o k) :
    Join c (a.after o o') (r.after o o') := by
  intro k
  have hk := hj k
  cases ha : a k with
  | some e =>
    obtain ⟨p, x⟩ := e
    rw [ha] at hk
    obtain ⟨s, hs⟩ := hk.val_right
    have hox : o k = some x := val_of_join hr hs
    rw [after_some ha, after_some hs]
    by_cases hw : W k
    · obtain ⟨v, hv⟩ := hcov k hw
      rw [ha] at hv; cases hv
      have hc : c k = none := hk.left_none_of_full
      rw [hc] at hk ⊢
      have hs' : r k = some (Perm.full, x) := hk
      rw [hs] at hs'; cases hs'; rfl
    · have ho' : o' k = o k := hun k hw (by rw [hox]; rfl)
      rw [ho', hox]; rw [hs] at hk; exact hk
  | none =>
    rw [ha] at hk
    have hrc : r k = c k := EJoin.none_right.1 hk
    cases hc : c k with
    | none =>
      rw [hc] at hrc
      show EJoin none _ _
      simp only [after, ha, hrc]; rfl
    | some e =>
      obtain ⟨q, y⟩ := e
      rw [hc] at hrc
      have hoy : o k = some y := val_of_join hr hrc
      have hw : ¬ W k := fun hw => by obtain ⟨v, hv⟩ := hcov k hw; rw [ha] at hv; cases hv
      have ho' : o' k = o k := hun k hw (by rw [hoy]; rfl)
      rw [after_none_some ha hoy, after_some hrc, ho', hoy]
      exact EJoin.none_right.2 rfl

end Frag

/-! ## Resources and assertions -/

/-- A resource: owned cells and owned records, each at a permission with a value. The global
part is never owned. -/
structure Res (Blk Loc Cell Info : Type) where
  /-- the owned cells, each at a permission with its value -/
  cells : Frag Loc Cell
  /-- the owned block records, each at a permission with its value -/
  recs : Frag Blk Info

namespace Res

variable {Blk Loc Cell Info : Type}

/-- The resource that owns nothing: no cell and no record. -/
def emp : Res Blk Loc Cell Info := ⟨Frag.emp, Frag.emp⟩

/-- `Join a b r`: the resources `a` and `b` compose to `r`, on the cells and on the records
separately (`Frag.Join`). -/
def Join (a b r : Res Blk Loc Cell Info) : Prop :=
  Frag.Join a.cells b.cells r.cells ∧ Frag.Join a.recs b.recs r.recs

theorem Join.comm {a b r : Res Blk Loc Cell Info} (h : Join a b r) : Join b a r :=
  ⟨h.1.comm, h.2.comm⟩

theorem Join.assoc {a b c ab r : Res Blk Loc Cell Info} (h₁ : Join a b ab) (h₂ : Join ab c r) :
    ∃ bc, Join b c bc ∧ Join a bc r := by
  obtain ⟨x, hx₁, hx₂⟩ := Frag.Join.assoc h₁.1 h₂.1
  obtain ⟨y, hy₁, hy₂⟩ := Frag.Join.assoc h₁.2 h₂.2
  exact ⟨⟨x, y⟩, ⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩

/-- Composition is a function: two composites of the same resources are equal. -/
theorem Join.unique {a b r r' : Res Blk Loc Cell Info} (h : Join a b r) (h' : Join a b r') :
    r = r' := by
  obtain ⟨c, rs⟩ := r
  obtain ⟨c', rs'⟩ := r'
  have e1 : c = c' := funext fun l => EJoin.unique (h.1 l) (h'.1 l)
  have e2 : rs = rs' := funext fun k => EJoin.unique (h.2 k) (h'.2 k)
  rw [e1, e2]

theorem Join.emp_left_iff {a r : Res Blk Loc Cell Info} : Join emp a r ↔ r = a := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have := Frag.Join.emp_left_iff.1 h₁; have := Frag.Join.emp_left_iff.1 h₂
    cases r; cases a; simp_all
  · rintro rfl; exact ⟨Frag.Join.emp_left_iff.2 rfl, Frag.Join.emp_left_iff.2 rfl⟩

end Res

/-- An assertion on owned memory: a predicate on resources, read as the set of resources that
satisfy it. -/
abbrev MProp (Blk Loc Cell Info : Type) : Type := Res Blk Loc Cell Info → Prop

namespace MProp

variable {Blk Loc Cell Info : Type}

/-- The separating conjunction `P ∗ Q`: the resource splits into two parts that compose to it
(`Res.Join`), one satisfying `P` and the other `Q`. -/
def sep (P Q : MProp Blk Loc Cell Info) : MProp Blk Loc Cell Info :=
  fun r => ∃ a b, Res.Join a b r ∧ P a ∧ Q b

/-- The assertion that owns nothing, the unit of `∗` (`emp_sep`, `sep_emp`). -/
def emp : MProp Blk Loc Cell Info := fun r => r = Res.emp

/-- Ownership of one cell `l` at permission `p` with value `v`, and nothing else. -/
def cellPt (l : Loc) (p : Perm) (v : Cell) : MProp Blk Loc Cell Info := fun r =>
  r.cells l = some (p, v) ∧ (∀ k, k ≠ l → r.cells k = none) ∧ ∀ b, r.recs b = none

/-- Ownership of one record `b` at permission `p` with value `i`, and nothing else. -/
def recPt (b : Blk) (p : Perm) (i : Info) : MProp Blk Loc Cell Info := fun r =>
  r.recs b = some (p, i) ∧ (∀ k, k ≠ b → r.recs k = none) ∧ ∀ l, r.cells l = none

@[inherit_doc] scoped infixr:65 " ∗ " => MProp.sep

theorem sep_comm (P Q : MProp Blk Loc Cell Info) : (P ∗ Q) = (Q ∗ P) := by
  funext r; apply propext
  constructor <;> rintro ⟨a, b, h, hP, hQ⟩ <;> exact ⟨b, a, h.comm, hQ, hP⟩

theorem sep_assoc (P Q R : MProp Blk Loc Cell Info) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  funext r; apply propext
  constructor
  · rintro ⟨ab, c, h₂, ⟨a, b, h₁, hP, hQ⟩, hR⟩
    obtain ⟨bc, hbc, habc⟩ := Res.Join.assoc h₁ h₂
    exact ⟨a, bc, habc, hP, b, c, hbc, hQ, hR⟩
  · rintro ⟨a, bc, h₂, hP, b, c, h₁, hQ, hR⟩
    -- reassociate the other way through commutativity
    obtain ⟨ba, hba, hcba⟩ := Res.Join.assoc h₁.comm h₂.comm
    exact ⟨ba, c, hcba.comm, ⟨a, b, hba.comm, hP, hQ⟩, hR⟩

theorem emp_sep (P : MProp Blk Loc Cell Info) : (emp ∗ P) = P := by
  funext r; apply propext
  constructor
  · rintro ⟨a, b, h, rfl, hP⟩; rwa [Res.Join.emp_left_iff.1 h]
  · intro hP; exact ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, hP⟩

/-- The unit on the right. -/
theorem sep_emp (P : MProp Blk Loc Cell Info) : (P ∗ emp) = P := by rw [sep_comm, emp_sep]

/-- The separating conjunction is associative, for `ac_rfl`. -/
instance instAssociativeSep : Std.Associative (α := MProp Blk Loc Cell Info) MProp.sep :=
  ⟨sep_assoc⟩

/-- The separating conjunction is commutative, for `ac_rfl`. -/
instance instCommutativeSep : Std.Commutative (α := MProp Blk Loc Cell Info) MProp.sep :=
  ⟨sep_comm⟩

end MProp

/-! ## The view, coverage and the new owned part, over any memory model -/

open MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-- **The view**: full permission on every existing cell and record. -/
def view (m : μ) : Res Blk Loc Cell Info := ⟨Frag.view (cell? m), Frag.view (info? m)⟩

/-- **In the view of `m`**: the context `c` and the owned part `b` compose to the view of `m`.
Every statement about an owned part of a state goes through this relation or `ViewPart`: the
facts of this module, ownership (`own`), guarded locality and frame preservation (`Bridge`). So a
finer view (one in which a fraction can be given up for good) changes these definitions and the
lemmas about them, not their users. -/
def InView (c b : Res Blk Loc Cell Info) (m : μ) : Prop := Res.Join c b (view m)

/-- **A part of the view of `m`**: a resource that some context completes to the view. -/
def ViewPart (a : Res Blk Loc Cell Info) (m : μ) : Prop := ∃ c, InView c a m

/-- **Coverage**: `b` holds every read item at some permission and every written item in full. -/
structure Covers (b : Res Blk Loc Cell Info) (f : Footprint Blk Loc) : Prop where
  /-- every cell read is held, at some permission -/
  reads : ∀ l, f.reads l → (b.cells l).isSome
  /-- every cell written is held in full -/
  wcells : ∀ l, f.wcells l → Full (b.cells l)
  /-- every record read is held, at some permission -/
  rrecs : ∀ k, f.rrecs k → (b.recs k).isSome
  /-- every record written is held in full -/
  wrecs : ∀ k, f.wrecs k → Full (b.recs k)

/-- The new owned part after a step `m → m'` (see `Frag.after`). -/
def Res.after (b : Res Blk Loc Cell Info) (m m' : μ) : Res Blk Loc Cell Info :=
  ⟨b.cells.after (cell? m) (cell? m'), b.recs.after (info? m) (info? m')⟩

/-- A step that leaves the state unchanged leaves the owned part unchanged. -/
theorem Res.after_self {b c : Res Blk Loc Cell Info} {m : μ} (h : InView c b m) :
    b.after m m = b := by
  show Res.mk _ _ = b
  rw [Frag.after_self h.1, Frag.after_self h.2]

/-- An owned cell carries the state's value. -/
theorem Res.cell_of_join {b c : Res Blk Loc Cell Info} {m : μ} (h : InView c b m)
    {l : Loc} {p : Perm} {x : Cell} (hb : b.cells l = some (p, x)) : cell? m l = some x :=
  Frag.val_of_join h.1 hb

/-- An owned record carries the state's value. -/
theorem Res.info_of_join {b c : Res Blk Loc Cell Info} {m : μ} (h : InView c b m)
    {k : Blk} {p : Perm} {x : Info} (hb : b.recs k = some (p, x)) : info? m k = some x :=
  Frag.val_of_join h.2 hb

/-- The full view, after a step, is the new full view. -/
theorem Res.after_view {m m' : μ} : (view m).after m m' = view m' := by
  show Res.mk ((Frag.view (cell? m)).after (cell? m) (cell? m'))
    ((Frag.view (info? m)).after (info? m) (info? m')) = _
  rw [Frag.after_view, Frag.after_view]; rfl

/-! ### Parts of the view -/

theorem InView.comm {c b : Res Blk Loc Cell Info} {m : μ} (h : InView c b m) : InView b c m :=
  Res.Join.comm h

theorem InView.viewPart {c b : Res Blk Loc Cell Info} {m : μ} (h : InView c b m) : ViewPart b m :=
  ⟨c, h⟩

/-- Both parts of a resource in the view are in the view. -/
theorem ViewPart.split {a b r : Res Blk Loc Cell Info} {m : μ} (hab : Res.Join a b r)
    (hr : ViewPart r m) : ViewPart a m ∧ ViewPart b m := by
  obtain ⟨d, hd⟩ := hr
  obtain ⟨bd, -, h1⟩ := Res.Join.assoc hab (InView.comm hd)
  obtain ⟨ad, -, h2⟩ := Res.Join.assoc hab.comm (InView.comm hd)
  exact ⟨⟨bd, h1.comm⟩, ⟨ad, h2.comm⟩⟩

/-- A part of a part of the view is a part of the view. -/
theorem ViewPart.of_join {a o r : Res Blk Loc Cell Info} {m : μ} (h : Res.Join a o r)
    (hr : ViewPart r m) : ViewPart a m :=
  (ViewPart.split h hr).1

open MProp in
/-- **Monotonicity of `∗` on the parts of the view**: entailments that hold of every part of the
view combine across a separating conjunction. -/
theorem sep_conv {P P' Q Q' : MProp Blk Loc Cell Info} {m : μ}
    (hP : ∀ a, ViewPart a m → P a → P' a) (hQ : ∀ a, ViewPart a m → Q a → Q' a) :
    ∀ a, ViewPart a m → (P ∗ Q) a → (P' ∗ Q') a := by
  rintro r hr ⟨a, b, hab, hPa, hQb⟩
  have := ViewPart.split hab hr
  exact ⟨a, b, hab, hP a this.1 hPa, hQ b this.2 hQb⟩

/-! ### The new owned part, item by item (observers inferred from the goal) -/

section after
variable {b : Res Blk Loc Cell Info} {m m' : μ}

theorem Res.after_cell_some {l : Loc} {p : Perm} {x : Cell} (h : b.cells l = some (p, x)) :
    (b.after m m').cells l = (cell? m' l).map (p, ·) :=
  Frag.after_some (o := cell? m) h

theorem Res.after_cell_none_some {l : Loc} {x : Cell} (h : b.cells l = none)
    (ho : cell? m l = some x) : (b.after m m').cells l = none :=
  Frag.after_none_some (o' := cell? m') h ho

theorem Res.after_cell_none_none {l : Loc} (h : b.cells l = none) (ho : cell? m l = none) :
    (b.after m m').cells l = (cell? m' l).map (Perm.full, ·) :=
  Frag.after_none_none h ho

/-- An unowned cell stays unowned across a step that does not create it. -/
theorem Res.after_cell_none {l : Loc} (h : b.cells l = none)
    (hd : (cell? m' l).isSome → (cell? m l).isSome) : (b.after m m').cells l = none := by
  cases ho : cell? m l with
  | some x => exact Res.after_cell_none_some h ho
  | none =>
    rw [Res.after_cell_none_none h ho]
    cases h' : cell? m' l with
    | none => rfl
    | some _ => rw [h', ho] at hd; exact absurd (hd rfl) (by simp)

theorem Res.after_rec_some {k : Blk} {p : Perm} {x : Info} (h : b.recs k = some (p, x)) :
    (b.after m m').recs k = (info? m' k).map (p, ·) :=
  Frag.after_some (o := info? m) h

theorem Res.after_rec_none_some {k : Blk} {x : Info} (h : b.recs k = none)
    (ho : info? m k = some x) : (b.after m m').recs k = none :=
  Frag.after_none_some (o' := info? m') h ho

theorem Res.after_rec_none_none {k : Blk} (h : b.recs k = none) (ho : info? m k = none) :
    (b.after m m').recs k = (info? m' k).map (Perm.full, ·) :=
  Frag.after_none_none h ho

/-- An unowned record stays unowned across a step that does not create it. -/
theorem Res.after_rec_none {k : Blk} (h : b.recs k = none)
    (hd : (info? m' k).isSome → (info? m k).isSome) : (b.after m m').recs k = none := by
  cases ho : info? m k with
  | some x => exact Res.after_rec_none_some h ho
  | none =>
    rw [Res.after_rec_none_none h ho]
    cases h' : info? m' k with
    | none => rfl
    | some _ => rw [h', ho] at hd; exact absurd (hd rfl) (by simp)

end after

/-- **Coverage is monotone**: a part of `r` that covers a footprint makes `r` cover it. -/
theorem Covers.of_join {b c r : Res Blk Loc Cell Info} {f : Footprint Blk Loc}
    (hj : Res.Join c b r) (h : Covers b f) : Covers r f where
  reads l hl := by
    have hs := h.reads l hl
    cases hb : b.cells l with
    | none => rw [hb] at hs; cases hs
    | some e =>
      obtain ⟨p, x⟩ := e
      have := hj.1 l; rw [hb] at this
      obtain ⟨s, hs'⟩ := this.val_right; rw [hs']; rfl
  wcells l hl := by
    obtain ⟨v, hv⟩ := h.wcells l hl
    have := hj.1 l; rw [hv] at this
    rw [this.left_none_of_full] at this
    exact ⟨v, this⟩
  rrecs k hk := by
    have hs := h.rrecs k hk
    cases hb : b.recs k with
    | none => rw [hb] at hs; cases hs
    | some e =>
      obtain ⟨p, x⟩ := e
      have := hj.2 k; rw [hb] at this
      obtain ⟨s, hs'⟩ := this.val_right; rw [hs']; rfl
  wrecs k hk := by
    obtain ⟨v, hv⟩ := h.wrecs k hk
    have := hj.2 k; rw [hv] at this
    rw [this.left_none_of_full] at this
    exact ⟨v, this⟩

/-! ## Set-indexed points-to -/

namespace MProp

variable {Blk Loc Cell Info : Type}

/-- **Ownership of exactly the cells `S`**, cell `l` at permission `P l` with value `f l`, and of
no record (a byte range, a whole block, …). -/
def ownPt (S : Loc → Prop) (P : Loc → Perm) (f : Loc → Cell) : MProp Blk Loc Cell Info :=
  fun r => (∀ l, S l → r.cells l = some (P l, f l)) ∧ (∀ l, ¬ S l → r.cells l = none) ∧
    ∀ k, r.recs k = none

/-- One cell is the singleton case. -/
theorem cellPt_eq_ownPt (l : Loc) (p : Perm) (v : Cell) :
    (cellPt l p v : MProp Blk Loc Cell Info) = ownPt (· = l) (fun _ => p) (fun _ => v) := by
  funext r; apply propext
  constructor
  · rintro ⟨h, ho, hr⟩
    exact ⟨fun k hk => by subst hk; exact h, fun k hk => ho k hk, hr⟩
  · rintro ⟨h, ho, hr⟩
    exact ⟨h l rfl, fun k hk => ho k hk, hr⟩

/-- **Disjoint union**: owning `S₁` and `S₂` separately is owning their union. -/
theorem ownPt_union {S₁ S₂ : Loc → Prop} (hd : ∀ l, S₁ l → ¬ S₂ l) (P : Loc → Perm)
    (f : Loc → Cell) :
    (ownPt S₁ P f ∗ ownPt S₂ P f : MProp Blk Loc Cell Info) = ownPt (fun l => S₁ l ∨ S₂ l) P f := by
  classical
  funext r; apply propext
  constructor
  · rintro ⟨a, b, hj, ⟨ha₁, ha₂, ha₃⟩, ⟨hb₁, hb₂, hb₃⟩⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun k => ?_⟩
    · have := hj.1 l
      rcases hl with h₁ | h₂
      · rw [ha₁ l h₁, hb₂ l (hd l h₁)] at this; exact this
      · rw [ha₂ l (fun h₁ => hd l h₁ h₂), hb₁ l h₂] at this; exact this
    · have := hj.1 l
      rw [ha₂ l (fun h => hl (.inl h)), hb₂ l (fun h => hl (.inr h))] at this; exact this
    · have := hj.2 k; rw [ha₃ k, hb₃ k] at this; exact this
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨fun l => if S₁ l then r.cells l else none, fun _ => none⟩,
      ⟨fun l => if S₁ l then none else r.cells l, fun _ => none⟩, ⟨fun l => ?_, fun k => ?_⟩,
      ⟨fun l hl => ?_, fun l hl => ?_, fun _ => rfl⟩,
      ⟨fun l hl => ?_, fun l hl => ?_, fun _ => rfl⟩⟩
    · by_cases hs : S₁ l
      · simp only [hs, ↓reduceIte]; exact EJoin.none_right.2 rfl
      · simp only [hs, ↓reduceIte]; exact EJoin.none_left.2 rfl
    · show EJoin none none _; rw [h₃ k]; rfl
    · simp only [hl, ↓reduceIte]; exact h₁ l (.inl hl)
    · simp only [hl, ↓reduceIte]
    · simp only [show ¬ S₁ l from fun h => hd l h hl, ↓reduceIte]; exact h₁ l (.inr hl)
    · by_cases hs : S₁ l
      · simp only [hs, ↓reduceIte]
      · simp only [hs, ↓reduceIte]; exact h₂ l (fun h => h.elim hs hl)

/-- **Half + half**: two half owners of `S` (same values) are one full owner. -/
theorem ownPt_halves (S : Loc → Prop) (f : Loc → Cell) :
    (ownPt S (fun _ => Perm.half) f ∗ ownPt S (fun _ => Perm.half) f : MProp Blk Loc Cell Info) =
      ownPt S (fun _ => Perm.full) f := by
  funext r; apply propext
  constructor
  · rintro ⟨a, b, hj, ⟨ha₁, ha₂, ha₃⟩, ⟨hb₁, hb₂, hb₃⟩⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun k => ?_⟩
    · have := hj.1 l
      rw [ha₁ l hl, hb₁ l hl] at this
      obtain ⟨-, s, hs, hr⟩ := this
      rw [hr, show s = Perm.full from Perm.ext (by rw [hs, ← Perm.half_add_half])]
    · have := hj.1 l; rw [ha₂ l hl, hb₂ l hl] at this; exact this
    · have := hj.2 k; rw [ha₃ k, hb₃ k] at this; exact this
  · rintro ⟨h₁, h₂, h₃⟩
    let a : Res Blk Loc Cell Info :=
      ⟨fun l => (r.cells l).map (fun e => (Perm.half, e.2)), fun _ => none⟩
    have ha : ownPt S (fun _ => Perm.half) f a :=
      ⟨fun l hl => by simp [a, h₁ l hl], fun l hl => by simp [a, h₂ l hl], fun _ => rfl⟩
    refine ⟨a, a, ⟨fun l => ?_, fun k => ?_⟩, ha, ha⟩
    · cases hr : r.cells l with
      | none => simp only [a, hr, Option.map_none]; rfl
      | some e =>
        obtain ⟨p, x⟩ := e
        by_cases hl : S l
        · rw [h₁ l hl] at hr; cases hr; simp only [a, h₁ l hl, Option.map_some]
          exact EJoin.half_half
        · rw [h₂ l hl] at hr; cases hr
    · show EJoin none none _; rw [h₃ k]; rfl

/-- **Half + half** for a record. -/
theorem recPt_halves (b : Blk) (i : Info) :
    (recPt b Perm.half i ∗ recPt b Perm.half i : MProp Blk Loc Cell Info) =
      recPt b Perm.full i := by
  funext r; apply propext
  constructor
  · rintro ⟨x, y, hj, ⟨hx₁, hx₂, hx₃⟩, ⟨hy₁, hy₂, hy₃⟩⟩
    refine ⟨?_, fun k hk => ?_, fun l => ?_⟩
    · have := hj.2 b
      rw [hx₁, hy₁] at this
      obtain ⟨-, s, hs, hr⟩ := this
      rw [hr, show s = Perm.full from Perm.ext (by rw [hs, ← Perm.half_add_half])]
    · have := hj.2 k; rw [hx₂ k hk, hy₂ k hk] at this; exact this
    · have := hj.1 l; rw [hx₃ l, hy₃ l] at this; exact this
  · rintro ⟨h₁, h₂, h₃⟩
    let a : Res Blk Loc Cell Info :=
      ⟨fun _ => none, fun k => (r.recs k).map (fun e => (Perm.half, e.2))⟩
    have ha : recPt b Perm.half i a :=
      ⟨by simp [a, h₁], fun k hk => by simp [a, h₂ k hk], fun _ => rfl⟩
    refine ⟨a, a, ⟨fun l => ?_, fun k => ?_⟩, ha, ha⟩
    · show EJoin none none _; rw [h₃ l]; rfl
    · by_cases hk : k = b
      · subst hk; simp only [a, h₁, Option.map_some]; exact EJoin.half_half
      · simp only [a, h₂ k hk, Option.map_none]; rfl

end MProp

/-! ## Separating conjunctions over a list, and more separation facts -/

open MProp in
/-- Monotonicity on the right of a separating conjunction. -/
theorem sep_mono {R P P' : MProp Blk Loc Cell Info} (h : ∀ r, P r → P' r) :
    ∀ r, (R ∗ P) r → (R ∗ P') r := fun _ ⟨a, b, hj, hR, hP⟩ => ⟨a, b, hj, hR, h b hP⟩

namespace MProp

section List

variable {Blk Loc Cell Info : Type} {A A' B B' : MProp Blk Loc Cell Info}
  {r : Res Blk Loc Cell Info}

/-- Monotonicity on the left of a separating conjunction. -/
theorem sep_mono_l (h : ∀ r, A r → A' r) (hr : (A ∗ B) r) : (A' ∗ B) r :=
  let ⟨a, b, hj, ha, hb⟩ := hr; ⟨a, b, hj, h a ha, hb⟩

theorem sep_swap (h : (A ∗ B) r) : (B ∗ A) r := by rw [sep_comm]; exact h

/-- **Rearranging by associativity and commutativity**: `sep_ac (by ac_rfl) h`. -/
theorem sep_ac {P Q : MProp Blk Loc Cell Info} (e : P = Q) (h : P r) : Q r := e ▸ h

/-- An existential on the left side comes out. -/
theorem sep_exists_l {Y : Type} {A : Y → MProp Blk Loc Cell Info} :
    ((fun r => ∃ y, A y r) ∗ B) r ↔ ∃ y, (A y ∗ B) r :=
  ⟨fun ⟨a, b, hj, ⟨y, ha⟩, hb⟩ => ⟨y, a, b, hj, ha, hb⟩,
    fun ⟨y, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨y, ha⟩, hb⟩⟩

variable {α : Type}

/-- `A t₁ ∗ … ∗ A tₙ` over the items `t₁ … tₙ` of a list. -/
def sepAll : List α → (α → MProp Blk Loc Cell Info) → MProp Blk Loc Cell Info
  | [], _ => emp
  | t :: ts, A => A t ∗ sepAll ts A

/-- `A` with entry `i` replaced by `x`. -/
def upd [DecidableEq α] (A : α → MProp Blk Loc Cell Info) (i : α) (x : MProp Blk Loc Cell Info) :
    α → MProp Blk Loc Cell Info := fun j => if j = i then x else A j

@[simp] theorem upd_same [DecidableEq α] (A : α → MProp Blk Loc Cell Info) (i : α)
    (x : MProp Blk Loc Cell Info) : upd A i x i = x := by simp [upd]

theorem upd_ne [DecidableEq α] (A : α → MProp Blk Loc Cell Info) {i j : α}
    (x : MProp Blk Loc Cell Info) (h : j ≠ i) : upd A i x j = A j := by simp [upd, h]

theorem sepAll_congr {ts : List α} {A B : α → MProp Blk Loc Cell Info}
    (h : ∀ j ∈ ts, A j = B j) : sepAll ts A = sepAll ts B := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sepAll]
    rw [h t (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- **Picking an item out**: `sepAll ts A` is `A i` next to the others, for distinct items. -/
theorem sepAll_pick [DecidableEq α] {ts : List α} {i : α} (A : α → MProp Blk Loc Cell Info)
    (h : i ∈ ts) (hnd : ts.Nodup) : sepAll ts A = (A i ∗ sepAll ts (upd A i emp)) := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    rw [List.nodup_cons] at hnd
    simp only [sepAll]
    by_cases hi : i = t
    · subst hi
      rw [upd_same, emp_sep, sepAll_congr (B := A) fun j hj => upd_ne A _ fun h => hnd.1 (by
        subst h; exact hj)]
    · rw [ih (List.mem_of_ne_of_mem hi h) hnd.2, upd_ne A _ (Ne.symm hi), ← sep_assoc,
        sep_comm (A t), sep_assoc]

/-- An item added last. -/
theorem sepAll_snoc (ts : List α) (n : α) (A : α → MProp Blk Loc Cell Info) :
    sepAll (ts ++ [n]) A = (sepAll ts A ∗ A n) := by
  induction ts with
  | nil => simp [sepAll, sep_emp, emp_sep]
  | cons t ts ih => simp only [List.cons_append, sepAll, ih, sep_assoc]

theorem sepAll_append {α : Type} (l₁ l₂ : List α) (A : α → MProp Blk Loc Cell Info) :
    sepAll (l₁ ++ l₂) A = (sepAll l₁ A ∗ sepAll l₂ A) := by
  induction l₁ with
  | nil => simp only [List.nil_append, sepAll, emp_sep]
  | cons t ts ih => simp only [List.cons_append, sepAll, ih, sep_assoc]

theorem sepAll_map {α β : Type} (l : List α) (f : α → β) (A : β → MProp Blk Loc Cell Info) :
    sepAll (l.map f) A = sepAll l (fun x => A (f x)) := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, sepAll, ih]

/-- A separating conjunction of pairs is the pair of the separating conjunctions. -/
theorem sepAll_sep {α : Type} (l : List α) (A A' : α → MProp Blk Loc Cell Info) :
    sepAll l (fun x => A x ∗ A' x) = (sepAll l A ∗ sepAll l A') := by
  induction l with
  | nil => simp only [sepAll, emp_sep]
  | cons t ts ih =>
    simp only [sepAll, ih]
    ac_rfl

theorem sepAll_mono {α : Type} {l : List α} {A A' : α → MProp Blk Loc Cell Info}
    (h : ∀ x ∈ l, ∀ r, A x r → A' x r) : ∀ r, sepAll l A r → sepAll l A' r := by
  induction l with
  | nil => exact fun _ h => h
  | cons t ts ih =>
    exact fun _ ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, h t (List.mem_cons_self ..) a ha,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) b hb⟩

end List

end MProp

open MProp in
/-- What holds of the parts of the view (`ViewPart`) combines over a list (`sep_conv` for each
item). -/
theorem sepAll_conv {α : Type} {ts : List α} {A B : α → MProp Blk Loc Cell Info} {m : μ}
    (h : ∀ j ∈ ts, ∀ a, ViewPart a m → A j a → B j a) :
    ∀ a, ViewPart a m → sepAll ts A a → sepAll ts B a := by
  induction ts with
  | nil => exact fun _ _ h => h
  | cons t ts ih =>
    exact sep_conv (h t (List.mem_cons_self ..)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end FVM.Memory
