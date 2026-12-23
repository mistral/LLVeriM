import FVM.Core.Memory.Prog
import FVM.Libraries.Memory.Product.Pair
import FVM.Libraries.Memory.Product.Model

/-!
# Triples lifted into the product

A local triple about one memory, through its own lens, is a local triple about the pair of
memories, through the pair's lens, when the program keeps the other memory (docs: memory products,
"Lifting triples"). The other memory's owned part then passes the program untouched, like any
frame, so a proof about one memory needs no restatement when a second memory sits beside it.
Provisional: a release may change it without an alias (CONTRIBUTING, "Stability tiers").

* **Resources over the product.** `Frag.sum` puts two fragments side by side, `Frag.left` and
  `Frag.right` take a fragment over the sums apart; `Res.prod`, `Res.fst` and `Res.snd` do the same
  for resources, and `Res.inl`, `Res.inr` place one memory's resource in the product. Joins pass
  both ways (`Res.Join.prod`, `Res.Join.fst`, `Res.Join.snd`), and a part of a product's view is
  the product of its parts (`Res.Join.eq_prod`): an owned item of the first memory never holds a
  content of the second. The view of a pair is the product of the views (`view_prod`).
* **Assertions over the product.** `MProp.inl`, `SAssn.inl` and `SEAssn.inl` (and `inr`): an
  assertion about one memory, read in the product, owns nothing of the other. The separating
  conjunction passes through them (`MProp.inl_sep`, `MProp.inr_sep`), so an assertion about two
  parts of one memory is read in the product part by part.
* **The lifts.** `LTriple.inl`: a local triple through `L₁`, for a program that keeps the second
  memory (`MemPres L₂ x`), is a local triple through `Lens.pair L₁ L₂`, every assertion lifted by
  `inl`; `LTriple.inr` is the same for the second memory. The proof fixes the start state and
  frames the first memory's part of the context's assertion, so the lift holds whatever that
  assertion says of both memories.

The product's instances come from `open scoped FVM.Memory.Product`
(`FVM.Libraries.Memory.Product.Model`).
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp
open scoped FVM.Memory.Product

/-! ## Fragments and resources over the product -/

section Entries

variable {V W : Type}

/-- Entries mapped by a function of their values compose as the entries did. -/
theorem EJoin.map {a b r : Option (Perm × V)} (f : V → W) (h : EJoin a b r) :
    EJoin (a.map fun e => (e.1, f e.2)) (b.map fun e => (e.1, f e.2))
      (r.map fun e => (e.1, f e.2)) := by
  rcases a with _ | ⟨p, v⟩ <;> rcases b with _ | ⟨q, w⟩
  · exact congrArg _ h
  · exact congrArg _ h
  · exact congrArg _ h
  · obtain ⟨rfl, s, hs, rfl⟩ := h
    exact ⟨rfl, s, hs, rfl⟩

/-- Entries read through a partial function of their values (none where it has no value) compose
as the entries did. -/
theorem EJoin.pick {a b r : Option (Perm × V)} (f : V → Option W) (h : EJoin a b r) :
    EJoin (a.bind fun e => (f e.2).map (e.1, ·)) (b.bind fun e => (f e.2).map (e.1, ·))
      (r.bind fun e => (f e.2).map (e.1, ·)) := by
  rcases a with _ | ⟨p, v⟩ <;> rcases b with _ | ⟨q, w⟩
  · subst h; exact rfl
  · subst h; exact rfl
  · subst h
    show EJoin ((f v).map (p, ·)) none ((f v).map (p, ·))
    cases f v <;> exact rfl
  · obtain ⟨rfl, s, hs, rfl⟩ := h
    show EJoin ((f w).map (p, ·)) ((f w).map (q, ·)) ((f w).map (s, ·))
    cases f w with
    | none => rfl
    | some y => exact ⟨rfl, s, hs, rfl⟩

/-- A part of an entry whose value lies in the image of `f` has its value in that image too. -/
theorem EJoin.exists_map {a b : Option (Perm × V)} {r : Option (Perm × W)} {f : W → V}
    (h : EJoin a b (r.map fun e => (e.1, f e.2))) :
    ∃ a' : Option (Perm × W), a = a'.map fun e => (e.1, f e.2) := by
  rcases a with _ | ⟨p, v⟩
  · exact ⟨none, rfl⟩
  · rcases r with _ | ⟨s, y⟩
    · rcases b with _ | ⟨q, w⟩ <;> simp [EJoin] at h
    · rcases b with _ | ⟨q, w⟩
      · simp only [EJoin, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨some (p, y), by rw [← h.2]; rfl⟩
      · simp only [EJoin, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, s', -, -, hv⟩ := h
        exact ⟨some (p, y), by rw [← hv]; rfl⟩

end Entries

namespace Frag

variable {K₁ K₂ V₁ V₂ : Type}

/-- **Two fragments side by side**, over the sums of their items and of their values. -/
def sum (a : Frag K₁ V₁) (b : Frag K₂ V₂) : Frag (K₁ ⊕ K₂) (V₁ ⊕ V₂) := fun k =>
  match k with
  | .inl k => (a k).map fun e => (e.1, .inl e.2)
  | .inr k => (b k).map fun e => (e.1, .inr e.2)

/-- The first side of a fragment over sums: its items of the first kind that hold values of the
first kind. -/
def left (a : Frag (K₁ ⊕ K₂) (V₁ ⊕ V₂)) : Frag K₁ V₁ := fun k =>
  (a (.inl k)).bind fun e => (Sum.getLeft? e.2).map (e.1, ·)

/-- The second side of a fragment over sums: its items of the second kind that hold values of the
second kind. -/
def right (a : Frag (K₁ ⊕ K₂) (V₁ ⊕ V₂)) : Frag K₂ V₂ := fun k =>
  (a (.inr k)).bind fun e => (Sum.getRight? e.2).map (e.1, ·)

@[simp] theorem left_sum (a : Frag K₁ V₁) (b : Frag K₂ V₂) : left (sum a b) = a := by
  funext k
  show ((a k).map fun e => (e.1, Sum.inl e.2)).bind _ = a k
  cases a k <;> rfl

@[simp] theorem right_sum (a : Frag K₁ V₁) (b : Frag K₂ V₂) : right (sum a b) = b := by
  funext k
  show ((b k).map fun e => (e.1, Sum.inr e.2)).bind _ = b k
  cases b k <;> rfl

theorem Join.sum {a₁ b₁ r₁ : Frag K₁ V₁} {a₂ b₂ r₂ : Frag K₂ V₂} (h₁ : Join a₁ b₁ r₁)
    (h₂ : Join a₂ b₂ r₂) : Join (Frag.sum a₁ a₂) (Frag.sum b₁ b₂) (Frag.sum r₁ r₂) := by
  rintro (k | k)
  · exact (h₁ k).map Sum.inl
  · exact (h₂ k).map Sum.inr

theorem Join.left {a b r : Frag (K₁ ⊕ K₂) (V₁ ⊕ V₂)} (h : Join a b r) :
    Join (Frag.left a) (Frag.left b) (Frag.left r) :=
  fun k => (h (.inl k)).pick Sum.getLeft?

theorem Join.right {a b r : Frag (K₁ ⊕ K₂) (V₁ ⊕ V₂)} (h : Join a b r) :
    Join (Frag.right a) (Frag.right b) (Frag.right r) :=
  fun k => (h (.inr k)).pick Sum.getRight?

/-- **A part of two fragments side by side is two fragments side by side**: an item of either
kind holds a value of its own kind, as in the whole. -/
theorem Join.eq_sum {a b : Frag (K₁ ⊕ K₂) (V₁ ⊕ V₂)} {r₁ : Frag K₁ V₁} {r₂ : Frag K₂ V₂}
    (h : Join a b (Frag.sum r₁ r₂)) : a = Frag.sum (Frag.left a) (Frag.right a) := by
  funext k
  rcases k with k | k
  · obtain ⟨a', ha⟩ := EJoin.exists_map (h (.inl k))
    show a (.inl k) = ((a (.inl k)).bind fun e => (Sum.getLeft? e.2).map (e.1, ·)).map _
    rw [ha]; cases a' <;> rfl
  · obtain ⟨a', ha⟩ := EJoin.exists_map (h (.inr k))
    show a (.inr k) = ((a (.inr k)).bind fun e => (Sum.getRight? e.2).map (e.1, ·)).map _
    rw [ha]; cases a' <;> rfl

@[simp] theorem sum_emp : Frag.sum (emp : Frag K₁ V₁) (emp : Frag K₂ V₂) = emp := by
  funext k; cases k <;> rfl

end Frag

namespace Res

variable {Blk₁ Loc₁ Cell₁ Info₁ Blk₂ Loc₂ Cell₂ Info₂ : Type}

/-- **Two resources side by side**, one over each memory: a resource over the product. -/
def prod (a : Res Blk₁ Loc₁ Cell₁ Info₁) (b : Res Blk₂ Loc₂ Cell₂ Info₂) :
    Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) :=
  ⟨Frag.sum a.cells b.cells, Frag.sum a.recs b.recs⟩

/-- The part of a resource over the product that lies in the first memory. -/
def fst (r : Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂)) :
    Res Blk₁ Loc₁ Cell₁ Info₁ :=
  ⟨Frag.left r.cells, Frag.left r.recs⟩

/-- The part of a resource over the product that lies in the second memory. -/
def snd (r : Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂)) :
    Res Blk₂ Loc₂ Cell₂ Info₂ :=
  ⟨Frag.right r.cells, Frag.right r.recs⟩

/-- A resource of the first memory in the product: nothing of the second. -/
def inl (a : Res Blk₁ Loc₁ Cell₁ Info₁) :
    Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) :=
  prod a emp

/-- A resource of the second memory in the product: nothing of the first. -/
def inr (b : Res Blk₂ Loc₂ Cell₂ Info₂) :
    Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) :=
  prod emp b

@[simp] theorem fst_prod (a : Res Blk₁ Loc₁ Cell₁ Info₁) (b : Res Blk₂ Loc₂ Cell₂ Info₂) :
    (prod a b).fst = a := by
  simp only [prod, fst, Frag.left_sum]

@[simp] theorem snd_prod (a : Res Blk₁ Loc₁ Cell₁ Info₁) (b : Res Blk₂ Loc₂ Cell₂ Info₂) :
    (prod a b).snd = b := by
  simp only [prod, snd, Frag.right_sum]

@[simp] theorem prod_emp :
    prod (emp : Res Blk₁ Loc₁ Cell₁ Info₁) (emp : Res Blk₂ Loc₂ Cell₂ Info₂) = emp := by
  simp only [prod, emp, Frag.sum_emp]

variable {a₁ b₁ r₁ : Res Blk₁ Loc₁ Cell₁ Info₁} {a₂ b₂ r₂ : Res Blk₂ Loc₂ Cell₂ Info₂}
  {a b r : Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂)}

theorem Join.prod (h₁ : Join a₁ b₁ r₁) (h₂ : Join a₂ b₂ r₂) :
    Join (prod a₁ a₂) (prod b₁ b₂) (prod r₁ r₂) :=
  ⟨h₁.1.sum h₂.1, h₁.2.sum h₂.2⟩

theorem Join.fst (h : Join a b r) : Join a.fst b.fst r.fst := ⟨h.1.left, h.2.left⟩

theorem Join.snd (h : Join a b r) : Join a.snd b.snd r.snd := ⟨h.1.right, h.2.right⟩

/-- **A part of a resource over the product is the product of its parts**: no owned item of one
memory holds a content of the other, as in the whole. -/
theorem Join.eq_prod (h : Join a b (Res.prod r₁ r₂)) : a = Res.prod a.fst a.snd := by
  obtain ⟨cells, recs⟩ := a
  show (⟨cells, recs⟩ : Res _ _ _ _) = ⟨Frag.sum (Frag.left cells) (Frag.right cells),
    Frag.sum (Frag.left recs) (Frag.right recs)⟩
  rw [← Frag.Join.eq_sum h.1, ← Frag.Join.eq_sum h.2]

end Res

/-! ## The view of a pair -/

variable {μ₁ μ₂ Blk₁ Loc₁ Cell₁ Info₁ Γ₁ Blk₂ Loc₂ Cell₂ Info₂ Γ₂ : Type}
  {Op₁ Op₂ : Type → Type} {Err₁ Err₂ : Type}
  [MemModel μ₁ Blk₁ Loc₁ Cell₁ Info₁ Γ₁ Op₁ Err₁] [MemModel μ₂ Blk₂ Loc₂ Cell₂ Info₂ Γ₂ Op₂ Err₂]

/-- **The view of a pair is the product of the views.** -/
theorem view_prod (m : μ₁ × μ₂) : view m = Res.prod (view m.1) (view m.2) := by
  show (⟨Frag.view (cell? m), Frag.view (info? m)⟩ : Res _ _ _ _) = ⟨_, _⟩
  congr 1
  · funext k
    rcases k with l | l
    · show ((cell? m.1 l).map Sum.inl).map _ = ((cell? m.1 l).map _).map _
      cases cell? m.1 l <;> rfl
    · show ((cell? m.2 l).map Sum.inr).map _ = ((cell? m.2 l).map _).map _
      cases cell? m.2 l <;> rfl
  · funext k
    rcases k with b | b
    · show ((info? m.1 b).map Sum.inl).map _ = ((info? m.1 b).map _).map _
      cases info? m.1 b <;> rfl
    · show ((info? m.2 b).map Sum.inr).map _ = ((info? m.2 b).map _).map _
      cases info? m.2 b <;> rfl

/-! ## Assertions over the product -/

namespace MProp

variable {Blk₁ Loc₁ Cell₁ Info₁ Blk₂ Loc₂ Cell₂ Info₂ : Type}

/-- **An assertion about the first memory, read in the product**: a resource of the first memory
that satisfies it, placed in the product; it owns nothing of the second memory. -/
def inl (P : MProp Blk₁ Loc₁ Cell₁ Info₁) :
    MProp (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) :=
  fun r => ∃ a, P a ∧ r = Res.inl a

/-- **An assertion about the second memory, read in the product**: a resource of the second
memory that satisfies it, placed in the product; it owns nothing of the first memory. -/
def inr (P : MProp Blk₂ Loc₂ Cell₂ Info₂) :
    MProp (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) :=
  fun r => ∃ a, P a ∧ r = Res.inr a

/-- A join of two products is a product. -/
theorem _root_.FVM.Memory.Res.Join.eq_prod_of_prod {a₁ b₁ : Res Blk₁ Loc₁ Cell₁ Info₁}
    {a₂ b₂ : Res Blk₂ Loc₂ Cell₂ Info₂}
    {r : Res (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂)}
    (h : Res.Join (Res.prod a₁ a₂) (Res.prod b₁ b₂) r) : r = Res.prod r.fst r.snd := by
  have h₁ := h.fst; have h₂ := h.snd
  simp only [Res.fst_prod, Res.snd_prod] at h₁ h₂
  exact Res.Join.unique h (Res.Join.prod h₁ h₂)

/-- **The separating conjunction passes into the product**: two assertions about the first memory,
side by side, read in the product, are their readings side by side. -/
theorem inl_sep (P Q : MProp Blk₁ Loc₁ Cell₁ Info₁) :
    (inl (P ∗ Q) : MProp (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂)) =
      (inl P ∗ inl Q) := by
  funext r; apply propext; constructor
  · rintro ⟨x, ⟨a, b, h, hP, hQ⟩, rfl⟩
    exact ⟨Res.inl a, Res.inl b, Res.Join.prod h (Res.Join.emp_left_iff.2 rfl), ⟨a, hP, rfl⟩,
      ⟨b, hQ, rfl⟩⟩
  · rintro ⟨_, _, h, ⟨a, hP, rfl⟩, ⟨b, hQ, rfl⟩⟩
    have h₁ := h.fst; have h₂ := h.snd
    simp only [Res.inl, Res.fst_prod, Res.snd_prod] at h₁ h₂
    refine ⟨r.fst, ⟨a, b, h₁, hP, hQ⟩, ?_⟩
    rw [h.eq_prod_of_prod, Res.Join.emp_left_iff.1 h₂, Res.fst_prod]; rfl

/-- **The separating conjunction passes into the product**, for the second memory. -/
theorem inr_sep (P Q : MProp Blk₂ Loc₂ Cell₂ Info₂) :
    (inr (P ∗ Q) : MProp (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂)) =
      (inr P ∗ inr Q) := by
  funext r; apply propext; constructor
  · rintro ⟨x, ⟨a, b, h, hP, hQ⟩, rfl⟩
    exact ⟨Res.inr a, Res.inr b, Res.Join.prod (Res.Join.emp_left_iff.2 rfl) h, ⟨a, hP, rfl⟩,
      ⟨b, hQ, rfl⟩⟩
  · rintro ⟨_, _, h, ⟨a, hP, rfl⟩, ⟨b, hQ, rfl⟩⟩
    have h₁ := h.fst; have h₂ := h.snd
    simp only [Res.inr, Res.fst_prod, Res.snd_prod] at h₁ h₂
    refine ⟨r.snd, ⟨a, b, h₂, hP, hQ⟩, ?_⟩
    rw [h.eq_prod_of_prod, Res.Join.emp_left_iff.1 h₁, Res.snd_prod]; rfl

end MProp

variable {σ ε E : Type}

/-- An assertion about the first memory, read in the product at every oracle, state and history
(`MProp.inl`). -/
def SAssn.inl (P : SAssn Blk₁ Loc₁ Cell₁ Info₁ σ E) :
    SAssn (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) σ E :=
  fun o s h => (P o s h).inl

/-- An assertion about the second memory, read in the product at every oracle, state and history
(`MProp.inr`). -/
def SAssn.inr (P : SAssn Blk₂ Loc₂ Cell₂ Info₂ σ E) :
    SAssn (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) σ E :=
  fun o s h => (P o s h).inr

/-- An error assertion about the first memory, read in the product (`MProp.inl`). -/
def SEAssn.inl (P : SEAssn Blk₁ Loc₁ Cell₁ Info₁ ε σ E) :
    SEAssn (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) ε σ E :=
  fun e s h => (P e s h).inl

/-- An error assertion about the second memory, read in the product (`MProp.inr`). -/
def SEAssn.inr (P : SEAssn Blk₂ Loc₂ Cell₂ Info₂ ε σ E) :
    SEAssn (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) ε σ E :=
  fun e s h => (P e s h).inr

/-! ## The lifts -/

section Lift

variable {α : Type} {L₁ : Lens σ μ₁} {L₂ : Lens σ μ₂} {hd : LensDisjoint L₁ L₂}
  {hc : ∀ m₁ m₂ s, L₁.set m₁ (L₂.set m₂ s) = L₂.set m₂ (L₁.set m₁ s)} {x : SemM ε σ E α}
  {D : DivPost E}

/-- **A triple about the first memory is a triple about the pair**, every assertion read in the
product, when the program keeps the second memory. The proof fixes the start state and frames the
first memory's part of the context's assertion; the second memory's part passes unchanged, so the
context may say anything of both memories (docs: memory products, "Lifting triples"). -/
theorem LTriple.inl {P : SAssn Blk₁ Loc₁ Cell₁ Info₁ σ E} {Q : α → SAssn Blk₁ Loc₁ Cell₁ Info₁ σ E}
    {QE : SEAssn Blk₁ Loc₁ Cell₁ Info₁ ε σ E} (hK : MemPres L₂ x) (h : LTriple L₁ x P Q QE D) :
    LTriple (Lens.pair L₁ L₂ hd hc) x P.inl (fun v => (Q v).inl) QE.inl D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, a, _, hab, hR, p, hP, hp⟩ => ?_⟩
  subst hp
  have hj' : Res.Join c b (Res.prod (view (L₁.get s)) (view (L₂.get s))) := by
    have := hj; unfold InView at this; rwa [view_prod] at this
  have hb : b = Res.prod b.fst b.snd := hj'.comm.eq_prod
  have hj₁ : Res.Join c.fst b.fst (view (L₁.get s)) := by
    have := hj'.fst; simp only [Res.fst_prod] at this; exact this
  have hj₂ : Res.Join c.snd b.snd (view (L₂.get s)) := by
    have := hj'.snd; simp only [Res.snd_prod] at this; exact this
  have hab₁ : Res.Join a.fst p b.fst := by
    have := hab.fst; simp only [Res.inl, Res.fst_prod] at this; exact this
  have hab₂ : b.snd = a.snd := by
    have := hab.snd; simp only [Res.inl, Res.snd_prod] at this
    exact Res.Join.emp_left_iff.1 this.comm
  have ha : a = Res.prod a.fst a.snd := by rw [hb] at hab; exact hab.eq_prod
  have hw := (h (fun r => r = a.fst)).le_wp o s hi
    ⟨hwf.1, b.fst, c.fst, hj₁, a.fst, p, hab₁, rfl, hP⟩
  rw [wp_eq] at hw ⊢
  revert hw
  cases hrun : x.run o s with
  | ret l pr =>
    obtain ⟨res, s'⟩ := pr
    have hs : L₂.get s' = L₂.get s := hK o s l res s' hrun
    have hw₂ : Wf (L₂.get s') := by rw [hs]; exact hwf.2
    have hv : ∀ c' b', InView c' b' (L₁.get s') →
        InView (Res.prod c' c.snd) (Res.prod b' b.snd) ((Lens.pair L₁ L₂ hd hc).get s') := by
      intro c' b' h'
      show Res.Join _ _ (view (L₁.get s', L₂.get s'))
      rw [view_prod]; dsimp only; rw [hs]; exact h'.prod hj₂
    have hn : ∀ q b', Res.Join a.fst q b' → Res.Join a (Res.inl q) (Res.prod b' b.snd) := by
      intro q b' h'
      rw [ha, hab₂]; exact h'.prod (Res.Join.emp_left_iff.2 rfl).comm
    cases res with
    | ok v =>
      rintro ⟨hwf', b', c', hj', _, q, haq, rfl, hQ⟩
      exact ⟨⟨hwf', hw₂⟩, _, _, hv c' b' hj', a, Res.inl q, hn q b' haq, hR, q, hQ, rfl⟩
    | error e =>
      rintro ⟨hwf', b', c', hj', _, q, haq, rfl, hQ⟩
      exact ⟨⟨hwf', hw₂⟩, _, _, hv c' b' hj', a, Res.inl q, hn q b' haq, hR, q, hQ, rfl⟩
  | div t => exact id

/-- **A triple about the second memory is a triple about the pair**, every assertion read in the
product, when the program keeps the first memory (`LTriple.inl` for the second memory). -/
theorem LTriple.inr {P : SAssn Blk₂ Loc₂ Cell₂ Info₂ σ E} {Q : α → SAssn Blk₂ Loc₂ Cell₂ Info₂ σ E}
    {QE : SEAssn Blk₂ Loc₂ Cell₂ Info₂ ε σ E} (hK : MemPres L₁ x) (h : LTriple L₂ x P Q QE D) :
    LTriple (Lens.pair L₁ L₂ hd hc) x P.inr (fun v => (Q v).inr) QE.inr D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, a, _, hab, hR, p, hP, hp⟩ => ?_⟩
  subst hp
  have hj' : Res.Join c b (Res.prod (view (L₁.get s)) (view (L₂.get s))) := by
    have := hj; unfold InView at this; rwa [view_prod] at this
  have hb : b = Res.prod b.fst b.snd := hj'.comm.eq_prod
  have hj₁ : Res.Join c.fst b.fst (view (L₁.get s)) := by
    have := hj'.fst; simp only [Res.fst_prod] at this; exact this
  have hj₂ : Res.Join c.snd b.snd (view (L₂.get s)) := by
    have := hj'.snd; simp only [Res.snd_prod] at this; exact this
  have hab₂ : Res.Join a.snd p b.snd := by
    have := hab.snd; simp only [Res.inr, Res.snd_prod] at this; exact this
  have hab₁ : b.fst = a.fst := by
    have := hab.fst; simp only [Res.inr, Res.fst_prod] at this
    exact Res.Join.emp_left_iff.1 this.comm
  have ha : a = Res.prod a.fst a.snd := by rw [hb] at hab; exact hab.eq_prod
  have hw := (h (fun r => r = a.snd)).le_wp o s hi
    ⟨hwf.2, b.snd, c.snd, hj₂, a.snd, p, hab₂, rfl, hP⟩
  rw [wp_eq] at hw ⊢
  revert hw
  cases hrun : x.run o s with
  | ret l pr =>
    obtain ⟨res, s'⟩ := pr
    have hs : L₁.get s' = L₁.get s := hK o s l res s' hrun
    have hw₁ : Wf (L₁.get s') := by rw [hs]; exact hwf.1
    have hv : ∀ c' b', InView c' b' (L₂.get s') →
        InView (Res.prod c.fst c') (Res.prod b.fst b') ((Lens.pair L₁ L₂ hd hc).get s') := by
      intro c' b' h'
      show Res.Join _ _ (view (L₁.get s', L₂.get s'))
      rw [view_prod]; dsimp only; rw [hs]; exact hj₁.prod h'
    have hn : ∀ q b', Res.Join a.snd q b' → Res.Join a (Res.inr q) (Res.prod b.fst b') := by
      intro q b' h'
      rw [ha, hab₁]; exact (Res.Join.emp_left_iff.2 rfl).comm.prod h'
    cases res with
    | ok v =>
      rintro ⟨hwf', b', c', hj', _, q, haq, rfl, hQ⟩
      exact ⟨⟨hw₁, hwf'⟩, _, _, hv c' b' hj', a, Res.inr q, hn q b' haq, hR, q, hQ, rfl⟩
    | error e =>
      rintro ⟨hwf', b', c', hj', _, q, haq, rfl, hQ⟩
      exact ⟨⟨hw₁, hwf'⟩, _, _, hv c' b' hj', a, Res.inr q, hn q b' haq, hR, q, hQ, rfl⟩
  | div t => exact id

end Lift

end FVM.Memory
