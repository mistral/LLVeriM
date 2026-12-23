import FVM.Core.Memory.Bridge
import FVM.Core.Effects.Monad

/-!
# Ownership, and the program logic on the bare memory state

The base of the program logic (docs: memory layer, "The program logic"). `Prog` imports this module
and re-exports it. Programs live in the semantic monad `SemM ε σ E` (`FVM.Core.Effects.Monad`; docs:
effects layer, "Four effects in one monad"). Holds:

1. **Ownership**, shared by every program logic of the layer: `own P m` (affine: some part of the
   view `view m` satisfies `P`), `own_mono`, `own_weaken`, and the facts an owned
   resource or either side of `∗` implies (`own_elim`, `sep_elim_left`, `sep_elim_right`) (docs:
   memory layer, "Ownership"); facts on `wp`: `wp_mono` (monotone in the postcondition and the
   outcome postcondition), `wp_tryCatch_of` (the `wp` of a program with an error handler, from
   those of the guarded program and the error handler; from `Std.WP`'s
   `le_wp_tryCatch_ExceptT_apply` at each oracle).
2. **The program logic on the bare state**, for a language whose whole state is the memory (the
   toy's `FVM/Tests/Core/Memory/ProgBare.lean`); an error does not keep the assertion beside the
   triple (docs: memory layer, "The program logic on the bare state"). `memOpBare o`
   (`wp_memOpBare`); `LTripleBare x Φ P Ψ Q Ep`, a `Triple` beside every assertion `R`, with the
   invariant `Wf` and global facts `Φ`, `Ψ` on `glob`; `LTripleBare.frame`, `.bind`, `.pure`,
   `.conseq`, `.memOp` (from the request's `LocalG`), `.toTriple`; errors by kind, `kindEPost`,
   `kindEPost_kinds`, `no_ubBare` (an error that ends a run has an allowed kind). Unknown code on
   the bare state is `ViaRun` at the identity lens (`Lens.self`, in `ProgUnknown`), where a request
   is `memOpBare` (`memOp_self`).

The triple through a lens, `LTriple`, whose errors keep the assertion beside it, is in `Prog`;
`LTriple.toLTripleBare` there reads it back as an `LTripleBare` at the identity lens.

**Credits.** The frame rule `LTripleBare.frame` comes from separation logic (O'Hearn, Reynolds and
Yang, 2001) (docs: credits, "The memory layer").
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-! ## Ownership -/

/-- **Affine ownership**: some part of the view satisfies `P`; the rest (`c`) is the context. -/
def own (P : MProp Blk Loc Cell Info) (m : μ) : Prop :=
  ∃ b c, InView c b m ∧ P b

theorem own_mono {P P' : MProp Blk Loc Cell Info} (h : ∀ r, P r → P' r) {m : μ} :
    own P m → own P' m := fun ⟨b, c, hj, hP⟩ => ⟨b, c, hj, h b hP⟩

/-- A fact every owned resource implies holds. -/
theorem own_elim {P : MProp Blk Loc Cell Info} {m : μ} {φ : Prop} (h : own P m)
    (hP : ∀ r, P r → φ) : φ := by
  obtain ⟨b, -, -, hb⟩ := h; exact hP b hb

/-- A fact the left side of a separating conjunction implies holds. -/
theorem sep_elim_left {P Q : MProp Blk Loc Cell Info} {φ : Prop} {r : Res Blk Loc Cell Info}
    (h : (P ∗ Q) r) (hP : ∀ a, P a → φ) : φ := by
  obtain ⟨a, -, -, ha, -⟩ := h; exact hP a ha

/-- A fact the right side of a separating conjunction implies holds. -/
theorem sep_elim_right {P Q : MProp Blk Loc Cell Info} {φ : Prop} {r : Res Blk Loc Cell Info}
    (h : (P ∗ Q) r) (hQ : ∀ b, Q b → φ) : φ := by
  obtain ⟨-, b, -, -, hb⟩ := h; exact hQ b hb

/-- Affinity: ownership of `P ∗ Q` gives ownership of `P`. -/
theorem own_weaken {P Q : MProp Blk Loc Cell Info} {m : μ} : own (P ∗ Q) m → own P m := by
  rintro ⟨r, c, hj, a, b, hab, hP, -⟩
  obtain ⟨bc, -, hbc⟩ := Res.Join.assoc hab hj.comm
  exact ⟨a, bc, hbc.comm, hP⟩

/-- `wp` on `SemM` is monotone in the postcondition and in the outcome postcondition, the outcome
part of the exception postcondition (the effects layer's `SemM.wp_mono_at`, at every oracle). -/
theorem wp_mono {α : Type} {x : SemM ε σ E α} {post post' : α → Assn σ E}
    {EU EU' : ε → σ → List E → Prop} {D : DivPost E}
    (hp : ∀ a o s h, post a o s h → post' a o s h) (he : ∀ e s h, EU e s h → EU' e s h)
    {o : Orc} {s : σ} {h : List E} : wp x post (EU, D) o s h → wp x post' (EU', D) o s h :=
  SemM.wp_mono_at (fun a => hp a o) he

/-- **A program with an error handler**, on `SemM`: the `wp` of `tryCatch x h` holds where that of
the guarded program `x` holds with the error handler's `wp` as its outcome postcondition (from
`Std.WP`'s `le_wp_tryCatch_ExceptT_apply`, at each oracle). -/
theorem wp_tryCatch_of {α : Type} {D : DivPost E} (x : SemM ε σ E α) (h : ε → SemM ε σ E α)
    (post : α → Assn σ E) (EU : ε → σ → List E → Prop) (o : Orc) (s : σ) (hi : List E)
    (hx : wp x post (fun e s' hi' => wp (h e) post (EU, D) o s' hi', D) o s hi) :
    wp (tryCatch x h) post (EU, D) o s hi :=
  WPMonad.le_wp_tryCatch_ExceptT_apply (m := StateT σ (T E)) (x o) (fun e => h e o) s hi hx

/-! ## The program logic on the bare state (errors keep no assertion beside the triple) -/

/-- A request as a program on the bare memory state: the handler's answer and new state,
or its error with the state as it was. No event is emitted. -/
def memOpBare {β : Type} (o : Op β) : SemM Err μ E β :=
  fun _ => ExceptT.mk fun s => T.ret [] (match MemModel.run o s with
    | .ok (v, s') => (.ok v, s')
    | .error e => (.error e, s))

theorem run_memOpBare {β : Type} (o : Op β) (orc : Orc) (s : μ) :
    (memOpBare o : SemM Err μ E β).run orc s = T.ret [] (match MemModel.run o s with
      | .ok (v, s') => (.ok v, s')
      | .error e => (.error e, s)) := rfl

theorem wp_memOpBare {β : Type} (o : Op β) (Q : β → Assn μ E) (Ep : EPost Err μ E) (orc : Orc)
    (s : μ) (h : List E) :
    wp (memOpBare o : SemM Err μ E β) Q Ep orc s h =
      match MemModel.run o s with
      | .ok (v, s') => Q v orc s' h
      | .error e => Ep.1 e s h := by
  rw [show Ep = (Ep.1, Ep.2) from rfl, wp_eq, run_memOpBare]
  cases MemModel.run o s with
  | ok vs => obtain ⟨v, s'⟩ := vs; simp
  | error e => simp

/-- **The bare local triple**: beside every assertion `R`, from an invariant state whose global
part satisfies `Φ` and which owns `R ∗ P`, a return `v` ends in an invariant state whose global
part satisfies `Ψ v` and which owns `R ∗ Q v`; errors and divergence go to the exception
postcondition `Ep`, which does not keep `R`. -/
def LTripleBare {α : Type} (x : SemM Err μ E α) (Φ : Γ → Prop) (P : MProp Blk Loc Cell Info)
    (Ψ : α → Γ → Prop) (Q : α → MProp Blk Loc Cell Info) (Ep : EPost Err μ E) : Prop :=
  ∀ R : MProp Blk Loc Cell Info,
    Triple x (fun _ m _ => Wf m ∧ Φ (glob m) ∧ own (R ∗ P) m)
      (fun v _ m _ => Wf m ∧ Ψ v (glob m) ∧ own (R ∗ Q v) m) Ep

section Rules

variable {α β : Type} {Φ : Γ → Prop} {P : MProp Blk Loc Cell Info} {Ψ : α → Γ → Prop}
  {Q : α → MProp Blk Loc Cell Info} {Ep : EPost Err μ E}

/-- **The frame rule**: an assertion `F` beside the precondition and the postcondition. -/
theorem LTripleBare.frame {x : SemM Err μ E α} (F : MProp Blk Loc Cell Info)
    (h : LTripleBare x Φ P Ψ Q Ep) : LTripleBare x Φ (F ∗ P) Ψ (fun v => F ∗ Q v) Ep := by
  intro R
  have := h (R ∗ F)
  simpa only [MProp.sep_assoc] using this

/-- **Sequencing.** -/
theorem LTripleBare.bind {x : SemM Err μ E α} {f : α → SemM Err μ E β} {Ψ' : β → Γ → Prop}
    {Q' : β → MProp Blk Loc Cell Info} (hx : LTripleBare x Φ P Ψ Q Ep)
    (hf : ∀ a, LTripleBare (f a) (Ψ a) (Q a) Ψ' Q' Ep) : LTripleBare (x >>= f) Φ P Ψ' Q' Ep :=
  fun R => Triple.bind x f _ (hx R) (fun a => hf a R)

/-- `pure` keeps everything. -/
theorem LTripleBare.pure (a : α) :
    LTripleBare (pure a : SemM Err μ E α) Φ P (fun _ => Φ) (fun _ => P) Ep :=
  fun _ => Triple.pure a (fun _ _ _ h => h)

/-- **Consequence.** -/
theorem LTripleBare.conseq {x : SemM Err μ E α} {Φ' : Γ → Prop} {P' : MProp Blk Loc Cell Info}
    {Ψ' : α → Γ → Prop} {Q' : α → MProp Blk Loc Cell Info} {EU EU' : Err → μ → List E → Prop}
    {D : DivPost E} (h : LTripleBare x Φ P Ψ Q (EU, D)) (hΦ : ∀ g, Φ' g → Φ g)
    (hP : ∀ r, P' r → P r) (hΨ : ∀ v g, Ψ v g → Ψ' v g) (hQ : ∀ v r, Q v r → Q' v r)
    (hE : ∀ e s h, EU e s h → EU' e s h) : LTripleBare x Φ' P' Ψ' Q' (EU', D) := by
  intro R
  refine ⟨fun o m hist ⟨hwf, hΦ', hown⟩ => ?_⟩
  have := (h R).le_wp o m hist ⟨hwf, hΦ _ hΦ', own_mono (sep_mono hP) hown⟩
  exact wp_mono (fun v _ m _ ⟨hw, hψ, ho⟩ => ⟨hw, hΨ v _ hψ, own_mono (sep_mono (hQ v)) ho⟩)
    hE this

variable [LawfulMemModel μ]

/-- **A request's rule, from its `LocalG`** (bare state; the failures that `fails` admits go to
`Ep`, without the assertion beside the triple). The guard follows from the global fact `Φ`; global
facts reach the post-state only through the request's modifies relation `G'`; the invariant
through `wf_run`. -/
theorem LTripleBare.memOp {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    {Ψ : β → Γ → Prop} (hloc : LocalG μ o G pre post G' fails) (hG : ∀ g, Φ g → G g)
    (hΨ : ∀ v g g', Φ g → G' v g g' → Ψ v g') (hE : ∀ e s h, fails e → Ep.1 e s h) :
    LTripleBare (memOpBare o : SemM Err μ E β) Φ pre Ψ post Ep := by
  intro R
  refine ⟨fun orc m hist ⟨hwf, hΦ, r, c, hj, a, b, hab, hR, hpre⟩ => ?_⟩
  rw [wp_memOpBare]
  -- the context of the request's owned part `b`: the part `a` that `R` holds, and the rest `c`
  obtain ⟨ac, hac, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  have := hloc m b ac hwf (hG _ hΦ) hbac.comm hpre
  revert this
  cases hr : MemModel.run o m with
  | error e => exact hE e m hist
  | ok vs =>
    obtain ⟨v, m'⟩ := vs
    rintro ⟨hG', b', hpost, hj'⟩
    obtain ⟨ab', hab', hcab'⟩ := Res.Join.assoc hac.comm hj'
    exact ⟨wf_run o m m' v hwf hr, hΨ v _ _ hΦ hG', ab', c, hcab', a, b', hab', hR, hpost⟩

end Rules

/-- A bare local triple read as a plain triple (with `emp` beside it). -/
theorem LTripleBare.toTriple {α : Type} {x : SemM Err μ E α} {Φ : Γ → Prop}
    {P : MProp Blk Loc Cell Info} {Ψ : α → Γ → Prop} {Q : α → MProp Blk Loc Cell Info}
    {Ep : EPost Err μ E} (h : LTripleBare x Φ P Ψ Q Ep) :
    Triple x (fun _ m _ => Wf m ∧ Φ (glob m) ∧ own P m)
      (fun v _ m _ => Wf m ∧ Ψ v (glob m) ∧ own (Q v) m) Ep := by
  have := h MProp.emp
  simpa only [MProp.emp_sep] using this

/-- The exception postcondition of the bare logic, by kind: its outcome part is false on `ub` and
`unsupported`, true on `exhausted`, and the trap assertion `tp` on `trap`. -/
def kindEPost (tp : Err → μ → List E → Prop) (D : DivPost E) : EPost Err μ E :=
  (fun e s h => match kind (μ := μ) e with
    | .ub | .unsupported => False
    | .exhausted => True
    | .trap => tp e s h, D)

/-- **How the four kinds map onto `EPost`.** -/
theorem kindEPost_kinds (tp : Err → μ → List E → Prop) (D : DivPost E) (e : Err) (s : μ)
    (h : List E) :
    (kind (μ := μ) e = .ub → ¬ (kindEPost tp D).1 e s h) ∧
    (kind (μ := μ) e = .exhausted → (kindEPost tp D).1 e s h) ∧
    (kind (μ := μ) e = .trap → ((kindEPost tp D).1 e s h ↔ tp e s h)) ∧
    (kind (μ := μ) e = .unsupported → ¬ (kindEPost tp D).1 e s h) := by
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;> simp only [kindEPost, hk] <;>
    trivial

/-- **A triple with `kindEPost` excludes `ub` and `unsupported`**: an error that ends a run has
an allowed kind (`trap` or `exhausted`). -/
theorem no_ubBare {α : Type} {x : SemM Err μ E α} {pre : Assn μ E} {post : α → Assn μ E}
    {tp : Err → μ → List E → Prop} {D : DivPost E} (ht : Triple x pre post (kindEPost tp D))
    {o : Orc} {s s' : μ} {h l : List E} {e : Err} (hpre : pre o s h)
    (hrun : x.run o s = .ret l (.error e, s')) : (kind (μ := μ) e).allowed = true := by
  have := ht.le_wp o s h hpre
  rw [show kindEPost tp D = ((kindEPost tp D).1, D) from rfl, wp_eq, hrun] at this
  cases hk : kind (μ := μ) e with
  | ub => exact absurd this ((kindEPost_kinds tp D e s' (h ++ l)).1 hk)
  | unsupported => exact absurd this ((kindEPost_kinds tp D e s' (h ++ l)).2.2.2 hk)
  | trap => rfl
  | exhausted => rfl

end FVM.Memory
