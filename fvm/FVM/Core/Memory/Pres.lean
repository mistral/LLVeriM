import FVM.Core.Memory.Prog
import FVM.Core.Effects.Fixes

/-!
# Steps that leave the memory alone, and the lift of plain triples

A step that leaves the memory alone (`MemPres L x`, `FVM/Core/Memory/ProgUnknown.lean`) passes any
owned memory: the owned part a precondition names is still owned, unchanged, when the step returns
or fails. So a plain triple of such a step is a local triple beside every assertion. This module
gives the facts `MemPres L x` for a language's definitions, and the rules that lift its plain
triples (docs: memory layer, "Steps that leave the memory alone").

* **`MemPres` is what the walker proves at the lens.** `MemPres L x` is `Fixes L.get x`
  (`memPres_iff_fixes`; `FVM/Core/Effects/Fixes.lean`): every run that ends keeps `L.get`. So the
  closure rules of `Fixes`, registered for `semwalk`, are those of `MemPres`: a language registers
  one leaf `Fixes L.get d` per definition `d` that leaves its memory alone, and the walker proves
  `MemPres` of the definitions built from them with the registered combinators (binds, `pure`,
  `throw`, `tryCatch`, `map`, the list loops, `modify g` with `g` keeping `L.get`) and its own case
  splits (conditionals, `match`).
  The rules restated at `MemPres` (`MemPres.pure`, `bind`, `throw`, `tryCatch`, `map`, `ite`,
  `dite`, `get`, `set`, `modify`, `emit`, `choose`, `liftExcept`, the list loops) are the closure
  rules for a proof by hand. `mem_pres` proves `MemPres L x` by the walker.
* **What the walker leaves to the caller**: `iter`, `runBM` and recursive functions (no `Fixes`
  rule; a proof by hand, or a leaf per definition), and a `set` of a state read by `get` with
  another component changed. `MemPres.set` asks that *every* state share the written state's
  memory, which holds only of a constant memory; the write-back of the state read is
  `MemPres.get_set` (through `FixesFrom`, `FVM/Core/Effects/Fixes.lean`), or `MemPres.modify`.
* **The lift.** `LTriple.ofPresR`: a step that leaves the memory alone, with a plain triple for
  every owned part `r` (the triple's assertions are the local ones at `r`), has the local triple.
  `LTriple.ofPres` (`FVM/Core/Memory/Prog.lean`) is its case of a triple that does not read the
  owned part, the owned part a conjunct. `LTriple.ofPresWP` lifts a transformer-style specification
  (`∀ Q E, Triple x (pre Q E) Q E`, the form that `vcgen`'s `@[spec]`s take): the local triple whose
  precondition is `pre` at the local postcondition, read at the owned part.
* **A specification that is the `wp` of a smaller program** (`Triple x (wp y Q E) Q E`, a
  language's per-step `@[spec]`s stated as the program they run): `LTriple.ofWP` and
  `LTriple.ofWP_bind` replace `x` by `y` in a local triple (`wp_bind_le` for the bind), with no
  `MemPres`.
* **Facts on the state across a step that keeps it.** The assertion beside a local specification
  is a resource, which holds no fact on the state. A step that keeps a projection `f` of the state
  (`Fixes f x`) passes any fact on it: `triple_of_fixes` (the plain triple from `Φ (f s)` to
  `Φ (f s)`, every error and divergence allowed) and `LTriple.keepFact`, a local triple of the
  step with `Φ (f s)` conjoined to its pre- and postcondition. `fixes_memOp`: a request that
  returns the memory it ran on (a read) keeps every projection of the state.

`lvcgen` (`FVM/Core/Memory/VCGen.lean`) uses the plain triples tagged `@[lspec_pres]` on a step no
local triple covers: as the `wp` of a smaller program, as a deterministic or guarded step, and last
by the lift, with `mem_pres` for its `MemPres` side goal.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type} {L : Lens σ μ} {α β : Type}

/-! ## `MemPres` is `Fixes` at the lens -/

/-- **`MemPres L x` is `Fixes L.get x`**: both say that every run that ends keeps the memory. -/
theorem memPres_iff_fixes {x : SemM ε σ E α} : MemPres L x ↔ Fixes L.get x :=
  ⟨fun h => Fixes.of_run h, fun h _ _ _ _ _ hr => h.run hr⟩

namespace MemPres

theorem of_fixes {x : SemM ε σ E α} (h : Fixes L.get x) : MemPres L x :=
  memPres_iff_fixes.2 h

theorem fixes {x : SemM ε σ E α} (h : MemPres L x) : Fixes L.get x :=
  memPres_iff_fixes.1 h

protected theorem pure (a : α) : MemPres L (Pure.pure a : SemM ε σ E α) :=
  of_fixes (Fixes.pure' a)

protected theorem throw (e : ε) : MemPres L (MonadExcept.throw e : SemM ε σ E α) :=
  of_fixes (Fixes.throw' e)

protected theorem bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} (hx : MemPres L x)
    (hf : ∀ a, MemPres L (f a)) : MemPres L (x >>= f) :=
  of_fixes (hx.fixes.bind fun a => (hf a).fixes)

protected theorem map {x : SemM ε σ E α} {g : α → β} (hx : MemPres L x) :
    MemPres L (g <$> x) :=
  of_fixes hx.fixes.map

protected theorem tryCatch {x : SemM ε σ E α} {h : ε → SemM ε σ E α} (hx : MemPres L x)
    (hh : ∀ e, MemPres L (h e)) : MemPres L (tryCatch x h) :=
  of_fixes (hx.fixes.tryCatch' fun e => (hh e).fixes)

protected theorem ite {c : Prop} [Decidable c] {x y : SemM ε σ E α} (hx : c → MemPres L x)
    (hy : ¬c → MemPres L y) : MemPres L (if c then x else y) :=
  of_fixes (Fixes.ite' (fun h => (hx h).fixes) fun h => (hy h).fixes)

protected theorem dite {c : Prop} [Decidable c] {x : c → SemM ε σ E α}
    {y : ¬c → SemM ε σ E α} (hx : ∀ h, MemPres L (x h)) (hy : ∀ h, MemPres L (y h)) :
    MemPres L (if h : c then x h else y h) :=
  of_fixes (Fixes.dite' (fun h => (hx h).fixes) fun h => (hy h).fixes)

protected theorem get : MemPres L (MonadState.get : SemM ε σ E σ) :=
  of_fixes Fixes.get'

/-- Writing a state `t` whose memory every state shares. For a state built from one read by `get`,
another field changed, use `MemPres.get_set` or `MemPres.modify`. -/
protected theorem set {t : σ} (ht : ∀ s, L.get t = L.get s) :
    MemPres L (MonadState.set t : SemM ε σ E PUnit) :=
  of_fixes (Fixes.set' ht)

/-- **Writing back the state read, another field changed** (`get`, then `set (g s)` with `g`
keeping the memory), through `FixesFrom` (`get_bind`, `set'`), which names the state read: the
closure rules cannot, since `MemPres.set` asks every state to share the written one's memory. -/
protected theorem get_set {g : σ → σ} (hg : ∀ s, L.get (g s) = L.get s) :
    MemPres L (get >>= fun s => set (g s) : SemM ε σ E PUnit) :=
  of_fixes (FixesFrom.to_fixes fun _ =>
    FixesFrom.get_bind fun s hs => FixesFrom.set' ((hg s).trans hs))

/-- A state update that keeps the memory (a setter of another field). -/
protected theorem modify {g : σ → σ} (hg : ∀ s, L.get (g s) = L.get s) :
    MemPres L (modify g : SemM ε σ E PUnit) :=
  of_fixes (Fixes.modify' hg)

protected theorem emit (e : E) : MemPres L (SemM.emit e : SemM ε σ E Unit) :=
  memPres_emit e

/-- An oracle choice, when its counter lies outside the memory. -/
protected theorem choose [HasTicks σ] {k : ChoiceKind}
    (hk : ∀ s, L.get (HasTicks.bump s k) = L.get s) :
    MemPres L (choose k : SemM ε σ E Nat) :=
  of_fixes (Fixes.choose' hk)

protected theorem liftExcept (x : Except ε α) : MemPres L (liftExcept x : SemM ε σ E α) :=
  of_fixes (Fixes.liftExcept' x)

protected theorem forIn_list {δ : Type} {xs : List δ} {b : β}
    {g : δ → β → SemM ε σ E (ForInStep β)} (hg : ∀ x b, MemPres L (g x b)) :
    MemPres L (forIn xs b g) :=
  of_fixes (Fixes.forIn_list fun x b => (hg x b).fixes)

protected theorem mapM_list {δ : Type} {g : δ → SemM ε σ E β} (hg : ∀ x, MemPres L (g x))
    {xs : List δ} : MemPres L (xs.mapM g) :=
  of_fixes (Fixes.mapM_list fun x => (hg x).fixes)

protected theorem foldlM_list {δ : Type} {g : β → δ → SemM ε σ E β}
    (hg : ∀ b x, MemPres L (g b x)) {xs : List δ} {b : β} : MemPres L (xs.foldlM g b) :=
  of_fixes (Fixes.foldlM_list fun b x => (hg b x).fixes)

end MemPres

/-- `mem_pres` proves `MemPres L x` by the walk of `Fixes L.get x` (`semwalk`, with the leaves a
language registers), closing the side goals of the state updates (`∀ s, L.get (g s) = L.get s`)
by `rfl` or `simp`; `mem_pres (disch := tac)` closes them with `tac` instead. What the walk cannot
decompose is left open: `iter`, `runBM`, recursion, and a `set` of a state read by `get`
(`MemPres.get_set` by hand; see the module doc). -/
syntax (name := memPresTac) "mem_pres" (" (" &"disch" " := " tacticSeq ")")? : tactic

macro_rules
  | `(tactic| mem_pres) =>
    `(tactic| (refine MemPres.of_fixes ?_; semwalk (disch :=
      first | (intros; rfl) | (intros; simp))))
  | `(tactic| mem_pres (disch := $d)) =>
    `(tactic| (refine MemPres.of_fixes ?_; semwalk (disch := $d)))

/-! ## The lift of plain triples -/

variable {P : SAssn Blk Loc Cell Info σ E} {Q : α → SAssn Blk Loc Cell Info σ E}
  {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **The lift.** A step that leaves the memory alone, with a plain triple at every owned
part `r` (precondition `P · · · r`, postcondition `Q v · · · r`, errors in `QE e · · r`), has the
local triple: the owned part the precondition names is owned, unchanged, at the end. -/
theorem LTriple.ofPresR {x : SemM ε σ E α} (hx : MemPres L x)
    (ht : ∀ r, Triple x (fun o s hi => P o s hi r) (fun v o s hi => Q v o s hi r)
      (fun e s hi => QE e s hi r, D)) :
    LTriple L x P Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP⟩ => ?_⟩
  have hw := (ht r₂).le_wp o s hi hP
  rw [wp_eq] at hw ⊢
  revert hw
  cases hrun : x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    have hg := hx o s l res s' hrun
    cases res with
    | ok a => intro hQ; dsimp only; rw [hg]; exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hQ⟩
    | error e => intro hE; dsimp only; rw [hg]; exact ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hE⟩
  | div t => exact id

/-- **A plain triple of a step that leaves the memory alone, from a known start**: from the
state `s₀`, the step also ends with `s₀`'s memory (the fact the lift's strongest postcondition
keeps, `vc_pres_bind_sp`). -/
theorem MemPres.triple_from {x : SemM ε σ E α} (hx : MemPres L x) {s₀ : σ} {pre : Assn σ E}
    {post : α → Assn σ E} {EP : EPost ε σ E}
    (ht : Triple x (fun o s hi => s = s₀ ∧ pre o s hi) post EP) :
    Triple x (fun o s hi => s = s₀ ∧ pre o s hi)
      (fun v o s hi => L.get s = L.get s₀ ∧ post v o s hi) EP := by
  obtain ⟨EU, D⟩ := EP
  refine ⟨fun o s hi hp => ?_⟩
  have hw := ht.le_wp o s hi hp
  rw [wp_eq] at hw ⊢
  revert hw
  cases hrun : x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    have hg := hx o s l res s' hrun
    cases res with
    | ok a => intro hQ; exact ⟨hp.1 ▸ hg, hQ⟩
    | error e => exact id
  | div t => exact id

/-- **The lift of a transformer-style specification** (`∀ Q E, Triple x (pre Q E) Q E`, as
`vcgen`'s `@[spec]`s are stated): for a step that leaves the memory alone, the local triple whose
precondition is `pre` at the local postcondition read at the owned part. -/
theorem LTriple.ofPresWP {x : SemM ε σ E α} (hx : MemPres L x)
    {pre : (α → Assn σ E) → EPost ε σ E → Assn σ E}
    (hspec : ∀ (Q : α → Assn σ E) (EP : EPost ε σ E), Triple x (pre Q EP) Q EP)
    (Q : α → SAssn Blk Loc Cell Info σ E) (QE : SEAssn Blk Loc Cell Info ε σ E) (D : DivPost E) :
    LTriple L x
      (fun o s hi r => pre (fun v o s hi => Q v o s hi r) (fun e s hi => QE e s hi r, D) o s hi)
      Q QE D :=
  LTriple.ofPresR hx fun _ => hspec _ _

/-! ## A step through the `wp` of a smaller program -/

/-- **The `wp` of a bind is at most the first step's `wp` at the continuation's**: on `SemM` both
read the same run (the converse is `WPMonad.bind_le_wp_bind`). -/
theorem wp_bind_le {x : SemM ε σ E α} {f : α → SemM ε σ E β} {Q : β → Assn σ E}
    {EU : ε → σ → List E → Prop} {o : Orc} {s : σ} {h : List E}
    (hw : wp (x >>= f) Q (EU, D) o s h) : wp x (fun a => wp (f a) Q (EU, D)) (EU, D) o s h := by
  rw [wp_eq, run_bind] at hw
  rw [wp_eq]
  cases hx : x.run o s with
  | div t => rw [hx] at hw; exact hw
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    rw [hx] at hw
    cases r with
    | error e => simpa using hw
    | ok a =>
      dsimp only
      rw [wp_eq]
      simp only [T.ret_bind] at hw
      cases hf : (f a).run o s' with
      | div t => rw [hf] at hw; simpa using hw
      | ret l' p' =>
        obtain ⟨r', s''⟩ := p'
        rw [hf] at hw
        cases r' <;> simpa using hw

/-- **A step through a specification that is the `wp` of a smaller program** (`Triple x (wp y Q E)
Q E` at every postcondition, the form of a `@[spec]` that rewrites a definition to the program
`vcgen` walks): a local triple of `y` is one of `x`, beside every assertion. No `MemPres` is
needed: the specification holds at every postcondition, those with an assertion beside them
included. -/
theorem LTriple.ofWP {x y : SemM ε σ E α}
    (hxy : ∀ (Q : α → Assn σ E) (EP : EPost ε σ E), Triple x (wp y Q EP) Q EP)
    (h : LTriple L y P Q QE D) : LTriple L x P Q QE D :=
  fun R => ⟨fun o s hi hpre => (hxy _ _).le_wp o s hi ((h R).le_wp o s hi hpre)⟩

/-- `LTriple.ofWP` followed by the rest of the program (`wp_bind_le`). -/
theorem LTriple.ofWP_bind {x y : SemM ε σ E α} {f : α → SemM ε σ E β}
    {Q' : β → SAssn Blk Loc Cell Info σ E}
    (hxy : ∀ (Q : α → Assn σ E) (EP : EPost ε σ E), Triple x (wp y Q EP) Q EP)
    (h : LTriple L (y >>= f) P Q' QE D) : LTriple L (x >>= f) P Q' QE D := by
  intro R
  refine ⟨fun o s hi hpre => ?_⟩
  have hy := wp_bind_le ((h R).le_wp o s hi hpre)
  exact WPMonad.bind_le_wp_bind (m := SemM ε σ E) x f _ _ o s hi
    ((hxy (fun a => wp (f a) _ _) _).le_wp o s hi hy)

/-! ## Facts on the state across a step that keeps it -/

/-- **A step that keeps a projection keeps every fact on it**: the plain triple of
`Fixes f x`, a fact `Φ (f s)` from the start to every return, every error and divergence
allowed. -/
theorem triple_of_fixes {x : SemM ε σ E α} {γ : Type} {f : σ → γ} (hk : Fixes f x)
    (Φ : γ → Prop) :
    Triple x (fun _ s _ => Φ (f s)) (fun _ _ s _ => Φ (f s))
      (fun _ _ _ => True, fun _ => True) := by
  refine ⟨fun o s hi hp => ?_⟩
  rw [wp_eq]
  cases hrun : x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a => show Φ (f s'); rw [hk.run hrun]; exact hp
    | error e => trivial
  | div t => trivial

/-- **A fact on the state passes a step that keeps it**: a local triple of a step that keeps the
projection `f` (`Fixes f x`) holds with a fact `Φ (f s)` added to its precondition and to its
postcondition (`LTriple.andTriple`, `triple_of_fixes`). The fact is no resource, so no assertion
beside the step carries it: a specification states only what it owns, and this rule carries the
facts on the state across it. `lvcgen` uses it at `f = id` (`vc_spec_keep`, `vc_spec_bind_keep`). -/
theorem LTriple.keepFact {x : SemM ε σ E α} {γ : Type} {f : σ → γ} (hk : Fixes f x)
    (Φ : γ → Prop) (h : LTriple L x P Q QE D) :
    LTriple L x (fun o s hi r => P o s hi r ∧ Φ (f s))
      (fun v o s hi r => Q v o s hi r ∧ Φ (f s)) QE D :=
  h.andTriple (triple_of_fixes hk Φ)

/-- **A request that returns the memory it ran on keeps the state** (a load): through the lens's
`set_get`, every projection of the state is kept. -/
theorem fixes_memOp {ι : Err → ε} {β γ : Type} {f : σ → γ} {o : Op β}
    (ho : ∀ (m : μ) v m', MemModel.run o m = .ok (v, m') → m' = m) :
    Fixes f (memOp L ι o : SemM ε σ E β) := by
  refine Fixes.of_run fun orc s l r s' h => ?_
  rw [run_memOp] at h
  cases hm : MemModel.run o (L.get s) with
  | ok p =>
    obtain ⟨v, m'⟩ := p
    simp only [hm] at h
    cases h
    rw [ho _ _ _ hm, L.set_get]
  | error e => simp only [hm] at h; cases h; rfl

end FVM.Memory
