import FVM.Core.Machine.Stack
import FVM.Core.Trace.WP
import FVM.Core.Trace.Stack
import FVM.Core.Trace.Partial
import FVM.Core.Effects.Oracle

/-!
# The semantic monad `SemM`

```
SemM ε σ E := ReaderT Orc (ExceptT ε (StateT σ (T E)))
--            choices     outcomes     state      trace + result; `div t` = divergence with trace t
```

A language picks the outcome type `ε`, the state `σ` and the event type `E`; the layer keeps them
as parameters (docs: effects layer, "Four effects in one monad"). The order of the transformers is
a design decision:

* **the oracles in a reader**: by typing, no command changes the oracles that the commands after it
  read (`withReader` changes them only inside its argument), and a triple quantifies over them, so
  it holds whichever way the choices go (docs: effects layer, "Why the oracles are in a reader");
* **outcomes outside the state**: an outcome's postcondition sees the state at the throw, and a
  catch does not roll the state back; in the other order `set s; throw e = throw e`
  (docs: machine layer, "The monad SemB and its base"); the trace base keeps the events in either
  order (docs: effects layer, "Why outcomes sit outside the state");
* **`T` at the base**: a diverging run keeps its trace (`FVM/Core/Trace/T.lean`).

**The monad inside the reader.** `SemM ε σ E` is `ReaderT Orc (SemT ε σ E)`, and `SemT ε σ E` is
`SemB ε σ (T E)` (`FVM/Core/Machine/Stack.lean`, `FVM/Core/Trace/Stack.lean`), by `rfl`. Statements
that hold at fixed oracles are stated there, reader-free (on a generic base when they only need a
result view); they hold on `SemM` at each oracle through `SemM.run_eq_semB` and the other bridges
(docs: bases, "One theorem on four monads"). Write `ReaderT.run x o` for the computation of `SemT`
at the oracles `o`: on a `SemM` term, `x.run` is `SemM.run`.

**Every type class but the result views.** `WPMonad` (for `vcgen`), `CCPO`, `MonoBind`,
`MonadTail` (for `partial_fixpoint`), `BindAdm` (for the iteration laws and machine = big step),
`Stuck` (for `iterFuel`) and `PartialWP` (for partial correctness under `divOK`) are all found by
instance search. The `example`s that follow check the first five, and
`FVM/Tests/Core/Effects/Monad.lean` the last two; `stuck_spec` (`FVM/Core/Effects/Bounded.lean`)
uses `Stuck`. The result views are not found, since FVM lifts them through `StateT` only (docs:
effects layer, "The type classes of SemM"). The `wp` has the shape

```
wp : SemM ε σ E α → (α → Orc → σ → List E → Prop)   -- result, oracles, state, history
       → (ε → σ → List E → Prop) × DivPost E         -- per outcome; whole trace if divergent
       → Orc → σ → List E → Prop
```

**The divergence postcondition** (docs: effects layer, "Weakest preconditions on SemM"). The
exception postcondition is a pair: one predicate per outcome, and the divergence postcondition
`D : DivPost E` on the whole trace of a diverging run. Partial correctness, total correctness and
eventful divergence are `DivPost.partial`, `DivPost.total` and `DivPost.eventful`
(`FVM/Core/Trace/WP.lean`); a triple is admissible, hence provable by fixpoint induction, when `D`
is (`adm_wp`, `adm_triple`): partial correctness is admissible, and `DivPost.always G`, an event
predicate on every event of a run that never ends, is admissible after a history that meets it
(`adm_triple_always`); total correctness and eventful divergence are not (`not_wp_bot_total`;
`T.not_adm_wp_eventful`). An event predicate on every event of every run: `safePost`, `safeEPost`,
`wp_safe_iff` (section below).

**Credits.** That the order of the transformers can change the meaning of a program comes from
Liang, Hudak and Jones (1995); `SemM` keeps the order of `SemB`, which puts the outcomes outside
the state so that the outcome postcondition reads the state at the throw
(docs: credits, "The machine layer").
-/

open Lean.Order Std.WP

namespace FVM

/-- The semantic monad: the oracles in a reader, outcomes, state, and the trace base. -/
abbrev SemM (ε σ E : Type) := ReaderT Orc (ExceptT ε (StateT σ (T E)))

namespace SemM

variable {ε σ E α β : Type}

/-- Assertions over `SemM`: oracles, state, history. -/
abbrev Assn (σ E : Type) := Orc → σ → List E → Prop

/-- The exception postcondition of `SemM`: one predicate per outcome, and the divergence
postcondition. -/
abbrev EPost (ε σ E : Type) := (ε → σ → List E → Prop) × DivPost E

/-! ## The type class instances, together -/

example : WPMonad (SemM ε σ E) (Assn σ E) (EPost ε σ E) := inferInstance
example : LawfulMonad (SemM ε σ E) := inferInstance
example : ∀ α, CCPO (SemM ε σ E α) := fun _ => inferInstance
example : MonoBind (SemM ε σ E) := inferInstance
example : MonadTail (SemM ε σ E) := inferInstance
example : BindAdm (SemM ε σ E) := inferInstance
/-- Generic code asks for `MonoBind` over the CCPO-derived order; `FVM/Core/Order.lean`'s bridge
makes it resolve. -/
example :
    @MonoBind (SemM ε σ E) _ (fun α => (inferInstance : CCPO (SemM ε σ E α)).toPartialOrder) :=
  inferInstance
/-- The `MonadTail` CCPO is the core CCPO: one order. -/
example : (inferInstance : CCPO (SemM ε σ E Nat)) =
    @MonadTail.instCCPO (SemM ε σ E) _ inferInstance Nat ⟨0⟩ := rfl

/-! ## The run at fixed oracles and state -/

/-- The run of a computation at fixed oracles and initial state: a run of the base `T`. -/
def run (x : SemM ε σ E α) (o : Orc) (s : σ) : T E (Except ε α × σ) := (x o).run s

/-- **Extensionality**: computations with the same run at every oracle and initial state are
equal (`SemM` unfolds to a function of both). An equation between programs is proved run by run,
then rewrites under binds, loops and handlers. -/
theorem ext {x y : SemM ε σ E α} (h : ∀ o s, x.run o s = y.run o s) : x = y := by
  funext o s
  exact h o s

/-- `SemM` is the oracle reader over `SemT`, the trace layer's monad. -/
example : SemM ε σ E = ReaderT Orc (SemT ε σ E) := rfl

/-- **The run bridge**: a run at fixed oracles is the run of the trace layer's monad at those
oracles. -/
theorem run_eq_semB (x : SemM ε σ E α) (o : Orc) (s : σ) :
    x.run o s = SemB.run (ReaderT.run x o) s := rfl

@[simp] theorem run_pure (a : α) (o : Orc) (s : σ) :
    (pure a : SemM ε σ E α).run o s = .ret [] (.ok a, s) := rfl

theorem run_bind (x : SemM ε σ E α) (f : α → SemM ε σ E β) (o : Orc) (s : σ) :
    (x >>= f).run o s = (x.run o s >>= fun p => match p with
      | (.ok a, s') => (f a).run o s'
      | (.error e, s') => pure (.error e, s')) := by
  show (x o s >>= fun p => ExceptT.bindCont (fun a => f a o) p.1 p.2) = _
  congr 1; funext p; obtain ⟨r, s'⟩ := p; cases r <;> rfl

@[simp] theorem run_throw (e : ε) (o : Orc) (s : σ) :
    (throw e : SemM ε σ E α).run o s = .ret [] (.error e, s) := rfl

/-- The `wp` of a computation is the `wp` of its run in `T`. -/
theorem wp_eq_run (x : SemM ε σ E α) (post : α → Assn σ E) (EU : ε → σ → List E → Prop)
    (D : DivPost E) (o : Orc) (s : σ) (h : List E) :
    wp x post (EU, D) o s h =
      wp (x.run o s) (fun p => pushExcept (fun a => post a o) EU p.1 p.2) D h := rfl

/-- **The canonical unfolding** of `wp` on `SemM`: a three-way case on the run. Rewrite with it to
case-split a `wp` on the run. -/
theorem wp_eq (x : SemM ε σ E α) (post : α → Assn σ E) (EU : ε → σ → List E → Prop)
    (D : DivPost E) (o : Orc) (s : σ) (h : List E) :
    wp x post (EU, D) o s h = match x.run o s with
      | .ret l (.ok a, s') => post a o s' (h ++ l)
      | .ret l (.error e, s') => EU e s' (h ++ l)
      | .div t => D (Str.prepend h t) := by
  rw [wp_eq_run]
  cases x.run o s with
  | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> rfl
  | div t => rfl

/-- A triple is `wp` entailment at every oracle, state and history: it quantifies over the
oracles, so it holds whichever way the choices go. -/
theorem triple_iff (x : SemM ε σ E α) (pre : Assn σ E) (post : α → Assn σ E) (Q : EPost ε σ E) :
    Triple x pre post Q ↔ ∀ o s h, pre o s h → wp x post Q o s h :=
  ⟨fun t => t.le_wp, fun t => ⟨t⟩⟩

/-- **`wp` is monotone at one oracle** in the postcondition and in the outcome postcondition, at
any divergence postcondition: the implications are needed only at the oracle of the run. -/
theorem wp_mono_at {x : SemM ε σ E α} {post post' : α → Assn σ E}
    {EU EU' : ε → σ → List E → Prop} {D : DivPost E} {o : Orc}
    (hp : ∀ a s h, post a o s h → post' a o s h) (he : ∀ e s h, EU e s h → EU' e s h)
    {s : σ} {h : List E} : wp x post (EU, D) o s h → wp x post' (EU', D) o s h := by
  rw [wp_eq, wp_eq]
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok a => exact hp _ _ _
    | error e => exact he _ _ _
  | div t => exact id

/-! ## The command of the base -/

/-- Emit an observable event: the base's one command, lifted. -/
def emit (e : E) : SemM ε σ E Unit := monadLift (T.emit e : T E Unit)

@[simp] theorem run_emit (e : E) (o : Orc) (s : σ) :
    (emit e : SemM ε σ E Unit).run o s = .ret [e] (.ok (), s) := rfl

/-- Provisional: `emit e` appends `e` to the history. Registered for `vcgen`. -/
@[spec] theorem emit_spec (e : E) (post : Unit → Assn σ E) (Q : EPost ε σ E) :
    Triple (emit e : SemM ε σ E Unit) (fun o s h => post () o s (h ++ [e])) post Q :=
  ⟨fun _ _ _ hp => hp⟩

/-! ## Admissibility: the divergence postcondition decides -/

/-- A predicate of the run at fixed oracles and state is admissible on `SemM` when it is on `T`:
the order of `SemM` is pointwise in the oracles and the state. -/
theorem adm_run {Q : T E (Except ε α × σ) → Prop} (hQ : admissible Q) (o : Orc) (s : σ) :
    admissible (fun x : SemM ε σ E α => Q (x.run o s)) :=
  admissible_apply (β := fun _ : Orc => ExceptT ε (StateT σ (T E)) α) (fun _ y => Q (y.run s)) o
    (admissible_apply (β := fun _ : σ => T E (Except ε α × σ)) (fun _ z => Q z) s hQ)

/-- **Admissibility of `wp` on `SemM`**, for any outcome postcondition and any divergence
postcondition admissible on streams (after the history). -/
theorem adm_wp (post : α → Assn σ E) (EU : ε → σ → List E → Prop) (D : DivPost E) (o : Orc)
    (s : σ) (h : List E) (hD : admissible (fun t => D (Str.prepend h t))) :
    admissible (fun x : SemM ε σ E α => wp x post (EU, D) o s h) :=
  adm_run (T.adm_wp _ D h hD) o s

/-- Partial correctness is admissible on `SemM`: fixpoint induction proves partial-correctness
triples, with no measure (docs: program-logic layer, "Admissible triples"). -/
theorem adm_wp_partial (post : α → Assn σ E) (EU : ε → σ → List E → Prop) (o : Orc) (s : σ)
    (h : List E) : admissible (fun x : SemM ε σ E α => wp x post (EU, DivPost.partial) o s h) :=
  adm_run (T.adm_wp_partial _ h) o s

/-- Triples are admissible when the divergence postcondition is, after every history the
precondition allows: the admissibility side condition of fixpoint induction (docs: bases,
"Admissibility decides the proof method"). -/
theorem adm_triple (pre : Assn σ E) (post : α → Assn σ E) (EU : ε → σ → List E → Prop)
    (D : DivPost E) (hD : ∀ o s h, pre o s h → admissible (fun t => D (Str.prepend h t))) :
    admissible (fun x : SemM ε σ E α => Triple x pre post (EU, D)) := by
  simp only [triple_iff]
  refine admissible_pi _ fun o => admissible_pi _ fun s => admissible_pi _ fun h => ?_
  intro c hc hall hp
  exact adm_wp post EU D o s h (hD o s h hp) c hc fun x hx => hall x hx hp

/-- Partial-correctness triples are admissible. -/
theorem adm_triple_partial (pre : Assn σ E) (post : α → Assn σ E) (EU : ε → σ → List E → Prop) :
    admissible (fun x : SemM ε σ E α => Triple x pre post (EU, DivPost.partial)) :=
  adm_triple pre post EU _ fun _ _ _ _ => admissible_const_true

/-- Triples whose divergence postcondition is `DivPost.always G` are admissible when the
precondition guarantees a history that meets `G`. -/
theorem adm_triple_always (pre : Assn σ E) (post : α → Assn σ E) (EU : ε → σ → List E → Prop)
    (G : Nat → E → Prop) (hpre : ∀ o s h, pre o s h → SafeHist G h) :
    admissible (fun x : SemM ε σ E α => Triple x pre post (EU, DivPost.always G)) :=
  adm_triple pre post EU _ fun o s h hp => T.adm_always_prepend G h (hpre o s h hp)

/-! ## An event predicate on every event of every run

`DivPost.always G` constrains diverging runs only. To ask `G` of every event a run emits, whether
it returns, throws an outcome or diverges, the history must meet `G` in all three postconditions.
`safePost` and `safeEPost` add that conjunct to the normal and outcome postconditions, and take
`DivPost.always G` as the divergence postcondition (`wp_safe_iff`). -/

/-- The normal postcondition that asks `G` of every event: the final history meets `G`, and
`post`. -/
def safePost (G : Nat → E → Prop) (post : α → Assn σ E) : α → Assn σ E :=
  fun a o s h => SafeHist G h ∧ post a o s h

/-- The exception postcondition that asks `G` of every event: on an outcome the history meets `G`
and `EU` holds; on divergence every event of the whole trace meets `G`. -/
def safeEPost (G : Nat → E → Prop) (EU : ε → σ → List E → Prop) : EPost ε σ E :=
  (fun e s h => SafeHist G h ∧ EU e s h, DivPost.always G)

@[simp] theorem safePost_apply (G : Nat → E → Prop) (post : α → Assn σ E) (a : α) (o : Orc)
    (s : σ) (h : List E) : safePost G post a o s h = (SafeHist G h ∧ post a o s h) := rfl
@[simp] theorem safeEPost_fst (G : Nat → E → Prop) (EU : ε → σ → List E → Prop) :
    (safeEPost G EU).1 = fun e s h => SafeHist G h ∧ EU e s h := rfl
@[simp] theorem safeEPost_snd (G : Nat → E → Prop) (EU : ε → σ → List E → Prop) :
    (safeEPost (σ := σ) G EU).2 = DivPost.always G := rfl

/-- **An event predicate on every event of every run, read off the run**: every event of the
history followed by the run meets `G` at its index, and, when the run halts, its result or outcome
satisfies `post` or `EU` (read through `pushExcept`). -/
theorem wp_safe_iff (x : SemM ε σ E α) (G : Nat → E → Prop) (post : α → Assn σ E)
    (EU : ε → σ → List E → Prop) (o : Orc) (s : σ) (h : List E) :
    wp x (safePost G post) (safeEPost G EU) o s h ↔
      DivPost.always G (Str.prepend h (x.run o s).events) ∧
        ∀ l r s', x.run o s = .ret l (r, s') →
          pushExcept (fun a => post a o s') (fun e => EU e s') r (h ++ l) := by
  rw [wp_eq_run]
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    simp only [T.wp_ret, T.events_ret, ← SafeHist.append_iff_always]
    have : pushExcept (fun a => safePost G post a o) (safeEPost G EU).1 r s' (h ++ l) ↔
        SafeHist G (h ++ l) ∧ pushExcept (fun a => post a o s') (fun e => EU e s') r (h ++ l) := by
      cases r <;> rfl
    rw [this]
    constructor
    · rintro ⟨hs, hp⟩; exact ⟨hs, by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact hp⟩
    · rintro ⟨hs, hp⟩; exact ⟨hs, hp _ _ _ rfl⟩
  | div t => simp

/-- Triples that ask `G` of every event of every run are admissible under a precondition that the
history meets `G`. -/
theorem adm_triple_safe (pre : Assn σ E) (post : α → Assn σ E) (EU : ε → σ → List E → Prop)
    (G : Nat → E → Prop) (hpre : ∀ o s h, pre o s h → SafeHist G h) :
    admissible (fun x : SemM ε σ E α => Triple x pre (safePost G post) (safeEPost G EU)) :=
  adm_triple_always pre _ _ G hpre

/-- The bottom of `SemM`: every run diverges silently. -/
def bot : SemM ε σ E α := fun _ _ => .div Str.empty

theorem bot_eq : (Lean.Order.bot : SemM ε σ E α) = bot :=
  PartialOrder.rel_antisymm (Lean.Order.bot_le _) (fun _ _ => T.bot_le _)

/-- The bottom meets no total `wp`, at any oracle, state and history: total correctness is not
admissible and needs a measure (docs: program-logic layer, "Partial and total correctness"). -/
theorem not_wp_bot_total (post : α → Assn σ E) (EU : ε → σ → List E → Prop) (o : Orc) (s : σ)
    (h : List E) : ¬ wp (bot : SemM ε σ E α) post (EU, DivPost.total) o s h := id

/-! ## Properties closed under the monad's structure

The walker's closure kit (`FVM.Core.Effects.Walk`) works on these, and a property that only needs
the monad, such as reading the oracles at the counters (`FVM.Core.Effects.TickRead`), derives its
rules for the loops from them. -/

section Closed
variable {γ : Type}

/-- **A property closed under the monad's structure**: it holds of `pure` and is closed under
`bind`. The other structural rules of the walk follow (`Closed.map`, `Closed.mapM`, …). -/
class Closed (Φ : (α : Type) → SemM ε σ E α → Prop) : Prop where
  /-- the property holds of `pure` -/
  pure : ∀ {α : Type} (a : α), Φ α (Pure.pure a)
  /-- the property is closed under `bind` -/
  bind : ∀ {α β : Type} {x : SemM ε σ E α} {f : α → SemM ε σ E β}, Φ α x → (∀ a, Φ β (f a)) →
    Φ β (x >>= f)

namespace Closed

variable {Φ : (α : Type) → SemM ε σ E α → Prop} [Closed Φ]

theorem map (g : α → β) {x : SemM ε σ E α} (hx : Φ α x) : Φ β (g <$> x) := by
  rw [map_eq_pure_bind]; exact Closed.bind hx fun _ => Closed.pure _

/-- `discard x` (`do discard <| …`) is a `map`. -/
theorem discard {x : SemM ε σ E α} (hx : Φ α x) : Φ PUnit (Functor.discard x) := by
  show Φ _ (Functor.mapConst () x)
  rw [LawfulFunctor.map_const]; exact map _ hx

/-- `List.mapM`: a finite sequence of binds. -/
theorem mapM {f : α → SemM ε σ E β} (hf : ∀ a, Φ β (f a)) : ∀ l : List α, Φ (List β) (l.mapM f)
  | [] => Closed.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact Closed.bind (hf a) fun _ => Closed.bind (mapM hf l) fun _ => Closed.pure _

/-- A `for … in` loop over a list: bounded by the list. -/
theorem forIn {f : α → γ → SemM ε σ E (ForInStep γ)} (hf : ∀ a b, Φ (ForInStep γ) (f a b)) :
    ∀ (l : List α) (b : γ), Φ γ (forIn l b f)
  | [], _ => Closed.pure _
  | a :: l, b => by
    rw [List.forIn_cons]
    refine Closed.bind (hf a b) fun r => ?_
    cases r with
    | done c => exact Closed.pure _
    | yield c => exact forIn hf l c

/-- A `for … in` loop over an array: the loop over its list. -/
theorem forIn_array {f : α → γ → SemM ε σ E (ForInStep γ)} (hf : ∀ a b, Φ (ForInStep γ) (f a b))
    (l : Array α) (b : γ) : Φ γ (ForIn.forIn l b f) := by
  rw [← Array.forIn_toList]; exact Closed.forIn hf _ _

/-- `List.foldlM`: a finite sequence of binds. -/
theorem foldlM {f : γ → α → SemM ε σ E γ} (hf : ∀ b a, Φ γ (f b a)) :
    ∀ (l : List α) (b : γ), Φ γ (l.foldlM f b)
  | [], _ => Closed.pure _
  | a :: l, b => by
    rw [List.foldlM_cons]
    exact Closed.bind (hf b a) fun c => foldlM hf l c

end Closed

end Closed

/-! `partial_fixpoint` sees through `bind`, `map`, `seq` and the monadic traversals (core), `iter`
(`monotone_iter`, `FVM/Core/Iter.lean`), `T.prepend` (`FVM/Core/Trace/T.lean`) and `withReader`
(`monotone_withReader`, `FVM/Core/IterMorph.lean`).
`throw`, and `tryCatch` that does not enclose a recursive call, need nothing
(`FVM/Tests/Core/Effects/Monad.lean`); a `tryCatch` around a recursive call needs the iteration
layer's `monotone_tryCatch_ReaderT` (`FVM/Core/Iteration/Combinators.lean`). -/

end SemM

end FVM
