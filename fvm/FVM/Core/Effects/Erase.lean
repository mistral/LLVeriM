import FVM.Core.Machine.Morph
import FVM.Core.Trace.Erase
import FVM.Core.Effects.Monad

/-!
# Erasure of the semantic monad to the log base

`LogM ε σ E` is the semantic monad over the log base `LogBase E`: the events are kept in the log,
the state of the log base, and a diverging run is `none` and loses its trace.
`SemM.erase` maps `SemM` to it (`T.erase` pointwise in the oracles and the state; docs: effects
layer, "The monad LogM and the erasure"), and

* is an `IterMorph`, so it commutes with `iter` (`SemM.erase_iter`), hence with every loop and
  with the explicit-stack machine, which is an `iter`. The big-step call is a `partial_fixpoint`,
  not an `iter`: the erasure reaches it only through the machine theorem `runM_call_nil`
  (machine = big step), applied on both sides. So the machine and the big step of a frame semantics
  `F` erase to those of `F.erase`, `F` with each primitive erased (`FrameSem.erase`,
  `SemM.runM_erase`, `SemM.callBig_erase`, from `runM_map` and `callBig_map` of
  `FVM.Core.Machine.Morph`);
* maps the commands and combinators that its `@[simp]` lemmas cover to their `LogM` counterparts
  (`erase_pure`, `erase_bind`, `erase_map`, `erase_seqRight`, `erase_ite`, `erase_throw`,
  `erase_tryCatch`, `erase_read`, `erase_get`, `erase_set`, `erase_modify`, `erase_choose`;
  `erase_emit` appends the event to the log in the state), so `simp` computes the erasure of a
  program written with them; `withReader` has no such lemma;
* gives `none`, a run that never ends over the log base, exactly when the `SemM` run is a `div`
  (`SemM.erase_eq_none_iff`);
* turns a `LogM` specification into a `SemM` one with a constant divergence postcondition, and
  back (`SemM.wp_erase`, `SemM.triple_erase_iff`): a triple proved by `vcgen` on the `LogM`
  program holds on the `SemM` program (docs: effects layer, "Triples through the erasure").

`LogM` puts the outcomes outside the state, as `SemM` does, so the outcome postconditions of the
two monads have the same type and read the state at the throw on both sides (`wp_erase`).
-/

open Lean.Order Std.WP

namespace FVM

/-- The semantic monad over the log base: the events are kept in the log, the state of the log
base, and a diverging run is `none`. -/
abbrev LogM (ε σ E : Type) := ReaderT Orc (ExceptT ε (StateT σ (LogBase E)))

/-- `LogM` is the oracle reader over `SemB` at the log base, so every theorem on `SemB` applies to
it at each oracle, through `ReaderT.run x o` (its view is the `StateT` lift). -/
example {ε σ E : Type} : LogM ε σ E = ReaderT Orc (SemB ε σ (LogBase E)) := rfl

/-- Emitting over the log base: append the event to the log in the state. -/
def LogM.emit {ε σ E : Type} (e : E) : LogM ε σ E Unit := modifyThe (List E) (· ++ [e])

namespace SemM

variable {ε σ E α : Type}

/-- Erase the trace of diverging runs: `T.erase` at every oracle and state. -/
def erase (x : SemM ε σ E α) : LogM ε σ E α := fun o s => T.erase (x o s)

theorem erase_apply (x : SemM ε σ E α) (o : Orc) (s : σ) (h : List E) :
    erase x o s h = T.erase (x.run o s) h := rfl

/-- The erasure is an `IterMorph`: `T.erase`, lifted through the state, exception and reader
transformers. -/
theorem erase_iterMorph :
    IterMorph (m := SemM ε σ E) (n := LogM ε σ E) (fun _ => erase) :=
  T.erase_iterMorph.stateT.exceptT.readerT

/-! ## The erasure of the commands -/

/-- A program whose run halts at once, with no event, at every oracle and state erases to any
`LogM` program that returns the same pair there and leaves the log unchanged. -/
theorem erase_of_run_pure {x : SemM ε σ E α} {y : LogM ε σ E α}
    (h : ∀ o s, ∃ p, x.run o s = .ret [] p ∧ ∀ t, y o s t = some (p, t)) : erase x = y := by
  funext o s t
  obtain ⟨p, hx, hy⟩ := h o s
  rw [erase_apply, hx, hy, T.erase_ret, List.append_nil]

@[simp] theorem erase_pure (a : α) : erase (pure a : SemM ε σ E α) = pure a :=
  erase_iterMorph.map_pure a

@[simp] theorem erase_bind {β : Type} (x : SemM ε σ E α) (f : α → SemM ε σ E β) :
    erase (x >>= f) = (erase x >>= fun a => erase (f a)) :=
  erase_iterMorph.map_bind x f

@[simp] theorem erase_map {β : Type} (f : α → β) (x : SemM ε σ E α) :
    erase (f <$> x) = f <$> erase x := by
  rw [← bind_pure_comp, ← bind_pure_comp, erase_bind]; simp only [erase_pure]

@[simp] theorem erase_seqRight {β : Type} (x : SemM ε σ E α) (y : SemM ε σ E β) :
    erase (x *> y) = erase x *> erase y := by
  rw [seqRight_eq_bind, seqRight_eq_bind, erase_bind]

@[simp] theorem erase_ite (c : Prop) [Decidable c] (x y : SemM ε σ E α) :
    erase (if c then x else y) = if c then erase x else erase y := by
  split <;> rfl

@[simp] theorem erase_throw (e : ε) : erase (throw e : SemM ε σ E α) = throw e :=
  erase_of_run_pure fun _ _ => ⟨_, rfl, fun _ => rfl⟩

@[simp] theorem erase_read : erase (read : SemM ε σ E Orc) = read :=
  erase_of_run_pure fun _ _ => ⟨_, rfl, fun _ => rfl⟩

@[simp] theorem erase_get : erase (get : SemM ε σ E σ) = get :=
  erase_of_run_pure fun _ _ => ⟨_, rfl, fun _ => rfl⟩

@[simp] theorem erase_set (s' : σ) : erase (set s' : SemM ε σ E PUnit) = set s' :=
  erase_of_run_pure fun _ _ => ⟨_, rfl, fun _ => rfl⟩

@[simp] theorem erase_modify (f : σ → σ) : erase (modify f : SemM ε σ E PUnit) = modify f :=
  erase_of_run_pure fun _ _ => ⟨_, rfl, fun _ => rfl⟩

@[simp] theorem erase_choose [HasTicks σ] (k : ChoiceKind) :
    erase (choose k : SemM ε σ E Nat) = choose k :=
  erase_of_run_pure fun _ _ => ⟨_, rfl, fun _ => rfl⟩

/-- Emitting erases to appending the event to the log in the state. -/
@[simp] theorem erase_emit (e : E) : erase (emit e : SemM ε σ E Unit) = LogM.emit e := rfl

/-- Catching commutes with erasure: a caught outcome is a run that ended in both monads. -/
@[simp] theorem erase_tryCatch (x : SemM ε σ E α) (handler : ε → SemM ε σ E α) :
    erase (tryCatch x handler) = tryCatch (erase x) (fun e => erase (handler e)) := by
  funext o s t
  rw [erase_apply]
  cases hx : x.run o s with
  | div u =>
    have : (tryCatch x handler).run o s = .div u := by
      show (x o s >>= _) = _; rw [show x o s = x.run o s from rfl, hx]; rfl
    rw [this]
    show none = ((erase x o).run s).run t >>= _
    rw [show ((erase x o).run s).run t = erase x o s t from rfl, erase_apply, hx]; rfl
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    have hy : ((erase x o).run s).run t = some ((r, s'), t ++ l) := by
      show erase x o s t = _; rw [erase_apply, hx]; rfl
    cases r with
    | ok a =>
      have : (tryCatch x handler).run o s = .ret l (.ok a, s') := by
        show (x o s >>= _) = _; rw [show x o s = x.run o s from rfl, hx]
        show T.prepend l (T.ret [] _) = _; simp
      rw [this]
      show _ = ((erase x o).run s).run t >>= _
      rw [hy]; rfl
    | error e =>
      have : (tryCatch x handler).run o s = T.prepend l ((handler e).run o s') := by
        show (x o s >>= _) = _; rw [show x o s = x.run o s from rfl, hx]; rfl
      rw [this, T.erase_prepend]
      show _ = ((erase x o).run s).run t >>= _
      rw [hy]; rfl

/-- **Erasure commutes with `iter`**: the least fixpoint over `SemM`, erased, is the least
fixpoint over the log base. -/
theorem erase_iter {S R : Type} (step : S → SemM ε σ E (S ⊕ R)) (s : S) :
    erase (iter step s) = iter (fun s => erase (step s)) s :=
  erase_iterMorph.map_iter step s

/-- The erased run diverges exactly when the `SemM` run is a `div`, whatever its trace. -/
theorem erase_eq_none_iff (x : SemM ε σ E α) (o : Orc) (s : σ) (h : List E) :
    erase x o s h = none ↔ ∃ t, x.run o s = .div t := by
  rw [erase_apply, T.erase_eq_none_iff]

/-- **Specifications through the erasure**: the `wp` of the erased program over the log base is
the `wp` over `SemM` whose divergence postcondition ignores the trace. The assertions have the
same type; only the divergence component differs, `Unit → Prop` against `DivPost E`. -/
theorem wp_erase (x : SemM ε σ E α) (post : α → Orc → σ → List E → Prop)
    (EU : ε → σ → List E → Prop) (D : Unit → Prop) (o : Orc) (s : σ) (h : List E) :
    wp (erase x) post (EU, D) o s h = wp x post (EU, fun _ => D ()) o s h := by
  simp only [ReaderT.wp_apply_eq, ExceptT.wp_apply_eq, StateT.wp_apply_eq]
  show wp (T.erase (x o s) h) _ _ = wp (x o s) _ _ h
  cases x o s with
  | ret l p => obtain ⟨_ | _, _⟩ := p <;> rfl
  | div t => rfl

/-- **Triples through the erasure**: a triple over the log base for the erased program is the
triple over `SemM` with the constant divergence postcondition. -/
theorem triple_erase_iff (x : SemM ε σ E α) (pre : Orc → σ → List E → Prop)
    (post : α → Orc → σ → List E → Prop) (EU : ε → σ → List E → Prop) (D : Unit → Prop) :
    Triple (erase x) pre post (EU, D) ↔ Triple x pre post (EU, fun _ => D ()) := by
  constructor
  · exact fun hx => ⟨fun o s h hp => (wp_erase x post EU D o s h) ▸ hx.le_wp o s h hp⟩
  · exact fun hx => ⟨fun o s h hp => (wp_erase x post EU D o s h).symm ▸ hx.le_wp o s h hp⟩

/-- A triple proved over the log base for the erased program holds over `SemM`. -/
theorem triple_of_erase {x : SemM ε σ E α} {pre : Orc → σ → List E → Prop}
    {post : α → Orc → σ → List E → Prop} {EU : ε → σ → List E → Prop} {D : Unit → Prop}
    (hx : Triple (erase x) pre post (EU, D)) : Triple x pre post (EU, fun _ => D ()) :=
  (triple_erase_iff x pre post EU D).mp hx

end SemM

variable {C Fr R : Type}

/-! ## The erasure of a frame semantics, its machine and its big step -/

section Erase
variable {ε σ E : Type}

/-- `F` with each primitive erased (`SemM.erase`): the frame semantics over the log base, with the
events in the log. -/
abbrev FrameSem.erase (F : FrameSem (SemM ε σ E) C Fr R) : FrameSem (LogM ε σ E) C Fr R :=
  F.map fun _ => SemM.erase

namespace SemM

/-- **The machine over `T`, erased, is the machine over the log base.** -/
theorem runM_erase (F : FrameSem (SemM ε σ E) C Fr R) (s : MState C Fr R) :
    SemM.erase (runM F s) = runM F.erase s :=
  runM_map SemM.erase_iterMorph F s

/-- **The big step over `T`, erased, is the big step over the log base.** -/
theorem callBig_erase (F : FrameSem (SemM ε σ E) C Fr R) (c : C) :
    SemM.erase (callBig F c) = callBig F.erase c :=
  callBig_map SemM.erase_iterMorph F c

end SemM

end Erase

end FVM
