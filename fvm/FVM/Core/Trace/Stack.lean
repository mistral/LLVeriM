import FVM.Core.Machine.Frame
import FVM.Core.Machine.Stack
import FVM.Core.Trace.WP
import FVM.Core.Trace.Fuel

/-!
# The monad `SemT`: `SemB` over the trace base, without a reader

```
SemT ε σ E := SemB ε σ (T E) = ExceptT ε (StateT σ (T E))
```

The monad `SemB` (`FVM.Core.Machine.Stack`) over the trace base (docs: trace layer, "The monad
SemT"): a run from a state is a run of `T`, which emits events and may diverge with a stream. The
basic statements that need the trace base itself (a diverging run's stream, `T.emit`, the `DivPost`
of a `wp`) are stated here; adequacy is in `FVM.Core.Trace.Adequacy`. A
reader around `SemT` is removed at each reader value (`ReaderT.triple_run_iff` for triples,
`FVM.Core.Machine.Morph` for the machine and the big step; docs: machine layer, "Fixing the
reader").

The `wp` of `SemT` reads the state and the history:

```
wp : SemT ε σ E α → (α → σ → List E → Prop) → (ε → σ → List E → Prop) × DivPost E
       → σ → List E → Prop
```

Here: the canonical unfolding of `wp` on a run (`SemT.wp_eq_run`, the trace form of
`SemB.wp_eq_run`, and `SemT.wp_eq`), triples (`SemT.triple_iff`), the base's one command
(`SemT.emit`, `SemT.emit_spec`), the `vcgen` specification of `stuck` for every divergence
postcondition (`SemT.stuck_spec`), and the part of rule 2 that adequacy uses, on `SemT`
(docs: machine layer, "Three rules for a frame semantics", rule 2): `SemT.NoDiv` and
`FrameSem.PrimsNoDiv`, primitives that never diverge, whose runs end from every state
(docs: trace layer, "Loop-free primitives").
-/

open Lean.Order Std.WP

namespace FVM

/-- The monad `SemB` over the trace base: outcomes `ε`, state `σ`, events `E`. -/
abbrev SemT (ε σ E : Type) := SemB ε σ (T E)

namespace SemT

variable {ε σ E α : Type}

/-- The `wp` of a computation is the `wp` of its run in `T`. -/
theorem wp_eq_run (x : SemT ε σ E α) (post : α → σ → List E → Prop)
    (EU : ε → σ → List E → Prop) (D : DivPost E) (s : σ) (h : List E) :
    wp x post (EU, D) s h = wp (x.run s) (fun p => pushExcept post EU p.1 p.2) D h := rfl

/-- **The canonical unfolding** of `wp` on `SemT`: a three-way case on the run. -/
theorem wp_eq (x : SemT ε σ E α) (post : α → σ → List E → Prop) (EU : ε → σ → List E → Prop)
    (D : DivPost E) (s : σ) (h : List E) :
    wp x post (EU, D) s h = match x.run s with
      | .ret l (.ok a, s') => post a s' (h ++ l)
      | .ret l (.error e, s') => EU e s' (h ++ l)
      | .div t => D (Str.prepend h t) := by
  rw [wp_eq_run]
  cases x.run s with
  | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> rfl
  | div t => rfl

/-- A triple is `wp` entailment at every state and history. -/
theorem triple_iff (x : SemT ε σ E α) (pre : σ → List E → Prop) (post : α → σ → List E → Prop)
    (Q : (ε → σ → List E → Prop) × DivPost E) :
    Triple x pre post Q ↔ ∀ s h, pre s h → wp x post Q s h :=
  ⟨fun t => t.le_wp, fun t => ⟨t⟩⟩

/-- Emit the event `e`: the base's one command, lifted. -/
def emit (e : E) : SemT ε σ E Unit := monadLift (T.emit e : T E Unit)

@[simp] theorem run_emit (e : E) (s : σ) :
    (emit e : SemT ε σ E Unit).run s = .ret [e] (.ok (), s) := rfl

/-- Provisional: `emit e` appends `e` to the history. Registered for `vcgen`; its key is
`SemT.emit`, so it does not compete with the specification of another monad's `emit`. -/
@[spec] theorem emit_spec (e : E) (post : Unit → σ → List E → Prop)
    (Q : (ε → σ → List E → Prop) × DivPost E) :
    Triple (emit e : SemT ε σ E Unit) (fun s h => post () s (h ++ [e])) post Q :=
  ⟨fun _ _ hp => hp⟩

/-- Provisional: `stuck` diverges silently, so its `wp` reads only the divergence postcondition, at
the history. Where its fuel runs out, an unrolling continues with `stuck`, which partial correctness
accepts; under total correctness the precondition is `False`. Registered for `vcgen` at the default
priority, so it is tried before the generic `SemB.stuck_spec_total`, which covers total
correctness only. -/
@[spec] theorem stuck_spec (post : α → σ → List E → Prop) (EU : ε → σ → List E → Prop)
    (D : DivPost E) :
    Triple (stuck : SemT ε σ E α) (fun _ h => D (Str.prepend h Str.empty)) post (EU, D) :=
  ⟨fun _ _ hp => hp⟩

/-- `x` never diverges, from any state: every run is a `T.ret` (it may end with an outcome). -/
def NoDiv (x : SemT ε σ E α) : Prop := ∀ s, ∃ l y, x.run s = .ret l y

end SemT

/-- **Primitives that never diverge**, the part of rule 2 (loop-free primitives) that adequacy
uses, on `SemT`: the runs of `init`, `fstep` and `resume` end from every state, maybe with an
outcome. -/
structure FrameSem.PrimsNoDiv {ε σ E C Fr R : Type} (F : FrameSem (SemT ε σ E) C Fr R) : Prop where
  /-- `init` never diverges. -/
  init : ∀ c, (F.init c).NoDiv
  /-- `fstep` never diverges. -/
  fstep : ∀ fr, (F.fstep fr).NoDiv
  /-- `resume` never diverges. -/
  resume : ∀ fr r, (F.resume fr r).NoDiv

end FVM
