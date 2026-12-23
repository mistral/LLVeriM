import FVM.Core.Machine.Frame
import FVM.Core.Machine.Morph
import FVM.Core.Machine.Stack
import FVM.Core.Trace.Classify
import FVM.Core.Trace.StepActivation
import FVM.Core.Trace.Stack
import FVM.Core.Trace.Adequacy
import FVM.Core.Effects.Monad

/-!
# The machine over `SemM` at fixed oracles: the bridges, and primitives that never diverge

The theorems about the machine's runs are stated once, at fixed oracles: on the trace layer's monad
`SemT ε σ E` when they read the events of a run that never ends (adequacy, the three kinds of run,
the absence of silent divergence as a `wp`; `FVM.Core.Trace.Adequacy`), and on `SemB` over every
base with a result view otherwise. This module states none of them again on `SemM`. It holds the
bridges by which each of them holds on `SemM` at every oracle, in two or three lines, and the
assumption that adequacy takes, at every oracle (docs: bases, "One theorem on four monads").

**The bridges.** At fixed oracles a loop's run is the loop of its step on pairs (`SemM.cstep`,
`SemM.run_iter`), and the machine's event step `SemM.machineStep F o` is, by definition, the
reader-free one of the specialised frame semantics, `SemT.machineStep (F.at o)`
(`SemM.machineStep_at`; `SemM.mstep_at` for one machine step, `SemM.cstep_mstep_at` for the step on
pairs). With `SemM.run_eq_semB` (a
`SemM` run at fixed oracles is a run of the trace layer's monad) and the machine layer's
`runM_run_reader`, `callBig_run_reader`, `ReaderT.run_iter` and `ReaderT.triple_run_iff`, they move
the oracles out of a run, the machine, the big step, a fixpoint or a triple. A machine step is
computed from its primitive's run (`SemM.machineStep_eq_of_run`, with `SemM.mstep_noDiv` and
`SemM.run_map`).

**Primitives that never diverge, at every oracle,** is `FrameSem.PrimsNoDivAll`: at every oracle and
state, no primitive (`init`, `fstep`, `resume`) diverges, that is, the specialisation `F.at o` is
`PrimsNoDiv` at every `o` (`FrameSem.PrimsNoDivAll.at`, `FrameSem.primsNoDivAll_iff`). Its fields
are `SemM.NoDiv` at each oracle, which the walker proves by one walk of a primitive's body, with the
rules for `pure`, `throw`, `emit`, bind and map stated here (`FVM.Core.Effects.Walk`).

`cstep`, `SemM.NoDiv` and `machineStep` are plain definitions that a language unfolds: `SemM.NoDiv`
of a primitive whose run is a closed term holds by `fun _ => ⟨_, _, rfl⟩`, and
`simp only [machineStep, SemT.machineStep, toTStep]` unfolds a machine step.
-/

open Lean.Order Std.WP

namespace FVM

/-! ## The step of a loop on pairs at fixed oracles -/

namespace SemM

section Config
variable {ε σ E S R : Type}

/-- **The step of a loop on pairs** over `SemM` at fixed oracles: a pair is a loop state with the
state, and the step is a run in the trace base. It is `SemB.cstep` of the step at those oracles
(by `rfl`). -/
def cstep (step : S → SemM ε σ E (S ⊕ R)) (o : Orc) (p : S × σ) :
    T E ((S × σ) ⊕ (Except ε R × σ)) :=
  route <$> (step p.1).run o p.2

/-- **Fixing the oracles and the state commutes with `iter`**: the run of a loop over `SemM` is the
least fixpoint of its step on pairs (`SemB.run_iter` at fixed oracles). -/
theorem run_iter (step : S → SemM ε σ E (S ⊕ R)) (o : Orc) (s : S) (s₀ : σ) :
    (iter step s).run o s₀ = iter (cstep step o) (s, s₀) := by
  rw [SemM.run_eq_semB, _root_.ReaderT.run_iter]
  exact SemB.run_iter _ s s₀

end Config

end SemM

/-! ## Computations that never diverge at fixed oracles -/

namespace SemM

variable {ε σ E α β : Type}

/-- `x` never diverges at the oracles `o`, from any state. -/
def NoDiv (x : SemM ε σ E α) (o : Orc) : Prop := ∀ s, ∃ l y, x.run o s = .ret l y

/-- `NoDiv` at fixed oracles is `SemT.NoDiv` of the computation at those oracles. -/
theorem noDiv_iff {x : SemM ε σ E α} {o : Orc} : x.NoDiv o ↔ SemT.NoDiv (ReaderT.run x o) :=
  Iff.rfl

theorem noDiv_pure (a : α) (o : Orc) : NoDiv (pure a : SemM ε σ E α) o :=
  noDiv_iff.mpr (SemT.noDiv_pure a)

theorem noDiv_throw (e : ε) (o : Orc) : NoDiv (throw e : SemM ε σ E α) o :=
  noDiv_iff.mpr (SemT.noDiv_throw e)

theorem noDiv_emit (ev : E) (o : Orc) : NoDiv (emit ev : SemM ε σ E Unit) o :=
  noDiv_iff.mpr (SemT.noDiv_emit ev)

theorem noDiv_bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} {o : Orc} (hx : NoDiv x o)
    (hf : ∀ a, NoDiv (f a) o) : NoDiv (x >>= f) o :=
  noDiv_iff.mpr (SemT.noDiv_bind (noDiv_iff.mp hx) fun a => noDiv_iff.mp (hf a))

theorem noDiv_map (g : α → β) {x : SemM ε σ E α} {o : Orc} (hx : NoDiv x o) :
    NoDiv (g <$> x) o :=
  noDiv_iff.mpr (SemT.noDiv_map g (noDiv_iff.mp hx))

end SemM

/-! ## Primitives that never diverge, and the machine at fixed oracles -/

section Machine
variable {ε σ E C Fr R : Type}

/-- **Primitives that never diverge, at every oracle**: at every oracle and state, `init`, `fstep`
and `resume` end (with a result or an outcome). Of rule 2, "primitives neither call nor loop"
(docs: machine layer, "Three rules for a frame semantics", rule 2), that they do not call is
structural; that they never diverge is the property adequacy uses (docs: trace layer,
"Loop-free primitives"). -/
structure FrameSem.PrimsNoDivAll (F : FrameSem (SemM ε σ E) C Fr R) : Prop where
  /-- `init` never diverges, at any oracle. -/
  init : ∀ c o, (F.init c).NoDiv o
  /-- `fstep` never diverges, at any oracle. -/
  fstep : ∀ fr o, (F.fstep fr).NoDiv o
  /-- `resume` never diverges, at any oracle. -/
  resume : ∀ fr r o, (F.resume fr r).NoDiv o

/-- `PrimsNoDivAll` gives `PrimsNoDiv` of `F.at o` at every `o`. -/
theorem FrameSem.PrimsNoDivAll.at {F : FrameSem (SemM ε σ E) C Fr R} (hF : F.PrimsNoDivAll)
    (o : Orc) :
    (F.at o).PrimsNoDiv :=
  ⟨fun c => hF.init c o, fun fr => hF.fstep fr o, fun fr r => hF.resume fr r o⟩

/-- **`PrimsNoDivAll` is the trace layer's `PrimsNoDiv` at every oracle**: the primitives never
diverge at every oracle iff, at every `o : Orc`, those of the specialisation `F.at o` never
diverge. -/
theorem FrameSem.primsNoDivAll_iff {F : FrameSem (SemM ε σ E) C Fr R} :
    F.PrimsNoDivAll ↔ ∀ o, (F.at o).PrimsNoDiv :=
  ⟨fun hF o => hF.at o, fun h => ⟨fun c o => (h o).init c, fun fr o => (h o).fstep fr,
    fun fr r o => (h o).resume fr r⟩⟩

end Machine

namespace SemM

section Machine
variable {ε σ E C Fr R : Type}

/-- **One machine step at fixed oracles** is the step of the specialised frame semantics `F.at o`:
`mstep_run_reader` at `SemM`, read the other way, to rewrite a step of `F.at o` into one of `F`. -/
theorem mstep_at (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) (s : MState C Fr R) :
    mstep (F.at o) s = ReaderT.run (mstep F s) o :=
  (mstep_run_reader F o s).symm

/-- The machine's step on pairs at fixed oracles is the reader-free step on pairs of the
specialised machine: fixing the reader commutes with `mstep` (`mstep_run_reader`). -/
theorem cstep_mstep_at (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) :
    cstep (mstep F) o = SemB.cstep (mstep (F.at o)) := by
  funext p
  exact congrArg (fun y => route <$> SemB.run y p.2) (mstep_run_reader F o p.1)

/-- **The machine's event step at fixed oracles**: one machine step per transition, with the
events it emitted; an outcome ends the step sequence with the state at the throw. It is the
reader-free event step of the specialised frame semantics `F.at o`. -/
abbrev machineStep (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) :
    TStep E (MState C Fr R × σ) (Except ε R × σ) :=
  SemT.machineStep (F.at o)

/-- **The event step at fixed oracles is the reader-free one of the specialised frame semantics**,
by definition: the bridge by which a `SemT` theorem about `SemT.machineStep` holds of
`machineStep F o` (docs: bases, "One theorem on four monads"). -/
theorem machineStep_at (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) :
    machineStep F o = SemT.machineStep (F.at o) := rfl

/-- When the primitives never diverge (`PrimsNoDivAll`), no machine step diverges. -/
theorem mstep_noDiv {F : FrameSem (SemM ε σ E) C Fr R} (hF : F.PrimsNoDivAll) (s : MState C Fr R) (o : Orc) :
    (mstep F s).NoDiv o := by
  rw [SemM.noDiv_iff, mstep_run_reader]; exact SemT.mstep_noDiv (hF.at o) s

end Machine

end SemM

/-! ## A machine step from its primitive's run -/

namespace SemM

section Machine
variable {ε σ E C Fr R : Type}

/-- The run of a mapped computation: the map applied to the result, state and trace unchanged
(`SemB.run_map` at fixed oracles). -/
theorem run_map {α β : Type} (g : α → β) (x : SemM ε σ E α) (o : Orc) (s : σ) :
    (g <$> x).run o s = (fun p => (p.1.map g, p.2)) <$> x.run o s :=
  SemB.run_map g (ReaderT.run x o) s

/-- **A machine step is read off the run of `mstep F s`** (its primitive, then the transition):
the events, and the routed result. Lets a step be computed by rewriting when that run is not a
closed term (for instance, a primitive that reads a symbolic state). -/
theorem machineStep_eq_of_run {F : FrameSem (SemM ε σ E) C Fr R} {o : Orc}
    {s : MState C Fr R} {σ₀ σ' : σ} {l : List E} {r : Except ε (MState C Fr R ⊕ R)}
    (h : (mstep F s).run o σ₀ = .ret l (r, σ')) : machineStep F o (s, σ₀) = (l, route (r, σ')) := by
  rw [machineStep_at]
  exact SemT.machineStep_eq_of_run (by rw [← mstep_run_reader]; exact h)

end Machine

end SemM

end FVM
