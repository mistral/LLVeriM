import FVM.Core.IterMorph
import FVM.Core.Machine.Frame
import FVM.Core.Machine.Stack
import FVM.Core.Trace.WP
import FVM.Core.Trace.Classify
import FVM.Core.Trace.StepActivation
import FVM.Core.Trace.Stack

/-!
# Adequacy of the machine over `SemT`

**Rule 2, "primitives neither call nor loop"** (docs: machine layer, "Three rules for a frame
semantics", rule 2), is what makes every machine step total, which is all that the adequacy
theorems assume. On `SemT` the part of rule 2 that adequacy uses is `FrameSem.PrimsNoDiv`,
primitives that never diverge (`FVM.Core.Trace.Stack`; docs: trace layer, "Loop-free primitives"):
from every state, no primitive (`init`, `fstep`, `resume`) diverges. That primitives do not call
their own language is structural (a frame semantics cannot mention its own `callBig`; a call is
`fstep` returning it), and adequacy does not use it; that they never diverge is the totality, which
a language over `SemT` proves once per primitive with `vcgen` on a total-correctness triple
(divergence postcondition `DivPost.total`, `FrameSem.primsNoDiv_of_triples`).

The machine's step is an event step on pairs of a configuration and a state
(`SemT.machineStep F : TStep E (MState C Fr R × σ) (Except ε R × σ)`, an outcome being a final
result that keeps the state). With primitives that never diverge, the machine's least fixpoint
*is* the run of that event step
(`SemT.runM_run_eq`; docs: trace layer, "Adequacy of the machine"). So every theorem on `TStep`
(`FVM.Core.Trace.Step`, `FVM.Core.Trace.Classify`, `FVM.Core.Trace.StepActivation`) applies to the
machine and, by `runM_call_nil`, to the big step (the reference):

* `SemT.runM_classify`, `SemT.callBig_classify`: every run halts, diverges silently (with a
  finite trace), or diverges eventfully (with a trace known at every index);
* `SemT.runM_div_iff`, `SemT.callBig_div_iff`: a run diverges iff its step sequence is infinite
  (`Diverges`): no step hides a divergence, so the events of a callee that never returns are kept;
* `SemT.callBig_not_reachesSilentDiv_iff_wp`: the absence of silent divergence is a `wp` on the
  big step with divergence postcondition `DivPost.eventful`. The measure rule
  `TStep.wp_eventful_of_measure_vc` on `SemT.machineStep F` proves it from one triple per step,
  which `vcgen` reduces to one verification condition once `TStep.toT` is unfolded; no `vcgen`
  specification proves the `wp` on the big step directly;
* `SemT.callBig_halts_of_wp_total`: a total-correctness `wp` on the big step (divergence
  postcondition `DivPost.total`) makes its step sequence halt, with an outcome, if any, that the
  outcome postcondition accepts.

Rule 2 cannot be left out: a diverging primitive makes a machine step diverge, which the step
sequence reads as a silent step to the same state, losing the events the primitive emitted. For a
primitive that emits forever, the step sequence reaches a silent divergence while the run has an
infinite trace (the test `primsNoDiv_cannot_be_left_out` in `FVM.Tests.Core.Trace.Adequacy`).

The module also holds the facts that the step-sequence theorems are instantiated with: one machine
step changes the depth by at most one (`SemT.machineStep_depth`), so `UpByOne`, the premise of the
per-activation rule, holds (`SemT.machineStep_upByOne`); and a machine step is computed from the
run of `mstep` (`SemT.machineStep_eq_of_run`; from `fstep`'s run, `SemT.machineStep_exec_eq`).
Separately, a loop over `SemT` whose step has no gap has none (`SemT.iter_gapFree`).

**Halts with no rule 2.** For a step `f` on `T` that may diverge, the halts of its fixpoint are
still those of the event step read off it (`iter_eq_ret_iff_halts`, from `iter_of_halts_toTStep`
and `halts_toTStep_of_iter`, with no `StepNoDiv`): a step that diverges makes the fixpoint diverge,
and the event step reads it as a silent step to the same state, repeated forever, so neither halts.
A termination judgement that a library states as a halt of the event step (`TStep.Halts`) is so a
halt of the fixpoint.

**Why on `SemT`.** Adequacy is about the run of a step in `T` (`TStep.run = iter st.toT`,
`T.GapFree`, `TStep.classify`), and nothing else of a semantics plays a part in it, so it needs
nothing from a higher layer. Stated on `SemT ε σ E = SemB ε σ (T E)`, it ships with the trace
layer; a semantics with a reader around `SemT` gets it at each reader value through the reader
bridges of `FVM.Core.Machine.Morph` (`runM_run_reader`, `callBig_run_reader`; docs: machine layer,
"Fixing the reader").

**Credits.** Adequacy, "a run diverges iff its step sequence is infinite", follows Plotkin (1977)
and Leroy and Grall (2009) (docs: credits, "The trace layer"). Adequacy as a library theorem, for
every frame semantics whose primitives never diverge, is FVM's own
(docs: credits, "Original to FVM").
-/

open Lean.Order Std.WP

namespace FVM

/-! ## Total steps -/

section Total
variable {E X Y : Type}

/-- No single step diverges. -/
def StepNoDiv (f : X → T E (X ⊕ Y)) : Prop := ∀ x, ∃ l y, f x = .ret l y

/-- Read a `T`-valued step as an event step. A diverging step (ruled out by `StepNoDiv`) is read as
a silent step to the same state: the reading that rule 2 makes unnecessary. -/
def toTStep (f : X → T E (X ⊕ Y)) : TStep E X Y := fun x =>
  match f x with
  | .ret l y => (l, y)
  | .div _ => ([], .inl x)

theorem toTStep_toT {f : X → T E (X ⊕ Y)} (hf : StepNoDiv f) : (toTStep f).toT = f := by
  funext x
  obtain ⟨l, y, h⟩ := hf x
  simp only [TStep.toT, toTStep, h]

theorem toTStep_run {f : X → T E (X ⊕ Y)} (hf : StepNoDiv f) : (toTStep f).run = iter f := by
  rw [TStep.run, toTStep_toT hf]

/-- **A halt of the event step read off `f` is a halt of `f`'s fixpoint.** -/
theorem iter_of_halts_toTStep {f : X → T E (X ⊕ Y)} {x : X} {t : List E} {y : Y}
    (h : TStep.Halts (toTStep f) x t y) : iter f x = .ret t y := by
  induction h with
  | ret x es y hs =>
    rw [iter_unfold]
    cases hf : f x with
    | ret l z =>
      simp only [toTStep, hf, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp
    | div s => simp [toTStep, hf] at hs
  | next x x' es t y hs _ ih =>
    rw [iter_unfold]
    cases hf : f x with
    | ret l z =>
      simp only [toTStep, hf, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp [ih]
    | div s =>
      simp only [toTStep, hf, Prod.mk.injEq, Sum.inl.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      rw [iter_unfold, hf] at ih
      cases ih

/-- **A halt of `f`'s fixpoint is a halt of the event step read off `f`.** -/
theorem halts_toTStep_of_iter {f : X → T E (X ⊕ Y)} : ∀ {x : X} {t : List E} {y : Y},
    iter f x = .ret t y → TStep.Halts (toTStep f) x t y := by
  suffices H : ∀ x t y, iter f x = .ret t y → TStep.Halts (toTStep f) x t y from
    fun {x t y} h => H x t y h
  apply iter.fixpoint_induct f (fun G => ∀ x t y, G x = .ret t y → TStep.Halts (toTStep f) x t y)
  · exact admissible_pi _ fun x => adm_at x (T.adm_of_div
      (fun z : T E Y => ∀ t y, z = .ret t y → TStep.Halts (toTStep f) x t y)
      fun _ _ _ h => by cases h)
  · intro G ih x t y hx
    replace hx : (f x >>= kont G) = .ret t y := hx
    cases hf : f x with
    | div s => rw [hf] at hx; cases hx
    | ret l z =>
      rw [hf, T.ret_bind] at hx
      cases z with
      | inr y' =>
        simp only [kont_inr, T.pure_eq, T.prepend_ret, List.append_nil, T.ret.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact .ret x l y' (by simp [toTStep, hf])
      | inl x' =>
        rw [kont_inl] at hx
        obtain ⟨t', ht', rfl⟩ := T.prepend_eq_ret hx
        exact .next x x' l t' y (by simp [toTStep, hf]) (ih x' t' y ht')

/-- **The fixpoint of `f` halts exactly when the event step read off `f` does**, whether or not a
step of `f` diverges (no `StepNoDiv`): a step that diverges makes the fixpoint diverge, and the
event step reads it as a silent step to the same state, repeated forever, so neither halts. -/
theorem iter_eq_ret_iff_halts {f : X → T E (X ⊕ Y)} {x : X} {t : List E} {y : Y} :
    iter f x = .ret t y ↔ TStep.Halts (toTStep f) x t y :=
  ⟨halts_toTStep_of_iter, iter_of_halts_toTStep⟩

end Total

/-! ## Divergence is an infinite step sequence

`Diverges` and its two lemmas are stated without `T` (`FVM.Core.Trace.Step`); here, the run's value
agrees with them. -/

namespace TStep

variable {E S R : Type} (st : TStep E S R)

/-- **A run diverges iff its step sequence is infinite.** -/
theorem run_div_iff (s : S) : (∃ u, st.run s = .div u) ↔ Diverges st s := by
  constructor
  · rintro ⟨u, hu⟩
    refine diverges_of_not_halts st fun ⟨t, r, ht⟩ => ?_
    rw [run_of_halts st ht] at hu; cases hu
  · intro hd
    cases hr : st.run s with
    | div u => exact ⟨u, rfl⟩
    | ret t r => exact absurd hd (not_diverges_of_halts st ((run_eq_ret_iff st s t r).mp hr))

end TStep

/-! ## Rule 2 -/

namespace SemT

variable {ε σ E α β : Type}

theorem noDiv_pure (a : α) : NoDiv (pure a : SemT ε σ E α) := fun _ => ⟨_, _, rfl⟩

theorem noDiv_throw (e : ε) : NoDiv (throw e : SemT ε σ E α) := fun _ => ⟨_, _, rfl⟩

theorem noDiv_emit (ev : E) : NoDiv (emit ev : SemT ε σ E Unit) := fun _ => ⟨_, _, rfl⟩

theorem noDiv_bind {x : SemT ε σ E α} {f : α → SemT ε σ E β} (hx : NoDiv x)
    (hf : ∀ a, NoDiv (f a)) : NoDiv (x >>= f) := by
  intro s
  obtain ⟨l, ⟨r, s'⟩, h⟩ := hx s
  rw [SemB.run_bind, h, T.ret_bind]
  cases r with
  | error e => exact ⟨_, _, rfl⟩
  | ok a =>
    obtain ⟨l', y, h'⟩ := hf a s'
    exact ⟨l ++ l', y, by simp only [h', T.prepend_ret]⟩

theorem noDiv_map (g : α → β) {x : SemT ε σ E α} (hx : NoDiv x) : NoDiv (g <$> x) := by
  rw [← bind_pure_comp]; exact noDiv_bind hx fun _ => noDiv_pure _

/-- A total-correctness triple (divergence postcondition `DivPost.total`) with a precondition
that holds everywhere proves `NoDiv`: how a language proves rule 2 with `vcgen`. -/
theorem noDiv_of_triple {x : SemT ε σ E α} {Q : α → σ → List E → Prop}
    {EU : ε → σ → List E → Prop} (h : Triple x (fun _ _ => True) Q (EU, DivPost.total)) :
    NoDiv x := by
  intro s
  have hw := (triple_iff _ _ _ _).mp h s [] trivial
  rw [wp_eq] at hw
  revert hw
  cases x.run s with
  | ret l y => exact fun _ => ⟨l, y, rfl⟩
  | div t => exact False.elim

end SemT

section Machine
variable {ε σ E C Fr R : Type}

/-- `PrimsNoDiv`, the part of rule 2 that adequacy uses, from total-correctness triples on the
three primitives, from every state (triples a language proves with `vcgen`). -/
theorem FrameSem.primsNoDiv_of_triples (F : FrameSem (SemT ε σ E) C Fr R)
    {Qi : Fr → σ → List E → Prop} {Qs : Fr ⊕ (R ⊕ (C × Fr)) → σ → List E → Prop}
    {Qr : Fr ⊕ R → σ → List E → Prop} {EU : ε → σ → List E → Prop}
    (hi : ∀ c, Triple (F.init c) (fun _ _ => True) Qi (EU, DivPost.total))
    (hs : ∀ fr, Triple (F.fstep fr) (fun _ _ => True) Qs (EU, DivPost.total))
    (hr : ∀ fr r, Triple (F.resume fr r) (fun _ _ => True) Qr (EU, DivPost.total)) :
    F.PrimsNoDiv :=
  ⟨fun c => SemT.noDiv_of_triple (hi c), fun fr => SemT.noDiv_of_triple (hs fr),
    fun fr r => SemT.noDiv_of_triple (hr fr r)⟩

namespace SemT

/-- When the primitives never diverge (`PrimsNoDiv`), no machine step diverges. -/
theorem mstep_noDiv {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (s : MState C Fr R) :
    (mstep F s).NoDiv := by
  match s with
  | .call c st => exact noDiv_map _ (hF.init c)
  | .exec fr st => exact noDiv_map _ (hF.fstep fr)
  | .ret r [] => exact noDiv_pure _
  | .ret r (susp :: st) => exact noDiv_map _ (hF.resume susp r)

/-- When the primitives never diverge (`PrimsNoDiv`), the machine's step on pairs,
`SemB.cstep (mstep F)`, is total (`StepNoDiv`). -/
theorem stepNoDiv_mstep {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) :
    StepNoDiv (SemB.cstep (mstep F)) := by
  rintro ⟨s, s₀⟩
  obtain ⟨l, y, h⟩ := mstep_noDiv hF s s₀
  refine ⟨l, route y, ?_⟩
  simp only [SemB.cstep, h, map_eq_pure_bind, T.ret_bind, pure, T.prepend_ret, List.append_nil]

/-- **The machine's event step**: one machine step per transition, with the events it emitted;
under rule 2 no step diverges (otherwise `toTStep` reads it as a silent step to the same state).
An outcome ends the step sequence with the state at the throw. -/
def machineStep (F : FrameSem (SemT ε σ E) C Fr R) :
    TStep E (MState C Fr R × σ) (Except ε R × σ) :=
  toTStep (SemB.cstep (mstep F))

/-- **The machine is the run of its event step** (adequacy of the machine): when the primitives
never diverge (`PrimsNoDiv`), the least fixpoint of the machine, from a fixed state, is the run of
`machineStep`. -/
theorem runM_run_eq {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (s : MState C Fr R)
    (s₀ : σ) : (runM F s).run s₀ = (machineStep F).run (s, s₀) := by
  rw [machineStep, toTStep_run (stepNoDiv_mstep hF)]
  exact SemB.run_iter _ s s₀

/-- **The big step is the run of the machine's event step** too, when the primitives never
diverge, from a call on the empty stack. -/
theorem callBig_run_eq {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (c : C) (s₀ : σ) :
    (callBig F c).run s₀ = (machineStep F).run (.call c [], s₀) := by
  rw [← runM_call_nil]; exact runM_run_eq hF _ s₀

/-- **The three kinds of machine run**: when the primitives never diverge (`PrimsNoDiv`), every
run halts with its trace and result or outcome (`Halts` of the step sequence); or diverges
silently, with a finite trace; or diverges eventfully, with a trace known at every index. -/
theorem runM_classify {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv)
    (s : MState C Fr R) (s₀ : σ) :
    (∃ t r, (runM F s).run s₀ = .ret t r ∧ (machineStep F).Halts (s, s₀) t r) ∨
    (∃ t, (runM F s).run s₀ = .div (Str.ofList t) ∧ (machineStep F).ReachesSilentDiv (s, s₀)) ∨
    (∃ u, (runM F s).run s₀ = .div u ∧ (∀ n, u n ≠ none) ∧
      ¬ (machineStep F).ReachesSilentDiv (s, s₀)) := by
  rw [runM_run_eq hF]; exact TStep.classify _ _

/-- **The three kinds of big-step call**, the reference semantics, through the machine: when the
primitives never diverge (`PrimsNoDiv`), every call halts, diverges silently with a finite trace,
or diverges eventfully. -/
theorem callBig_classify {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (c : C) (s₀ : σ) :
    (∃ t r, (callBig F c).run s₀ = .ret t r ∧ (machineStep F).Halts (.call c [], s₀) t r) ∨
    (∃ t, (callBig F c).run s₀ = .div (Str.ofList t) ∧
      (machineStep F).ReachesSilentDiv (.call c [], s₀)) ∨
    (∃ u, (callBig F c).run s₀ = .div u ∧ (∀ n, u n ≠ none) ∧
      ¬ (machineStep F).ReachesSilentDiv (.call c [], s₀)) := by
  rw [← runM_call_nil]; exact runM_classify hF _ s₀

/-- **A call diverges silently iff its big step diverges with a finite trace**
(`reachesSilentDiv_iff_finite`). -/
theorem callBig_reachesSilentDiv_iff_finite {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv)
    (c : C) (s₀ : σ) : (machineStep F).ReachesSilentDiv (.call c [], s₀) ↔
      ∃ t, (callBig F c).run s₀ = .div (Str.ofList t) := by
  rw [callBig_run_eq hF]; exact TStep.reachesSilentDiv_iff_finite _ _

/-- `wp` with trivial normal and outcome postconditions only reads the divergence postcondition:
`SemT`'s and `T`'s agree. -/
theorem wp_true_iff {α : Type} (x : SemT ε σ E α) (D : DivPost E) (s : σ) (h : List E) :
    wp x (fun _ _ _ => True) ((fun _ _ _ => True), D) s h ↔
      wp (x.run s) (fun _ _ => True) D h := by
  rw [wp_eq, T.wp_eq]
  cases x.run s with
  | ret l p => obtain ⟨_ | _, _⟩ := p <;> exact Iff.rfl
  | div t => exact Iff.rfl

/-- **No silent divergence, as a `wp` on the big step**: the divergence postcondition
`DivPost.eventful` (every index of a diverging run's trace known). The measure rule
`TStep.wp_eventful_of_measure_vc` on `machineStep F` proves this `wp`; `vcgen`, after
`unfold TStep.toT`, reduces each per-step triple through `T.ret_spec` to one condition on the
computed step (`SemT.machineStep_eq_of_run`). -/
theorem callBig_not_reachesSilentDiv_iff_wp {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv)
    (c : C) (s₀ : σ) : ¬ (machineStep F).ReachesSilentDiv (.call c [], s₀) ↔
      wp (callBig F c) (fun _ _ _ => True) ((fun _ _ _ => True), DivPost.eventful) s₀ [] := by
  rw [wp_true_iff, callBig_run_eq hF]; exact TStep.not_reachesSilentDiv_iff_wp _ _ []

/-- A total-correctness `wp` on the big step rules out silent divergence. -/
theorem callBig_not_reachesSilentDiv_of_total {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv)
    (c : C) (s₀ : σ) {Q : R → σ → List E → Prop} {EU : ε → σ → List E → Prop}
    (h : wp (callBig F c) Q (EU, DivPost.total) s₀ []) :
    ¬ (machineStep F).ReachesSilentDiv (.call c [], s₀) := by
  rw [callBig_not_reachesSilentDiv_iff_wp hF, wp_true_iff]
  rw [wp_eq] at h
  revert h
  cases (callBig F c).run s₀ with
  | ret l p => exact fun _ => trivial
  | div t => exact False.elim

/-- **A total-correctness `wp` on the big step makes the machine halt**, with an end whose outcome,
if any, satisfies the outcome postcondition: the divergence postcondition `False` rules out both
kinds of divergence. -/
theorem callBig_halts_of_wp_total {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) {c : C}
    {s₀ : σ} {EU : ε → σ → List E → Prop}
    (h : wp (callBig F c) (fun _ _ _ => True) (EU, DivPost.total) s₀ []) :
    ∃ t r, (machineStep F).Halts (.call c [], s₀) t r ∧
      ∀ e s, r = (.error e, s) → EU e s t := by
  rw [wp_eq, callBig_run_eq hF] at h
  revert h
  cases hrun : (machineStep F).run (.call c [], s₀) with
  | ret l p =>
    obtain ⟨r, s⟩ := p
    intro h
    refine ⟨l, (r, s), TStep.halts_of_run _ _ _ _ hrun, fun e s' heq => ?_⟩
    cases heq
    simpa using h
  | div u => intro h; simp at h

/-- **Adequacy of divergence**: when the primitives never diverge (`PrimsNoDiv`), the machine
diverges from a state iff its step sequence is infinite. No step hides a divergence, so the events
of a callee that never returns are emitted by steps of the same run. -/
theorem runM_div_iff {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (s : MState C Fr R)
    (s₀ : σ) : (∃ u, (runM F s).run s₀ = .div u) ↔ (machineStep F).Diverges (s, s₀) := by
  rw [runM_run_eq hF]; exact TStep.run_div_iff _ _

/-- When the primitives never diverge (`PrimsNoDiv`), a big-step call diverges iff the machine's
step sequence from the call is infinite. -/
theorem callBig_div_iff {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (c : C) (s₀ : σ) :
    (∃ u, (callBig F c).run s₀ = .div u) ↔ (machineStep F).Diverges (.call c [], s₀) := by
  rw [← runM_call_nil]; exact runM_div_iff hF _ s₀

/-- A big-step call that halts is a finite step sequence of the machine, with the same trace. -/
theorem callBig_ret_iff {F : FrameSem (SemT ε σ E) C Fr R} (hF : F.PrimsNoDiv) (c : C) (s₀ : σ)
    (t : List E) (r : Except ε R × σ) :
    (callBig F c).run s₀ = .ret t r ↔ (machineStep F).Halts (.call c [], s₀) t r := by
  rw [callBig_run_eq hF]; exact TStep.run_eq_ret_iff _ _ _ _

end SemT

end Machine

/-! ## Fixpoints of a step without gaps have none -/

namespace SemT

variable {ε σ E α : Type}

/-- Every run of the computation, from any state, has a trace with no gap. -/
def GapFree (x : SemT ε σ E α) : Prop := ∀ s, (x.run s).GapFree

/-- **Fixpoints keep the absence of gaps** on `SemT`: `iter` of a step whose runs have no gap has
none (`T.iter_gapFree` through `ExceptT` and `StateT`), so every run of it is one of the three
kinds of `T.classify`. -/
theorem iter_gapFree {S R : Type} (step : S → SemT ε σ E (S ⊕ R))
    (hstep : ∀ s, (step s).GapFree) : ∀ s, (iter step s).GapFree := by
  refine iter_closed (m := SemT ε σ E) GapFree (fun _ _ => T.gapFree_pure _)
    (fun x f hx hf s => ?_)
    (fun {_} => admissible_pi _ fun s => SemB.adm_run T.adm_gapFree s) step hstep
  rw [SemB.run_bind]
  refine (hx s).bind fun p => ?_
  obtain ⟨r, s'⟩ := p
  cases r
  · exact T.gapFree_pure _
  · exact hf _ s'

end SemT

/-! ## The machine: generic facts about `machineStep` -/

namespace SemT

variable {ε σ E C Fr R : Type}

/-- **A machine step is read off the run of `mstep F s`** (its primitive, then the transition):
the events, and the routed result. Lets a step be computed by rewriting when that run is not a
closed term (for instance, a primitive that reads a symbolic state). -/
theorem machineStep_eq_of_run {F : FrameSem (SemT ε σ E) C Fr R} {s : MState C Fr R}
    {σ₀ σ' : σ} {l : List E} {r : Except ε (MState C Fr R ⊕ R)}
    (h : (mstep F s).run σ₀ = .ret l (r, σ')) : machineStep F (s, σ₀) = (l, route (r, σ')) := by
  simp only [machineStep, toTStep, SemB.cstep, h, T.map_ret]

/-- The machine step of a running frame, from the run of its `fstep`. -/
theorem machineStep_exec_eq {F : FrameSem (SemT ε σ E) C Fr R} {fr : Fr} {st : List Fr}
    {σ₀ σ' : σ} {l : List E} {r : Except ε (Fr ⊕ (R ⊕ (C × Fr)))}
    (h : (F.fstep fr).run σ₀ = .ret l (r, σ')) :
    machineStep F (.exec fr st, σ₀) = (l, route (r.map (execK st), σ')) := by
  apply machineStep_eq_of_run
  rw [mstep_exec, SemB.run_map, h, T.map_ret]

/-- **One machine step changes the depth by at most one**, read on the step sequence
(`mstep_depth`). A step read as a silent step to the same state (a diverging primitive, ruled out
by rule 2) keeps it. -/
theorem machineStep_depth (F : FrameSem (SemT ε σ E) C Fr R) {x x' : MState C Fr R × σ}
    {es : List E} (h : machineStep F x = (es, .inl x')) :
    x'.1.depth ≤ x.1.depth + 1 ∧ x.1.depth ≤ x'.1.depth + 1 := by
  obtain ⟨X, p, g, hm, hg⟩ := mstep_depth F x.1
  simp only [machineStep, toTStep, SemB.cstep, hm, SemB.run_map] at h
  cases hr : p.run x.2 with
  | div t => rw [hr] at h; cases h; omega
  | ret l q =>
    obtain ⟨r, s'⟩ := q
    rw [hr] at h
    cases r with
    | error e => cases h
    | ok a =>
      cases hga : g a with
      | inr _ => simp [Functor.map, T.bind, Except.map, hga, route] at h
      | inl s'' =>
        simp [Functor.map, T.bind, Except.map, hga, route] at h
        obtain ⟨-, rfl⟩ := h
        exact hg a s'' hga

/-- `UpByOne` holds on every machine. -/
theorem machineStep_upByOne (F : FrameSem (SemT ε σ E) C Fr R) :
    (machineStep F).UpByOne (·.1.depth) :=
  fun _ _ _ h => (machineStep_depth F h).1

end SemT

end FVM
