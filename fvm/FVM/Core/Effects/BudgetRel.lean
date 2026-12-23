import FVM.Core.Effects.Adequacy
import FVM.Core.Effects.Walk.Registry

/-!
# One computation under two budgets (docs: effects layer, "FVM.Core.Effects.BudgetRel")

FVM's budget theory. A budget is a parameter of the frame semantics, a setting (docs: machine
layer, "Three rules for a frame semantics", rule 1), so every computation of the semantics has two
versions: one under a budget `b`, one unbounded. `SemM.BudgetRel peak over b x x'` relates the two
runs of one computation, `x` under the budget and `x'` unbounded, at every oracle and initial state
(docs: effects layer, "One computation under two budgets"):

* **completeness** (`complete`): a halted run of `x'` whose ghost high-water mark `peak` ends
  within `b` is a run of `x`, same trace, same result, same final state;
* **soundness** (`sound`): a halted run of `x` that does not end in an overflow (an outcome that
  `over` classifies as one, `SemM.Overflow`) is a run of `x'`.

The relation asks nothing of the peak along the run: a budget is read only where the semantics
charges it, and everything else is the same computation under both budgets (`refl`, `bind_same`).

**How a charge writes the peak.** A charge compares an amount, the use after it, with `b`, and
raises an overflow beyond it. Under both budgets, a charge that goes through does the same thing
and raises the peak to at least the amount compared. The two charges are then related with no
invariant: an unbounded charge whose end peak is within `b` charged an amount within `b`, so the
bounded charge goes through and ends the same (completeness), and a bounded charge that did not
overflow went through, as the unbounded one does (soundness).

That a computation never lowers the peak (`SemM.PeakMono`) is needed, in the rules, only after a
charge, where the end peak must bound the charged amount (`bind`, with `PeakMono` of the
continuation). So a language relates its two machine steps with a lemma per charge, not one per
primitive. On runs, `runM_rel` asks `PeakMono` of every unbounded machine step; `runM_complete`
asks `RunWithin` instead.

Rules: `refl`, `bind_same` (the same first computation, related continuations), `bind` (related
first computations, related continuations that keep the peak), `map`, `bind_pure`, `ite`, `dite`.
The structural ones (`refl`, `bind_same`, `map`, `ite`, `dite`) are registered with the walker
(`@[semwalk]`, `FVM.Core.Effects.Walk.Registry`): `semwalk` decomposes two computations that differ
only at their charges down to the pairs it cannot relate, which a semantics' own lemmas close (a
charge, `bind` with the continuation's `PeakMono`). `bind` is not registered: on two different first
computations it would leave a `PeakMono` goal where the pair should stay whole. When the overflow is
one outcome `e` (`over := (· = e)`), soundness reads with `≠` (`sound_of_ne`, built by `mk_ne`).

**Lifted to the machine and the big step** (docs: effects layer, "Budgets at every oracle"), for
two frame semantics, `F` under the budget and `F'` unbounded, whose machine steps are related at
every configuration and whose primitives never diverge (`FrameSem.PrimsNoDivAll`):

* one machine step (`machineStep_complete`, `machineStep_sound`): an unbounded step whose end is
  within the budget is the bounded step, and a bounded step that does not end the run in an
  overflow is the unbounded step;
* the cases (`runM_cases`, `callBig_cases`), at every oracle and state: the bounded run is the
  unbounded run, or it takes the unbounded run's steps, with their events, to a configuration from
  which its own next step overflows. Hence soundness (`callBig_sound`) and divergence with the same
  stream (`callBig_div`);
* contracts (`callBig_triple_of_unbounded`, `callBig_triple_of_bounded`), from the cases: a triple
  of the unbounded call holds of the bounded call once its outcome postcondition accepts the
  overflow, and a triple of the bounded call whose outcome postcondition excludes the overflow
  holds of the unbounded call, with no bound on its run;
* completeness (`runM_complete`, `callBig_complete`): an unbounded run whose every configuration
  and end are within the budget (`SemM.RunWithin`, which an invariant that bounds the peak gives,
  `RunWithin.of_inv`) is the bounded run, whether it halts or not. On
  step sequences, the two machines agree on every configuration that the unbounded run reaches
  (`agreeOn_of_within`), and on every one that the bounded run reaches if it never overflows
  (`agreeOn_of_noOverflow`), so finite and halting step sequences transfer (`TStep.AgreeOn.star`,
  `TStep.AgreeOn.halts`), and so does the run (`TStep.AgreeOn.run_eq`);
* the relation itself (`runM_rel`, `callBig_rel`), when every unbounded machine step keeps the
  peak: a run that ends within the budget then stayed within it (`RunWithin.of_peakMono`).

The lift reads both machines as event steps (`machineStep`) and uses two facts of the trace layer
about event steps (docs: trace layer, "Budgets on the trace base"): a step that agrees with another
except where it stops (`TStep.run_eq_or_stops`), and event steps that agree on a set of states
(`TStep.AgreeOn.run_eq`).

**What is not compared.** The relation of the two machine steps says nothing of a step that
overflows, so the events that it emitted before its overflow are not compared with the unbounded
run's: the bounded run's events are a prefix of the unbounded run's, followed by that one step's.

**Credits.** The stack budget follows Quantitative CompCert (Carbonneaux, Hoffmann, Ramananandro and
Shao, 2014). Here the budget is a parameter of the frame semantics with an outcome of its own, and
the two versions of a computation are related rule by rule (docs: credits, "The machine layer").
-/

open Std.WP

namespace FVM

namespace SemM

variable {ε σ E α β : Type}

/-! ## The high-water mark -/

/-- **`x` never lowers the ghost high-water mark `peak`**: no run of `x` that halts, at any oracle
and from any state, ends with a lower peak than it started with. -/
def PeakMono (peak : σ → Nat) (x : SemM ε σ E α) : Prop :=
  ∀ o s l y, x.run o s = .ret l y → peak s ≤ peak y.2

section PeakMono

variable {peak : σ → Nat}

theorem peakMono_pure (a : α) : PeakMono peak (pure a : SemM ε σ E α) := by
  intro o s l y h
  rw [run_pure] at h
  cases h; exact Nat.le_refl _

theorem peakMono_throw (e : ε) : PeakMono peak (throw e : SemM ε σ E α) := by
  intro o s l y h
  rw [run_throw] at h
  cases h; exact Nat.le_refl _

/-- Emitting an event does not change the state, hence not the peak. -/
theorem peakMono_emit (ev : E) : PeakMono peak (emit ev : SemM ε σ E Unit) := by
  intro o s l y h
  rw [run_emit] at h
  cases h; exact Nat.le_refl _

theorem peakMono_bind {x : SemM ε σ E α} {f : α → SemM ε σ E β} (hx : PeakMono peak x)
    (hf : ∀ a, PeakMono peak (f a)) : PeakMono peak (x >>= f) := by
  intro o s l y h
  rw [run_bind] at h
  cases hx' : x.run o s with
  | div t => rw [hx'] at h; cases h
  | ret l₁ p =>
    obtain ⟨r, s₁⟩ := p
    have h₁ := hx o s _ _ hx'
    rw [hx', T.ret_bind] at h
    cases r with
    | error e => cases h; exact h₁
    | ok a =>
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      exact Nat.le_trans h₁ (hf a o s₁ l₂ y h₂)

theorem peakMono_map (g : α → β) {x : SemM ε σ E α} (hx : PeakMono peak x) :
    PeakMono peak (g <$> x) := by
  rw [← bind_pure_comp]; exact peakMono_bind hx fun _ => peakMono_pure _

end PeakMono

/-! ## Two versions of one computation -/


/-- **The result `r` is an overflow**, as `over` classifies the outcomes: an `error e` with
`over e`; no value is one. -/
def Overflow (over : ε → Prop) : Except ε α → Prop
  | .error e => over e
  | .ok _ => False

@[simp] theorem overflow_error (over : ε → Prop) (e : ε) :
    Overflow (α := α) over (.error e) ↔ over e := Iff.rfl

@[simp] theorem not_overflow_ok (over : ε → Prop) (a : α) : ¬ Overflow over (.ok a : Except ε α) :=
  id

/-- **One overflow outcome**: not an overflow is not that error. -/
theorem not_overflow_eq {e : ε} {r : Except ε α} : ¬ Overflow (· = e) r ↔ r ≠ .error e := by
  cases r <;> simp [Overflow]

/-- **`x` (under budget `b`) and `x'` (unbounded) agree within the budget**: a run of `x'` that ends
with a high-water mark `peak` of at most `b` is a run of `x` (`complete`), and a run of `x` that
does not end in an overflow (`Overflow over`) is a run of `x'` (`sound`). -/
structure BudgetRel (peak : σ → Nat) (over : ε → Prop) (b : Nat) (x x' : SemM ε σ E α) :
    Prop where
  /-- A halted unbounded run whose end peak is within `b` is the budgeted run. -/
  complete : ∀ o s l y, x'.run o s = .ret l y → peak y.2 ≤ b → x.run o s = .ret l y
  /-- A halted budgeted run that does not end in an overflow is the unbounded run. -/
  sound : ∀ o s l y, x.run o s = .ret l y → ¬ Overflow over y.1 → x'.run o s = .ret l y

namespace BudgetRel

variable {peak : σ → Nat} {over : ε → Prop} {b : Nat}

/-- **The relation for one overflow outcome `e`**, soundness stated with `≠`. -/
theorem mk_ne {e : ε} {x x' : SemM ε σ E α}
    (complete : ∀ o s l y, x'.run o s = .ret l y → peak y.2 ≤ b → x.run o s = .ret l y)
    (sound : ∀ o s l y, x.run o s = .ret l y → y.1 ≠ .error e → x'.run o s = .ret l y) :
    BudgetRel peak (· = e) b x x' :=
  ⟨complete, fun o s l y h hy => sound o s l y h (not_overflow_eq.1 hy)⟩

/-- **Soundness for one overflow outcome `e`**: a run of `x` that does not end in `e` is a run of
`x'`. -/
theorem sound_of_ne {e : ε} {x x' : SemM ε σ E α} (h : BudgetRel peak (· = e) b x x') {o : Orc}
    {s : σ} {l : List E} {y : Except ε α × σ} (hx : x.run o s = .ret l y) (hy : y.1 ≠ .error e) :
    x'.run o s = .ret l y :=
  h.sound o s l y hx (not_overflow_eq.2 hy)

theorem refl (x : SemM ε σ E α) : BudgetRel peak over b x x :=
  ⟨fun _ _ _ _ h _ => h, fun _ _ _ _ h _ => h⟩

/-- **The same first computation, then related continuations.** -/
theorem bind_same (x : SemM ε σ E β) {f f' : β → SemM ε σ E α}
    (hf : ∀ a, BudgetRel peak over b (f a) (f' a)) :
    BudgetRel peak over b (x >>= f) (x >>= f') := by
  constructor
  · intro o s l y h hy
    rw [SemM.run_bind] at h ⊢
    cases hx : x.run o s with
    | div t => rw [hx] at h; cases h
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx, T.ret_bind] at h; rw [T.ret_bind]
      cases r with
      | error e => exact h
      | ok a =>
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        show T.prepend l₁ ((f a).run o s₁) = _
        rw [(hf a).complete o s₁ l₂ y h₂ hy]; rfl
  · intro o s l y h hy
    rw [SemM.run_bind] at h ⊢
    cases hx : x.run o s with
    | div t => rw [hx] at h; cases h
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx, T.ret_bind] at h; rw [T.ret_bind]
      cases r with
      | error e => exact h
      | ok a =>
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        show T.prepend l₁ ((f' a).run o s₁) = _
        rw [(hf a).sound o s₁ l₂ y h₂ hy]; rfl

/-- **Related first computations, then related continuations that keep the peak**: an unbounded
run whose end peak is within `b` passed its first computation within `b`, since nothing after it
lowers the peak (`PeakMono` of the unbounded continuations). A charge followed by the rest of a
step is the instance: the charge is related to the unbounded charge, and the rest keeps the peak. -/
theorem bind {x x' : SemM ε σ E β} {f f' : β → SemM ε σ E α} (hx : BudgetRel peak over b x x')
    (hf : ∀ a, BudgetRel peak over b (f a) (f' a)) (hm : ∀ a, PeakMono peak (f' a)) :
    BudgetRel peak over b (x >>= f) (x' >>= f') := by
  constructor
  · intro o s l y h hy
    rw [SemM.run_bind] at h ⊢
    cases hx' : x'.run o s with
    | div t => rw [hx'] at h; cases h
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hx', T.ret_bind] at h
      cases r with
      | error e =>
        cases h
        rw [hx.complete o s _ _ hx' hy, T.ret_bind]; rfl
      | ok a =>
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        rw [hx.complete o s _ _ hx' (Nat.le_trans (hm a o s₁ l₂ y h₂) hy), T.ret_bind]
        show T.prepend l₁ ((f a).run o s₁) = _
        rw [(hf a).complete o s₁ l₂ y h₂ hy]; rfl
  · intro o s l y h hy
    rw [SemM.run_bind] at h ⊢
    cases hxr : x.run o s with
    | div t => rw [hxr] at h; cases h
    | ret l₁ p =>
      obtain ⟨r, s₁⟩ := p
      rw [hxr, T.ret_bind] at h
      cases r with
      | error e =>
        cases h
        rw [hx.sound o s _ _ hxr hy, T.ret_bind]; rfl
      | ok a =>
        obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
        rw [hx.sound o s _ _ hxr (not_overflow_ok over a), T.ret_bind]
        show T.prepend l₁ ((f' a).run o s₁) = _
        rw [(hf a).sound o s₁ l₂ y h₂ hy]; rfl

/-- **Related computations, then the same pure function of their result.** -/
theorem bind_pure (g : β → α) {x x' : SemM ε σ E β} (h : BudgetRel peak over b x x') :
    BudgetRel peak over b (x >>= fun a => pure (g a)) (x' >>= fun a => pure (g a)) :=
  h.bind (fun _ => refl _) (fun _ => peakMono_pure _)

theorem map (g : β → α) {x x' : SemM ε σ E β} (h : BudgetRel peak over b x x') :
    BudgetRel peak over b (g <$> x) (g <$> x') := by
  simp only [← bind_pure_comp]; exact h.bind_pure g

theorem ite {c : Prop} [Decidable c] {x x' y y' : SemM ε σ E α}
    (h₁ : c → BudgetRel peak over b x x') (h₂ : ¬ c → BudgetRel peak over b y y') :
    BudgetRel peak over b (if c then x else y) (if c then x' else y') := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact h₁ hc
  · simp only [hc, ite_false]; exact h₂ hc

theorem dite {c : Prop} [Decidable c] {x x' : c → SemM ε σ E α} {y y' : ¬ c → SemM ε σ E α}
    (h₁ : ∀ hc, BudgetRel peak over b (x hc) (x' hc))
    (h₂ : ∀ hc, BudgetRel peak over b (y hc) (y' hc)) :
    BudgetRel peak over b (if hc : c then x hc else y hc) (if hc : c then x' hc else y' hc) := by
  by_cases hc : c
  · simp only [hc, dite_true]; exact h₁ hc
  · simp only [hc, dite_false]; exact h₂ hc

attribute [semwalk] refl bind_same map ite dite

/-! ## Machine steps within the budget -/

section Machine

variable {C Fr R : Type} {F F' : FrameSem (SemM ε σ E) C Fr R} {o : Orc}

/-- The state a machine step ends in: the next configuration's, or the end's. -/
def resSt : (MState C Fr R × σ) ⊕ (Except ε R × σ) → σ
  | .inl x => x.2
  | .inr r => r.2

@[simp] theorem resSt_route (p : Except ε (MState C Fr R ⊕ R) × σ) : resSt (route p) = p.2 := by
  obtain ⟨r, s⟩ := p; rcases r with e | x | r <;> rfl

/-- **Completeness of one machine step**: an unbounded step that ends with a high-water mark of at
most `b` is the step under the budget. -/
theorem machineStep_complete (hF' : F'.PrimsNoDivAll)
    (hrel : ∀ x, BudgetRel peak over b (mstep F x) (mstep F' x)) {x : MState C Fr R × σ}
    {es : List E} {y : (MState C Fr R × σ) ⊕ (Except ε R × σ)}
    (h : machineStep F' o x = (es, y)) (hb : peak (resSt y) ≤ b) :
    machineStep F o x = (es, y) := by
  obtain ⟨xs, xσ⟩ := x
  obtain ⟨l, ⟨r, σ'⟩, hu⟩ := mstep_noDiv hF' xs o xσ
  rw [machineStep_eq_of_run hu] at h
  cases h
  rw [resSt_route] at hb
  exact machineStep_eq_of_run ((hrel xs).complete o xσ _ (r, σ') hu hb)

/-- **Soundness of one machine step**: a step under the budget that does not end the run in an
overflow is the unbounded step. -/
theorem machineStep_sound (hF : F.PrimsNoDivAll)
    (hrel : ∀ x, BudgetRel peak over b (mstep F x) (mstep F' x)) {x : MState C Fr R × σ}
    {es : List E} {y : (MState C Fr R × σ) ⊕ (Except ε R × σ)}
    (h : machineStep F o x = (es, y)) (hy : ∀ e s, over e → y ≠ .inr (.error e, s)) :
    machineStep F' o x = (es, y) := by
  obtain ⟨xs, xσ⟩ := x
  obtain ⟨l, ⟨r, σ'⟩, hb⟩ := mstep_noDiv hF xs o xσ
  rw [machineStep_eq_of_run hb] at h
  cases h
  have hr : ¬ Overflow over r := by
    cases r with
    | error e => exact fun he => hy e σ' he rfl
    | ok _ => exact id
  exact machineStep_eq_of_run ((hrel xs).sound o xσ _ (r, σ') hb hr)

/-- **The bounded step is the unbounded one, or it overflows**: at every configuration, a
consequence of soundness (`machineStep_sound`). It is the premise of the trace layer's
`TStep.run_eq_or_stops`, with the overflows as the stops. -/
theorem machineStep_eq_or_overflow (hF : F.PrimsNoDivAll)
    (hrel : ∀ x, BudgetRel peak over b (mstep F x) (mstep F' x)) (o : Orc)
    (x : MState C Fr R × σ) :
    machineStep F o x = machineStep F' o x ∨
      ∃ es r, machineStep F o x = (es, .inr r) ∧ Overflow over r.1 := by
  rcases h : machineStep F o x with ⟨es, y⟩
  by_cases hy : ∃ r, y = .inr r ∧ Overflow over r.1
  · obtain ⟨r, rfl, hr⟩ := hy
    exact .inr ⟨es, r, rfl, hr⟩
  · exact .inl (machineStep_sound hF hrel h fun e s he hye => hy ⟨(.error e, s), hye, he⟩).symm

/-- **A machine step keeps the peak** when the machine steps of its frame semantics do
(`PeakMono` of `mstep`): the state it ends in has a peak at least that of the configuration. -/
theorem machineStep_peak (hF : F.PrimsNoDivAll) (hm : ∀ x, PeakMono peak (mstep F x))
    {x : MState C Fr R × σ} {es : List E} {y : (MState C Fr R × σ) ⊕ (Except ε R × σ)}
    (h : machineStep F o x = (es, y)) : peak x.2 ≤ peak (resSt y) := by
  obtain ⟨xs, xσ⟩ := x
  obtain ⟨l, ⟨r, σ'⟩, hu⟩ := mstep_noDiv hF xs o xσ
  rw [machineStep_eq_of_run hu] at h
  cases h
  rw [resSt_route]
  exact hm xs o xσ _ _ hu

end Machine

end BudgetRel

/-! ## Runs within the budget -/

section Runs

variable {C Fr R : Type}

/-- **The run of `F` from `x₀` stays within the budget `b`**, at the oracles `o`: every
configuration that its machine reaches from `x₀`, and every end, has a high-water mark of at most
`b`. It bounds the whole run, not only its end: completeness of a run (`BudgetRel.runM_complete`)
asks it of the unbounded run instead of a monotone peak. -/
structure RunWithin (peak : σ → Nat) (b : Nat) (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc)
    (x₀ : MState C Fr R × σ) : Prop where
  /-- every configuration that the run reaches is within the budget -/
  reach : ∀ t x, (machineStep F o).Star x₀ t x → peak x.2 ≤ b
  /-- every end of the run is within the budget -/
  halts : ∀ t r, (machineStep F o).Halts x₀ t r → peak r.2 ≤ b

variable {F F' : FrameSem (SemM ε σ E) C Fr R} {peak : σ → Nat} {over : ε → Prop} {b : Nat}

/-- **A run whose machine steps keep the peak stays within the budget if it ends within it**: every
configuration it reaches has a peak at most that of its end. -/
theorem RunWithin.of_peakMono (hF : F.PrimsNoDivAll) (hm : ∀ x, PeakMono peak (mstep F x))
    {o : Orc} {x₀ : MState C Fr R × σ} {t : List E} {r : Except ε R × σ}
    (hh : (machineStep F o).Halts x₀ t r) (hr : peak r.2 ≤ b) : RunWithin peak b F o x₀ := by
  have mono : ∀ x t r, (machineStep F o).Halts x t r → peak x.2 ≤ peak r.2 := by
    intro x t r h
    induction h with
    | ret x es r hs => exact BudgetRel.machineStep_peak hF hm hs
    | next x x' es t r hs _ ih => exact Nat.le_trans (BudgetRel.machineStep_peak hF hm hs) ih
  refine ⟨fun t' x hs => ?_, fun t' r' hh' => ?_⟩
  · obtain ⟨u, hu⟩ := TStep.Halts.of_star hs hh
    exact Nat.le_trans (mono x u r hu) hr
  · have he := (TStep.run_of_halts _ hh).symm.trans (TStep.run_of_halts _ hh')
    cases he
    exact hr

/-- **A run stays within the budget if an invariant of it bounds the peak**: an invariant of the
configurations that holds at `x₀` and is kept by every machine step that continues, under which
every configuration, and every end that a step from one reaches, has a peak of at most `b`. At
every oracle, it bounds the run at each. -/
theorem RunWithin.of_inv {o : Orc} {x₀ : MState C Fr R × σ} (Inv : MState C Fr R × σ → Prop)
    (h₀ : Inv x₀) (hstep : ∀ x x' es, Inv x → machineStep F o x = (es, .inl x') → Inv x')
    (hpeak : ∀ x, Inv x → peak x.2 ≤ b)
    (hend : ∀ x es r, Inv x → machineStep F o x = (es, .inr r) → peak r.2 ≤ b) :
    RunWithin peak b F o x₀ where
  reach t x hs := hpeak x (TStep.Star.inv hstep hs h₀)
  halts t r hh := by
    clear hpeak
    induction hh with
    | ret x es r hs => exact hend x es r h₀ hs
    | next x x' es t r hs _ ih => exact ih (hstep x x' es h₀ hs)

namespace BudgetRel

/-- The machine is the run of its event step at fixed oracles: the trace layer's
`SemT.runM_run_eq` at `F.at o`, through the bridges of `FVM.Core.Effects.Adequacy`. -/
private theorem runM_run_eq (hF : F.PrimsNoDivAll) (o : Orc) (s : MState C Fr R) (s₀ : σ) :
    (runM F s).run o s₀ = (machineStep F o).run (s, s₀) := by
  rw [machineStep_at, SemM.run_eq_semB, runM_run_reader]
  exact SemT.runM_run_eq (hF.at o) s s₀

variable (hF : F.PrimsNoDivAll) (hF' : F'.PrimsNoDivAll)
  (hrel : ∀ x, BudgetRel peak over b (mstep F x) (mstep F' x))
include hF hF' hrel

omit hF in
/-- **Within the budget, the two machines take the same steps**: on every configuration that the
unbounded run from `x₀` reaches, when that run stays within the budget (`RunWithin`), the bounded
machine step is the unbounded one (`machineStep_complete`). So a step sequence of the unbounded
machine from `x₀` is one of the bounded machine (`TStep.AgreeOn.symm`, then `TStep.AgreeOn.halts`
or `TStep.AgreeOn.star`). -/
theorem agreeOn_of_within {o : Orc} {x₀ : MState C Fr R × σ} (hb : RunWithin peak b F' o x₀) :
    (machineStep F o).AgreeOn (machineStep F' o)
      (fun x => ∃ t, (machineStep F' o).Star x₀ t x) := by
  rintro x ⟨t, hs⟩
  rcases hu : machineStep F' o x with ⟨es, y⟩
  have hpk : peak (resSt y) ≤ b := by
    rcases y with x' | r
    · exact hb.reach _ x' (hs.trans (TStep.Star.single hu))
    · exact hb.halts _ r (TStep.halts_of_star hs hu)
  have heq := machineStep_complete hF' hrel hu hpk
  refine ⟨heq, fun es' x' hst => ?_⟩
  rw [heq] at hst; cases hst
  exact ⟨_, hs.trans (TStep.Star.single hu)⟩

omit hF' in
/-- **Without an overflow, the two machines take the same steps**: on every configuration that the
bounded run from `x₀` reaches, when that run never ends in an overflow, the unbounded machine step
is the bounded one (`machineStep_sound`). -/
theorem agreeOn_of_noOverflow {o : Orc} {x₀ : MState C Fr R × σ}
    (hno : ∀ t r, (machineStep F o).Halts x₀ t r → ¬ Overflow over r.1) :
    (machineStep F' o).AgreeOn (machineStep F o)
      (fun x => ∃ t, (machineStep F o).Star x₀ t x) := by
  rintro x ⟨t, hs⟩
  rcases hB : machineStep F o x with ⟨es, y⟩
  have hy : ∀ e s, over e → y ≠ .inr (.error e, s) := by
    rintro e s he rfl
    exact hno _ _ (TStep.halts_of_star hs hB) he
  have heq := machineStep_sound hF hrel hB hy
  refine ⟨heq, fun es' x' hst => ?_⟩
  rw [heq] at hst; cases hst
  exact ⟨_, hs.trans (TStep.Star.single hB)⟩

/-- **Budget completeness on the machine**: an unbounded run that stays within the budget
(`RunWithin`) is the bounded run, at the same oracles and state, whether it halts or not. -/
theorem runM_complete {o : Orc} {s : MState C Fr R} {s₀ : σ} (hb : RunWithin peak b F' o (s, s₀)) :
    (runM F s).run o s₀ = (runM F' s).run o s₀ := by
  rw [runM_run_eq hF, runM_run_eq hF']
  exact (agreeOn_of_within hF' hrel hb).run_eq ⟨[], .refl _⟩

/-- **Budget completeness** on the reference semantics: an unbounded call whose run stays within
the budget is the bounded call. -/
theorem callBig_complete {o : Orc} {c : C} {s₀ : σ} (hb : RunWithin peak b F' o (.call c [], s₀)) :
    (callBig F c).run o s₀ = (callBig F' c).run o s₀ := by
  rw [← runM_call_nil, ← runM_call_nil]
  exact runM_complete hF hF' hrel hb

/-- **The bounded run is the unbounded run, or it overflows after a prefix of the unbounded run's
events**, at every oracle and state. In the second case the unbounded machine reaches a
configuration `x` after the events `l`, so its run is `l` followed by its run from `x`; the bounded
run is `l`, then the events `l'` of its own step from `x`, which ends in an overflow `e`.
The events `l'` are the bounded step's own: nothing compares them with the unbounded run's. -/
theorem runM_cases (o : Orc) (s : MState C Fr R) (s₀ : σ) :
    (runM F s).run o s₀ = (runM F' s).run o s₀ ∨
      ∃ l x l' e s', (machineStep F' o).Star (s, s₀) l x ∧
        machineStep F o x = (l', .inr (.error e, s')) ∧ over e ∧
        (runM F s).run o s₀ = .ret (l ++ l') (.error e, s') ∧
        (runM F' s).run o s₀ = T.prepend l ((machineStep F' o).run x) := by
  rw [runM_run_eq hF, runM_run_eq hF']
  rcases TStep.run_eq_or_stops (st₁ := machineStep F o) (st₂ := machineStep F' o)
      (stop := fun r : Except ε R × σ => Overflow over r.1)
      (machineStep_eq_or_overflow hF hrel o) (s, s₀) with
    h | ⟨l, x, l', ⟨r, s'⟩, hs, hx, hr, h₁, h₂⟩
  · exact .inl h
  · cases r with
    | ok a => exact absurd hr (not_overflow_ok over a)
    | error e => exact .inr ⟨l, x, l', e, s', hs, hx, hr, h₁, h₂⟩

/-- **The bounded call is the unbounded call, or it overflows after a prefix of the unbounded
call's events** (`runM_cases` from a call on the empty stack). -/
theorem callBig_cases (o : Orc) (c : C) (s₀ : σ) :
    (callBig F c).run o s₀ = (callBig F' c).run o s₀ ∨
      ∃ l x l' e s', (machineStep F' o).Star (.call c [], s₀) l x ∧
        machineStep F o x = (l', .inr (.error e, s')) ∧ over e ∧
        (callBig F c).run o s₀ = .ret (l ++ l') (.error e, s') ∧
        (callBig F' c).run o s₀ = T.prepend l ((machineStep F' o).run x) := by
  rw [← runM_call_nil, ← runM_call_nil]
  exact runM_cases hF hF' hrel o _ s₀

/-- **Budget soundness**: a bounded call that halts otherwise than in an overflow is the unbounded
call, with the same events, result and final state. -/
theorem callBig_sound {o : Orc} {c : C} {s₀ : σ} {l : List E} {y : Except ε R × σ}
    (h : (callBig F c).run o s₀ = .ret l y) (hy : ¬ Overflow over y.1) :
    (callBig F' c).run o s₀ = .ret l y := by
  rcases callBig_cases hF hF' hrel o c s₀ with heq | ⟨_, _, _, e, s', -, -, he, h₁, -⟩
  · rw [← heq, h]
  · rw [h] at h₁; cases h₁; exact absurd he hy

/-- **Budget and divergence**: a bounded call diverges only if the unbounded call diverges, with the
same stream of events. -/
theorem callBig_div {o : Orc} {c : C} {s₀ : σ} {t : Str E}
    (h : (callBig F c).run o s₀ = .div t) : (callBig F' c).run o s₀ = .div t := by
  rcases callBig_cases hF hF' hrel o c s₀ with heq | ⟨_, _, _, _, _, -, -, -, h₁, -⟩
  · rw [← heq, h]
  · rw [h] at h₁; cases h₁

/-- **A contract of the unbounded call holds of the bounded call, with the overflow allowed**:
prove a call correct with no budget, and the same triple holds under the budget once its outcome
postcondition also accepts an overflow. The divergence postcondition is unchanged, since a bounded
call diverges only as the unbounded one does. A corollary of `callBig_cases`: from every oracle and
state, the bounded run is the unbounded run, or it ends in an overflow. -/
theorem callBig_triple_of_unbounded {c : C} {P : Assn σ E} {Q : R → Assn σ E}
    {EU : ε → σ → List E → Prop} {D : DivPost E} (h : Triple (callBig F' c) P Q (EU, D)) :
    Triple (callBig F c) P Q (fun e s hist => over e ∨ EU e s hist, D) := by
  rw [SemM.triple_iff] at h ⊢
  intro o s hist hp
  have hw := h o s hist hp
  rw [SemM.wp_eq] at hw ⊢
  rcases callBig_cases hF hF' hrel o c s with heq | ⟨_, _, _, e, s', -, -, he, h₁, -⟩
  · rw [heq]
    revert hw
    rcases (callBig F' c).run o s with ⟨_, ⟨_ | _, _⟩⟩ | _
    · exact .inr
    · exact id
    · exact id
  · rw [h₁]; exact .inl he

/-- **A contract of the bounded call that excludes the overflow holds of the unbounded call**: a
proof under the budget whose outcome postcondition rules every overflow out is a proof of the
unbounded call, with the same triple. It needs no bound on the unbounded run: by `callBig_cases`,
the bounded run is the unbounded run unless it ends in an overflow, which the triple excludes. -/
theorem callBig_triple_of_bounded {c : C} {P : Assn σ E} {Q : R → Assn σ E}
    {EU : ε → σ → List E → Prop} {D : DivPost E} (h : Triple (callBig F c) P Q (EU, D))
    (hno : ∀ e s hist, over e → ¬ EU e s hist) : Triple (callBig F' c) P Q (EU, D) := by
  rw [SemM.triple_iff] at h ⊢
  intro o s hist hp
  have hw := h o s hist hp
  rw [SemM.wp_eq] at hw ⊢
  rcases callBig_cases hF hF' hrel o c s with heq | ⟨_, _, _, e, s', -, -, he, h₁, -⟩
  · rwa [← heq]
  · rw [h₁] at hw; exact absurd hw (hno e s' _ he)

/-- **The relation lifts to the machine** when every unbounded machine step keeps the peak: a
halted unbounded run whose end is within the budget then stayed within it
(`RunWithin.of_peakMono`), so it is the bounded run (`runM_complete`); soundness is `runM_cases`. -/
theorem runM_rel (hm : ∀ x, PeakMono peak (mstep F' x)) (s : MState C Fr R) :
    BudgetRel peak over b (runM F s) (runM F' s) := by
  refine ⟨fun o s₀ l y h hy => ?_, fun o s₀ l y h hy => ?_⟩
  · have hh := TStep.halts_of_run _ _ _ _ ((runM_run_eq hF' o s s₀).symm.trans h)
    rw [runM_complete hF hF' hrel (RunWithin.of_peakMono hF' hm hh hy)]
    exact h
  · rcases runM_cases hF hF' hrel o s s₀ with heq | ⟨_, _, _, e, s', -, -, he, h₁, -⟩
    · rw [← heq]; exact h
    · rw [h] at h₁; cases h₁; exact absurd he hy

/-- **The relation lifts to the big step** when every unbounded machine step keeps the peak
(`runM_rel` from a call on the empty stack). -/
theorem callBig_rel (hm : ∀ x, PeakMono peak (mstep F' x)) (c : C) :
    BudgetRel peak over b (callBig F c) (callBig F' c) := by
  rw [← runM_call_nil, ← runM_call_nil]
  exact runM_rel hF hF' hrel hm _

end BudgetRel

end Runs

end SemM

end FVM
