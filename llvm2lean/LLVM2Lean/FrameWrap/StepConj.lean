import LLVM2Lean.FrameWrap.Jump
import LLVM2Lean.FrameWrap.Entry
import FVM.Core.Trace.StepQuietProgress

/-!
# A step simulated through a map, and the wrapped machine's event step

FVM's progress claims are stated over an event step (`TStep`): halts, silent and eventful
divergence above a depth, excuses, quiet divergence, non-return. When one event step simulates
another through a map of states `φ` and of results `ψ` (`StepConj`), the two have the same finite
runs, halts and divergences, for predicates read through the maps: each claim holds of the
simulating step from `φ x` iff it holds of the simulated step from `x` (`StepConj.actQuietDiv_iff`,
`StepConj.actNoReturn_iff`, `StepConj.halts_inv`). These are claims about infinite runs too, which
an equation of results (`runM_withJump_noPrim`) does not describe.

The wrapper's instance (`machineStep_withJump_noPrim`): with no primitive named and `pre` keeping
the fresh state, the event step of `withJump F H`'s machine simulates the plain one through
`liftCfg` and `liftEnd`, at every oracle. So a language's safety claim over the wrapped machine,
with a jump that leaves the outer call as one more bad end, is equivalent to its claim over the
plain machine for a semantics that names no primitive.

The entry wrapper agrees with the plain semantics only on some states (the poll is quiet on `Q`
states), so its instance is a simulation on the states of an invariant (`StepConjOn`): the step
restricted to the invariant (`restrictStep`) is simulated by both, and each claim from an
invariant state transfers through the two (`StepConjOn.actQuietDiv_iff`,
`StepConjOn.actNoReturn_iff`, `StepConjOn.halts_inv`). The instance
(`machineStep_withEntry_quiet`): on a quiet part (`QuietOn`), the event step of `withEntry F I`'s
machine simulates the plain one through `liftCfgE`, from configurations whose calls, frames and
state the part admits (`QuietCfg`), which the plain machine keeps (`quietCfg_keeps`).
-/

namespace FrameWrap

open FVM FVM.TStep

/-! ## An event step simulated through a map of states and results -/

section Conj

variable {E S S' R R' : Type} {st : TStep E S R} {st' : TStep E S' R'} {φ : S → S'} {ψ : R → R'}

/-- **`st'` simulates `st` through `φ` and `ψ`**: the step from `φ s` is the step from `s`, its
state mapped by `φ` and its result by `ψ`. -/
def StepConj (st : TStep E S R) (st' : TStep E S' R') (φ : S → S') (ψ : R → R') : Prop :=
  ∀ s, st' (φ s) = ((st s).1, Sum.map φ ψ (st s).2)

namespace StepConj

variable (hc : StepConj st st' φ ψ)
include hc

/-- A step to a state maps to a step to the mapped state. -/
theorem inl {s s₁ : S} {es : List E} (hs : st s = (es, .inl s₁)) : st' (φ s) = (es, .inl (φ s₁)) := by
  rw [hc s, hs]; rfl

/-- A step to a result maps to a step to the mapped result. -/
theorem inr {s : S} {r : R} {es : List E} (hs : st s = (es, .inr r)) : st' (φ s) = (es, .inr (ψ r)) := by
  rw [hc s, hs]; rfl

/-- A step of the simulating side to a state comes from a step of the simulated side. -/
theorem inl_inv {s : S} {y' : S'} {es : List E} (hs : st' (φ s) = (es, .inl y')) :
    ∃ y, y' = φ y ∧ st s = (es, .inl y) := by
  rw [hc s] at hs
  rcases hst : st s with ⟨es₀, y | r⟩ <;> rw [hst] at hs <;> simp at hs
  exact ⟨y, hs.2.symm, by rw [hs.1]⟩

/-- A step of the simulating side to a result comes from a step of the simulated side. -/
theorem inr_inv {s : S} {r' : R'} {es : List E} (hs : st' (φ s) = (es, .inr r')) :
    ∃ r, r' = ψ r ∧ st s = (es, .inr r) := by
  rw [hc s] at hs
  rcases hst : st s with ⟨es₀, y | r⟩ <;> rw [hst] at hs <;> simp at hs
  exact ⟨r, hs.2.symm, by rw [hs.1]⟩

/-- A finite run maps to a run with the same events. -/
theorem star {x y : S} {t : List E} (hs : Star st x t y) : Star st' (φ x) t (φ y) := by
  induction hs with
  | refl => exact .refl _
  | next s s' s'' es t hst _ ih => exact .next _ _ _ _ _ (hc.inl hst) ih

/-- A finite run of the simulating side from a mapped state comes from one of the simulated side. -/
theorem star_inv {x : S} {y' : S'} {t : List E} (hs : Star st' (φ x) t y') :
    ∃ y, y' = φ y ∧ Star st x t y := by
  generalize hx : φ x = x' at hs
  induction hs generalizing x with
  | refl => exact ⟨x, hx.symm, .refl _⟩
  | next s s' s'' es t hst _ ih =>
    subst hx
    obtain ⟨y, rfl, hy⟩ := hc.inl_inv hst
    obtain ⟨z, rfl, hz⟩ := ih (x := y) rfl
    exact ⟨z, rfl, .next _ _ _ _ _ hy hz⟩

/-- A halt maps to a halt with the mapped result. -/
theorem halts {x : S} {t : List E} {r : R} (hh : Halts st x t r) : Halts st' (φ x) t (ψ r) := by
  induction hh with
  | ret s es r hs => exact .ret _ _ _ (hc.inr hs)
  | next s s' es t r hs _ ih => exact .next _ _ _ _ _ (hc.inl hs) ih

/-- **Halts reflect**: a halt of the simulating side from a mapped state comes from a halt of the
simulated side, its result mapped. -/
theorem halts_inv {x : S} {t : List E} {r' : R'} (hh : Halts st' (φ x) t r') :
    ∃ r, r' = ψ r ∧ Halts st x t r := by
  generalize hx : φ x = x' at hh
  induction hh generalizing x with
  | ret s es r hs =>
    subst hx
    obtain ⟨r₀, rfl, h₀⟩ := hc.inr_inv hs
    exact ⟨r₀, rfl, .ret _ _ _ h₀⟩
  | next s s' es t r hs _ ih =>
    subst hx
    obtain ⟨y, rfl, hy⟩ := hc.inl_inv hs
    obtain ⟨r₀, rfl, h₀⟩ := ih (x := y) rfl
    exact ⟨r₀, rfl, .next _ _ _ _ _ hy h₀⟩

variable {dep : S → Nat} {dep' : S' → Nat} (hd : ∀ s, dep' (φ s) = dep s)
include hd

/-- Silent divergence above a depth maps, for depths read through the map. -/
theorem silentAbove {k : Nat} {x : S} (hx : SilentAbove st dep k x) :
    SilentAbove st' dep' k (φ x) :=
  SilentAbove.coinduct st' dep' k (fun x' => ∃ x, x' = φ x ∧ SilentAbove st dep k x)
    (fun x' ⟨x, hx', hsx⟩ => by
      subst hx'
      obtain ⟨y, hs, hk, hy⟩ := hsx.step
      exact ⟨φ y, hc.inl hs, by rw [hd]; exact hk, y, rfl, hy⟩) (φ x) ⟨x, rfl, hx⟩

/-- Silent divergence above a depth reflects. -/
theorem silentAbove_inv {k : Nat} {x : S} (hx : SilentAbove st' dep' k (φ x)) :
    SilentAbove st dep k x :=
  SilentAbove.coinduct st dep k (fun x => SilentAbove st' dep' k (φ x))
    (fun x hx => by
      obtain ⟨y', hs, hk, hy⟩ := hx.step
      obtain ⟨y, rfl, hy0⟩ := hc.inl_inv hs
      exact ⟨y, hy0, by rw [hd] at hk; exact hk, hy⟩) x hx

/-- Divergence above a depth maps. -/
theorem divAbove {k : Nat} {x : S} (hx : DivAbove st dep k x) : DivAbove st' dep' k (φ x) :=
  DivAbove.coinduct st' dep' k (fun x' => ∃ x, x' = φ x ∧ DivAbove st dep k x)
    (fun x' ⟨x, hx', hsx⟩ => by
      subst hx'
      obtain ⟨y, es, hs, hk, hy⟩ := hsx.step
      exact ⟨φ y, es, hc.inl hs, by rw [hd]; exact hk, y, rfl, hy⟩) (φ x) ⟨x, rfl, hx⟩

/-- Divergence above a depth reflects. -/
theorem divAbove_inv {k : Nat} {x : S} (hx : DivAbove st' dep' k (φ x)) : DivAbove st dep k x :=
  DivAbove.coinduct st dep k (fun x => DivAbove st' dep' k (φ x))
    (fun x hx => by
      obtain ⟨y', es, hs, hk, hy⟩ := hx.step
      obtain ⟨y, rfl, hy0⟩ := hc.inl_inv hs
      exact ⟨y, es, hy0, by rw [hd] at hk; exact hk, hy⟩) x hx

/-- A run above a depth maps. -/
theorem starAbove {k : Nat} {x y : S} {t : List E} (hs : StarAbove st dep k x t y) :
    StarAbove st' dep' k (φ x) t (φ y) := by
  induction hs with
  | refl => exact .refl _
  | snoc y z t es _ hst hk ih => exact .snoc _ _ _ _ _ ih (hc.inl hst) (by rw [hd]; exact hk)

/-- A run above a depth of the simulating side comes from one of the simulated side. -/
theorem starAbove_inv {k : Nat} {x : S} {y' : S'} {t : List E}
    (hs : StarAbove st' dep' k (φ x) t y') : ∃ y, y' = φ y ∧ StarAbove st dep k x t y := by
  induction hs with
  | refl => exact ⟨x, rfl, .refl _⟩
  | snoc y z t es _ hst hk ih =>
    obtain ⟨y₀, rfl, h₀⟩ := ih
    obtain ⟨z₀, rfl, hz⟩ := hc.inl_inv hst
    rw [hd] at hk
    exact ⟨z₀, rfl, .snoc _ _ _ _ _ h₀ hz hk⟩

/-! ### Predicates read through the map -/

/-- An excuse holds through the map, for exemptions read through it. -/
theorem excused_iff {exempt : Nat → S → Prop} {exempt' : Nat → S' → Prop}
    (he : ∀ d y, exempt' d (φ y) ↔ exempt d y) {rd : Excuse} {k : Nat} {x : S} :
    Excused st' dep' exempt' rd k (φ x) ↔ Excused st dep exempt rd k x := by
  constructor
  · rintro ⟨t, y', d, hs, hcov, hdy, hex, hdiv⟩
    obtain ⟨y, rfl, hs₀⟩ := hc.star_inv hs
    rw [hd] at hdy
    exact ⟨t, y, d, hs₀, hcov, hdy, (he d y).1 hex, hc.divAbove_inv hd hdiv⟩
  · rintro ⟨t, y, d, hs, hcov, hdy, hex, hdiv⟩
    exact ⟨t, φ y, d, hc.star hs, hcov, by rw [hd]; exact hdy, (he d y).2 hex, hc.divAbove hd hdiv⟩

/-- Quiet divergence above a depth holds through the map, for progress read through it. -/
theorem quietAbove_iff {prog : S → Prop} {prog' : S' → Prop} (hp : ∀ y, prog' (φ y) ↔ prog y)
    {k : Nat} {x : S} : QuietAbove st' dep' prog' k (φ x) ↔ QuietAbove st dep prog k x := by
  constructor
  · rintro ⟨hs, hq⟩
    exact ⟨hc.silentAbove_inv hd hs, fun t y hy => (not_congr (hp y)).1 (hq t (φ y) (hc.star hy))⟩
  · rintro ⟨hs, hq⟩
    refine ⟨hc.silentAbove hd hs, fun t y' hy' => ?_⟩
    obtain ⟨y, rfl, hy⟩ := hc.star_inv hy'
    exact (not_congr (hp y)).2 (hq t y hy)

/-- **Quiet divergence of an activation holds through the map**: the shape of a
violated forward-progress guarantee, with progress, debts and exemptions read through the map. -/
theorem actQuietDiv_iff {prog : S → Prop} {prog' : S' → Prop} {owes exempt : Nat → S → Prop}
    {owes' exempt' : Nat → S' → Prop} (hp : ∀ y, prog' (φ y) ↔ prog y)
    (ho : ∀ k y, owes' k (φ y) ↔ owes k y) (he : ∀ d y, exempt' d (φ y) ↔ exempt d y)
    {rd : Excuse} {x₀ : S} :
    ActQuietDiv st' dep' prog' owes' exempt' rd (φ x₀) ↔ ActQuietDiv st dep prog owes exempt rd x₀ := by
  refine exists_congr fun k => ⟨?_, ?_⟩
  · rintro ⟨t, x', hs, hk, how, hq, hne⟩
    obtain ⟨x, rfl, hs₀⟩ := hc.star_inv hs
    rw [hd] at hk
    exact ⟨t, x, hs₀, hk, (ho k x).1 how, (hc.quietAbove_iff hd hp).1 hq,
      fun h' => hne ((hc.excused_iff hd he).2 h')⟩
  · rintro ⟨t, x, hs, hk, how, hq, hne⟩
    exact ⟨t, φ x, hc.star hs, by rw [hd]; exact hk, (ho k x).2 how, (hc.quietAbove_iff hd hp).2 hq,
      fun h' => hne ((hc.excused_iff hd he).1 h')⟩

/-- Non-return above a depth holds through the map, for bad results read through it. -/
theorem noReturn_iff {bad : R → Prop} {bad' : R' → Prop} (hb : ∀ r, bad' (ψ r) ↔ bad r) {k : Nat}
    {x : S} : NoReturn st' dep' bad' k (φ x) ↔ NoReturn st dep bad k x := by
  constructor
  · rintro (hdiv | ⟨t, y', es, r', hs, hst, hbad⟩)
    · exact .inl (hc.divAbove_inv hd hdiv)
    · obtain ⟨y, rfl, hs₀⟩ := hc.starAbove_inv hd hs
      obtain ⟨r, rfl, hr⟩ := hc.inr_inv hst
      exact .inr ⟨t, y, es, r, hs₀, hr, (hb r).1 hbad⟩
  · rintro (hdiv | ⟨t, y, es, r, hs, hst, hbad⟩)
    · exact .inl (hc.divAbove hd hdiv)
    · exact .inr ⟨t, φ y, es, ψ r, hc.starAbove hd hs, hc.inr hst, (hb r).2 hbad⟩

/-- **Non-return of an activation holds through the map**: the shape of a violated
guarantee to return, with debts and bad results read through the map. -/
theorem actNoReturn_iff {owes : Nat → S → Prop} {owes' : Nat → S' → Prop} {bad : R → Prop}
    {bad' : R' → Prop} (ho : ∀ k y, owes' k (φ y) ↔ owes k y) (hb : ∀ r, bad' (ψ r) ↔ bad r)
    {x₀ : S} : ActNoReturn st' dep' owes' bad' (φ x₀) ↔ ActNoReturn st dep owes bad x₀ := by
  constructor
  · rintro ⟨k, t, x', hs, hk, how, hn⟩
    obtain ⟨x, rfl, hs₀⟩ := hc.star_inv hs
    rw [hd] at hk
    exact ⟨k, t, x, hs₀, hk, (ho k x).1 how, (hc.noReturn_iff hd hb).1 hn⟩
  · rintro ⟨k, t, x, hs, hk, how, hn⟩
    exact ⟨k, t, φ x, hc.star hs, by rw [hd]; exact hk, (ho k x).2 how, (hc.noReturn_iff hd hb).2 hn⟩

end StepConj

end Conj

/-! ## The event step of the jump machine, from a lifted configuration -/

section Machine

variable {ε σ E C Fr R J A : Type}

/-- A configuration of the plain machine with its state, in the wrapped one (`liftMS`). -/
def liftCfg (a : A) (x : MState C Fr R × σ) : MState C (Fr × A) (R ⊕ J) × σ := (liftMS a x.1, x.2)

/-- An end of the plain machine in the wrapped one: the result on the left. -/
def liftEnd (x : Except ε R × σ) : Except ε (R ⊕ J) × σ := (x.1.map Sum.inl, x.2)

/-- The event step, read off the runs of the machine steps. -/
theorem machineStep_eq_toTStep (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) :
    SemM.machineStep F o = toTStep (fun p => route <$> (mstep F p.1).run o p.2) := by
  rw [SemM.machineStep_at, SemT.machineStep]
  congr 1
  funext p
  rw [SemB.cstep, SemM.mstep_at]
  rfl

/-- **The event step, lifted** (`mstep_withJump_noPrim` on the event step): with no primitive named
and `pre` keeping the fresh state, the jump machine's event step simulates the plain one through
`liftCfg` and `liftEnd`, at every oracle. -/
theorem machineStep_withJump_noPrim (F : FrameSem (SemM ε σ E) C Fr R)
    (H : JumpHooks (SemM ε σ E) C Fr R J A) (hp : ∀ c, H.prim c = none)
    (hpre : ∀ fr, H.pre fr H.fresh = pure H.fresh) (o : Orc) :
    StepConj (SemM.machineStep F o) (SemM.machineStep (withJump F H) o) (liftCfg H.fresh)
      liftEnd := by
  rintro ⟨s, σ₀⟩
  show SemM.machineStep (withJump F H) o (liftMS H.fresh s, σ₀) = _
  rw [machineStep_eq_toTStep, machineStep_eq_toTStep]
  simp only [toTStep]
  rw [mstep_withJump_noPrim F H hp hpre, SemM.run_map]
  rcases (mstep F s).run o σ₀ with ⟨l, ⟨r, σ'⟩⟩ | u
  · rcases r with e | s' | r' <;> simp [T.map_ret, route, liftCfg, liftEnd, Except.map]
  · rfl

end Machine

/-! ## An event step simulated on the states of an invariant -/

section ConjOn

variable {E S S' R R' : Type} {st : TStep E S R} {st' : TStep E S' R'} {φ : S → S'} {ψ : R → R'}
  {Inv : S → Prop}

/-- The step keeps `Inv`: a step from an `Inv` state to a state ends in an `Inv` state (the
premise of `TStep.Star.inv`). -/
def StepKeeps (st : TStep E S R) (Inv : S → Prop) : Prop :=
  ∀ x x' es, Inv x → st x = (es, .inl x') → Inv x'

/-- A step's continuation, in the invariant it is known to satisfy. -/
def restrictRes : (y : S ⊕ R) → (∀ x, y = .inl x → Inv x) → {s // Inv s} ⊕ R
  | .inl x, h => .inl ⟨x, h x rfl⟩
  | .inr r, _ => .inr r

/-- Mapping a restricted continuation through the states' values maps the continuation. -/
theorem map_restrictRes (f : S → S') (g : R → R') (y : S ⊕ R) (h : ∀ x, y = .inl x → Inv x) :
    Sum.map (fun x => f x.1) g (restrictRes y h) = Sum.map f g y := by
  cases y <;> rfl

/-- Forgetting the invariant gives the continuation back. -/
theorem val_restrictRes (y : S ⊕ R) (h : ∀ x, y = .inl x → Inv x) :
    Sum.map Subtype.val id (restrictRes y h) = y := by
  cases y <;> rfl

/-- **The step on the states of `Inv`**, which it keeps. -/
def restrictStep (st : TStep E S R) (hk : StepKeeps st Inv) : TStep E {s // Inv s} R :=
  fun x => ((st x.1).1, restrictRes (st x.1).2 fun y hy => hk x.1 y _ x.2 (Prod.ext rfl hy))

/-- The step simulates its restriction, through the states' values. -/
theorem restrictStep_conj (hk : StepKeeps st Inv) :
    StepConj (restrictStep st hk) st Subtype.val id := by
  intro x
  simp only [restrictStep, val_restrictRes]

/-- **`st'` simulates `st` on the states of `Inv`**: the step from `φ s` is the step from `s`, its
state mapped by `φ` and its result by `ψ`, for every `s` in `Inv`. -/
def StepConjOn (Inv : S → Prop) (st : TStep E S R) (st' : TStep E S' R') (φ : S → S')
    (ψ : R → R') : Prop :=
  ∀ s, Inv s → st' (φ s) = ((st s).1, Sum.map φ ψ (st s).2)

namespace StepConjOn

variable (hc : StepConjOn Inv st st' φ ψ) (hk : StepKeeps st Inv)
include hc hk

/-- **A simulation on an invariant the step keeps simulates the restricted step**: every claim of
the `StepConj` family holds between `st'` and the restriction, and between the restriction and
`st` (`restrictStep_conj`). -/
theorem restrict : StepConj (restrictStep st hk) st' (fun x => φ x.1) ψ := by
  intro x
  rw [hc x.1 x.2]
  simp only [restrictStep, map_restrictRes]

/-- A finite run from an invariant state maps to a run with the same events. -/
theorem star {x y : S} {t : List E} (hx : Inv x) (hs : Star st x t y) :
    Star st' (φ x) t (φ y) := by
  obtain ⟨y₀, rfl, h₀⟩ := (restrictStep_conj hk).star_inv (x := ⟨x, hx⟩) hs
  exact (hc.restrict hk).star h₀

/-- A finite run of the simulating side from a mapped invariant state comes from one of the
simulated side. -/
theorem star_inv {x : S} {y' : S'} {t : List E} (hx : Inv x) (hs : Star st' (φ x) t y') :
    ∃ y, y' = φ y ∧ Star st x t y := by
  obtain ⟨y₀, rfl, h₀⟩ := (hc.restrict hk).star_inv (x := ⟨x, hx⟩) hs
  exact ⟨y₀.1, rfl, (restrictStep_conj hk).star h₀⟩

/-- A halt from an invariant state maps to a halt with the mapped result. -/
theorem halts {x : S} {t : List E} {r : R} (hx : Inv x) (hh : Halts st x t r) :
    Halts st' (φ x) t (ψ r) := by
  obtain ⟨r₀, rfl, h₀⟩ := (restrictStep_conj hk).halts_inv (x := ⟨x, hx⟩) hh
  exact (hc.restrict hk).halts h₀

/-- **Halts reflect**: a halt of the simulating side from a mapped invariant state comes from a
halt of the simulated side, its result mapped. -/
theorem halts_inv {x : S} {t : List E} {r' : R'} (hx : Inv x) (hh : Halts st' (φ x) t r') :
    ∃ r, r' = ψ r ∧ Halts st x t r := by
  obtain ⟨r₀, rfl, h₀⟩ := (hc.restrict hk).halts_inv (x := ⟨x, hx⟩) hh
  exact ⟨r₀, rfl, (restrictStep_conj hk).halts h₀⟩

/-- **Quiet divergence of an activation holds through the map** from an invariant state, with
depths, progress, debts and exemptions read through the map on invariant states. -/
theorem actQuietDiv_iff {dep : S → Nat} {dep' : S' → Nat} (hd : ∀ s, Inv s → dep' (φ s) = dep s)
    {prog : S → Prop} {prog' : S' → Prop} {owes exempt : Nat → S → Prop}
    {owes' exempt' : Nat → S' → Prop} (hp : ∀ y, Inv y → (prog' (φ y) ↔ prog y))
    (ho : ∀ k y, Inv y → (owes' k (φ y) ↔ owes k y))
    (he : ∀ d y, Inv y → (exempt' d (φ y) ↔ exempt d y)) {rd : Excuse} {x₀ : S} (hx : Inv x₀) :
    ActQuietDiv st' dep' prog' owes' exempt' rd (φ x₀) ↔
      ActQuietDiv st dep prog owes exempt rd x₀ :=
  ((hc.restrict hk).actQuietDiv_iff (dep := fun x => dep x.1) (prog := fun x => prog x.1)
      (owes := fun k x => owes k x.1) (exempt := fun d x => exempt d x.1)
      (fun x => hd x.1 x.2) (fun y => hp y.1 y.2) (fun k y => ho k y.1 y.2)
      (fun d y => he d y.1 y.2) (x₀ := ⟨x₀, hx⟩)).trans
    ((restrictStep_conj hk).actQuietDiv_iff (dep' := dep) (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).symm

/-- **Non-return of an activation holds through the map** from an invariant state, with depths and
debts read through the map on invariant states and bad results through `ψ`. -/
theorem actNoReturn_iff {dep : S → Nat} {dep' : S' → Nat} (hd : ∀ s, Inv s → dep' (φ s) = dep s)
    {owes : Nat → S → Prop} {owes' : Nat → S' → Prop} {bad : R → Prop} {bad' : R' → Prop}
    (ho : ∀ k y, Inv y → (owes' k (φ y) ↔ owes k y)) (hb : ∀ r, bad' (ψ r) ↔ bad r) {x₀ : S}
    (hx : Inv x₀) :
    ActNoReturn st' dep' owes' bad' (φ x₀) ↔ ActNoReturn st dep owes bad x₀ :=
  ((hc.restrict hk).actNoReturn_iff (dep := fun x => dep x.1) (owes := fun k x => owes k x.1)
      (fun x => hd x.1 x.2) (fun k y => ho k y.1 y.2) hb (x₀ := ⟨x₀, hx⟩)).trans
    ((restrictStep_conj hk).actNoReturn_iff (dep' := dep) (fun _ => rfl) (fun _ _ => Iff.rfl)
      (fun _ => Iff.rfl)).symm

end StepConjOn

end ConjOn

/-! ## The event step of the entry machine, on a quiet part -/

section EntryMachine

variable {ε σ E C Fr R Pr : Type}

/-- The configurations of the plain machine that a part admits: a call in `S`, frames in `P`. -/
def MStateIn (S : C → Prop) (P : Fr → Prop) : MState C Fr R → Prop
  | .call c st => S c ∧ ∀ f ∈ st, P f
  | .exec fr st => P fr ∧ ∀ f ∈ st, P f
  | .ret _ st => ∀ f ∈ st, P f

/-- A machine step's continuation that a part admits. -/
def MStepIn (S : C → Prop) (P : Fr → Prop) : MState C Fr R ⊕ R → Prop
  | .inl ms => MStateIn S P ms
  | .inr _ => True

/-- The configurations, with their state, where the entry machine agrees with the plain one: a
configuration the part admits, in a `Q` state. -/
def QuietCfg (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop) (x : MState C Fr R × σ) : Prop :=
  MStateIn S P x.1 ∧ Q x.2

/-- A configuration of the plain machine with its state, in the entry machine: every frame
running. -/
def liftCfgE (x : MState C Fr R × σ) : MState C (EFrame Fr Pr) R × σ := (EFrame.liftMS x.1, x.2)

/-- A mapped computation produces the images of what the computation produces. -/
theorem ensures_map {α β : Type} {V : α → Prop} {W : β → Prop} {x : SemM ε σ E α} {g : α → β}
    (hx : Ensures V x) (hg : ∀ a, V a → W (g a)) : Ensures W (g <$> x) := by
  intro o s l b s₁ h
  rw [SemM.run_map] at h
  rcases hr : x.run o s with ⟨l', ⟨e | a, s'⟩⟩ | d <;> rw [hr] at h
  · rw [T.map_ret] at h
    cases h
  · rw [T.map_ret] at h
    cases h
    exact hg a (hx _ _ _ _ _ hr)
  · cases h

/-- Mapping two computations with equal runs gives equal runs. -/
theorem run_map_congr {α β : Type} (g : α → β) {x y : SemM ε σ E α} {o : Orc} {s : σ}
    (h : x.run o s = y.run o s) : (g <$> x).run o s = (g <$> y).run o s := by
  rw [SemM.run_map, SemM.run_map, h]

/-- The continuation of a lifted step is the lifted continuation. -/
theorem execK_liftStep (st : List Fr) (y : Fr ⊕ (R ⊕ (C × Fr))) :
    execK (st.map EFrame.run) (EntryHooks.liftStep (Pr := Pr) y) =
      Sum.map EFrame.liftMS id (execK st y) := by
  rcases y with g | r | ⟨c, g⟩ <;> rfl

/-- The continuation of a lifted resumption is the lifted continuation. -/
theorem retK_run (st : List Fr) (y : Fr ⊕ R) :
    retK (C := C) (st.map EFrame.run) (Sum.map (EFrame.run (Pr := Pr)) id y) =
      Sum.map EFrame.liftMS id (retK st y) := by
  rcases y with g | r <;> rfl

variable {F : FrameSem (SemM ε σ E) C Fr R} {I : EntryHooks (SemM ε σ E) C Fr R Pr}
  {Q : σ → Prop} {S : C → Prop} {P : Fr → Prop}

/-- A machine step from a configuration the part admits gives one it admits, or a result. -/
theorem mstep_ensures (h : QuietOn F I Q S P) {ms : MState C Fr R} (hms : MStateIn S P ms) :
    Ensures (MStepIn S P) (mstep F ms) := by
  match ms, hms with
  | .call c st, ⟨hc, hst⟩ => exact ensures_map (h.init c hc) fun _ ha => ⟨ha, hst⟩
  | .exec fr st, ⟨hP, hst⟩ =>
    refine ensures_map (h.fstep fr hP) fun y hy => ?_
    rcases y with g | r | ⟨c, g⟩
    · exact ⟨hy, hst⟩
    · exact hst
    · exact ⟨hy.1, fun f hf => (List.mem_cons.1 hf).elim (· ▸ hy.2) (hst f)⟩
  | .ret r [], _ => exact ensures_pure trivial
  | .ret r (susp :: st), hst =>
    refine ensures_map (h.resume susp r (hst susp List.mem_cons_self)) fun y hy => ?_
    rcases y with g | q
    · exact ⟨hy, fun f hf => hst f (List.mem_cons_of_mem _ hf)⟩
    · exact fun f hf => hst f (List.mem_cons_of_mem _ hf)

/-- A machine step from a configuration the part admits keeps `Q`. -/
theorem mstep_keeps (h : QuietOn F I Q S P) {ms : MState C Fr R} (hms : MStateIn S P ms) :
    SemM.Preserves Q (mstep F ms) := by
  match ms, hms with
  | .call c st, ⟨hc, _⟩ => exact SemM.Preserves.map _ (h.keeps_init c hc)
  | .exec fr st, ⟨hP, _⟩ => exact SemM.Preserves.map _ (h.keeps_fstep fr hP)
  | .ret r [], _ => exact SemM.Preserves.pure' _
  | .ret r (susp :: st), hst =>
    exact SemM.Preserves.map _ (h.keeps_resume susp r (hst susp List.mem_cons_self))

/-- **The plain machine keeps the quiet configurations**: a step from one that continues ends in
one. -/
theorem quietCfg_keeps (h : QuietOn F I Q S P) (o : Orc) :
    StepKeeps (SemM.machineStep F o) (QuietCfg Q S P) := by
  rintro ⟨ms, s₀⟩ x' es ⟨hms, hq⟩ hs
  rw [machineStep_eq_toTStep] at hs
  simp only [toTStep] at hs
  rcases hr : (mstep F ms).run o s₀ with ⟨l, ⟨r, s'⟩⟩ | d <;> rw [hr] at hs
  · rw [T.map_ret] at hs
    rcases r with e | ms' | r <;>
      simp only [route, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, and_false] at hs
    obtain ⟨-, rfl⟩ := hs
    exact ⟨mstep_ensures h hms _ _ _ _ _ hr, mstep_keeps h hms _ _ _ _ _ hq hr⟩
  · rw [map_eq_pure_bind, T.div_bind] at hs
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    exact ⟨hms, hq⟩

/-- **One step, lifted, on a quiet part**: from a configuration the part admits and a `Q` state,
the run of a step of the entry machine from the lifted configuration is the plain one, lifted. -/
theorem mstep_withEntry_quiet (h : QuietOn F I Q S P) {ms : MState C Fr R}
    (hms : MStateIn S P ms) (o : Orc) {s₀ : σ} (hq : Q s₀) :
    (mstep (withEntry F I) (EFrame.liftMS ms)).run o s₀ =
      (Sum.map EFrame.liftMS id <$> mstep F ms).run o s₀ := by
  match ms, hms with
  | .call c st, ⟨hc, _⟩ =>
    show (mstep (withEntry F I) (.call c (st.map .run))).run o s₀ = _
    rw [mstep_call, mstep_call, withEntry_init_quiet h hc, Functor.map_map, Functor.map_map]
    rfl
  | .exec fr st, ⟨hP, _⟩ =>
    show (mstep (withEntry F I) (.exec (.run fr) (st.map .run))).run o s₀ = _
    rw [mstep_exec, mstep_exec, run_map_congr _ (withEntry_fstep_quiet h hP hq), Functor.map_map,
      Functor.map_map]
    simp only [execK_liftStep]
  | .ret r [], _ =>
    show (mstep (withEntry F I) (.ret r [])).run o s₀ = _
    rw [mstep_ret_nil, mstep_ret_nil, map_pure]
    rfl
  | .ret r (susp :: st), _ =>
    show (mstep (withEntry F I) (.ret r (.run susp :: st.map .run))).run o s₀ = _
    rw [mstep_ret_cons, mstep_ret_cons, withEntry_resume_run, Functor.map_map, Functor.map_map]
    simp only [retK_run]

/-- **The event step, lifted, on a quiet part** (`mstep_withEntry_quiet` on the event step): the
entry machine's event step simulates the plain one through `liftCfgE`, from the quiet
configurations (`QuietCfg`), which the plain machine keeps (`quietCfg_keeps`), at every oracle. -/
theorem machineStep_withEntry_quiet (F : FrameSem (SemM ε σ E) C Fr R)
    (I : EntryHooks (SemM ε σ E) C Fr R Pr) (Q : σ → Prop) (S : C → Prop) (P : Fr → Prop)
    (h : QuietOn F I Q S P) (o : Orc) :
    StepConjOn (QuietCfg Q S P) (SemM.machineStep F o) (SemM.machineStep (withEntry F I) o)
      liftCfgE id := by
  rintro ⟨ms, s₀⟩ ⟨hms, hq⟩
  show SemM.machineStep (withEntry F I) o (EFrame.liftMS ms, s₀) = _
  rw [machineStep_eq_toTStep, machineStep_eq_toTStep]
  simp only [toTStep]
  rw [mstep_withEntry_quiet h hms o hq, SemM.run_map]
  rcases (mstep F ms).run o s₀ with ⟨l, ⟨r, s'⟩⟩ | u
  · rcases r with e | ms' | r' <;> simp [T.map_ret, route, liftCfgE, Except.map]
  · rfl

end EntryMachine

end FrameWrap
