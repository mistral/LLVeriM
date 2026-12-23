import Equiv.Whole.StartLinkLock
import Equiv.Whole.StartLinkRFinal
import Equiv.Whole.LibOkExactReach

/-!
# The lock-step machine loop with a no-pointer halt

`lockstep_retNoPtr_stmt` is `StartLinkLock.lockstep_stmt` whose halt disjunct also carries
`StartLinkRFinal.RetNoPtr` of the unlinked result. A halt reached inside `main` (`InMain`) ends with an
`.inr` step at a configuration that is not a result on the empty stack (`LibOkExactReach.Live`), so by
`LibOkExactReach.cstep_live` it is never `.ok`: it is an error, and `RetNoPtr` holds vacuously.

The proof is `StartLinkLock.lockstep`'s, with `Ends'`/`Live'` for `Ends`/`Live` (the halt disjunct
with `∧ RetNoPtr a.1`) and `live_step'`'s ending case giving `RetNoPtr` by `cstep_live`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkLock

set_option autoImplicit false

/-- **`lockstep_stmt` with a no-pointer halt**: the halt disjunct also gives `RetNoPtr` of the
unlinked result. -/
def lockstep_retNoPtr_stmt : Prop :=
  ∀ (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop),
    (∀ cls, StepSim m lm oU oL c k startFn P cls) → OrcRel k oU oL →
    (∀ xU xL yU yL l, P xU xL → machineT {} m oU xU = .ret l (.inl yU) →
      machineT {} lm oL xL = .ret l (.inl yL) → P yU yL) →
    ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg),
      P xU xL → InMain xU → Rel c k δ Z startFn sf xU xL →
      (∃ l a a', loopT m oU xU = .ret l a ∧ loopT lm oL xL = .ret l a' ∧
        a'.1 = a.1.map (renRet c.ren) ∧ StartLinkRFinal.RetNoPtr a.1) ∨
      (∃ l Z' yU yL, ¬ InMain yU ∧ P yU yL ∧ Rel c k δ Z' startFn sf yU yL ∧
        loopT m oU xU = T.prepend l (loopT m oU yU) ∧
        loopT lm oL xL = T.prepend l (loopT lm oL yL)) ∨
      (∃ s, loopT m oU xU = .div s ∧ loopT lm oL xL = .div s)

/-- A configuration inside `main` is not a result on the empty stack. -/
theorem live_of_inMain {x : MCfg} (h : InMain x) : LibOkExactReach.Live x.1 := by
  obtain ⟨ms, s⟩ := x
  cases ms with
  | call _ _ => trivial
  | exec _ _ => trivial
  | ret r st =>
    cases st with
    | nil => simp [InMain] at h
    | cons _ _ => trivial

/-- **An ending step inside `main` ends with no returned pointer** (`cstep_live`: it is never
`.ok`). -/
theorem retNoPtr_of_inr {m : Module} {o : Orc} {x : MCfg} {l : List Event} {r : MEnd}
    (hin : InMain x) (h : machineT {} m o x = .ret l (.inr r)) : StartLinkRFinal.RetNoPtr r.1 := by
  obtain ⟨r1, s'⟩ := r
  cases r1 with
  | error e => intro v hv; cases hv
  | ok r0 =>
    letI : Who := Who.main
    exact (LibOkExactReach.cstep_live (sem (H := Mem) {} m) o x (live_of_inMain hin) h).elim

/-- **An end is reached** from a pair, the halt disjunct with `RetNoPtr`. -/
def Ends' (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop) (δ : Nat) (sf : FnFrame) (xU xL : MCfg) : Prop :=
  (∃ l a a', loopT m oU xU = .ret l a ∧ loopT lm oL xL = .ret l a' ∧
    a'.1 = a.1.map (renRet c.ren) ∧ StartLinkRFinal.RetNoPtr a.1) ∨
  (∃ l Z' yU yL, ¬ InMain yU ∧ P yU yL ∧ Rel c k δ Z' startFn sf yU yL ∧
    loopT m oU xU = T.prepend l (loopT m oU yU) ∧
    loopT lm oL xL = T.prepend l (loopT lm oL yL))

/-- **A live pair** for `Ends'`. -/
def Live' (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop) (δ : Nat) (sf : FnFrame) (xU xL : MCfg) : Prop :=
  P xU xL ∧ InMain xU ∧ (∃ Z, Rel c k δ Z startFn sf xU xL) ∧
    ¬ Ends' m lm oU oL c k startFn P δ sf xU xL

/-- `live_step` for `Live'`: the ending case also gives `RetNoPtr` (`retNoPtr_of_inr`). -/
theorem live_step' {m lm : Module} {oU oL : Orc} {c : Cut} {k : Off}
    {startFn : FnId} {P : MCfg → MCfg → Prop}
    (hS : ∀ cls, StepSim m lm oU oL c k startFn P cls) (hO : OrcRel k oU oL)
    (hP : ∀ xU xL yU yL l, P xU xL → machineT {} m oU xU = .ret l (.inl yU) →
      machineT {} lm oL xL = .ret l (.inl yL) → P yU yL)
    {δ : Nat} {sf : FnFrame} {xU xL : MCfg} (hL : Live' m lm oU oL c k startFn P δ sf xU xL) :
    ∃ l yU yL, machineT {} m oU xU = .ret l (.inl yU) ∧ machineT {} lm oL xL = .ret l (.inl yL) ∧
      Live' m lm oU oL c k startFn P δ sf yU yL := by
  obtain ⟨hp, hin, ⟨Z, hR⟩, hnE⟩ := hL
  have hs := hS (clsOf m xU) δ Z sf xU xL hp hin rfl hO hR
  obtain ⟨l, y, hy⟩ := machineT_total {} m oU xU
  cases y with
  | inr r =>
    obtain ⟨r', hl, hr⟩ := hs.2.1 l r hy
    exact (hnE (.inl ⟨l, r, r', loopT_inr hy, loopT_inr hl, hr, retNoPtr_of_inr hin hy⟩)).elim
  | inl yU =>
    obtain ⟨Z', yL, hl, hR'⟩ := hs.1 l yU hy
    have hp' := hP _ _ _ _ _ hp hy hl
    refine ⟨l, yU, yL, hy, hl, hp', ?_, ⟨Z', hR'⟩, ?_⟩
    · exact Classical.byContradiction fun hn =>
        hnE (.inr ⟨l, Z', yU, yL, hn, hp', hR', loopT_inl hy, loopT_inl hl⟩)
    · rintro (⟨l', a, a', h1, h2, h3, h4⟩ | ⟨l', Z'', zU, zL, hn, hpz, hRz, h1, h2⟩)
      · refine hnE (.inl ⟨l ++ l', a, a', ?_, ?_, h3, h4⟩)
        · rw [loopT_inl hy, h1, T.prepend_ret]
        · rw [loopT_inl hl, h2, T.prepend_ret]
      · refine hnE (.inr ⟨l ++ l', Z'', zU, zL, hn, hpz, hRz, ?_, ?_⟩)
        · rw [loopT_inl hy, h1, T.prepend_prepend]
        · rw [loopT_inl hl, h2, T.prepend_prepend]

/-- **The lock-step machine loop with a no-pointer halt, proved**: `lockstep`'s proof on
`Live'`. -/
theorem lockstep_retNoPtr : lockstep_retNoPtr_stmt := by
  intro m lm oU oL c k startFn P hS hO hP δ Z sf xU xL hp hin hR
  by_cases hE : Ends' m lm oU oL c k startFn P δ sf xU xL
  · rcases hE with h | h
    · exact .inl h
    · exact .inr (.inl h)
  refine .inr (.inr ?_)
  have hL0 : Live' m lm oU oL c k startFn P δ sf xU xL := ⟨hp, hin, ⟨Z, hR⟩, hE⟩
  have heq : FVM.iter (machineT {} m oU) xU = FVM.iter (machineT {} lm oL) xL := by
    refine FVM.iter_sim (Live' m lm oU oL c k startFn P δ sf) _ _ (fun s₁ s₂ hl => ?_) xU xL hL0
    obtain ⟨l, yU, yL, h1, h2, hl'⟩ := live_step' hS hO hP hl
    refine ⟨.ret l (.inl ⟨(yU, yL), hl'⟩), ?_, ?_⟩
    · rw [h1, T.map_ret]; rfl
    · rw [h2, T.map_ret]; rfl
  have hnh : ∀ x t y, TStep.Halts (toTStep (machineT {} m oU)) x t y →
      ∀ xL', Live' m lm oU oL c k startFn P δ sf x xL' → False := by
    intro x t y h
    induction h with
    | ret x es r hs =>
      intro xL' hl
      obtain ⟨l, yU, yL, h1, -, -⟩ := live_step' hS hO hP hl
      simp [toTStep, h1] at hs
    | next x x' es t r hs _ ih =>
      intro xL' hl
      obtain ⟨l, yU, yL, h1, -, hl'⟩ := live_step' hS hO hP hl
      simp only [toTStep, h1, Prod.mk.injEq, Sum.inl.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact ih yL hl'
  rw [loopT_eq, loopT_eq, ← heq]
  cases hT : FVM.iter (machineT {} m oU) xU with
  | ret t y => exact (hnh xU t y (halts_toTStep_of_iter hT) xL hL0).elim
  | div s => exact ⟨s, rfl, rfl⟩

end Equiv.Whole.StartLinkLock
