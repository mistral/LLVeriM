import Equiv.Whole.StartLinkRel

/-!
# The start link's lock-step machine loop

**Status: proved: `lockstep : lockstep_stmt` and
`lockstep_sameEvents : lockstep_sameEvents_stmt`, standard axioms only, no `sorry`, no
`native_decide`.**

`StartLinkRel.StepSim` matches **one** unlinked machine step (`machineT {} m oU`) of a pair of
`Rel`-related configurations with one linked step (`machineT {} lm oL`) while `main` runs
(`InMain`). This file lifts it to the **machine loops** (`loopT`, the frame machine's `iter` from a
configuration, at fixed oracles and state), from a related pair inside `main`:

* **halt**: both loops end with the same events, the linked result the unlinked one renamed
  (`renRet c.ren`), the way `StepSim`'s `.inr` arm ends one step;
* **exit**: after the same events `l`, both loops reach a related pair (`Rel`, the same `δ` and `sf`)
  whose unlinked side is no longer in `main` (`¬ InMain`: `main` returned into the start frame
  `rootStack`, or the start frame runs). There the linked run's start-function epilogue
  and R-final take over;
* **divergence**: both loops diverge with **the same stream** (so `StartLinkObsDiv.SameEvents`, by
  reflexivity).

`lockstep_sameEvents_stmt` is the same with the divergence disjunct (two streams with
`SameEvents`); it follows from `lockstep_stmt`.

**Proof.** Call a pair *live* when it is related inside `main`, satisfies `P`, and no halt or exit
is reached from it. `StepSim` at the pair's class (`clsOf` is total) and `machineT_total` give a
live pair a paired continuing step to a live pair (`live_step`): an ending step would be a halt, a
successor outside `main` an exit, and an end from the successors one from the pair. So
`FVM.iter_sim` makes the two loops from a live pair equal, and the unlinked loop cannot halt (its
halt is a finite step sequence, `halts_toTStep_of_iter`, whose last step would end a live pair):
both are `.div` of one stream.

`P` is the pair invariant `StepSim` assumes (at the start link, `StartLinkRel.ReachPair`); it must be
kept by paired continuing steps (`ReachL.step` on both sides for `ReachPair`).
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkLock
set_option autoImplicit false

/-- One frame-machine step of `sem {} m` at `main`'s identity (as `machineT` and
`UBFreeOracleIndepAComposeProof.stepA`). -/
abbrev stepM (m : Module) :
    MState CallTarget CallFrame Ret → M (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main
  mstep (sem {} m)

/-- **The machine loop from a configuration**, at the oracles `o`: the frame machine's `iter` from
the machine state `x.1`, run from the semantic state `x.2`. -/
def loopT (m : Module) (o : Orc) (x : MCfg) : T Event (Except Outcome Ret × St) :=
  (FVM.iter (stepM m) x.1).run o x.2

/-- **The lock-step machine loop (C3)**: from a `Rel`-related pair satisfying `P` inside `main`,
with `StepSim` at every class, `OrcRel`, and `P` kept by paired continuing steps, the two machine
loops halt alike (the result renamed), or reach after the same events a related pair outside
`main`, or diverge with the same stream. A `Prop`; nothing assumes it. -/
def lockstep_stmt : Prop :=
  ∀ (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop),
    (∀ cls, StepSim m lm oU oL c k startFn P cls) → OrcRel k oU oL →
    (∀ xU xL yU yL l, P xU xL → machineT {} m oU xU = .ret l (.inl yU) →
      machineT {} lm oL xL = .ret l (.inl yL) → P yU yL) →
    ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg),
      P xU xL → InMain xU → Rel c k δ Z startFn sf xU xL →
      -- (halt inside `main`) the same events, the result renamed
      (∃ l a a', loopT m oU xU = .ret l a ∧ loopT lm oL xL = .ret l a' ∧
        a'.1 = a.1.map (renRet c.ren)) ∨
      -- (`main` returned) the same events up to the first related pair outside `main`
      (∃ l Z' yU yL, ¬ InMain yU ∧ P yU yL ∧ Rel c k δ Z' startFn sf yU yL ∧
        loopT m oU xU = T.prepend l (loopT m oU yU) ∧
        loopT lm oL xL = T.prepend l (loopT lm oL yL)) ∨
      -- (divergence) the same stream
      (∃ s, loopT m oU xU = .div s ∧ loopT lm oL xL = .div s)

/-- **`lockstep_stmt` in `StartLinkObsDiv.SameEvents` form** (the
divergence disjunct with two streams that have the same known events). A `Prop`; nothing assumes
it. -/
def lockstep_sameEvents_stmt : Prop :=
  ∀ (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop),
    (∀ cls, StepSim m lm oU oL c k startFn P cls) → OrcRel k oU oL →
    (∀ xU xL yU yL l, P xU xL → machineT {} m oU xU = .ret l (.inl yU) →
      machineT {} lm oL xL = .ret l (.inl yL) → P yU yL) →
    ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg),
      P xU xL → InMain xU → Rel c k δ Z startFn sf xU xL →
      (∃ l a a', loopT m oU xU = .ret l a ∧ loopT lm oL xL = .ret l a' ∧
        a'.1 = a.1.map (renRet c.ren)) ∨
      (∃ l Z' yU yL, ¬ InMain yU ∧ P yU yL ∧ Rel c k δ Z' startFn sf yU yL ∧
        loopT m oU xU = T.prepend l (loopT m oU yU) ∧
        loopT lm oL xL = T.prepend l (loopT lm oL yL)) ∨
      (∃ s s', loopT m oU xU = .div s ∧ loopT lm oL xL = .div s' ∧
        StartLinkObsDiv.SameEvents s s')

/-! ## The proof -/

/-- The loop from a configuration is the `iter` of the configuration step `machineT`
(`SemM.run_iter`). -/
theorem loopT_eq (m : Module) (o : Orc) (x : MCfg) :
    loopT m o x = FVM.iter (machineT {} m o) x := by
  unfold loopT
  rw [SemM.run_iter]
  rfl

/-- A continuing step: the loop is the step's events, then the loop from the successor. -/
theorem loopT_inl {m : Module} {o : Orc} {x y : MCfg} {l : List Event}
    (h : machineT {} m o x = .ret l (.inl y)) : loopT m o x = T.prepend l (loopT m o y) := by
  rw [loopT_eq, loopT_eq, iter_unfold, h, T.ret_bind, kont_inl]

/-- An ending step: the loop ends with the step. -/
theorem loopT_inr {m : Module} {o : Orc} {x : MCfg} {l : List Event} {r : MEnd}
    (h : machineT {} m o x = .ret l (.inr r)) : loopT m o x = .ret l r := by
  rw [loopT_eq, iter_unfold, h, T.ret_bind, kont_inr, T.pure_eq, T.prepend_ret, List.append_nil]

/-- **An end is reached** from a pair: the halt or the exit disjunct of `lockstep_stmt`. -/
def Ends (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop) (δ : Nat) (sf : FnFrame) (xU xL : MCfg) : Prop :=
  (∃ l a a', loopT m oU xU = .ret l a ∧ loopT lm oL xL = .ret l a' ∧
    a'.1 = a.1.map (renRet c.ren)) ∨
  (∃ l Z' yU yL, ¬ InMain yU ∧ P yU yL ∧ Rel c k δ Z' startFn sf yU yL ∧
    loopT m oU xU = T.prepend l (loopT m oU yU) ∧
    loopT lm oL xL = T.prepend l (loopT lm oL yL))

/-- **A live pair**: related inside `main`, satisfying `P`, and no end is reached from it. -/
def Live (m lm : Module) (oU oL : Orc) (c : Cut) (k : Off) (startFn : FnId)
    (P : MCfg → MCfg → Prop) (δ : Nat) (sf : FnFrame) (xU xL : MCfg) : Prop :=
  P xU xL ∧ InMain xU ∧ (∃ Z, Rel c k δ Z startFn sf xU xL) ∧
    ¬ Ends m lm oU oL c k startFn P δ sf xU xL

/-- **A live pair takes a paired continuing step to a live pair**: an ending unlinked step would
be the halt disjunct, a successor outside `main` the exit disjunct, and an end reached from the
successors one reached from the pair. A step never diverges (`machineT_total`). -/
theorem live_step {m lm : Module} {oU oL : Orc} {c : Cut} {k : Off}
    {startFn : FnId} {P : MCfg → MCfg → Prop}
    (hS : ∀ cls, StepSim m lm oU oL c k startFn P cls) (hO : OrcRel k oU oL)
    (hP : ∀ xU xL yU yL l, P xU xL → machineT {} m oU xU = .ret l (.inl yU) →
      machineT {} lm oL xL = .ret l (.inl yL) → P yU yL)
    {δ : Nat} {sf : FnFrame} {xU xL : MCfg} (hL : Live m lm oU oL c k startFn P δ sf xU xL) :
    ∃ l yU yL, machineT {} m oU xU = .ret l (.inl yU) ∧ machineT {} lm oL xL = .ret l (.inl yL) ∧
      Live m lm oU oL c k startFn P δ sf yU yL := by
  obtain ⟨hp, hin, ⟨Z, hR⟩, hnE⟩ := hL
  have hs := hS (clsOf m xU) δ Z sf xU xL hp hin rfl hO hR
  obtain ⟨l, y, hy⟩ := machineT_total {} m oU xU
  cases y with
  | inr r =>
    obtain ⟨r', hl, hr⟩ := hs.2.1 l r hy
    exact (hnE (.inl ⟨l, r, r', loopT_inr hy, loopT_inr hl, hr⟩)).elim
  | inl yU =>
    obtain ⟨Z', yL, hl, hR'⟩ := hs.1 l yU hy
    have hp' := hP _ _ _ _ _ hp hy hl
    refine ⟨l, yU, yL, hy, hl, hp', ?_, ⟨Z', hR'⟩, ?_⟩
    · exact Classical.byContradiction fun hn =>
        hnE (.inr ⟨l, Z', yU, yL, hn, hp', hR', loopT_inl hy, loopT_inl hl⟩)
    · rintro (⟨l', a, a', h1, h2, h3⟩ | ⟨l', Z'', zU, zL, hn, hpz, hRz, h1, h2⟩)
      · refine hnE (.inl ⟨l ++ l', a, a', ?_, ?_, h3⟩)
        · rw [loopT_inl hy, h1, T.prepend_ret]
        · rw [loopT_inl hl, h2, T.prepend_ret]
      · refine hnE (.inr ⟨l ++ l', Z'', zU, zL, hn, hpz, hRz, ?_, ?_⟩)
        · rw [loopT_inl hy, h1, T.prepend_prepend]
        · rw [loopT_inl hl, h2, T.prepend_prepend]

/-- **The lock-step machine loop (C3), proved.** From a pair with no end, every pair reached stays
live (`live_step`), so the two loops are equal (`FVM.iter_sim` on live pairs, both sides stepping
with the same events) and the unlinked one does not halt (a halt is a finite step sequence,
`halts_toTStep_of_iter`, whose last step would end a live pair): both diverge with one stream. -/
theorem lockstep : lockstep_stmt := by
  intro m lm oU oL c k startFn P hS hO hP δ Z sf xU xL hp hin hR
  by_cases hE : Ends m lm oU oL c k startFn P δ sf xU xL
  · rcases hE with h | h
    · exact .inl h
    · exact .inr (.inl h)
  refine .inr (.inr ?_)
  have hL0 : Live m lm oU oL c k startFn P δ sf xU xL := ⟨hp, hin, ⟨Z, hR⟩, hE⟩
  -- live pairs have equal loops
  have heq : FVM.iter (machineT {} m oU) xU = FVM.iter (machineT {} lm oL) xL := by
    refine FVM.iter_sim (Live m lm oU oL c k startFn P δ sf) _ _ (fun s₁ s₂ hl => ?_) xU xL hL0
    obtain ⟨l, yU, yL, h1, h2, hl'⟩ := live_step hS hO hP hl
    refine ⟨.ret l (.inl ⟨(yU, yL), hl'⟩), ?_, ?_⟩
    · rw [h1, T.map_ret]; rfl
    · rw [h2, T.map_ret]; rfl
  -- a live pair's unlinked loop does not halt
  have hnh : ∀ x t y, TStep.Halts (toTStep (machineT {} m oU)) x t y →
      ∀ xL', Live m lm oU oL c k startFn P δ sf x xL' → False := by
    intro x t y h
    induction h with
    | ret x es r hs =>
      intro xL' hl
      obtain ⟨l, yU, yL, h1, -, -⟩ := live_step hS hO hP hl
      simp [toTStep, h1] at hs
    | next x x' es t r hs _ ih =>
      intro xL' hl
      obtain ⟨l, yU, yL, h1, -, hl'⟩ := live_step hS hO hP hl
      simp only [toTStep, h1, Prod.mk.injEq, Sum.inl.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact ih yL hl'
  rw [loopT_eq, loopT_eq, ← heq]
  cases hT : FVM.iter (machineT {} m oU) xU with
  | ret t y => exact (hnh xU t y (halts_toTStep_of_iter hT) xL hL0).elim
  | div s => exact ⟨s, rfl, rfl⟩

/-- **`lockstep_sameEvents_stmt`, proved**: `lockstep`, the one stream having the same known events
as itself. -/
theorem lockstep_sameEvents : lockstep_sameEvents_stmt := by
  intro m lm oU oL c k startFn P hS hO hP δ Z sf xU xL hp hin hR
  rcases lockstep m lm oU oL c k startFn P hS hO hP δ Z sf xU xL hp hin hR with
    h | h | ⟨s, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨s, s, h1, h2, fun j => ⟨j, rfl⟩, fun j => ⟨j, rfl⟩⟩)

end Equiv.Whole.StartLinkLock
