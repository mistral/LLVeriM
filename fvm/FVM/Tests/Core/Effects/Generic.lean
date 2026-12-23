import FVM.Core.Iteration.Combinators
import FVM.Core.Iteration.Laws
import FVM.Core.Trace.Fuel
import FVM.Core.Trace.Partial
import FVM.Core.Effects.Monad
import FVM.Core.Machine.Morph
import FVM.Core.Logic.Jumps
import FVM.Core.Machine.SmallStep
import FVM.Core.Machine.Transfer
import FVM.Core.Machine.Invariant
import FVM.Tests.Core.Logic.Support
import FVM.Tests.Core.Machine.Compress
import FVM.Tests.Core.Effects.Toy
import Std.Tactic.Do

/-!
# The lower layers' theorems at the semantic monad `SemM`

The tests of the iteration, logic and machine layers instantiate their theorems at toy monads over
`Option` (`ExceptT ε (StateT σ Option)`, with a `ReaderT` where the reader matters), so that those
layers' tests import no higher layer. This file instantiates them at the semantic monad
`SemM ε σ E`, which the effects layer owns, and at the trace base `T`: instance search finds on
`SemM` every type class that the lower layers ask of a monad but the result views, the theorems
apply, and runs over `T` keep the events emitted before an outcome and those of a run that never
ends.

* **Iteration**: `partial_fixpoint` under `tryCatch` at `SemM` and `ExceptT String (T Nat)`;
  `iterFuel` at `SemM` (out of fuel keeps the trace so far); the iteration laws at `SemM`, with
  executions.
* **Logic**: `PartialWP` at `SemM` and at the block monad over it (side condition
  `divOK_partial`, and `DivPost.always`, an event predicate on every event of a run that never
  ends, as the divergence postcondition); the sum loop by `vcgen` over `SemM`, as one `iter` and
  as a CFG, with the trace in the invariant.
* **Machine**: the toy language over `SemM String Unit Nat` (`FVM.Tests.Core.Effects.Toy`): machine
  and big step agree on events; `stepN` events per step; the block loop; fixing the oracles; a
  trace-exact contract transferred to the machine; the no-abort frame invariant.

Adequacy and the erasure of the machine over `SemM` are in `FVM.Tests.Core.Effects.Adequacy` and
`FVM.Tests.Core.Effects.Erase`; budgets on a version of the toy language with a stack budget, in
`FVM.Tests.Core.Effects.BudgetRel`.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

/-! ## Iteration: `partial_fixpoint` under `tryCatch` (`FVM.Core.Iteration.Combinators`) -/

namespace FVM.Tests.Core.Effects.Generic.Combinators

open FVM

abbrev M := SemM String Unit Nat

/-- Counts down, emitting each `n`; at `0` it throws, and every level catches its callee's
outcome, so only the innermost handler runs. -/
def catchDown (n : Nat) : M Nat := do
  if n = 0 then throw "bottom"
  SemM.emit n
  tryCatch (catchDown (n - 1)) (fun _ => pure n)
partial_fixpoint

/-- The same with `try … catch` syntax and the handler using the outcome. -/
def catchLen (n : Nat) : M Nat := do
  if n = 0 then throw "abc"
  try catchLen (n - 1) catch e => pure e.length
partial_fixpoint

def observe {α : Type} (x : M α) : Option (List Nat × Except String α) :=
  (x.run Orc.zero ()).toOption.map fun (l, r, _) => (l, r)

#guard (observe (catchDown 3)).map (fun (l, r) => (l, r.toOption)) == some ([3, 2, 1], some 1)
#guard (observe (catchLen 5)).map (fun (l, r) => (l, r.toOption)) == some ([], some 3)
#guard (observe (catchDown 0)).map (fun (l, r) => (l, r.toOption)) == some ([], none)

/-- Over the trace base directly: `ExceptT String (T Nat)`. -/
def catchT (n : Nat) : ExceptT String (T Nat) Nat := do
  if n = 0 then throw "x"
  tryCatch (catchT (n - 1)) (fun _ => pure (10 * n))
partial_fixpoint

#guard ((catchT 4).run.toOption.map fun (l, r) => (l, r.toOption)) == some ([], some 10)

/-- The fixpoint induction principle exists, so catching definitions are provable by it. -/
example : True := by
  have := @catchDown.fixpoint_induct
  trivial

end FVM.Tests.Core.Effects.Generic.Combinators

/-! ## Iteration: fuel at `SemM` (`FVM.Core.Iteration.Fuel`, `FVM.Core.Trace.Fuel`) -/

namespace FVM.Tests.Core.Effects.Generic.Fuel

open FVM

abbrev M := SemM String Unit Nat

example (step : Nat → M (Nat ⊕ Nat)) (k : Nat) : iterFuel step k ⊑ iter step :=
  iterFuel_le_iter step k
example (step : Nat → M (Nat ⊕ Nat)) (s : Nat) : iterFuel step 3 s ⊑ iterFuel step 7 s :=
  iterFuel_mono step (by decide) s
example : (stuck : M Nat) = Lean.Order.bot := stuck_eq_bot

/-! ### Out of fuel keeps the trace so far -/

def observeT {α : Type} (x : M α) : T Nat (Except String α × Unit) := x.run Orc.zero ()

def countStep (n : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  SemM.emit i
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

def termOf {α : Type} : T Nat (Except String α × Unit) → Option (List Nat × Option α)
  | .ret l (r, _) => some (l, r.toOption)
  | .div _ => none

/-- The events of an out-of-fuel run, up to `n`. -/
def divPrefix {α : Type} (n : Nat) : T Nat α → Option (List (Option Nat))
  | .div s => some ((List.range n).map s)
  | .ret _ _ => none

#guard termOf (observeT (iterFuel (countStep 3) 4 0)) == some ([0, 1, 2, 3], some 3)
#guard termOf (observeT (iterFuel (countStep 3) 3 0)) == none
-- out of fuel after 2 unrollings: a divergent run whose trace is the 2 events so far
#guard divPrefix 3 (observeT (iterFuel (countStep 3) 2 0)) == some [some 0, some 1, none]

end FVM.Tests.Core.Effects.Generic.Fuel

/-! ## Iteration: the laws at `SemM` (`FVM.Core.Iteration.Laws`) -/

namespace FVM.Tests.Core.Effects.Generic.Laws

open FVM

abbrev M := SemM String Unit Nat

section Instances
variable {S R A B C : Type}

example (c : S → Bool) (step : S → M (S ⊕ R)) :
    iter (iter (fun s => tagBy c <$> step s)) = iter step := iter_nest c step
example (N : S → Bool) (step : S → M (S ⊕ R)) : iter (comp N step) = iter step :=
  iter_comp N step
example (f : A → M (A ⊕ (A ⊕ B))) : iter (iter f) = iter (fun a => flat2 <$> f a) :=
  iter_codiagonal f
example (f : A → M (A ⊕ B)) (k : B → M C) := iter_natural f k
example (f : A → M (B ⊕ C)) (g : B → M (A ⊕ C)) (a : A) := iter_dinatural f g a
example (step₁ : A → M ((A ⊕ B) ⊕ R)) (step₂ : B → M (B ⊕ R)) (a : A) :=
  iter_seq step₁ step₂ a
example (Rl : A → B → Prop) (step₁ : A → M (A ⊕ R)) (step₂ : B → M (B ⊕ R)) := iter_sim Rl step₁ step₂
example (φ : A → B) (step₁ : A → M (A ⊕ R)) (step₂ : B → M (B ⊕ R)) := iter_uniform φ step₁ step₂
example (g : B → A) (step : A → M (A ⊕ R)) (step' : B → M (B ⊕ R)) := iter_embed g step step'

end Instances

/-! ### Executions over `SemM String Unit Nat` -/

/-- What a test observes of a halted run: events and result (`none` for an outcome). -/
def observe {α : Type} (x : M α) : Option (List Nat × Option α) :=
  (x.run Orc.zero ()).toOption.map fun (l, r, _) => (l, r.toOption)

/-- Emits `i`, throws at `bad`, exits at `n`. -/
def countStep (n bad : Nat) (i : Nat) : M (Nat ⊕ Nat) := do
  SemM.emit i
  if i = bad then throw "ub"
  if i < n then pure (.inl (i + 1)) else pure (.inr i)

#guard observe (iter (countStep 3 100) 0) == some ([0, 1, 2, 3], some 3)
-- events emitted before the outcome are kept
#guard observe (iter (countStep 3 2) 0) == some ([0, 1, 2], none)
-- nested = flat, at `SemM`
#guard observe (iter (iter (fun s => tagBy (· % 2 == 0) <$> countStep 3 100 s)) 0) ==
  some ([0, 1, 2, 3], some 3)
#guard observe (iter (comp (· % 2 == 0) (countStep 3 100)) 0) == some ([0, 1, 2, 3], some 3)

end FVM.Tests.Core.Effects.Generic.Laws

/-! ## Logic: `PartialWP` at `SemM` (`FVM.Core.Logic.Admissible`, `FVM.Core.Trace.Partial`) -/

namespace FVM.Tests.Core.Effects.Generic.Admissible

open FVM FVM.Tests.Core.Logic

example : PartialWP (SemM Out St Nat) (SemM.Assn St Nat) (SemM.EPost Out St Nat)
    (fun P E => ∀ o s h, P o s h → admissible fun st => E.2 (Str.prepend h st)) :=
  inferInstance

example : PartialWP (BM Nat (List Nat) (SemM Out St Nat)) (SemM.Assn St Nat)
    ((Nat × List Nat → SemM.Assn St Nat) × SemM.EPost Out St Nat)
    (fun P E => ∀ o s h, P o s h → admissible fun st => E.2.2 (Str.prepend h st)) :=
  inferInstance

example (P : SemM.Assn St Nat) (Q : Nat → SemM.Assn St Nat) :
    admissible (fun x : SemM Out St Nat Nat =>
      Triple x P Q ((fun _ _ _ => False, DivPost.partial) : SemM.EPost Out St Nat)) :=
  admissible_triple P Q _ fun _ _ h _ => divOK_partial h

/-- The divergence postcondition `DivPost.always`: every event of a run that never ends is even.
Admissible from any history whose events are even. -/
example (Q : Nat → SemM.Assn St Nat) :
    admissible (fun x : SemM Out St Nat Nat =>
      Triple x (fun _ _ h => ∀ (n : Nat) e, h[n]? = some e → e % 2 = 0) Q
        ((fun _ _ _ => False, DivPost.always fun _ e => e % 2 = 0) : SemM.EPost Out St Nat)) :=
  admissible_triple _ Q _ fun _ _ h hh => divOK_always _ h hh

end FVM.Tests.Core.Effects.Generic.Admissible

/-! ## Logic: the sum loop over `SemM` (`FVM.Core.Logic.Floyd`) -/

namespace FVM.Tests.Core.Effects.Generic.Floyd

open FVM FVM.Tests.Core.Logic

abbrev TM := SemM Out Unit Nat

/-- One iteration that emits `i`. -/
def sumStepT : Nat × Nat × Nat → TM ((Nat × Nat × Nat) ⊕ Nat)
  | (i, acc, n) => do
    if i < n then
      SemM.emit i
      pure (.inl (i + 1, acc + i, n))
    else pure (.inr acc)

/-- Partial correctness over `T`, with the trace in the invariant: after `i` iterations the trace
is `0, 1, …, i - 1`. -/
theorem sumLoopT_partial (n : Nat) :
    ⦃ fun _ _ h => h = [] ⦄ iter sumStepT (0, 0, n)
    ⦃ fun r _ _ h => 2 * r + n = n * n ∧ h = List.range n;
      ((fun _ _ _ => False, DivPost.partial) : SemM.EPost Out Unit Nat) ⦄ := by
  vcgen [sumStepT] invariants
  | inv1 => fun (i, acc, n') _ _ h => n' = n ∧ i ≤ n ∧ 2 * acc + i = i * i ∧ h = List.range i
  vcs_eq 4
  · grind
  · intros; exact admissible_const_true
  · grind [List.range_succ]
  · grind

end FVM.Tests.Core.Effects.Generic.Floyd

/-! ## Logic: the sum loop as a CFG over `BM Nat (List Nat) (SemM String Unit Nat)`
(`FVM.Core.Logic.Jumps`)

The body emits `i` and the postcondition reads the whole trace. -/

namespace FVM.Tests.Core.Effects.Generic.Jumps

open FVM FVM.Tests.Core.Logic

abbrev TM := SemM String Unit Nat
abbrev BT := BM Nat (List Nat) TM
abbrev TEP := SemM.EPost String Unit Nat

def sumCfgT : Nat × List Nat → BT Nat
  | (0, [i, acc, n]) => if i < n then jump 1 [i, acc, n] else pure acc
  | (1, [i, acc, n]) => do
    (SemM.emit i : TM Unit)
    jump 0 [i + 1, acc + i, n]
  | _ => (throw "ill-formed" : TM Nat)

def sumCutT (n : Nat) : Nat × List Nat → List Nat → Prop
  | (0, [i, acc, n']), h => n' = n ∧ i ≤ n ∧ 2 * acc + i = i * i ∧ h = List.range i
  | (1, [i, acc, n']), h => n' = n ∧ i < n ∧ 2 * acc + i = i * i ∧ h = List.range i
  | _, _ => False

/-- `runBM_partial` at `BM Nat (List Nat) (SemM String Unit Nat)` through `vcgen`: the same VCs
as over `Option` (six), the divergence side condition now an admissibility fact about traces. -/
theorem sumT_partial (n : Nat) :
    ⦃ fun _ _ h => h = [] ⦄ runBM sumCfgT (0, [0, 0, n])
    ⦃ fun r _ _ h => 2 * r + n = n * n ∧ h = List.range n;
      ((fun _ _ _ => False, DivPost.partial) : TEP) ⦄ := by
  vcgen [sumCfgT] invariants
  | inv1 => fun j _ _ h => sumCutT n j h
  vcs_eq 6
  case vc2 => intros; exact admissible_const_true
  all_goals grind [sumCutT, List.range_succ]

/-- The rule applied directly at `SemM`, with the block VCs by `vcgen` per label. -/
example (n : Nat) :
    ⦃ fun _ _ h => h = [] ⦄ runBM sumCfgT (0, [0, 0, n])
    ⦃ fun r _ _ h => 2 * r + n = n * n ∧ h = List.range n;
      ((fun _ _ _ => False, DivPost.partial) : TEP) ⦄ :=
  ⟨fun o s h hh => (runBM_partial (m := TM) (fun j _ _ h => sumCutT n j h)
    (fun _ _ _ _ _ => admissible_const_true) (fun j => by
      vcgen [sumCfgT]
      all_goals grind [sumCutT, List.range_succ]) (0, [0, 0, n])).le_wp o s h
    ⟨rfl, Nat.zero_le _, rfl, hh⟩⟩

end FVM.Tests.Core.Effects.Generic.Jumps

/-! ## Machine: the toy language over `SemM String Unit Nat` (`FVM.Core.Machine.Frame`) -/

namespace FVM.Tests.Core.Effects.Generic.Frame

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Effects.Toy

def runT (c : Call) : TM Nat := runM (sem prog) (.call c [])
def bigT (c : Call) : TM Nat := callBig (sem prog) c

#guard obsTM (runT (0, [3])) == some ([1, 1, 2], .inr 6)
#guard obsTM (bigT (0, [3])) == some ([1, 1, 2], .inr 6)
#guard obsTM (runT (3, [3])) == some ([1, 1, 2, 6, 2, 6], .inr 14)
#guard obsTM (bigT (3, [3])) == some ([1, 1, 2, 6, 2, 6], .inr 14)
#guard obsTM (runT (5, [])) == some ([], .inl "no block")
#guard (List.range 6).all fun n => obsTM (runT (3, [n])) == obsTM (bigT (3, [n]))

example : runM (sem prog : FrameSem TM _ _ _) = denM (sem prog) := runM_eq_denM _

example (c : Call) : runT c = bigT c := runM_call_nil _ c

example (c : Call) (susp : Frame) (st : List Frame) :
    runM (sem prog : FrameSem TM _ _ _) (.call c (susp :: st)) =
      (callBig (sem prog) c >>= fun r => runM (sem prog) (.ret r (susp :: st))) :=
  runM_call_cons _ c susp st

example (fr : Frame) : runM (sem prog : FrameSem TM _ _ _) (.exec fr []) =
    iter (bigStep (sem prog) (callBig (sem prog))) fr :=
  runM_exec_nil _ fr

end FVM.Tests.Core.Effects.Generic.Frame

/-! ## Machine: one step at a time over `T` (`FVM.Core.Machine.SmallStep`) -/

namespace FVM.Tests.Core.Effects.Generic.SmallStep

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Effects.Toy

/-- The events of each step over the trace base: only `tick` steps are observable. -/
def stepEvents (n : Nat) (s : MState Call Frame Nat) : List (List Nat) :=
  (List.range n).filterMap fun k =>
    match ((stepN (sem prog) k s : TM _).run Orc.zero ()).toOption with
    | some (_, .ok (.inl s'), _) =>
      ((mstep (sem prog) s' : TM _).run Orc.zero ()).toOption.map (·.1)
    | _ => none

-- Only the `tick` step (the 10th) emits.
#guard stepEvents 13 (.call (0, [1]) []) == [[], [], [], [], [], [], [], [], [], [1], [], [], []]

example (n : Nat) (s : MState Call Frame Nat) :
    (runM (sem prog) s : TM Nat) = (stepN (sem prog) n s >>= kont (runM (sem prog))) :=
  runM_eq_stepN _ n s

/-- A prefix with `stuck` as the computable bottom is the iteration layer's `iterFuel`. -/
example (n : Nat) (s : MState Call Frame Nat) :
    (stepN (sem prog) n s >>= kont (fun _ => stuck) : TM Nat) = iterFuel (mstep (sem prog)) n s :=
  iterN_stuck_eq_iterFuel _ n s

/-- The run of `fact 0` over `T` is the five-step prefix: the big-step call computed by `stepN`,
as an equation proved by evaluation of the (fixpoint-free) prefix. -/
theorem fact0_big_T : (callBig (sem prog) (0, [0]) : TM Nat) = pure 1 :=
  callBig_of_stepN_inr _ 5 _ _ rfl

end FVM.Tests.Core.Effects.Generic.SmallStep

/-! ## Machine: the block loop over `SemM` (`FVM.Core.Machine.Compress`) -/

namespace FVM.Tests.Core.Effects.Generic.Compress

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Machine.Compress FVM.Tests.Core.Effects.Toy

example (call : Call → TM Nat) :
    iter (bigStep (sem prog) call) = iter (Machine.Compress.blockStep prog call) :=
  iter_bigStep_eq_block _ Mid _ (comp_eq_blockStep prog) call

example (c : Call) :
    (runM (sem prog) (.call c []) : TM Nat) =
      (init prog c >>= iter (Machine.Compress.blockStep prog (callBig (sem prog)))) :=
  runM_call_block _ Mid _ (comp_eq_blockStep prog) c

-- The block loop computes the same events.
#guard (List.range 7).all fun n =>
  obsTM (init prog (3, [n]) >>= iter (Machine.Compress.blockStep prog (callBig (sem prog)))) ==
    obsTM (runM (sem prog) (.call (3, [n]) []))

end FVM.Tests.Core.Effects.Generic.Compress

/-! ## Machine: fixing the oracles (`FVM.Core.Machine.Morph`) -/

namespace FVM.Tests.Core.Effects.Generic.Morph

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Effects.Toy

example (o : Orc) (s : MState Call Frame Nat) :
    ReaderT.run (runM (sem prog : FrameSem TM _ _ _) s) o = runM ((sem prog).at o) s :=
  runM_run_reader _ o s

example (o : Orc) (c : Call) :
    ReaderT.run (callBig (sem prog : FrameSem TM _ _ _) c) o = callBig ((sem prog).at o) c :=
  callBig_run_reader _ o c

-- The specialised semantics runs in `ExceptT String (StateT Unit (T Nat))`, with the same trace.
#guard ((runM ((sem prog : FrameSem TM _ _ _).at Orc.zero) (.call (0, [3]) [])).run ()).toOption.map
    (fun (l, r, _) => (l, match r with | .ok v => some v | .error _ => none)) ==
  some ([1, 1, 2], some 6)

end FVM.Tests.Core.Effects.Generic.Morph

/-! ## Machine: a trace-exact contract over `SemM`, transferred (`FVM.Core.Machine.Transfer`)

The proof pipeline (docs: machine layer, "Path compression and the proof pipeline") at
`SemM String Unit Nat`: `callBig_induct_block` with the
contract as an admissible motive (`SemM.adm_triple_partial`), `fact_body`, `Triple.bind` with the
induction hypothesis, then `transfer_nil`, `transfer_cons` and `transfer_ret_cons`. -/

namespace FVM.Tests.Core.Effects.Generic.Transfer

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Machine.Compress FVM.Tests.Core.Effects.Toy

/-- The events of `fact n`: the result of each recursive call, innermost first. -/
def factTrace : Nat → List Nat
  | 0 => []
  | k + 1 => factTrace k ++ [factorial k]

abbrev EP := SemM.EPost String Unit Nat

/-- The contract of `fact n` from history `h₀`: if it returns (partial correctness), it returns
`n!` and has emitted exactly `factTrace n`; it never aborts. -/
def FactSpec (X : Call → TM Nat) : Prop := ∀ n (h₀ : List Nat),
  ⦃ fun _ _ h => h = h₀ ⦄ X (0, [n])
  ⦃ fun r _ _ h => r = factorial n ∧ h = h₀ ++ factTrace n;
    (((fun _ _ _ => False), DivPost.partial) : EP) ⦄

theorem adm_FactSpec : admissible FactSpec :=
  admissible_pi _ fun n => admissible_pi _ fun h₀ =>
    adm_at (P := fun x : TM Nat => ⦃ fun _ _ h => h = h₀ ⦄ x
      ⦃ fun r _ _ h => r = factorial n ∧ h = h₀ ++ factTrace n;
        (((fun _ _ _ => False), DivPost.partial) : EP) ⦄) (0, [n])
      (SemM.adm_triple_partial _ _ _)

/-- **The contract on the big step** (the reference), by one fixpoint induction. -/
theorem fact_spec_big : FactSpec (callBig (sem prog)) := by
  refine callBig_induct_block _ Mid _ (comp_eq_blockStep prog) FactSpec adm_FactSpec ?_
  intro X ih n h₀
  show ⦃ _ ⦄ (init prog (0, [n]) >>= iter (Machine.Compress.blockStep prog X)) ⦃ _; _ ⦄
  rw [fact_body]
  cases n with
  | zero => exact Triple.pure _ fun _ _ _ hh => ⟨rfl, by simp [hh, factTrace]⟩
  | succ k =>
    dsimp only
    refine Triple.bind _ _ _ (ih k h₀) fun w => ?_
    refine Triple.bind _ _ (fun _ _ _ h => w = factorial k ∧ h = h₀ ++ factTrace (k + 1))
      (SemM.emit_spec w _ _ |>.entails_wp_of_pre ?_ |> fun t => ⟨t⟩) fun _ => ?_
    · intro _ _ h ⟨hw, hh⟩; exact ⟨hw, by simp [hh, factTrace, hw]⟩
    · exact Triple.pure _ fun _ _ _ ⟨hw, hh⟩ => ⟨by simp [hw, factorial], hh⟩

/-- **The same contract on the explicit-stack machine**, with no machine-level reasoning. -/
theorem fact_spec_machine (n : Nat) (h₀ : List Nat) :
    ⦃ fun _ _ h => h = h₀ ⦄ (runM (sem prog) (.call (0, [n]) []) : TM Nat)
    ⦃ fun r _ _ h => r = factorial n ∧ h = h₀ ++ factTrace n;
      (((fun _ _ _ => False), DivPost.partial) : EP) ⦄ :=
  transfer_nil _ _ (fact_spec_big n h₀)

/-- **A call above a suspended frame** (`transfer_cons`): `fact 3` called above any suspended frame
`susp` (such as `main`'s, suspended at `r1 := call fact(r0)` to resume at `pc = 1`), with the rest
of the run given by any contract on the machine's continuation. -/
theorem fact_spec_cons (susp : Frame) (st : List Frame) (h₀ : List Nat) (Q : Nat → SemM.Assn Unit Nat)
    (hk : ∀ r, ⦃ fun _ _ h => r = 6 ∧ h = h₀ ++ [1, 1, 2] ⦄
      (runM (sem prog) (.ret r (susp :: st)) : TM Nat)
      ⦃ Q; (((fun _ _ _ => False), DivPost.partial) : EP) ⦄) :
    ⦃ fun _ _ h => h = h₀ ⦄ (runM (sem prog) (.call (0, [3]) (susp :: st)) : TM Nat)
    ⦃ Q; (((fun _ _ _ => False), DivPost.partial) : EP) ⦄ :=
  transfer_cons _ _ susp st (fact_spec_big 3 h₀) fun r =>
    ⟨fun o s h ⟨hr, hh⟩ => (hk r).le_wp o s h ⟨hr, by simpa [factTrace, factorial] using hh⟩⟩

/-- **A suspended frame's own contract** (`transfer_ret_cons`): the frame of `fact 1` suspended at
its recursive call, receiving the callee's result `1`, ends with `1` after emitting `1`; on the
empty stack the machine returns it. The suspended frame's contract is stated on its big-step
continuation `contBig`. -/
theorem suspended_spec (h₀ : List Nat) :
    ⦃ fun _ _ h => h = h₀ ⦄
      (runM (sem prog) (.ret 1 [⟨0, 2, 2, (initRegs [1]).set 1 0, 2⟩]) : TM Nat)
    ⦃ fun r _ _ h => r = 1 ∧ h = h₀ ++ [1]; (((fun _ _ _ => False), DivPost.partial) : EP) ⦄ := by
  refine transfer_ret_cons _ _ _ _ (Q' := fun r _ _ h => r = 1 ∧ h = h₀ ++ [1]) ?_ fun r =>
    triple_resumeM_nil _ r fun _ _ _ h => h
  -- the suspended frame resumes at `pc = 2`: tick, multiply, return — by evaluation over `T`
  constructor
  intro o s h hh
  subst hh
  rw [SemM.wp_eq]
  have : (contBig (sem prog) ⟨0, 2, 2, (initRegs [1]).set 1 0, 2⟩ 1 : TM Nat).run o s =
      .ret [1] (.ok 1, s) := by
    simp only [contBig, sem_resume, pure_bind, kont_inl]
    -- three frame steps (tick, multiply, return) finish the activation: a fixpoint-free prefix
    rw [iter_of_iterN_inr _ 3 _ (SemM.emit 1 >>= fun _ => pure 1) rfl]
    rfl
  rw [this]
  exact ⟨rfl, rfl⟩

-- The contract agrees with execution.
#guard (List.range 6).all fun n =>
  obsTM (runM (sem prog) (.call (0, [n]) [])) == some (factTrace n, .inr (factorial n))

end FVM.Tests.Core.Effects.Generic.Transfer

/-! ## Machine: the toy checker's soundness over `SemM` (`FVM.Core.Machine.Invariant`)

The no-abort frame invariant of `FVM.Tests.Core.Machine.Invariant`, over `SemM String Unit Nat`: the
divergence side condition is the trace base's (`divOK_partial`). -/

namespace FVM.Tests.Core.Effects.Generic.Invariant

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Effects.Toy

/-! ### The toy checker -/

def instrWf (n : Nat) : Instr → Bool
  | .call _ f _ => decide (f < n)
  | _ => true

def termWf (nb : Nat) : Term → Bool
  | .br l => decide (l < nb)
  | .brz _ t e => decide (t < nb) && decide (e < nb)
  | .ret _ => true

def funcWf (n : Nat) (fn : Func) : Bool :=
  decide (0 < fn.blocks.length) &&
    fn.blocks.all fun b => b.insts.all (instrWf n) && termWf fn.blocks.length b.term

/-- The toy checker. -/
def progWf (p : Prog) : Bool := p.all (funcWf p.length)

/-- A frame is placed: its function exists and its block is one of the function's. -/
def Placed (p : Prog) (fr : Frame) : Prop :=
  ∃ fn, p[fr.fn]? = some fn ∧ fr.blk < fn.blocks.length

abbrev EP := SemM.EPost String Unit Nat

/-- No abort; divergence allowed (partial correctness). -/
def noAbort : EP := ((fun _ _ _ => False), DivPost.partial)

/-! ### The invariant, primitive by primitive -/

section
variable {p : Prog} (hp : progWf p = true)

include hp in
theorem func_wf {f : Nat} {fn : Func} (h : p[f]? = some fn) : funcWf p.length fn = true := by
  have := List.all_eq_true.mp hp fn (List.mem_of_getElem? h)
  exact this

include hp in
theorem block_wf {f : Nat} {fn : Func} (h : p[f]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    b.insts.all (instrWf p.length) = true ∧ termWf fn.blocks.length b.term = true := by
  have h1 := func_wf hp h
  simp only [funcWf, Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.2 b (List.mem_of_getElem? hb)
  simpa using this

/-- A pure precondition: it suffices to prove the triple from `⊤` assuming it. -/
theorem triple_pure_pre {α : Type} {φ : Prop} {x : TM α} {Q : α → SemM.Assn Unit Nat}
    {E : EP} (h : φ → Triple x (fun _ _ _ => True) Q E) : Triple x (fun _ _ _ => φ) Q E :=
  ⟨fun o s hh hφ => (h hφ).le_wp o s hh trivial⟩

include hp in
theorem init_inv (c : Call) :
    Triple (init p c : TM Frame) (fun _ _ _ => c.1 < p.length)
      (fun fr _ _ _ => Placed p fr) noAbort := by
  refine triple_pure_pre fun hc => ?_
  have hget : p[c.1]? = some p[c.1] := List.getElem?_eq_getElem hc
  have hwf := func_wf hp hget
  simp only [funcWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [init, hget]
  exact Triple.pure _ fun _ _ _ _ => ⟨_, hget, hwf.1⟩

include hp in
theorem fstep_inv (fr : Frame) :
    Triple (fstep p fr : TM _) (fun _ _ _ => Placed p fr)
      (stepPost (fun fr _ _ _ => Placed p fr) (fun _ _ _ _ => True)
        (fun s c' => ⌜Placed p s⌝ ⊓ fun _ _ _ => c'.1 < p.length)) noAbort := by
  refine triple_pure_pre fun ⟨fn, hfn, hblk⟩ => ?_
  have hb : fn.blocks[fr.blk]? = some fn.blocks[fr.blk] := List.getElem?_eq_getElem hblk
  have hblock : p.block fr.fn fr.blk = some fn.blocks[fr.blk] := by
    simp [Prog.block, hfn, hb]
  obtain ⟨hins, hterm⟩ := block_wf hp hfn hb
  simp only [fstep, hblock]
  cases hi : fn.blocks[fr.blk].insts[fr.pc]? with
  | some i =>
    have hiwf : instrWf p.length i = true :=
      List.all_eq_true.mp hins i (List.mem_of_getElem? hi)
    cases i with
    | op d e => exact Triple.pure _ fun _ _ _ _ => ⟨fn, hfn, hblk⟩
    | tick r =>
      exact Triple.bind _ _ (fun _ _ _ _ => True)
        ⟨fun _ _ _ _ => trivial⟩ fun _ => Triple.pure _ fun _ _ _ _ => ⟨fn, hfn, hblk⟩
    | call d f as =>
      simp only [instrWf, decide_eq_true_eq] at hiwf
      refine Triple.pure _ fun o s h _ => ?_
      show (⌜Placed p (fr.suspend d)⌝ ⊓ fun _ _ _ => f < p.length) o s h
      simp only [meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply, ofProp_prop_eq]
      exact ⟨⟨fn, hfn, hblk⟩, hiwf⟩
  | none =>
    refine Triple.pure _ fun _ _ _ _ => ?_
    cases ht : fn.blocks[fr.blk].term with
    | br l =>
      simp only [ht, termWf, decide_eq_true_eq] at hterm
      exact ⟨fn, hfn, hterm⟩
    | brz r t e =>
      simp only [ht, termWf, Bool.and_eq_true, decide_eq_true_eq] at hterm
      refine ⟨fn, hfn, ?_⟩
      show (if fr.regs r = 0 then t else e) < _
      split <;> simp [hterm]
    | ret r => trivial

/-- The toy language's frame invariant under `noAbort`. -/
def inv : FrameInv (fun P E => ∀ r s h, P r s h → admissible fun t => E.2 (Str.prepend h t)) Unit
    (sem p : FrameSem TM Call Frame Nat) noAbort where
  pre _ c _ _ _ := c.1 < p.length
  post _ _ _ _ _ _ := True
  frame _ _ fr _ _ _ := Placed p fr
  susp _ _ fr _ := Placed p fr
  callee _ _ _ _ := ()
  init _ c := init_inv hp c
  fstep _ _ fr := fstep_inv hp fr
  resume _ _ _ _ _ hs := Triple.pure _ fun _ _ _ _ => hs
  divPre _ _ _ _ h _ := divOK_partial h
  divFrame _ _ _ _ _ h _ := divOK_partial h

include hp in
/-- **No abort** (the toy's checker soundness): a call of a function of a checked program never
aborts on the big step; `no_abort_machine` gives the same on the machine. -/
theorem no_abort (c : Call) :
    Triple (callBig (sem p : FrameSem TM Call Frame Nat) c) (fun _ _ _ => c.1 < p.length)
      (fun _ _ _ _ => True) noAbort :=
  (inv hp).callBig () c

include hp in
theorem no_abort_machine (c : Call) :
    Triple (runM (sem p : FrameSem TM Call Frame Nat) (.call c [])) (fun _ _ _ => c.1 < p.length)
      (fun _ _ _ _ => True) noAbort :=
  (inv hp).runM_call_nil () c

include hp in
/-- **No abort above a stack** (`FrameInv.runM_call`, `FrameInv.contBig`): a call run by the
machine above any stack of placed suspended frames never aborts; each suspended frame is resumed
and its activation finished under the frame invariant. -/
theorem no_abort_stack (c : Call) : ∀ st : List Frame, (∀ s ∈ st, Placed p s) →
    Triple (runM (sem p : FrameSem TM Call Frame Nat) (.call c st)) (fun _ _ _ => c.1 < p.length)
      (fun _ _ _ _ => True) noAbort := by
  intro st hst
  refine (inv hp).runM_call () c st fun r => ?_
  induction st generalizing r with
  | nil => exact Triple.pure _ fun _ _ _ _ => trivial
  | cons s st ih =>
    rw [resumeBig_cons]
    refine Triple.bind _ _ (fun _ _ _ _ => True) ?_
      fun r' => ih (fun s' h => hst s' (List.mem_cons_of_mem _ h)) r'
    exact (inv hp).contBig (fun fr _ _ _ => Placed p fr) (fun _ _ _ _ => True)
      (fun fr _ => Placed p fr) (fun _ _ => ()) ((inv hp).divFrame () c) ((inv hp).fstep () c)
      ((inv hp).resume () c) ((inv hp).resume () c s c r (hst s (List.mem_cons_self ..)))

end

/-! ### On concrete programs -/

/-- The toy programs before `bad` (without `bad` and `twice`). -/
def good : Prog := [fact, fib, sumLoop, main, spin]

theorem good_wf : progWf good = true := by decide

example (n : Nat) : Triple (callBig (sem good : FrameSem TM Call Frame Nat) (3, [n]))
    (fun _ _ _ => True) (fun _ _ _ _ => True) noAbort :=
  ⟨fun o s hh _ => (no_abort good_wf (3, [n])).le_wp o s hh (show 3 < good.length by decide)⟩

/-- The checker rejects `prog` (its `bad` jumps to a missing block)... -/
example : progWf prog = false := by decide

-- ...and indeed `bad` aborts: the hypothesis of `no_abort` is not vacuous.
#guard obsTM (callBig (sem prog) (5, [])) == some ([], .inl "no block")

end FVM.Tests.Core.Effects.Generic.Invariant
