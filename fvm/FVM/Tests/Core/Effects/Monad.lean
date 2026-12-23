import FVM.Core.Effects.Monad
import FVM.Core.Trace.Partial
import Std.Tactic.Do

/-!
# Tests for `FVM.Core.Effects.Monad`

`Stuck` and `PartialWP` are found by instance search on `SemM ε σ E`: the last two type classes of
the list in `FVM.Core.Effects.Monad`, which checks the first five.

On a toy instance `M := SemM Out Ticks Ev`:
* `partial_fixpoint` definitions that emit events, read the internal oracle, `throw`, and use
  `tryCatch` and `withReader`; they execute (`#guard`);
* `vcgen` proves a block triple (internal choice, outcome on a zero answer, event), weakened at
  one oracle by `SemM.wp_mono_at`;
* a loop's partial-correctness triple by fixpoint induction (admissible by `adm_triple_partial`)
  with `vcgen` on the body;
* a server, whose trace is infinite, meets an event predicate on every event of every run
  (`safePost`, `safeEPost`), by fixpoint induction (`adm_triple_safe`);
* events emitted before an outcome are visible to the outcome postcondition;
* outcomes sit outside the state: the state at a throw is observable, and a catch does not roll it
  back (`#guard`);
* `DivPost.always` alone says nothing of a run that halts, while `safePost`/`safeEPost` reject a
  halting run with a bad event (`wp_safe_iff`);
* partial correctness is admissible (`adm_wp_partial`) and the bottom meets no total `wp`
  (`bot_eq`, `not_wp_bot_total`);
* the run bridge `SemM.run_eq_semB`: a run at fixed oracles is the run of `SemB` (`SemB.run`) at
  those oracles, so the equations of `SemB` apply to it.
-/

open Lean.Order Std.WP

set_option experimental.vcgen true

namespace FVM.Tests.Core.Effects.Monad

open FVM

inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

inductive Out where
  | ub
  | trap
  deriving DecidableEq, Repr

abbrev M := SemM Out Ticks Ev
abbrev EP := SemM.EPost Out Ticks Ev

/-- What a test observes of a run: the trace, the result or outcome, the counters. -/
def observe {α : Type} (x : M α) (o : Orc) : Option (List Ev × Except Out α × Ticks) :=
  (x.run o {}).toOption.map fun (l, r, s) => (l, r, s)

def okNat : Option (List Ev × Except Out Nat × Ticks) → Option (List Ev × Option Nat × Ticks)
  | some (l, .ok a, s) => some (l, some a, s)
  | some (l, .error _, s) => some (l, none, s)
  | none => none

/-! ## `Stuck` and `PartialWP` by instance search -/

section Classes

variable {ε σ E : Type}

/-- `Stuck`, for `iterFuel`: the computable bottom of the trace base, lifted by the transformers. -/
example : Stuck (SemM ε σ E) := inferInstance

/-- `PartialWP`, for partial correctness: its side condition `divOK` asks that the divergence
postcondition be admissible after every history that the precondition allows. -/
example : PartialWP (SemM ε σ E) (SemM.Assn σ E) (SemM.EPost ε σ E)
    (fun P D => ∀ o s h, P o s h → admissible fun st => D.2 (Str.prepend h st)) :=
  inferInstance

end Classes

/-! ## `partial_fixpoint` on `SemM` -/

/-- Counts down from `n`, emitting `tick` at each step, and returns `0`. -/
def loop (n : Nat) : M Nat := do
  if n = 0 then return 0
  SemM.emit .tick
  loop (n - 1)
partial_fixpoint

#guard okNat (observe (loop 3) Orc.zero) == some ([.tick, .tick, .tick], some 0, {})

/-- Reads the internal oracle, throws `ub` on a zero answer, then emits `puts` and throws a trap
that it catches. The `tryCatch` is not around the recursive call, so no extra monotonicity lemma is
needed. -/
def guarded (n : Nat) : M Nat := do
  let v ← chooseInt
  if v = 0 then throw .ub
  let r ← tryCatch (do SemM.emit .puts; throw .trap) (fun _ => pure v)
  if n = 0 then return r
  guarded (n - 1)
partial_fixpoint

#guard okNat (observe (guarded 2) ⟨fun _ => 1, fun _ => 0⟩) ==
  some ([.puts, .puts, .puts], some 1, { int := 3 })
-- The outcome `ub` on the second choice keeps the event emitted before it, and the counters.
#guard okNat (observe (guarded 2) ⟨fun i => if i = 1 then 0 else 1, fun _ => 0⟩) ==
  some ([.puts], none, { int := 2 })

/-- A callee reading a shifted oracle: `withReader` around the recursive call
(`monotone_withReader`, `FVM/Core/IterMorph.lean`). -/
def shifted (n : Nat) : M Nat := do
  if n = 0 then chooseInt
  else withReader (fun o => { o with int := fun i => o.int (i + 1) }) (shifted (n - 1))
partial_fixpoint

#guard okNat (observe (shifted 2) ⟨fun i => i * 10, fun _ => 0⟩) == some ([], some 20, { int := 1 })

/-! ## Outcomes sit outside the state -/

-- The state at a throw is observable: `set s; throw e` is not `throw e`.
#guard okNat (observe (do set ({ int := 5 } : Ticks); throw Out.ub : M Nat) Orc.zero) ==
  some ([], none, { int := 5 })
#guard okNat (observe (throw Out.ub : M Nat) Orc.zero) == some ([], none, {})
-- A catch does not roll the state back.
#guard okNat (observe (tryCatch (do set ({ int := 1 } : Ticks); throw Out.ub)
  (fun _ => do let s ← get; pure s.int) : M Nat) Orc.zero) == some ([], some 1, { int := 1 })

/-! ## `vcgen` on a block -/

/-- A block: an internal choice, the outcome `ub` when it answers `0`, an event, a result. -/
def blk : M Nat := do
  let v ← chooseInt
  if v = 0 then throw Out.ub
  SemM.emit .puts
  pure (100 / v)

theorem blk_spec :
    ⦃ fun (o : Orc) (s : Ticks) (h : List Ev) => s.int = 0 ∧ o.int 0 ≠ 0 ∧ h = [] ⦄ blk
    ⦃ fun r o s h => h = [.puts] ∧ s.int = 1 ∧ r = 100 / o.int 0;
      (((fun _ _ _ => False), DivPost.total) : EP) ⦄ := by
  vcgen [blk]
  all_goals simp_all

/-- `wp` is monotone at one oracle (`SemM.wp_mono_at`): at an oracle that answers `5`, the block
returns `20`, an implication that holds at that oracle only. -/
example (o : Orc) (ho : o.int 0 = 5) :
    wp blk (fun r _ _ _ => r = 20) (((fun _ _ _ => False), DivPost.total) : EP) o {} [] :=
  SemM.wp_mono_at (fun r _ _ ⟨_, _, hr⟩ => by rw [hr, ho]) (fun _ _ _ h => h)
    (blk_spec.le_wp o {} [] ⟨rfl, by rw [ho]; decide, rfl⟩)

/-- Events emitted before an outcome are kept, and the outcome postcondition sees them. -/
theorem ub_keeps_trace :
    ⦃ fun (_ : Orc) (_ : Ticks) (h : List Ev) => h = [] ⦄ (do SemM.emit .puts; throw Out.ub : M Nat)
    ⦃ fun _ _ _ _ => False; (((fun e _ h => e = .ub ∧ h = [.puts]), DivPost.total) : EP) ⦄ := by
  vcgen
  all_goals simp_all

/-! ## A loop by fixpoint induction, `vcgen` on the body -/

def LoopSpec (X : Nat → M Nat) : Prop := ∀ n (h₀ : List Ev),
  ⦃ fun _ _ h => h = h₀ ⦄ X n
  ⦃ fun r _ _ h => r = 0 ∧ h = h₀ ++ List.replicate n .tick;
    (((fun _ _ _ => False), DivPost.partial) : EP) ⦄

/-- Partial correctness, trace-exact: if `loop n` returns, it emitted exactly `n` events `.tick`.
No measure: the motive is admissible because the divergence postcondition is `DivPost.partial`. -/
theorem loop_spec : LoopSpec loop := by
  refine loop.fixpoint_induct LoopSpec ?_ ?_
  · exact admissible_pi_apply (β := fun _ : Nat => M Nat) _ fun n =>
      admissible_pi _ fun h₀ => SemM.adm_triple_partial _ _ _
  · intro X ih n h₀
    have ih' : ∀ m h₁, ⦃ fun _ _ h => h = h₁ ⦄ X m
        ⦃ fun r _ _ h => r = 0 ∧ h = h₁ ++ List.replicate m .tick;
          (((fun _ _ _ => False), DivPost.partial) : EP) ⦄ := ih
    vcgen [ih']
    · subst_vars; simp
    · rename_i hn _ _ _ _ hr
      obtain ⟨rfl, rfl⟩ := hr
      subst_vars
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [List.replicate_succ', ← List.replicate_succ]

/-! ## A server: an event predicate on every event of an infinite trace, by fixpoint induction -/

/-- Emits `puts` forever. -/
def server : M Unit := do SemM.emit .puts; server
partial_fixpoint

/-- Only `puts` is allowed. -/
abbrev OnlyPuts : Nat → Ev → Prop := fun _ e => e = .puts

/-- Every event of the server's (infinite) trace is `puts`: an event predicate on every event of
every run (`safePost`/`safeEPost`, which for a run that never returns is the divergence
postcondition), proved by fixpoint induction (admissible by `adm_triple_safe`) and `vcgen`. -/
theorem server_trace :
    ⦃ fun _ _ h => SafeHist OnlyPuts h ⦄ server
    ⦃ SemM.safePost OnlyPuts fun _ _ _ _ => True; SemM.safeEPost OnlyPuts fun _ _ _ => True ⦄ := by
  refine server.fixpoint_induct (fun X => ⦃ fun _ _ h => SafeHist OnlyPuts h ⦄ X
    ⦃ SemM.safePost OnlyPuts fun _ _ _ _ => True; SemM.safeEPost OnlyPuts fun _ _ _ => True ⦄)
    (SemM.adm_triple_safe _ _ _ _ fun _ _ _ hp => hp) ?_
  intro X ih
  vcgen [ih]
  simp_all

/-! ## An event predicate on every event of every run, against `DivPost.always` alone -/

/-- Emits `puts` then `tick`, and returns: it halts, so `DivPost.always` alone says nothing. -/
def badRun : M Unit := do SemM.emit .puts; SemM.emit .tick

/-- With only the divergence component constraining events, the triple holds... -/
example : ⦃ fun _ _ h => h = [] ⦄ badRun
    ⦃ fun _ _ _ _ => True; (((fun _ _ _ => True), DivPost.always OnlyPuts) : EP) ⦄ := by
  vcgen [badRun]

/-- ...but the event predicate on every event of every run (`safePost`, `safeEPost`) fails on
it. -/
example : ¬ wp badRun (SemM.safePost OnlyPuts fun _ _ _ _ => True)
    (SemM.safeEPost OnlyPuts fun _ _ _ => True) Orc.zero {} [] := by
  rw [SemM.wp_safe_iff]
  rintro ⟨h, -⟩
  exact absurd (h 1 .tick rfl) (by decide)

/-! ## Admissibility and the bottom -/

example (post : Nat → SemM.Assn Ticks Ev) (o : Orc) (s : Ticks) (h : List Ev) :
    admissible (fun x : M Nat => wp x post ((fun _ _ _ => False), DivPost.partial) o s h) :=
  SemM.adm_wp_partial post _ o s h

example (post : Nat → SemM.Assn Ticks Ev) (o : Orc) (s : Ticks) (h : List Ev) :
    ¬ wp (Lean.Order.bot : M Nat) post ((fun _ _ _ => True), DivPost.total) o s h := by
  rw [SemM.bot_eq]; exact SemM.not_wp_bot_total post _ o s h

/-! ## The run bridge -/

example (x : M Nat) (o : Orc) (s : Ticks) : x.run o s = SemB.run (ReaderT.run x o) s :=
  SemM.run_eq_semB x o s

/-- The bridge as a rewrite: equations of `SemB` (`SemB.run_bind`, `SemB.run_throw` at the trace
base) compute a `SemM` run past a throw, with the state and the empty trace at the throw. -/
example (o : Orc) (s : Ticks) (f : Nat → M Nat) :
    ((throw Out.ub : M Nat) >>= f).run o s = .ret [] (.error Out.ub, s) := by
  rw [SemM.run_eq_semB]
  show SemB.run ((throw Out.ub : SemT Out Ticks Ev Nat) >>= fun a => ReaderT.run (f a) o) s = _
  rw [SemB.run_bind, SemB.run_throw]; rfl

end FVM.Tests.Core.Effects.Monad
