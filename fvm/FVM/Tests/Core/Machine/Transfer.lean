import FVM.Core.Machine.Transfer
import FVM.Core.Machine.SmallStep
import FVM.Core.Logic.Admissible
import FVM.Tests.Core.Machine.Compress

/-!
# Tests for `FVM.Core.Machine.Transfer`

An event-exact contract for the toy `fact` over `ReaderT Nat (ExceptT String (LogBase Nat))`
(events in the state), proved on the big step and transferred to the machine, end to end along the
proof pipeline (docs: machine layer, "Path compression and the proof pipeline"):

1. `callBig_induct_block`: fixpoint induction on the big step at block granularity, with the
   contract as an admissible motive (`admissible_triple`, the `PartialWP` of the monad built from
   transformers);
2. `fact_body`: one activation unfolded to its blocks (the block loop of the compression equation);
3. `Triple.bind` with the induction hypothesis as the callee's contract;
4. `transfer_nil`: the same contract on the machine; `transfer_cons`: a call above a suspended
   frame, with the suspended frame's contract on its big-step continuation (`transfer_ret_cons`).
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Machine.Transfer

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Machine.Compress

/-- The events of `fact n`: the result of each recursive call, innermost first. -/
def factTrace : Nat → List Nat
  | 0 => []
  | k + 1 => factTrace k ++ [factorial k]

/-- Assertions over `LM`: the reader value and the event log. -/
abbrev Assn := Nat → List Nat → Prop

/-- Exception postconditions of `LM`: per abort message, and on divergence. -/
abbrev EP := (String → List Nat → Prop) × (Unit → Prop)

/-- No abort; divergence allowed (partial correctness). -/
abbrev noAbort : EP := (fun _ _ => False, fun _ => True)

/-- The contract of `fact n` from log `h₀`: if it returns (partial correctness), it returns `n!`
and has appended exactly `factTrace n`; it never aborts. -/
def FactSpec (X : Call → LM Nat) : Prop := ∀ n (h₀ : List Nat),
  ⦃ fun _ h => h = h₀ ⦄ X (0, [n]) ⦃ fun r _ h => r = factorial n ∧ h = h₀ ++ factTrace n; noAbort ⦄

theorem adm_FactSpec : admissible FactSpec :=
  admissible_pi _ fun n => admissible_pi _ fun h₀ =>
    adm_at (P := fun x : LM Nat => ⦃ fun _ h => h = h₀ ⦄ x
      ⦃ fun r _ h => r = factorial n ∧ h = h₀ ++ factTrace n; noAbort ⦄) (0, [n])
      (admissible_triple _ _ _ fun _ _ _ => trivial)

/-- The toy's `tick` appends to the log. -/
theorem tick_spec (v : Nat) (post : Unit → Assn) (E : EP) :
    Triple (ToyEff.tick v : LM Unit) (fun r h => post () r (h ++ [v])) post E :=
  ⟨fun r s hp => by rw [wp_stack_eq]; exact hp⟩

/-- **The contract on the big step** (the reference), by one fixpoint induction. -/
theorem fact_spec_big : FactSpec (callBig (sem prog)) := by
  refine callBig_induct_block _ Mid _ (comp_eq_blockStep prog) FactSpec adm_FactSpec ?_
  intro X ih n h₀
  show ⦃ _ ⦄ (init prog (0, [n]) >>= iter (blockStep prog X)) ⦃ _; _ ⦄
  rw [fact_body]
  cases n with
  | zero => exact Triple.pure _ fun _ _ hh => ⟨rfl, by simp [hh, factTrace]⟩
  | succ k =>
    dsimp only
    refine Triple.bind _ _ _ (ih k h₀) fun w => ?_
    refine Triple.bind _ _ (fun _ _ h => w = factorial k ∧ h = h₀ ++ factTrace (k + 1))
      (tick_spec w _ _ |>.entails_wp_of_pre ?_ |> fun t => ⟨t⟩) fun _ => ?_
    · intro _ h ⟨hw, hh⟩; exact ⟨hw, by simp [hh, factTrace, hw]⟩
    · exact Triple.pure _ fun _ _ ⟨hw, hh⟩ => ⟨by simp [hw, factorial], hh⟩

/-- **The same contract on the explicit-stack machine**, with no machine-level reasoning. -/
theorem fact_spec_machine (n : Nat) (h₀ : List Nat) :
    ⦃ fun _ h => h = h₀ ⦄ (runM (sem prog) (.call (0, [n]) []) : LM Nat)
    ⦃ fun r _ h => r = factorial n ∧ h = h₀ ++ factTrace n; noAbort ⦄ :=
  transfer_nil _ _ (fact_spec_big n h₀)

/-- **A call above a suspended frame** (`transfer_cons`): `fact 3` called above any suspended frame
`susp` (such as `main`'s, suspended at `r1 := call fact(r0)` to resume at `pc = 1`), with the rest
of the run given by any contract on the machine's continuation. -/
theorem fact_spec_cons (susp : Frame) (st : List Frame) (h₀ : List Nat) (Q : Nat → Assn)
    (hk : ∀ r, ⦃ fun _ h => r = 6 ∧ h = h₀ ++ [1, 1, 2] ⦄
      (runM (sem prog) (.ret r (susp :: st)) : LM Nat) ⦃ Q; noAbort ⦄) :
    ⦃ fun _ h => h = h₀ ⦄ (runM (sem prog) (.call (0, [3]) (susp :: st)) : LM Nat)
    ⦃ Q; noAbort ⦄ :=
  transfer_cons _ _ susp st (fact_spec_big 3 h₀) fun r =>
    ⟨fun o h ⟨hr, hh⟩ => (hk r).le_wp o h ⟨hr, by simpa [factTrace, factorial] using hh⟩⟩

/-- **A suspended frame's own contract** (`transfer_ret_cons`): the frame of `fact 1` suspended at
its recursive call, receiving the callee's result `1`, ends with `1` after appending `1`; on the
empty stack the machine returns it. The suspended frame's contract is stated on its big-step
continuation `contBig`. -/
theorem suspended_spec (h₀ : List Nat) :
    ⦃ fun _ h => h = h₀ ⦄
      (runM (sem prog) (.ret 1 [⟨0, 2, 2, (initRegs [1]).set 1 0, 2⟩]) : LM Nat)
    ⦃ fun r _ h => r = 1 ∧ h = h₀ ++ [1]; noAbort ⦄ := by
  refine transfer_ret_cons _ _ _ _ (Q' := fun r _ h => r = 1 ∧ h = h₀ ++ [1]) ?_ fun r =>
    triple_resumeM_nil _ r fun _ _ h => h
  -- the suspended frame resumes at `pc = 2`: tick, multiply, return — by evaluation
  constructor
  intro o h hh
  subst hh
  rw [wp_stack_eq]
  have : (contBig (sem prog) ⟨0, 2, 2, (initRegs [1]).set 1 0, 2⟩ 1 : LM Nat) =
      (ToyEff.tick 1 >>= fun _ => pure 1) := by
    simp only [contBig, sem_resume, pure_bind, kont_inl]
    -- three frame steps (tick, multiply, return) finish the activation: a fixpoint-free prefix
    exact iter_of_iterN_inr _ 3 _ _ rfl
  rw [this]
  exact ⟨rfl, rfl⟩

-- The contract agrees with execution.
#guard (List.range 6).all fun n =>
  obsLM (runM (sem prog) (.call (0, [n]) [])) == some (factTrace n, .inr (factorial n))

end FVM.Tests.Core.Machine.Transfer
