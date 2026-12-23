import Equiv.Whole.ArgvStrLowNewRest
import Equiv.Whole.ArgvStrLowNewEnvExamples

/-!
# Rule 6 for the rest arm of F5 (c)

`newLowRest_of_arms` (`ArgvStrLowNewRest`): a continuing step of the `"todo"` run from a reached
configuration that is not `Placing` adds no block (`size_step_rest`), so it satisfies `NewLow`
(`newLow_of_size_le`). The module is `ArgvStrLowNewEnvExamples.fM`
(`malloc(16)`, `free`, `putchar(65)`,
`ret 0`) at the oracle `oP (2^20)`; every run is evaluated in the kernel (`decide +kernel`).

* **Instance** (`init_newLow`): the reached start configuration of the `"todo"` run is a `.call`
  (not `Placing`, `not_placing_call`); its step (`init`) is computed, and `size_step_rest`'s `init`
  arm (`size_le_of_view (viewK_init …)`, with `Mem.Wf` from `wf_start6`) gives the block count not
  growing, hence `NewLow` by `newLow_of_size_le`. The environment class has its instances in
  `ArgvStrLowNewEnvExamples` (`free_size`, `putchar_size`, `exit_size`).
* **Mutation** (`placing_grows`): at the reached acting `malloc` frame (a `Placing` configuration,
  step 3), the step takes the block count from 8 to 9 (`growsB_3`, as `malloc_size_grows`). So the `¬ Placing`
  premise of `size_step_rest` cannot be dropped: without it the count bound fails at a reached
  configuration.

**Premises.** The statement-level instance of `newLowRest_of_arms` needs `StrCtx`, whose `RunHypF6`
at a program comes as for the other arms (`ArgvStrLowNewAllocaExamples`): through
`StrLowStmt`'s instance.

**Status:** proved; kernel evaluation only, no `native_decide`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrLowNewRestExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrLowNewEnvExamples (fM cfgAt reachL_of_cfgAt actMallocB anyName)
open Equiv.Whole.ArgvStrLowNewMallocExamples (oP)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)

/-- A `.call` configuration is not `Placing`. -/
theorem not_placing_call (m : Module) {x : MCfg} {c : CallTarget} {st : List CallFrame}
    (h : x.1 = .call c st) : ¬ Placing m x := by
  rintro (⟨_, _, _, _, _, _, _, hx, -⟩ | ⟨_, _, _, hx, -⟩) <;> rw [h] at hx <;> cases hx

/-- The decidable form: the `"todo"` set-up returns and the start's step continues. -/
def initB : Bool :=
  match (mainSetupG fM 0 (argcArgsL "todo")).run (oP (2^20)) St.init with
  | .ret _ (.ok c, s0) =>
    match machineT {} fM (oP (2^20)) (.call c rootStack, s0) with
    | .ret _ (.inl _) => true
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem initB_true : initB = true := by decide +kernel

/-- **Instance**: the reached start configuration's step (`init`) is not `Placing`, keeps the
block count from growing (`size_step_rest`'s `init` arm) and satisfies `NewLow`. -/
theorem init_newLow : ∃ x x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) x ∧ ¬ Placing fM x ∧
    machineT {} fM (oP (2^20)) x = .ret l' (.inl x') ∧
    x'.2.mem.blocks.size ≤ x.2.mem.blocks.size ∧ NewLow x.2.mem x'.2.mem := by
  have h := initB_true
  unfold initB at h
  split at h
  · rename_i l c s0 hs
    split at h
    · rename_i l' x' hm
      have hle : x'.2.mem.blocks.size ≤ s0.mem.blocks.size := by
        letI : Who := Who.main
        have h1 := machineT_inl hm
        obtain ⟨fr, h2, -⟩ := run_map_ok h1
        change (init {} fM c : M CallFrame).run _ s0 = _ at h2
        exact size_le_of_view (viewK_init {} fM c) (wf_start6 hs) h2
      exact ⟨(.call c rootStack, s0), x', l', ReachL.start hs, not_placing_call fM rfl, hm, hle,
        newLow_of_size_le hle⟩
    · cases h
  · cases h

/-- The decidable form of the mutation: `n` steps reach a configuration whose step continues and
ends with more blocks than it started with. -/
def growsB (n : Nat) : Bool :=
  match cfgAt (oP (2^20)) n with
  | some (.exec (.env e) st, s) =>
    actMallocB e &&
    match machineT {} fM (oP (2^20)) (.exec (.env e) st, s) with
    | .ret _ (.inl x') => decide (s.mem.blocks.size < x'.2.mem.blocks.size)
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem growsB_3 : growsB 3 = true := by decide +kernel

/-- **Mutation**: a reached `Placing` configuration (the acting `malloc` frame, step 3, 8 blocks
to 9) whose step grows the block count: the `¬ Placing` premise of `size_step_rest` is
load-bearing. -/
theorem placing_grows : ∃ x x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) x ∧ Placing fM x ∧
    machineT {} fM (oP (2^20)) x = .ret l' (.inl x') ∧
    ¬ x'.2.mem.blocks.size ≤ x.2.mem.blocks.size := by
  have h := growsB_3
  unfold growsB at h
  split at h
  · rename_i e st s hx
    rw [Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    split at h
    · rename_i l' x' hm
      refine ⟨_, x', l', reachL_of_cfgAt hx, Or.inr ?_, hm, Nat.not_le.mpr (of_decide_eq_true h)⟩
      unfold actMallocB at ha
      rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
      obtain ⟨dc, hd, hn⟩ := anyName ha.2
      exact ⟨e, st, dc, rfl, ha.1, hd, hn⟩
    · cases h
  · cases h

end Equiv.Whole.ArgvStrLowNewRestExamples
