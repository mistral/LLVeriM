import Equiv.Whole.UBFreeOracleIndepABase
import Equiv.Whole.PrefixLockLkArgcExamples

/-!
# `invOwn4_start` reached on `mainargs.ll`, and a mutation

* `StartCase` itself is proved once, in `UBFreeOracleIndepAReachClose.startCase`, from
  `invOwn4_start`; this file does not repeat it.
* Rule 6 for `invOwn4_start`:
  - `setting_mainargs`, `start_mainargs` and `run_mainargs` show that the premises hold on corpus
    `stage0/fidelity/mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv)`, file `"todo"`), and
    that the set-up returns at every oracle. `invOwn4_mainargs` is the reached instance.
  - `not_invOwn4_bad` is the mutation. With the same module, the same `Setting` and the zero oracle,
    `mainSetupG` with `badArgs` (`argv` replaced by a pointer without provenance, which `startL`
    never chooses) returns a call that fails `InvOwn4`. So the `startL` premise is needed.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStart

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.ExamplesRunF1 (mainargsP corrP_mainargs)
open Equiv.Whole.RelF1ArgcExamples (mainargsM argcFn argcFn_get)
open Equiv.Whole.PrefixLockLkArgcExamples (inF4_mainargs scalarParams_mainargs)

set_option autoImplicit false

/-- `mainargs.ll` is in `invOwn4_start`'s setting, with file `"todo"`. -/
theorem setting_mainargs : UBFreeF4.Setting mainargsP mainargsM "todo" :=
  ⟨inF4_mainargs, scalarParams_mainargs, corrP_mainargs, by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_todo mainargsM⟩

/-- `startL` chooses `@main` (index 0) with `argc = 1` and `argvSetupL "todo"`. -/
theorem start_mainargs :
    startL mainargsM "todo" = some (0, do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "todo"]) :=
  Equiv.Whole.Glue.startL_argv (fn := argcFn) (by decide +kernel) argcFn_get (by decide +kernel)

/-- The set-up returns at every oracle (`mainSetupL_argc1`: no global, no kernel). -/
theorem run_mainargs (o : Orc) :
    ∃ q s, (mainSetupG mainargsM 0 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "todo"])).run
        o St.init = .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val q)], [], {}⟩, s) := by
  obtain ⟨q, s, h, -⟩ := Equiv.Sim.L.mainSetupL_argc1 (m := mainargsM) 0 "todo" (by decide +kernel)
    (by decide +kernel) (by decide +kernel) o
  exact ⟨q, s, h⟩

/-- **Reached instance.** At every oracle, the set-up of `mainargs.ll` returns, and
`invOwn4_start` gives `InvOwn4` of the start configuration. -/
theorem invOwn4_mainargs (o : Orc) :
    ∃ q s, (mainSetupG mainargsM 0 (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "todo"])).run
        o St.init = .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val q)], [], {}⟩, s) ∧
      InvOwn4 (.call ⟨.fn 0, [.int 32 (.val 1), .ptr (.val q)], [], {}⟩ rootStack, s) := by
  obtain ⟨q, s, h⟩ := run_mainargs o
  exact ⟨q, s, h, invOwn4_start _ _ _ setting_mainargs _ _ start_mainargs o _ _ _ h⟩

/-- The mutated arguments: `argv` is a pointer without provenance at address 8. -/
def badArgs : M (List Val) := pure [.int 32 (.val 1), .ptr (.noprov 8 none false none)]

/-- `true` when a run of the set-up returns a call one of whose arguments is a pointer without
provenance. -/
def noprovArgRun {E σ ε : Type} (r : T E (Except ε CallTarget × σ)) : Bool :=
  match r with
  | .ret _ (.ok c, _) => c.args.any fun v => match v with
    | .ptr (.noprov ..) => true
    | _ => false
  | _ => false

/-- The mutated set-up returns a pointer argument without provenance (kernel-checked). -/
theorem bad_run : noprovArgRun ((mainSetupG mainargsM 0 badArgs).run Orc.zero St.init) = true := by
  decide +kernel

/-- **Mutation.** With `badArgs`, which `startL` does not choose, the set-up returns at the zero oracle
with a start configuration that fails `InvOwn4` (`not_vLive_noprov`). So `invOwn4_start` needs its
`startL` premise. -/
theorem not_invOwn4_bad :
    ∃ l c s, (mainSetupG mainargsM 0 badArgs).run Orc.zero St.init = .ret l (.ok c, s) ∧
      ¬ InvOwn4 (.call c rootStack, s) := by
  have h := bad_run
  revert h
  unfold noprovArgRun
  split
  · rename_i l c s hr
    intro h
    refine ⟨l, c, s, hr, fun hI => ?_⟩
    obtain ⟨v, hv, hn⟩ := List.any_eq_true.1 h
    split at hn
    · exact not_vLive_noprov _ ((hI.2.2.1 _ hv).1)
    · cases hn
  · intro h; cases h

end Equiv.Whole.UBFreeOracleIndepAStart