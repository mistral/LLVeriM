import Equiv.Whole.StartLinkOptnone
import Equiv.Whole.StateMapComm

/-! # startlink: the step pieces of `allOptnone_step4_stmt`

`allOptnone_step4_stmt` (`StartLinkOptnone`) is proved by the state-map kit (`StateMapComm`) at
`W := withOpt b`. `withOpt b` changes only the address table, so it is `WOk` (`withOpt_wok`). The
only reader of the flag is `StG.exposureStands` inside `StG.exposedRes`, reached only for a
`PPtr.noprov` with a stamp (`st.any …`, Resolve.lean:228). The proof splits by the step's
primitive (`CommAt.stepM_of`): `init`, `fnStep`, `envStep`, `fnResume`/`EnvFrame.resume`.

**The environment step of a built-in** (`allOptnone_envStep_stmt`): an F4 module's declarations
are the built-ins `malloc`, `free`, `puts`,
`putchar` (`Equiv.Corr.DeclsBuiltin`, from `CorrP` by `declsBuiltin_of_corr`). An environment frame
that is not in exit processing and holds no stamped argument steps alike from `s` and from
`withOpt b s`, at every oracle and from every state. The only pointer resolution a built-in's step
makes is `free`'s `resolveP` of its argument (`freeChecked`, Libc/Base.lean:850), which at a
stamp-free argument never answers by exposure. Exit processing (`e.exit = some _`) is handled
separately (resume/leave/exit). -/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

/-- `withOpt b` keeps the counters and the memory (`WOk.setAddrs`). -/
theorem withOpt_wok (b : Bool) : WOk (withOpt b) :=
  WOk.setAddrs fun a => { a with allOptnone := b }

/-- **(c4) step 3, the environment step of a built-in** (module docstring): in a module whose
declarations are F4's built-ins, an environment frame `e` that is not in exit processing and whose
arguments carry no `inttoptr` stamp commutes with `withOpt b` at every oracle, from every state.
(A missing declaration is `illFormed` on both sides; a `started` frame steps to itself.) -/
def allOptnone_envStep_stmt : Prop :=
  ∀ (m : Module) (e : EnvFrame) (b : Bool),
    Equiv.Corr.DeclsBuiltin m → e.exit = none →
    (∀ v ∈ e.args, Val.noStamp v = true) →
    CommU (withOpt b) (haveI : Who := Who.main; envStep {} m e : M StepRes)

end Equiv.Whole.StartLinkOptnone
