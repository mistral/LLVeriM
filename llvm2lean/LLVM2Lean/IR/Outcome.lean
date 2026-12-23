import FVM.Core.Memory.ErrKind

/-!
# Abortive outcomes of the LLVM semantics (docs: semantics, "Runs and outcomes")

An outcome ends the whole run; it is the exception type of the semantic monad. Unwinding is not an
outcome but a frame result (docs: calls, "How a frame ends: return or unwind").

**The kind of an outcome** (`Outcome.kind`, FVM's generic `ErrKind`; docs: what LLVM2Lean takes from
FVM, "Outcome kinds"): `ub` is undefined behaviour of the program: what LangRef specifies as
undefined, and the UB a named deviation of the semantics adds (sound for safety, docs: readings of
LangRef, "Deviations that add undefined behaviour"). An ill-formed program and a failure of the
model are never `ub`. An ill-formed program has no meaning in LangRef, so a run that reaches a
failed well-formedness check (`illFormed`) is of kind `unsupported`, as a construct outside the
model is: the semantics makes no claim there, and the run is never reported as UB. `oom`,
`stackOverflow` and `cut` are `exhausted`; `exit` and `trap` are defined ends of the run, of kind
`trap`. The bad outcomes are those of a kind no safety claim allows (`Outcome.isBad_eq`).

What the two safety claims of `IR/Progress` rule out (`False`) or allow (`True`). `SafeCallAt`
(`Progress/Violation.lean`) is the claim modulo resource exhaustion, with or without a budget;
`SafeCallWithinAt cfg b` (`Progress/Budget.lean`) is the claim for `b` bytes of stack as `cfg.cost`
counts them (under the default `FrameCost.ir`, the live bytes of `alloca`s and `byval` copies only:
an IR bound, docs: termination and progress, "Stack budgets"): `SafeCallAt` under
`budget := some b`, and no run ends in `stackOverflow`.

| outcome | `SafeCallAt` | `SafeCallWithinAt cfg b` |
|---|---|---|
| `ub why` | `False` | `False` |
| `unsupported what` | `False`; never conflated with UB | `False` |
| `illFormed what` | `False`; never conflated with UB; ruled out by checker soundness, under its hypotheses (`Module.call_not_illFormed`) | `False` |
| `oom` | `True`: "assuming enough memory" | `True`: no address for a block, which the budget does not measure |
| `stackOverflow` | `True`, budget or not | `False`: the budget is exceeded, LangRef's insufficient stack |
| `exit code` | `True`, defined termination, unless a live activation owes `willreturn` | as `SafeCallAt` |
| `trap` | `True` (memory safety), unless a live activation owes `willreturn`; a functional theorem may make it `False` | as `SafeCallAt` |
| `cut why` | `True`: not a run of the program, under a named environment assumption | as `SafeCallAt` |
-/

namespace LLVM2Lean.IR
open FVM

open FVM.Memory (ErrKind)

inductive Outcome where
  /-- Immediate undefined behaviour; `why` names the violated rule. -/
  | ub (why : String)
  /-- A construct outside the modelled fragment, or a run past a limit of the interpreter (a copy
  or a search too large for it). -/
  | unsupported (what : String)
  /-- A dynamic check that the well-formedness checker guarantees never fails. -/
  | illFormed (what : String)
  /-- No address for a block (an allocation, an `alloca`, `lifetime.start`): heap exhaustion, and
  stack exhaustion that the stack budget, if one is configured, does not catch. -/
  | oom
  /-- An `alloca` or a call exceeded the configured stack budget. -/
  | stackOverflow
  /-- The run ends with this exit status: a call to `exit`, an external call the environment ends
  with an exit, or, in a module that runs threads, the main thread's return (`threadEnd`). -/
  | exit (code : BitVec 32)
  /-- An abnormal end of the run, for instance `llvm.trap`, `abort`, an exception unwinding out of
  the entry function (the program's, a thread's or a kernel's), or a volatile access the
  environment answers with a trap. -/
  | trap
  /-- **The run is cut**: it breaks a named assumption about the environment (docs: limits,
  "Assumptions about the environment"), so it is not one of the program's runs. `why` names the
  assumption and what broke it: a callback of an external call that exceeds the call's declared
  attributes (`callbacks-within-attributes`, `IR/Sem/Callback.lean`). No safety claim counts such a
  run, as none counts one that runs out of memory. -/
  | cut (why : String)
  deriving DecidableEq, Repr, Inhabited

/-- **The kind of an outcome** (docs: what LLVM2Lean takes from FVM, "Outcome kinds"): `ub` is
undefined behaviour of the program, what LangRef specifies as undefined and the UB a named deviation
of the semantics adds (sound for safety, docs: readings of LangRef, "Deviations that add undefined
behaviour"); an ill-formed program (`illFormed`, which LangRef gives no meaning) and a construct
outside the model (`unsupported`) are `unsupported`, where the semantics makes no claim, and an
ill-formed program is never `ub`; `oom`, `stackOverflow` and `cut` are `exhausted`, an allowed kind;
`trap` and `exit` are defined ends of the run, of kind `trap`. -/
def Outcome.kind : Outcome → ErrKind
  | .ub _ => .ub
  | .unsupported _ | .illFormed _ => .unsupported
  | .oom | .stackOverflow | .cut _ => .exhausted
  | .trap | .exit _ => .trap

/-- The outcomes every safety claim rules out (`SafeCallAt`); `SafeCallWithinAt` also rules out
`stackOverflow`. They are those of a kind no safety claim allows (`Outcome.isBad_eq`). -/
def Outcome.isBad : Outcome → Bool
  | .ub _ | .unsupported _ | .illFormed _ => true
  | .oom | .stackOverflow | .exit _ | .trap | .cut _ => false

/-- **An outcome is bad exactly when its kind is not allowed**: `ub` and `unsupported`. -/
theorem Outcome.isBad_eq (o : Outcome) : o.isBad = !o.kind.allowed := by
  cases o <;> rfl

/-- Only a `ub` outcome is of kind `ub`. -/
theorem Outcome.kind_eq_ub {o : Outcome} : o.kind = .ub ↔ ∃ why, o = .ub why := by
  cases o <;> simp [Outcome.kind]

end LLVM2Lean.IR
