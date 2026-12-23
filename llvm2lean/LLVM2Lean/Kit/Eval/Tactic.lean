import LLVM2Lean.Kit.Eval.Run
import LLVM2Lean.ProofKit.Eval.Diag

/-!
# `llvm_eval`: a claim about one run, proved by evaluation in one line

What a prover gets: `llvm_eval` closes a goal about one run of a concrete module by running the
interpreter in the kernel, at the zero oracle unless the goal names one. The goal forms it knows:

* `¬ ∀ s₀ : St, s₀.active = [] → SafeCall m T c s₀`: not every state with nothing active makes the
  call safe, at every alias table, from a run in UB from the state initialisation builds
  (`not_forall_safeCall_of_eval`; at a configuration, `SafeCallAt cfg`,
  `not_forall_safeCallAt_of_eval`); the goal does not record that run or which state fails, and a
  call that reads a global already fails from `St.init`, which has no globals;
* `¬ SafeCall m T c s` (`not_safeCall_of_eval`) and `¬ SafeCallAt cfg m c s`
  (`not_safeCallAt_of_eval`): the run from `s` ends in UB, or runs out of fuel
  in a silent cycle that owes progress; `HasUB cfg m o rd (.call c [], s)` (`hasUB_of_isUB`): it ends
  in UB; `MPViol cfg m o rd (.call c [], s)` (`mpViol_of_mpHit`) and
  `LoopMPViol cfg m o rd (.call c [], s)` (`loopMPViol_of_loopHit`): the progress detector hits
  where the run ran out of fuel;
* a conjunction of these: each part in turn;
* `∃ l s, runAt cfg m f args o = .ret l (.error (.ub why), s)`: the big-step run ends in that UB
  (`runAt_ub_of_ubWhy`);
* `∃ t s', Halts (.call c [], s) t (.ok (.ret v), s')`: the run returns `v`
  (`returns_eq_of_eval`);
* `∃ t v s', p v = true ∧ Halts …` and `∃ t y, p y = true ∧ Halts …`: the run returns a value, or
  ends with an end, that the `Bool` test `p` accepts (`returns_of_retP`, `halts_of_endP`);
* any other decidable goal, evaluated as it is (`(initState m).active = []`).

`llvm_eval using a, b` first supplies the witnesses of an existential (`∃ a b, …`);
`llvm_eval (fuel := n)` bounds the run at `n` machine steps (default 100000; a run that finishes
earlier costs no more).

When evaluation fails, the message says why (`ProofKit.Eval.explainVerdict`): **the claim is false**
(with how the run ended instead: UB, a return, another outcome, out of fuel), or **the kernel is
stuck** (the constant it cannot unfold, and the eliminators waiting on it).

Credit: the one-line pattern `not_safeCallAt_of_ubWhy … (by decide +kernel)` comes from the case
studies (`LLVM2Lean/Tests/CaseStudies/Kit/Eval/Eval.lean`, `LLVM2Lean/Tests/CaseStudies/F1/*.lean`); `LLVM2Lean/Tests/CaseStudies/Kit/Eval/UB.lean`
gives the same conclusions at every oracle by the program logic, which this tactic does not attempt.
-/

namespace LLVMKit.Eval

open Lean Meta Elab Tactic ProofKit.Eval

/-- How the run that a failed claim is about ended (`endCode`, computed by the kernel), if the
claim mentions one run (`driveCall` or `Exec.run`). -/
def describeRun (claim : Expr) : MetaM (Option MessageData) := do
  let isRun (e : Expr) : Bool :=
    e.isAppOfArity ``driveCall 6 || e.isAppOfArity ``LLVM2Lean.IR.Exec.run 8
  let some run := claim.find? isRun | return none
  let code ← kernelWhnf (← mkAppOptM ``endCode #[none, none, run])
  let n? : Option Nat := match code with
    | .lit (.natVal n) => some n
    | .const ``Nat.zero _ => some 0
    | _ => none
  let some n := n? | return none
  let fuel := if run.isAppOfArity ``driveCall 6 then run.appArg! else run.getArg! 6
  return some <| match n with
    | 0 => m!"The run ended in UB."
    | 1 => m!"The run returned, without UB."
    | 2 => m!"The run unwound (an exception left the call)."
    | 3 => m!"The run ended with another outcome (unsupported, out of memory, trap, ...)."
    | 4 => m!"The run ran out of fuel after {fuel} steps: raise it (`llvm_eval (fuel := n)`), \
        or the run diverges."
    | _ => m!"A step of the run diverged."

/-- Evaluate every goal in the kernel; on failure, explain why (`explainVerdict`, `describeRun`)
and fail. -/
def evalGoalsK : TacticM Unit := do
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    let saved ← saveState
    try
      evalTactic (← `(tactic| decide +kernel))
    catch _ =>
      saved.restore
      g.withContext do
        let p ← instantiateMVars (← g.getType)
        let v ← kernelVerdict (← mkDecide p)
        let mut msg ← explainVerdict m!"the claim" v
        match v with
        | .isFalse | .stuck _ => if let some d ← describeRun p then msg := msg ++ m!"\n{d}"
        | _ => pure ()
        throwError m!"llvm_eval: {msg}"
  setGoals []

/-- `llvm_eval` closes a claim about one run of a concrete module by evaluation in the kernel:
UB (`¬ SafeCall`, `¬ SafeCallAt`, `HasUB`, `runAt … = .ret _ (.error (.ub why), _)`), the facade refuted from the
start state, a returned value or an end a `Bool` test accepts. `llvm_eval using a, b` supplies the
witnesses of an existential first; `llvm_eval (fuel := n)` bounds the run (default 100000 steps).
On failure it says whether the claim is false (and how the run ended) or the kernel is stuck (on
which constant). -/
syntax (name := llvmEval) "llvm_eval" (" (" &"fuel" " := " term ")")? (" using " term,+)? : tactic

/-- Try `refine f`; restore the state and answer `false` if it fails. -/
def tryRefine (f : Term) : TacticM Bool := do
  let s ← saveState
  try
    withoutRecover <| evalTactic (← `(tactic| refine $f))
    return true
  catch _ =>
    s.restore
    return false

/-- `llvm_eval` on the main goal, once the witnesses are given: a conjunction is split, each part
evaluated; otherwise the first goal form that applies is refined and evaluated. -/
partial def llvmEvalCore (fuel : Term) : TacticM Unit := do
  let g ← getMainGoal
  let ty ← g.withContext do whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    for g' in gs do
      setGoals [g']
      llvmEvalCore fuel
    return
  let forms : Array Term := #[
    ← `(LLVMKit.Eval.not_forall_safeCall_of_eval (o := FVM.Orc.zero) (fuel := $fuel) ?_ ?_),
    ← `(LLVMKit.Eval.not_safeCall_of_eval (o := FVM.Orc.zero) (fuel := $fuel) (dfuel := 64) ?_),
    ← `(LLVMKit.Eval.not_forall_safeCallAt_of_eval (o := FVM.Orc.zero) (fuel := $fuel) ?_ ?_),
    ← `(LLVMKit.Eval.not_safeCallAt_of_eval (o := FVM.Orc.zero) (fuel := $fuel) (dfuel := 64) ?_),
    ← `(LLVMKit.Eval.hasUB_of_isUB (fuel := $fuel) ?_),
    ← `(LLVMKit.Eval.mpViol_of_mpHit (fuel := $fuel) (dfuel := 64) ?_),
    ← `(LLVMKit.Eval.loopMPViol_of_loopHit (fuel := $fuel) (dfuel := 64) ?_),
    ← `(LLVMKit.Eval.runAt_ub_of_ubWhy (fuel := $fuel) ?_),
    ← `(LLVMKit.Eval.returns_eq_of_eval (fuel := $fuel) ?_),
    ← `(LLVMKit.Eval.returns_of_retP (fuel := $fuel) ?_),
    ← `(LLVMKit.Eval.halts_of_endP (fuel := $fuel) ?_)]
  let mut applied := false
  for f in forms do
    unless applied do
      applied ← tryRefine f
  evalGoalsK

@[tactic llvmEval, inherit_doc llvmEval]
def evalLlvmEval : Tactic := fun stx => do
  let fuel : Term ← if stx[1].isNone then `(100000) else pure ⟨stx[1][3]⟩
  unless stx[2].isNone do
    let ws : Array Term := stx[2][1].getSepArgs.map (⟨·⟩)
    let args : Syntax.TSepArray `term "," := .ofElems (ws.push (← `(?_)))
    evalTactic (← `(tactic| refine ⟨$args,*⟩))
  llvmEvalCore fuel

end LLVMKit.Eval
