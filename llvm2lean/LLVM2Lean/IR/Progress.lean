import LLVM2Lean.IR.Progress.Rule2
import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.Modular
import LLVM2Lean.IR.Progress.CfgEq
import LLVM2Lean.IR.Progress.Detect
import LLVM2Lean.IR.Progress.NoOverflow
import LLVM2Lean.IR.Progress.Budget
import LLVM2Lean.IR.Progress.Noalias
import LLVM2Lean.IR.Progress.AliasMd

/-!
# Traces and `mustprogress` on the LLVM machine

(docs: termination and progress, "Violations of mustprogress and willreturn")

LLVM's forward-progress guarantee on the real frames: a `mustprogress` activation must eventually
return or interact with the environment (an `extCall` or `llvm.sideeffect` event); an infinite
silent suffix in one is UB, unless the activation waits on a direct non-`mustprogress` callee that
never returns (the literal carve-out, docs: readings of LangRef, "The two readings of the
mustprogress carve-out"). A `willreturn` activation must return (or unwind): never returning, or an
`exit` or trap while it is live, is UB. The generic theory (frame-aware violations, `willreturn`,
modular rule, silent-cycle detector) is `FVM/Core/Trace/StepActivation.lean`; `UpByOne` on every
machine is `SemT.machineStep_upByOne` (`FVM/Core/Trace/Adequacy.lean`), at every oracle through
`SemM.machineStep_at` (`FVM/Core/Effects/Adequacy.lean`). Steps that count as
progress though they emit nothing (`TStep.QuietAbove`, `TStep.ActQuietDiv`) and the quiet-cycle
check (`TStep.cycleQuiet`) are FVM's `FVM/Core/Trace/StepQuietProgress.lean`.

| module | content | manual |
|---|---|---|
| `NoOverflow` | the property `NoDivSO` (termination and, under a hypothesis, no `stackOverflow`), its walk `nodivso`, and its half on `Except Outcome`: one `exNoSO_` lemma per memory operation | (docs: what LLVM2Lean takes from FVM, "Each frame step terminates"; termination and progress, "Stack budgets") |
| `Rule2` | one `NoDivSO` lemma per definition; rule 2 on the LLVM frames (`sem_total`) and no `stackOverflow` without a budget (`noSO_mstep`) as its projections; the adequacy corollaries | (docs: what LLVM2Lean takes from FVM, "Each frame step terminates"; termination and progress, "Stack budgets") |
| `Violation` | the LLVM instance: `attrAt`, `mpAt`, `wrAt`, `MPViol`, `LoopMPViol`, `WillRetViol`; the safety statement at a configuration (`HasUB`, `HaltsBad`, `SafeCallAt`, the generic `SafeRun` with LLVM's loop violation: `safeCallAt_iff`; at the default configuration `noalias` on a definition's parameters is checked exactly, `Noalias` below) and the UB reading (`mpViol_run`); the progress and total-correctness routes | (docs: termination and progress, "The safety claims"; termination and progress, "Violations of mustprogress and willreturn") |
| `Loop` | loops that owe progress, read on the machine (`llvm.loop.mustprogress`): `frameAt`, `loopAt`, `SilentIn`, the silent-cycle lemmas, the measure rules `noSilentIn_of_measure` (call-free) and `blocked_of_silentIn_measure` (with calls); the violation `LoopMPViol` is `Violation`'s | (docs: termination and progress, "Loops that owe progress") |
| `Modular` | `Contract`, `llvm_activation_ok`, `noMPViol_of_frameOK`, `llvm_callee_nonMP`, the loop measure rule `noLoopMPViol_of_measure` (with the call obligation) and `noLoopMPViol_of_measure_noCalls` | (docs: termination and progress, "The modular rule") |
| `CfgEq` | decidable equality of LLVM configurations (for the detector) | — |
| `Detect` | the detector on the LLVM machine, a function's cycle or a loop's (`detectProgress`), and its use by the interpreter (`Exec.mpAfter`) | (docs: termination and progress, "The detector") |
| `Budget` | safety within a stack budget at a configuration (`SafeCallWithinAt`: a stack overflow is bad), lifted from `SafeCallAt` and a stack bound (`safeCallWithinAt_of_safeCallAt`), or from a total contract under the budget (`safeCallWithinAt_of_triple`) | (docs: termination and progress, "Stack budgets") |
| `Noalias` | the exact `noalias` check as a change of configuration, on by default (`SemCfg.exact`; `SemCfg.relaxed` turns it off): one semantics for a module without `noalias` parameters (`sem_withNoalias`, `safeCallAt_withNoalias`); the claims without alias metadata, `SafeCallStrip` and `SafeCallWithinStrip`, and the relaxation `SafeCallRelaxed` (`SafeCallStrip.of_relaxed`, `SafeCallWithinStrip.of_relaxed`) | (docs: attributes and operand bundles, "noalias"; attributes and operand bundles, "noalias as a caller assumption") |
| `AliasMd` | the safety claim: `SafeCall` and `SafeCallWithin`, `SafeCallStrip` with the alias judgement `AAOkAt` of the module's table (`IR/AliasMd`); a table without statements adds nothing (`SafeCall.of_strip`, `SafeCall.of_relaxed`) and a refutation of `SafeCallStrip` refutes it (`SafeCall.not_of_not_strip`) | (docs: metadata, "The alias judgement"; metadata, "Alias metadata") |

**Adding a definition to the semantics: one registered lemma per definition.** The properties every
definition of the semantics must have are proved by the walker (`semwalk`,
`FVM/Core/Effects/Walk/Registry.lean`), one lemma per definition, bottom-up, each by unfolding the
definition and walking its body, then registered for the walks of the definitions above it
(`@[semwalk]`, or `attribute [semwalk]` after the lemma):

1. **Termination and no `stackOverflow`**: `noDivSO_d : NoDivSO P (d args) o` in `Rule2`, by
   `unfold d; nodivso`, below the lemmas of the definitions `d` calls. A definition that charges the
   stack budget is proved at `P := cfg.budget = none`, every other one at any `P`. A recursive
   definition is proved by induction, closing the walk's open goals with the induction hypothesis.
2. **A new memory operation** over `Except Outcome`: its `exNoSO_` lemma in `NoOverflow`, from its
   errors' classification (`Budget.MemErr`, `IR/Memory/Budget.lean`).
3. **The frames the program logic needs**: the exit state (`keeps_d : Fixes StG.atexit (d args)`,
   `Spec/Run.lean`, by `keeps`) when the definition runs in a defined function's frame, and
   relocation (`reloc_d : Reloc (d args)`, `IR/Refine/Reloc/`, by `unfold d; rwalk`) at the whole
   memory, when `sem` reaches it: `Module.reloc_call'` needs every such definition's; and the OS
   state (`keepsOs_d : Fixes StG.os (d args)`, `Spec/KeepsOs/`, by `unfold d; keepsOs`) at the
   whole memory, when `sem` reaches it and it does not write the OS state:
   `Module.call_keepsOs` needs every such definition's (a definition that writes it, a POSIX
   entry, is excluded by the call's hypothesis, `Module.noOsCalls`); and the thread's signal
   state (`keepsSig_d : Fixes StG.sig (d args)`, `Spec/KeepsSig/`, by `unfold d; keepsSig`) at the
   whole memory, when `sem` reaches it, the OS entries included, since none writes the signal
   state: `Module.call_keepsSig` needs every definition's, with no hypothesis.
4. **The concurrency bindings**, for a definition that runs in the monad: reading the oracles at
   the counters (`d_tickRead : TickRead (d args)`, `IR/Concurrency/Bind/TicksSem.lean`, by
   `tick_read_def d`) and the shape of its memory log (`d_appends : LogS S (d args)`,
   `IR/Concurrency/Bind/LogShape.lean`, by `log_def d`).

Registration reads a lemma's statement only, so the lemmas of a module elaborate in parallel. A
definition with no registered lemma is a goal the walks above it leave open, which the build
reports at the first lemma that needs it.
-/
