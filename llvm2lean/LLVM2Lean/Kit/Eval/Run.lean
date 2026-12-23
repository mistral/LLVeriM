import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.Rule2
import LLVM2Lean.IR.Progress.Detect
import LLVM2Lean.IR.Progress.AliasMd
import LLVM2Lean.ProofKit.Eval.Run

/-!
# Runs of a concrete module, evaluated in the kernel

What a prover gets: claims about one run of a concrete module, at one oracle, that the kernel
proves by running the interpreter (`llvm_eval`, `LLVM2Lean/Kit/Eval/Tactic.lean`, closes them in one
line). The fuelled driver (`Exec.loop` over the machine step) is closed and computable; the lemmas
here carry what a finished run computed to the semantics' judgements.

* `driveCall`: the machine from a call above an empty stack at one oracle, the configuration
  `SafeCallAt` and `HasUB` judge; `initState`: the state module initialisation builds.
* Tests of a finished run, as `Bool`s the kernel computes: `ubWhy`, `isUB`, `endP`, `retP`,
  `endCode` (how it ended, for diagnostics).
* Adequacy: `hasUB_of_isUB`, `not_safeCallAt_of_isUB`, `not_forall_safeCallAt_of_eval` (the safety
  facade refuted: not every state with nothing active makes the call safe, by the run from the state
  initialisation builds; `not_forall_safeCall_of_eval` and `not_safeCall_of_eval` for the safety
  claim `SafeCall`, at every alias table), `halts_of_endP`, `returns_of_retP`, `returns_eq_of_eval`,
  `runAt_ub_of_ubWhy` (the big-step run `runAt`); `mpHit`, `mpViol_of_mpHit`, `loopHit`,
  `loopMPViol_of_loopHit`, `not_safeCallAt_of_eval`: a run out of fuel in a silent cycle that owes
  progress, a function's or a loop's (the two halves of the interpreter's `mpAfter` verdict,
  `detectMP_sound`, `detectLoopMP_sound`).

The driver, `endP`, `retP` and the adequacy of a finished run are the generic ones of
`LLVM2Lean/ProofKit/Eval/Run.lean` (over any frame semantics whose primitives never diverge at any
oracle, `FrameSem.PrimsNoDivAll`) at LLVM's semantics
`sem cfg m` (`sem_total`); this module keeps their LLVM names and shapes, and what reads LLVM's
types: the start state, the UB reason, the progress verdict and the big-step run `runAt`.

Credit: the case studies' `LLVM2Lean/Tests/CaseStudies/Kit/Eval/Eval.lean` (the driver, `ubWhy`, `endP`, `initState`
and their adequacy proofs, copied so that the library does not import `CaseStudies`); the `Bool`
form `isUB` (no reason to state), `retP` and `endCode` are this module's own.

Memory: `Mem.contents` is a tree map (`Mem.Contents`, a `Std.ExtTreeMap`), so the kernel
evaluates placement, stores, loads, C string reads (`printf`, `puts`, `strlen`) and the progress
detector's comparison of two memories (`LLVM2Lean/Tests/CaseStudies/Eval/Memory.lean`,
`LLVM2Lean/Tests/Kit/Eval/Tactic.lean`). A run stuck elsewhere (an opaque constant, a free variable) is
named by `llvm_eval`'s message.
-/

namespace LLVMKit.Eval

open LLVM2Lean FVM LLVM2Lean.IR

/-! ## The driver and the start state -/

/-- The machine from the call `c` above an empty stack in state `s`, at oracle `o`, at most `fuel`
steps, run by the main thread: the configuration `SafeCallAt` judges (`ProofKit.Eval.driveCall`
at `sem cfg m`). -/
def driveCall (cfg : SemCfg) (m : Module) (c : CallTarget) (s : St) (o : Orc) (fuel : Nat) :
    Exec.Halt Event MCfg MEnd × Unit :=
  haveI : Who := Who.main
  ProofKit.Eval.driveCall (sem cfg m) c s o fuel

/-- The state module initialisation (`initModule`) builds from the initial state at oracle `o`, run
by the main thread; `St.init` if it fails. -/
def initState (m : Module) (o : Orc := Orc.zero) : St :=
  haveI : Who := Who.main
  match (initModule m).run o St.init with
  | .ret _ (.ok _, s) => s
  | _ => St.init

/-! ## Tests of a finished run -/

/-- The UB reason a finished driver run ended with, if any. -/
def ubWhy {X O : Type} : Exec.Halt Event X MEnd × O → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

/-- Whether a driver run finished in UB, whatever the reason. -/
def isUB {X O : Type} (x : Exec.Halt Event X MEnd × O) : Bool := (ubWhy x).isSome

/-- Whether a driver run finished with an end that `p` accepts (`ProofKit.Eval.endP`). -/
def endP {X O : Type} (p : MEnd → Bool) : Exec.Halt Event X MEnd × O → Bool :=
  ProofKit.Eval.endP p

/-- Whether a driver run finished returning a value that `p` accepts (`ProofKit.Eval.retP`, a
return and not an unwinding). -/
def retP {X O : Type} (p : Val → Bool) : Exec.Halt Event X MEnd × O → Bool :=
  ProofKit.Eval.retP fun
    | .ret v => p v
    | _ => false

/-- How a driver run ended, as a code for diagnostics: `0` UB, `1` a return, `2` an unwinding,
`3` another outcome (`unsupported`, `oom`, ...), `4` out of fuel, `5` a diverging step. -/
def endCode {X O : Type} : Exec.Halt Event X MEnd × O → Nat
  | (.done _ (.error (.ub _), _), _) => 0
  | (.done _ (.ok (.ret _), _), _) => 1
  | (.done _ (.ok (.unwind _), _), _) => 2
  | (.done _ (.error _, _), _) => 3
  | (.outOfFuel _ _, _) => 4
  | (.stuck _, _) => 5

theorem ubWhy_eq {X O : Type} {x : Exec.Halt Event X MEnd × O} {why : String}
    (h : ubWhy x = some why) : ∃ out s o', x = (.done out (.error (.ub why), s), o') := by
  unfold ubWhy at h
  split at h
  · cases h; exact ⟨_, _, _, rfl⟩
  · cases h

theorem ubWhy_of_isUB {X O : Type} {x : Exec.Halt Event X MEnd × O} (h : isUB x = true) :
    ∃ why, ubWhy x = some why :=
  Option.isSome_iff_exists.mp h

/-! ## Adequacy -/

/-- **A run of `driveCall` that ends in UB is `HasUB`** at that oracle (rule 2's adequacy,
`ProofKit.Eval.halts_of_done` at `sem_total`). -/
theorem hasUB_of_ubWhy {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {why : String} (rd : Excuse) (h : ubWhy (driveCall cfg m c s o fuel) = some why) :
    haveI : Who := Who.main; HasUB cfg m o rd (.call c [], s) := by
  obtain ⟨out, s', o', hx⟩ := ubWhy_eq h
  obtain ⟨t, ht⟩ := haveI : Who := Who.main; ProofKit.Eval.halts_of_done (sem_total cfg m) hx
  exact .inl ⟨t, why, s', ht⟩

/-- **A run that ends in UB, whatever the reason, is `HasUB`** at that oracle. -/
theorem hasUB_of_isUB {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {rd : Excuse} (h : isUB (driveCall cfg m c s o fuel) = true) :
    haveI : Who := Who.main; HasUB cfg m o rd (.call c [], s) :=
  have ⟨_, hw⟩ := ubWhy_of_isUB h
  hasUB_of_ubWhy rd hw

/-- **The facade fails**: a run of `driveCall` that ends in UB refutes `SafeCallAt` from that
state. -/
theorem not_safeCallAt_of_isUB {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} (h : isUB (driveCall cfg m c s o fuel) = true) :
    haveI : Who := Who.main; ¬ SafeCallAt cfg m c s :=
  fun hs => (hs o).1 (hasUB_of_isUB h)

/-- **Not every state with nothing active makes the facade hold**: if the state initialisation
builds has nothing active and the run of `c` from it ends in UB, then not every state with nothing
active makes `c` safe; the statement does not record that run or which state fails. -/
theorem not_forall_safeCallAt_of_eval {cfg : SemCfg} {m : Module} {c : CallTarget} {o : Orc}
    {fuel : Nat} (h₁ : (initState m o).active.isEmpty = true)
    (h₂ : isUB (driveCall cfg m c (initState m o) o fuel) = true) :
    ¬ ∀ s₀ : St, s₀.active = [] → haveI : Who := Who.main; SafeCallAt cfg m c s₀ :=
  fun hs => not_safeCallAt_of_isUB h₂ (hs _ (List.isEmpty_iff.mp h₁))

/-- **A run of `driveCall` that finished with an end `p` accepts is a halting machine run** with
that end (`ProofKit.Eval.halts_of_endP` at `sem_total`). -/
theorem halts_of_endP {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {p : MEnd → Bool} (h : endP p (driveCall cfg m c s o fuel) = true) :
    ∃ t y, p y = true ∧
      (haveI : Who := Who.main; SemM.machineStep (sem cfg m) o).Halts (.call c [], s) t y :=
  haveI : Who := Who.main
  ProofKit.Eval.halts_of_endP (sem_total cfg m) h

/-- **A run of `driveCall` that returned a value `p` accepts is a machine run halting with that
return.** -/
theorem returns_of_retP {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {p : Val → Bool} (h : retP p (driveCall cfg m c s o fuel) = true) :
    ∃ t v s', p v = true ∧
      (haveI : Who := Who.main; SemM.machineStep (sem cfg m) o).Halts (.call c [], s) t
        (.ok (.ret v), s') := by
  obtain ⟨t, r, s', hy, hh⟩ :=
    haveI : Who := Who.main; ProofKit.Eval.returns_of_retP (sem_total cfg m) h
  cases r with
  | ret v => exact ⟨t, v, s', hy, hh⟩
  | unwind e => simp at hy

/-- **A run of `driveCall` that returned `v` is a machine run halting with that return.** -/
theorem returns_eq_of_eval {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {v : Val} (h : retP (fun v' => decide (v' = v)) (driveCall cfg m c s o fuel) = true) :
    ∃ t s', (haveI : Who := Who.main; SemM.machineStep (sem cfg m) o).Halts (.call c [], s) t
      (.ok (.ret v), s') := by
  obtain ⟨t, v', s', hv, hh⟩ := returns_of_retP h
  cases of_decide_eq_true hv
  exact ⟨t, s', hh⟩

/-- **The `mustprogress` verdict after a run** (as the interpreter's `mpAfter`): if the run ran out
of fuel, the progress detector (`detectMP`, at most `dfuel` steps) finds a silent cycle of an
activation that owes progress from where it stopped. -/
def mpHit {O : Type} (cfg : SemCfg) (m : Module) (o : Orc) (dfuel : Nat) :
    Exec.Halt Event MCfg MEnd × O → Bool
  | (.outOfFuel _ x, _) => haveI : Who := Who.main; (detectMP cfg m o x dfuel).isSome
  | _ => false

/-- **A detector hit after a run of `driveCall` is a `mustprogress` violation** of the call
(`Exec.loop_outOfFuel`, `detectMP_sound`). -/
theorem mpViol_of_mpHit {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel dfuel : Nat} {rd : Excuse}
    (h : mpHit cfg m o dfuel (driveCall cfg m c s o fuel) = true) :
    haveI : Who := Who.main; MPViol cfg m o rd (.call c [], s) := by
  unfold mpHit at h
  split at h
  · rename_i evs x o' hx
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, -, hstar⟩ := FVM.Exec.loop_outOfFuel _ _ _ _ _ _ _ _ _ _ hx
    exact detectMP_sound (by rw [machineStep_eq_toTStep]; exact hstar) hw
  · cases h

/-- **The loop verdict after a run** (the loop half of the interpreter's `mpAfter`): if the run ran
out of fuel, the loop detector (`detectLoopMP`, at most `dfuel` steps) finds a silent cycle that
stays in a loop that owes progress from where it stopped. -/
def loopHit {O : Type} (cfg : SemCfg) (m : Module) (o : Orc) (dfuel : Nat) :
    Exec.Halt Event MCfg MEnd × O → Bool
  | (.outOfFuel _ x, _) => haveI : Who := Who.main; (detectLoopMP cfg m o x dfuel).isSome
  | _ => false

/-- **A loop hit after a run of `driveCall` is a loop violation** of the call
(`Exec.loop_outOfFuel`, `detectLoopMP_sound`). -/
theorem loopMPViol_of_loopHit {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel dfuel : Nat} {rd : Excuse}
    (h : loopHit cfg m o dfuel (driveCall cfg m c s o fuel) = true) :
    haveI : Who := Who.main; LoopMPViol cfg m o rd (.call c [], s) := by
  unfold loopHit at h
  split at h
  · rename_i evs x o' hx
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, -, hstar⟩ := FVM.Exec.loop_outOfFuel _ _ _ _ _ _ _ _ _ _ hx
    exact detectLoopMP_sound (by rw [machineStep_eq_toTStep]; exact hstar) hw
  · cases h

/-- **The facade fails** when the run of `driveCall` ends in UB, or runs out of fuel in a silent
cycle that owes progress, a function's (`mpHit`) or a loop's (`loopHit`). -/
theorem not_safeCallAt_of_eval {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel dfuel : Nat}
    (h : (isUB (driveCall cfg m c s o fuel) || mpHit cfg m o dfuel (driveCall cfg m c s o fuel) ||
      loopHit cfg m o dfuel (driveCall cfg m c s o fuel)) = true) :
    haveI : Who := Who.main; ¬ SafeCallAt cfg m c s := by
  intro hs
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact (hs o).1 (hasUB_of_isUB h)
  · exact (hs o).1 (.inr (.inl (mpViol_of_mpHit h)))
  · exact (hs o).1 (.inr (.inr (.inl (loopMPViol_of_loopHit h))))

/-- **The safety claim fails**, at every alias table (`SafeCall`, `SafeCall.not_of_not_strip`),
when the run of `driveCall` at the default configuration ends in UB, or runs out of fuel in a
silent cycle that owes progress (`not_safeCallAt_of_eval` at `{}`). -/
theorem not_safeCall_of_eval {m : Module} {T : AATable} {c : CallTarget} {s : St} {sh₀ : AAState}
    {o : Orc} {fuel dfuel : Nat}
    (h : (isUB (driveCall {} m c s o fuel) || mpHit {} m o dfuel (driveCall {} m c s o fuel) ||
      loopHit {} m o dfuel (driveCall {} m c s o fuel)) = true) :
    haveI : Who := Who.main; ¬ SafeCall m T c s sh₀ :=
  letI : Who := Who.main
  fun hs => not_safeCallAt_of_eval h hs.strip

/-- **Not every state with nothing active makes the safety claim hold**, at every alias table:
`not_forall_safeCallAt_of_eval` at `{}`. -/
theorem not_forall_safeCall_of_eval {m : Module} {T : AATable} {c : CallTarget} {o : Orc}
    {fuel : Nat} (h₁ : (initState m o).active.isEmpty = true)
    (h₂ : isUB (driveCall {} m c (initState m o) o fuel) = true) :
    ¬ ∀ s₀ : St, s₀.active = [] → haveI : Who := Who.main; SafeCall m T c s₀ :=
  letI : Who := Who.main
  fun hs => not_safeCallAt_of_isUB h₂ (hs _ (List.isEmpty_iff.mp h₁)).strip

/-- **A driver run of `f` that ends in UB is the big-step run `runAt` ending in that UB**
(`Exec.runAt_of_done`). -/
theorem runAt_ub_of_ubWhy {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {o : Orc}
    {fuel : Nat} {why : String}
    (h : ubWhy (Exec.run cfg m (Exec.callSetup m f args) o (fun _ _ _ => ()) fuel ()) = some why) :
    ∃ l s, runAt cfg m f args o = .ret l (.error (.ub why), s) := by
  obtain ⟨out, s, o', hx⟩ := ubWhy_eq h
  exact ⟨out.toList, s, Exec.runAt_of_done cfg m f args o _ fuel () o' out _ hx⟩

end LLVMKit.Eval
