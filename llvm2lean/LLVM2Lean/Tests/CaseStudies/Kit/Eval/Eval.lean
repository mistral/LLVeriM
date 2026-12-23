import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.Rule2
import LLVM2Lean.IR.Progress.AliasMd

/-!
# UB presence by evaluation

A proved bug of the kind *UB presence*, by running the interpreter in the kernel: the fuelled
driver (`Exec.run`, `Exec.loop`) is closed and computable, so `decide +kernel` evaluates a run of a
concrete module at the zero oracle, and the adequacy lemmas carry its end to the semantics.

* `ubWhy`: the UB reason a finished driver run ended with, if any.
* `runAt_ub_of_ubWhy`: a driver run of `f` ending in UB is the reference run `IR.runAt` ending in
  that UB (`Exec.runAt_of_done`).
* `driveCall`, `hasUB_of_ubWhy`, `not_safeCallAt_of_ubWhy`: the machine from a call above an empty
  stack, the configuration `SafeCallAt` judges; a run of it ending in UB is `HasUB` at that oracle,
  so the facade `SafeCallAt` fails (`TStep.halts_of_run` after `Exec.loop_done`).
* `endP`, `halts_of_endP`: the same for any end a decidable test accepts (a poison result).
* `initState`: the state module initialisation builds at an oracle (`initModule`), a start state
  with nothing active for `driveCall`.
-/

namespace CaseStudies.Kit.Eval

open LLVM2Lean FVM LLVM2Lean.IR

/-- The UB reason a finished driver run ended with, if any. -/
def ubWhy {X O : Type} : Exec.Halt Event X MEnd × O → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

theorem ubWhy_eq {X O : Type} {x : Exec.Halt Event X MEnd × O} {why : String}
    (h : ubWhy x = some why) : ∃ out s o', x = (.done out (.error (.ub why), s), o') := by
  unfold ubWhy at h
  split at h
  · cases h; exact ⟨_, _, _, rfl⟩
  · cases h

/-- **A driver run of `f` that ends in UB is the reference run ending in that UB**
(`Exec.runAt_of_done`). -/
theorem runAt_ub_of_ubWhy {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {o : Orc}
    {fuel : Nat} {why : String}
    (h : ubWhy (Exec.run cfg m (Exec.callSetup m f args) o (fun _ _ _ => ()) fuel ()) = some why) :
    ∃ l s, runAt cfg m f args o = .ret l (.error (.ub why), s) := by
  obtain ⟨out, s, o', hx⟩ := ubWhy_eq h
  exact ⟨out.toList, s, Exec.runAt_of_done cfg m f args o _ fuel () o' out _ hx⟩

/-- The machine from the call `c` above an empty stack in state `s`, at oracle `o`, at most `fuel`
steps, run by the main thread: the configuration `SafeCallAt` judges. -/
def driveCall (cfg : SemCfg) (m : Module) (c : CallTarget) (s : St) (o : Orc) (fuel : Nat) :
    Exec.Halt Event MCfg MEnd × Unit :=
  haveI : Who := Who.main
  Exec.loop (SemM.cstep (mstep (sem cfg m)) o) id (fun _ _ _ => ()) fuel #[] () (.call c [], s)

/-- **A run of `driveCall` that ends in UB is `HasUB`** at that oracle (rule 2's adequacy:
`llvm_runM_run_eq`, `SemM.run_iter`, then `TStep.halts_of_run`). -/
theorem hasUB_of_ubWhy {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {why : String} (rd : Excuse) (h : ubWhy (driveCall cfg m c s o fuel) = some why) :
    haveI : Who := Who.main; HasUB cfg m o rd (.call c [], s) := by
  obtain ⟨out, s', o', hx⟩ := ubWhy_eq h
  obtain ⟨t, -, hi⟩ := Exec.loop_done _ _ _ _ _ _ _ _ _ _ hx
  have hr : (haveI : Who := Who.main; SemM.machineStep (sem cfg m) o).run (.call c [], s) =
      .ret t (.error (.ub why), s') := by
    rw [← llvm_runM_run_eq, runM, SemM.run_iter]; exact hi
  exact .inl ⟨t, why, s', TStep.halts_of_run _ _ _ _ hr⟩

/-- **The facade fails**: a run of `driveCall` that ends in UB refutes `SafeCallAt` from that
state. -/
theorem not_safeCallAt_of_ubWhy {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {why : String} (h : ubWhy (driveCall cfg m c s o fuel) = some why) :
    haveI : Who := Who.main; ¬ SafeCallAt cfg m c s :=
  fun hs => (hs o).1 (hasUB_of_ubWhy .direct h)

/-- Whether a driver run finished with an end that `p` accepts. -/
def endP {X O : Type} (p : MEnd → Bool) : Exec.Halt Event X MEnd × O → Bool
  | (.done _ y, _) => p y
  | _ => false

/-- **A run of `driveCall` that finished with an end `p` accepts is a halting machine run** with
that end. -/
theorem halts_of_endP {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} {p : MEnd → Bool} (h : endP p (driveCall cfg m c s o fuel) = true) :
    ∃ t y, p y = true ∧
      (haveI : Who := Who.main; SemM.machineStep (sem cfg m) o).Halts (.call c [], s) t y := by
  unfold endP at h
  split at h
  · rename_i out y o' hx
    obtain ⟨t, -, hi⟩ := Exec.loop_done _ _ _ _ _ _ _ _ _ _ hx
    refine ⟨t, y, h, TStep.halts_of_run _ _ _ _ ?_⟩
    rw [← llvm_runM_run_eq, runM, SemM.run_iter]; exact hi
  · cases h

/-- The state module initialisation (`initModule`) builds from the initial state at oracle `o`, run
by the main thread; `St.init` if it fails. -/
def initState (m : Module) (o : Orc := Orc.zero) : St :=
  haveI : Who := Who.main
  match (initModule m).run o St.init with
  | .ret _ (.ok _, s) => s
  | _ => St.init

end CaseStudies.Kit.Eval
