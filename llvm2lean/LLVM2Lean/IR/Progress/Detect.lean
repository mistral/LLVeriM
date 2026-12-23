import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.CfgEq

/-!
# The `mustprogress` detector on the LLVM machine (docs: termination and progress, "The detector")

The generic detector (`TStep.detect`, `detect_sound`, `actSilentDiv_of_cycle`) is in
`FVM/Core/Trace/StepActivation.lean`: a configuration that recurs after a silent cycle never going
below its depth, in an activation that owes progress, is a violation under both readings.

* `detectMP`, `detectMP_sound`: the detector on `SemM.machineStep (sem cfg m) o`, comparing
  configurations by `Progress/CfgEq.lean`'s decidable equality, with the quiet check: no state of
  the cycle takes a step that counts as progress without an event under any reading
  (`progAt .transitive`: an atomic access or a fence; `TStep.cycleQuiet`,
  `FVM/Core/Trace/StepQuietProgress.lean`).
* **The loop case** (`loopCycleOK`, `loopCycleOK_sound`): on the cycle found, the activation at the
  cycle's shallowest depth stays, at every state of the cycle, in one loop that owes progress
  (`Module.mpLoop`, LangRef `llvm.loop.mustprogress`). Every callee called inside the cycle
  returns, so nothing excuses the loop: a loop violation (`LoopMPViol`).
* `detectProgressAt rq`, `detectProgressAt_sound`: one Brent search, then the function's check,
  then the loop's, each with the quiet check under reading `rq` (`progAt rq`): a hit is a
  `mustprogress` violation under `rq`, a function's or a loop's. `detectProgress` is it at
  `.transitive`, a violation under every reading (`detectProgress_sound`); at `.direct` a hit
  that `detectProgress` misses is a cycle whose only progress is an atomic access or a fence that
  not every reading counts, a run the readings do not decide.
* `Exec.mpAfter`, `Exec.mpAfter_sound`: the interpreter's hook. When the fuelled driver runs out of
  fuel (a `timeout`), search a silent cycle from its last configuration (`detectProgress`); a hit
  means a `mustprogress` violation under the interpreter's configuration (whose caps only select
  or remove behaviours), so the verdict is `ub`. Searching only after a timeout keeps the normal
  path free of configuration comparisons. `Exec.mpAfterU`, `Exec.mpAfterU_sound`: on a miss, the
  same search at `.direct` (`detectProgressAt`); a hit is a violation under the reading with more
  UB, which `SafeCallAt` excludes, and the verdict is `unsupported`.

A function hit is preferred to a loop hit on the same cycle; both are `ub`, with the same message
in the interpreter. Incomplete by design: a silent divergence that repeats no configuration
within the search's bound (`while (1) i++` on an `i64` counter, a growing stack) stays `timeout`,
and so does a silent cycle through an environment frame that reads an answer: the configuration
holds the oracle counters, which the answer advances, even at the zero oracle. A violation blamed
on an activation below the cycle (the literal reading's `mp → mp → non-mp spin`, where the
spinning frame itself owes nothing) is not seen, because the detector only judges the activation
at the cycle's lowest depth. `willreturn` violations are not searched for.
-/

namespace LLVM2Lean
open FVM

/-! ## The LLVM machine -/

namespace IR

/-- **The `mustprogress` detector of the LLVM machine**, from configuration `x`, searching at most
`fuel` silent steps. -/
def detectMP [Who] (cfg : SemCfg) (m : Module) (o : Orc) (x : MCfg) (fuel : Nat) :
    Option (Nat × Nat) :=
  (TStep.detect (SemM.machineStep (sem cfg m) o) cfgDepth (mpAt m) x fuel).bind fun (lead, n) =>
    if TStep.cycleQuiet (SemM.machineStep (sem cfg m) o) cfgDepth (progAt .transitive m) x lead n then
      some (lead, n)
    else none

section
variable {w : Who}

/-- **A detector hit is a `mustprogress` violation** of every run that reaches `x`. -/
theorem detectMP_sound {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse} {x₀ x : MCfg}
    {t : List Event} {fuel : Nat} {w : Nat × Nat} (hreach : (SemM.machineStep (sem cfg m) o).Star x₀ t x)
    (h : detectMP cfg m o x fuel = some w) : MPViol cfg m o rd x₀ := by
  unfold detectMP at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨lead, n⟩, hd, h⟩ := h
  split at h
  · rename_i hq
    exact (TStep.actQuietDiv_of_cycleOK hreach (TStep.detect_cycleOK hd) hq).anti
      fun _ hs => progAt_transitive hs
  · cases h

end

/-! ### The loop case -/

/-- The owing headers of the activation at depth `k` of `x`: those of its function, when it is a
frame of a defined function. -/
def headersAt (m : Module) (k : Nat) (x : MCfg) : List Label :=
  match frameAt k x.1 with
  | some (.fn fr) => m.mpHeaders fr.fn
  | _ => []

/-- The function of the activation at depth `k` of `x`, when it is a frame of a defined
function. -/
def fnAt (k : Nat) (x : MCfg) : Option FnId :=
  match frameAt k x.1 with
  | some (.fn fr) => some fr.fn
  | _ => none

/-- **The re-check of a loop hit under reading `rq`**: `lead` silent steps from `x` reach a
configuration `y` whose activation at `y`'s own depth stays, for `n > 0` silent steps above that
depth that come back to `y`, inside the loop of one of its function's owing headers
(`inLoopFrameR`, the loop computed once; under `.direct` an open header's too), with no step that
counts as progress under `rq` (`progAt`). -/
def loopCycleOK [Who] (rq : Excuse) (cfg : SemCfg) (m : Module) (o : Orc) (x : MCfg)
    (lead n : Nat) : Bool :=
  match TStep.silentAbove? (SemM.machineStep (sem cfg m) o) cfgDepth 0 lead x with
  | some y =>
    match fnAt (cfgDepth y) y with
    | some f =>
      0 < n && (m.mpHeaders f ++ (if rq == .direct then m.openHeaders f else [])).any fun h =>
        silentWhile? (SemM.machineStep (sem cfg m) o) cfgDepth
          (fun z => inLoopFrameR rq m f h (cfgDepth y) z && !progAt rq m z) (cfgDepth y) n
          y == some y
    | none => false
  | none => false

/-- **The loop detector**: Brent's search from `x`; on the cycle found, `loopCycleOK` at the first
shallowest configuration. `some (lead, n)` is a proof certificate of a loop violation
(`detectLoopMP_sound`). -/
def detectLoopMP [Who] (cfg : SemCfg) (m : Module) (o : Orc) (x : MCfg) (fuel : Nat) :
    Option (Nat × Nat) :=
  let st := SemM.machineStep (sem cfg m) o
  (TStep.brent st x fuel).bind fun (i, n) =>
    let cyc := TStep.silentStates st n ((TStep.silentAbove? st cfgDepth 0 i x).getD x)
    let d := (cyc.map cfgDepth).foldl min (cyc.headD x |> cfgDepth)
    let j := cyc.findIdx fun s => cfgDepth s == d
    if loopCycleOK .transitive cfg m o x (i + j) n then some (i + j, n) else none

/-- **The progress detector under reading `rq`**: Brent's search from `x`; on the cycle found, the
function's check (`TStep.cycleOK` at the first shallowest configuration that owes progress, as
`TStep.detect`, with the quiet check `TStep.cycleQuiet` under `progAt rq`), then the loop's
(`loopCycleOK rq` at the first shallowest configuration). `some (lead, n)` is a proof certificate
of a violation under `rq`, a function's or a loop's (`detectProgressAt_sound`). -/
def detectProgressAt [Who] (rq : Excuse) (cfg : SemCfg) (m : Module) (o : Orc) (x : MCfg)
    (fuel : Nat) : Option (Nat × Nat) :=
  let st := SemM.machineStep (sem cfg m) o
  (TStep.brent st x fuel).bind fun (i, n) =>
    let cyc := TStep.silentStates st n ((TStep.silentAbove? st cfgDepth 0 i x).getD x)
    let d := (cyc.map cfgDepth).foldl min (cyc.headD x |> cfgDepth)
    let j := cyc.findIdx fun s => cfgDepth s == d && mpAt m (cfgDepth s) s
    if TStep.cycleOK st cfgDepth (mpAt m) x (i + j) n &&
        TStep.cycleQuiet st cfgDepth (progAt rq m) x (i + j) n then some (i + j, n) else
    let j := cyc.findIdx fun s => cfgDepth s == d
    if loopCycleOK rq cfg m o x (i + j) n then some (i + j, n) else none

/-- **The progress detector** (`detectProgressAt` at `.transitive`): a hit is a violation under
every reading (`detectProgress_sound`). -/
def detectProgress [Who] (cfg : SemCfg) (m : Module) (o : Orc) (x : MCfg) (fuel : Nat) :
    Option (Nat × Nat) :=
  detectProgressAt .transitive cfg m o x fuel

section
variable {w : Who}

/-- **A loop hit's re-check under `rq` is a loop violation under `rq`** of every run that reaches
`x`. -/
theorem loopCycleOK_sound {cfg : SemCfg} {m : Module} {o : Orc} {rq : Excuse} {x₀ x : MCfg}
    {t : List Event} {lead n : Nat} (hreach : (SemM.machineStep (sem cfg m) o).Star x₀ t x)
    (h : loopCycleOK rq cfg m o x lead n = true) : LoopMPViol cfg m o rq x₀ := by
  unfold loopCycleOK at h
  split at h
  · rename_i y hy
    split at h
    · rename_i f _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨hn, hd, -, hcyc⟩ := h
      have hsil := silentIn_of_cycle hn hcyc
      have hab := (silentWhile?_spec hcyc).1
      refine ⟨hd, cfgDepth y, t ++ [], y, hreach.trans (TStep.star_of_silentAbove? hy),
        Nat.le_refl _, hsil.mono fun z hz => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
          exact ⟨loopAtR_of_inLoopFrameR hz.1, hz.2⟩,
        not_blocked_of_cycle hn hab⟩
    · cases h
  · cases h

/-- **A hit of the loop detector is a loop violation** of every run that reaches `x`, under both
carve-out readings. -/
theorem detectLoopMP_sound {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse} {x₀ x : MCfg}
    {t : List Event} {fuel : Nat} {w : Nat × Nat}
    (hreach : (SemM.machineStep (sem cfg m) o).Star x₀ t x)
    (h : detectLoopMP cfg m o x fuel = some w) : LoopMPViol cfg m o rd x₀ := by
  unfold detectLoopMP at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨i, n⟩, -, h⟩ := h
  split at h
  · rename_i hok
    exact (loopCycleOK_sound hreach hok).ofTransitive
  · cases h

/-- **A hit of the progress detector under `rq` is a `mustprogress` violation under `rq`**, a
function's or a loop's, of every run that reaches `x`. -/
theorem detectProgressAt_sound {cfg : SemCfg} {m : Module} {o : Orc} {rq : Excuse}
    {x₀ x : MCfg} {t : List Event} {fuel : Nat} {w : Nat × Nat}
    (hreach : (SemM.machineStep (sem cfg m) o).Star x₀ t x)
    (h : detectProgressAt rq cfg m o x fuel = some w) :
    MPViol cfg m o rq x₀ ∨ LoopMPViol cfg m o rq x₀ := by
  unfold detectProgressAt at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨i, n⟩, -, h⟩ := h
  split at h
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    exact .inl (TStep.actQuietDiv_of_cycleOK hreach hok.1 hok.2)
  · split at h
    · rename_i hok
      exact .inr (loopCycleOK_sound hreach hok)
    · cases h

/-- **A hit of the progress detector is a `mustprogress` violation**, a function's or a loop's, of
every run that reaches `x`, under every reading. -/
theorem detectProgress_sound {cfg : SemCfg} {m : Module} {o : Orc} {rd : Excuse} {x₀ x : MCfg}
    {t : List Event} {fuel : Nat} {w : Nat × Nat}
    (hreach : (SemM.machineStep (sem cfg m) o).Star x₀ t x)
    (h : detectProgress cfg m o x fuel = some w) :
    MPViol cfg m o rd x₀ ∨ LoopMPViol cfg m o rd x₀ :=
  (detectProgressAt_sound hreach h).imp MPViol.ofTransitive LoopMPViol.ofTransitive

end

/-- The machine's step sequence is the driver's step read as a `TStep`, at the main thread, which
the driver runs. -/
theorem machineStep_eq_toTStep (cfg : SemCfg) (m : Module) (o : Orc) :
    haveI : Who := Who.main
    SemM.machineStep (sem cfg m) o = toTStep (machineT cfg m o) :=
  (congrArg toTStep (SemM.cstep_mstep_at _ o)).symm

namespace Exec

variable {O : Type}

/-- **The interpreter's `mustprogress` verdict**: when a run ran out of fuel, search a silent cycle
from its last configuration (at most `fuel` steps, `detectProgress`), as the main thread, whose
run it was. A hit turns the `timeout` into `ub`. -/
def mpAfter (cfg : SemCfg) (m : Module) (o : Orc) (fuel : Nat) :
    Halt Event MCfg MEnd → Option (Nat × Nat)
  | .outOfFuel _ x => haveI : Who := Who.main; detectProgress cfg m o x fuel
  | _ => none

/-- **Soundness of the interpreter's verdict**: a run of `Exec.run` that ran out of fuel and on
which the detector hits has a `mustprogress` violation, a function's or a loop's, from the
configuration its setup produced, under both carve-out readings. -/
theorem mpAfter_sound {cfg : SemCfg} {m : Module} {setup : M CallTarget} {o : Orc}
    {tap : O → MCfg → List Event → O} {fuel cfuel : Nat} {o₀ o' : O} {h : Halt Event MCfg MEnd}
    {w : Nat × Nat} {rd : Excuse} (hrun : run cfg m setup o tap fuel o₀ = (h, o'))
    (hd : mpAfter cfg m o cfuel h = some w) :
    ∃ l c s, (setup.run o St.init : T Event _) = .ret l (.ok c, s) ∧
      (haveI : Who := Who.main;
        MPViol cfg m o rd (.call c rootStack, s) ∨ LoopMPViol cfg m o rd (.call c rootStack, s)) := by
  cases h with
  | done | stuck => cases hd
  | outOfFuel evs x =>
    simp only [run, FVM.Exec.runCall] at hrun
    split at hrun
    · rename_i l c s hsetup
      obtain ⟨t, -, hstar⟩ := loop_outOfFuel _ _ _ _ _ _ _ _ _ _ hrun
      exact ⟨l, c, s, hsetup,
        detectProgress_sound (by rw [machineStep_eq_toTStep]; exact hstar) hd⟩
    · cases hrun
    · cases hrun

/-- **The interpreter's verdict on a run the readings do not decide**: when a run ran out of fuel
and `mpAfter` found nothing, search again at the reading with more UB (`detectProgressAt
.direct`), as the main thread. A hit is a silent cycle whose only steps that may count as
progress are atomic accesses or fences that not every reading counts (`progAt`), or one that stays
in a loop whose latches disagree on its loop identifier (`Module.openHeaders`): the verdict is
`unsupported`. -/
def mpAfterU (cfg : SemCfg) (m : Module) (o : Orc) (fuel : Nat) :
    Halt Event MCfg MEnd → Option (Nat × Nat)
  | .outOfFuel _ x => haveI : Who := Who.main; detectProgressAt .direct cfg m o x fuel
  | _ => none

/-- **What the `unsupported` verdict claims**: a run of `Exec.run` that ran out of fuel and on which
`mpAfterU` hits has a violation under the reading with more UB, which `SafeCallAt` excludes. -/
theorem mpAfterU_sound {cfg : SemCfg} {m : Module} {setup : M CallTarget} {o : Orc}
    {tap : O → MCfg → List Event → O} {fuel cfuel : Nat} {o₀ o' : O} {h : Halt Event MCfg MEnd}
    {w : Nat × Nat} (hrun : run cfg m setup o tap fuel o₀ = (h, o'))
    (hd : mpAfterU cfg m o cfuel h = some w) :
    ∃ l c s, (setup.run o St.init : T Event _) = .ret l (.ok c, s) ∧
      (haveI : Who := Who.main;
        MPViol cfg m o .direct (.call c rootStack, s) ∨
          LoopMPViol cfg m o .direct (.call c rootStack, s)) := by
  cases h with
  | done | stuck => cases hd
  | outOfFuel evs x =>
    simp only [run, FVM.Exec.runCall] at hrun
    split at hrun
    · rename_i l c s hsetup
      obtain ⟨t, -, hstar⟩ := loop_outOfFuel _ _ _ _ _ _ _ _ _ _ hrun
      exact ⟨l, c, s, hsetup,
        detectProgressAt_sound (by rw [machineStep_eq_toTStep]; exact hstar) hd⟩
    · cases hrun
    · cases hrun

end Exec

end IR

end LLVM2Lean
