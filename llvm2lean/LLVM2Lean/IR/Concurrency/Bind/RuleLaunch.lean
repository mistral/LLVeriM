import LLVM2Lean.IR.Concurrency.Bind.RuleRun
import LLVM2Lean.IR.Concurrency.Launch

/-!
# GPU launches under the race rule

(docs: memory model and atomic orderings, "Sampling runs under the race rule")

The executable sampler of LangRef's race rule (`ruleFix`, `Bind/RuleRun.lean`) over a GPU launch.

* **A GPU launch under the rule** (`ruleLaunchWith`): the launch's pool program (`launchProg`,
  `IR/Concurrency/Launch.lean`) over `Regioned PMem`, so the region check runs before each request
  of the poisoning heap, and the same fixpoint. Its happens-before has the host's spawns and joins
  of the launched threads and each group's barrier: every arrival at a phase happens before every
  leave of it, so a group's accesses on either side of a `__syncthreads` are ordered, and two
  groups' are not (their barriers are distinct). With no read poisoned it is the launch over the
  logging heap (`pLaunchWith`), whose data races `rulePairs` lists.

A finished silent launch is a run with silenced threads of the launch's pool program over
`Regioned PMem` (`pLaunchSilWith_done`), as `pRunSilWith_done` for `main`'s threads; what a run is
tied to is as for `ruleRun` (`Bind/RuleRun.lean`, *What a run is tied to*).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory

/-- A launch's thread controls over the poisoning heap. -/
abbrev PLCtl := LCtl (Regioned PMem)

/-- The pool's start for a launch over the poisoning heap (`launchInit`): the host alone, on the
empty memory and an empty log, the reads at `P` reading poison. The launch spawns, so an
`unordered` access is `unsupported` (`LogHeap.spawns`). `memory(...)`'s exemption keeps the
block-count test (`LogHeap.ownFrames` off), as the launch over the whole memory (`runLaunchN`): the
region check makes another thread's `alloca` or `byval` copy UB to reach (`foreignStack`,
`claimCopy`), so the test drops no UB, and a thread's own copies stay exempt. -/
def pLaunchInit (args : MG (Regioned PMem) (List Val)) (P : List PRead) :
    Cfg (StG PMem) LogSh Event PLCtl Ret :=
  launchInit (H := PMem) args
    { mem := { mem := { mem := Mem.empty, poison := P }, ownFrames := false } }

/-! ### Compiling the semantics at `Regioned PMem` in stages

As at `PMem` (`pMachMain`): the definitions below run the launched thread's step at
`Regioned PMem`, a part each, so that `pLaunchWith`, which the compiler would otherwise charge with
the whole specialisation, and each of them stay well within the heartbeat limit. They only stage
the compilation. -/

/-- Launched thread `t`'s machine step at `Regioned PMem`, at place `p`. -/
def plMachThread (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx)
    (s : MState CallTarget CallFrame Ret) :
    MG (Regioned PMem) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.launched t p; machStep cfg m t s

/-- Launched thread `t`'s step at `Regioned PMem`, at place `p` (`lstep`'s, without barriers). -/
def plThreadStep (cfg : SemCfg) (m : Module) (t : Tid) (p : GpuCtx) (c : TCtlG (Regioned PMem)) :
    MG (Regioned PMem)
      (Next (StG (Regioned PMem)) (LShared.Sh (Regioned PMem)) (TCtlG (Regioned PMem)) Ret) :=
  haveI : Who := Who.launched t p; tstepT cfg m t c

/-- **One launch of kernel `k` over the poisoning heap** (`launchProg` over `Regioned PMem`, the
region check on every content request): the kernel's arguments computed by `args`, scheduled and
answered by `po` (`launchPOrc`), the loads at `P` poisoned, at most `fuel` pool steps
(`Exec.loop` over `poolStep`, as `runLaunchN` over `Mem`). With `P` empty it is the launch over the
logging heap: every access logged, none poisoned. -/
def pLaunchWith (cfg : SemCfg) (m : Module) (k : FnId) (args : MG (Regioned PMem) (List Val))
    (po : POrc) (fuel : Nat) (P : List PRead) : PHaltC PLCtl :=
  (Exec.loop (poolStep (launchProg (H := PMem) cfg m k) po) id (fun _ _ _ => ()) fuel #[] ()
      (0, pLaunchInit args P)).1

/-- **A launch over the poisoning heap that finishes within its fuel is the pool's run** of the
launch over `Regioned PMem`, with the same events and end (as `runLaunchN_done` over `Mem`): the
races and the verdict read off it are those of a run of the launch's pool program. -/
theorem pLaunchWith_done (cfg : SemCfg) (m : Module) (k : FnId)
    (args : MG (Regioned PMem) (List Val)) (po : POrc) (fuel : Nat) (P : List PRead)
    {out : Array (Ev Event LogEv)} {y : PPOutC PLCtl}
    (h : pLaunchWith cfg m k args po fuel P = .done out y) :
    Concurrency.run (launchProg (H := PMem) cfg m k) po (pLaunchInit args P) = .ret out.toList y := by
  unfold pLaunchWith at h
  generalize hl : Exec.loop (poolStep (launchProg (H := PMem) cfg m k) po) id (fun _ _ _ => ()) fuel
    #[] () (0, pLaunchInit args P) = r at h
  obtain ⟨h₁, ⟨⟩⟩ := r
  subst h
  obtain ⟨t, ht, hi⟩ := Exec.loop_done _ _ _ fuel #[] () (0, pLaunchInit args P) out y () hl
  simp only [List.nil_append] at ht
  rw [ht]
  exact hi

/-- **One silent launch of kernel `k` over the poisoning heap** (`LetterFirst.step` over `launchProg`): as
`pLaunchWith`, a thread silenced at its UB and the others going on (`pRunSilWith`). -/
def pLaunchSilWith (cfg : SemCfg) (m : Module) (k : FnId) (args : MG (Regioned PMem) (List Val))
    (po : POrc) (fuel ext : Nat) (P : List PRead) : SHaltG LogSh PMem PLCtl :=
  (Exec.loop (LetterFirst.step (launchProg (H := PMem) cfg m k) po (some ext)) id (fun _ _ _ => ()) fuel #[] ()
      (LetterFirst.State.init (pLaunchInit args P))).1

/-- **A silent launch that finishes within its fuel** is a run with silenced threads of the
launch's pool program over `Regioned PMem`, from the start that holds the poisoned reads `P`
(`LetterFirst.End.Inv`, as `pRunSilWith_done`). -/
theorem pLaunchSilWith_done (cfg : SemCfg) (m : Module) (k : FnId)
    (args : MG (Regioned PMem) (List Val)) (po : POrc) (fuel ext : Nat) (P : List PRead)
    {out : Array (Ev Event LogEv)} {e : LetterFirst.End (StG PMem) LogSh Outcome Event PLCtl Ret}
    (h : pLaunchSilWith cfg m k args po fuel ext P = .done out e) :
    e.Inv (launchProg (H := PMem) cfg m k) po (pLaunchInit args P) out.toList :=
  LetterFirst.run_sound _ _ _ (silLoop_done _ _ _ _ fuel h)

/-- **The silent launch with its moves' spans** (`silSpanTap`): `pLaunchSilWith`'s run
(`pLaunchSilSpansWith_fst`) and each thread's latest move, so that the rule's fixpoint runs under
each reading of a faulting move that logged an access (`ruleFixReadings`). -/
def pLaunchSilSpansWith (cfg : SemCfg) (m : Module) (k : FnId)
    (args : MG (Regioned PMem) (List Val)) (po : POrc) (fuel ext : Nat) (P : List PRead) :
    SHaltG LogSh PMem PLCtl × MoveSpans :=
  Exec.loop (LetterFirst.step (launchProg (H := PMem) cfg m k) po (some ext)) id (silSpanTap po) fuel #[] []
    (LetterFirst.State.init (pLaunchInit args P))

theorem pLaunchSilSpansWith_fst (cfg : SemCfg) (m : Module) (k : FnId)
    (args : MG (Regioned PMem) (List Val)) (po : POrc) (fuel ext : Nat) (P : List PRead) :
    (pLaunchSilSpansWith cfg m k args po fuel ext P).1 = pLaunchSilWith cfg m k args po fuel ext P :=
  loop_fst_tap _ _ _ _ _ _ _ _

/-- **A launch of kernel `k` under the rule** (`ruleFixReadings` over the silent launches
`pLaunchSilWith`, with their faulting moves' spans, `pLaunchSilSpansWith`):
the launch's racing reads poisoned until they are its racing reads. Happens-before is the rule's (`ruleAccs`), with
the launch's own edges: the host's spawns and joins of the launched threads, and each group's
barrier, whose arrivals of a phase happen before its leaves (`HbRun.step`). A barrier orders only
its group: two groups' accesses are ordered by atomics alone. -/
def ruleLaunchWith (cfg : SemCfg) (m : Module) (k : FnId) (args : MG (Regioned PMem) (List Val))
    (po : POrc) (fuel : Nat := 200000) (rounds : Nat := 6) (ext : Nat := ruleExtension) :
    RuleResC PLCtl :=
  ruleFixReadings (fun P =>
    let (h, sp) := pLaunchSilSpansWith cfg m k args po fuel ext P
    h.rrunSpans sp) rounds

end LLVM2Lean.IR
