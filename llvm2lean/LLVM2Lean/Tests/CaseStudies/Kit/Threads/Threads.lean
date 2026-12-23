import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Concurrency.Bind.LogShape
import LLVM2Lean.IR.Concurrency.Bind.Poison

/-!
# Threaded modules: the chain's links over any module, and the judgements the library lacks

* **The chain's links over a module `m` and an entry call** (`SeqProof`, `Realizes`, `DrfSc`,
  `Sim`, `SimUnsupported`): `LLVM2Lean/Tests/IR/Concurrency/EndToEnd.lean`'s links (`SeqProof`,
  `CjRealizes`, `CjDrfSc`, `CjSim`, `CjSimUnsupported`) with `cjMod`, `0` and `[]` as parameters,
  so a case study names them for its own module; `consRF_of_links` (race freedom of the consistent
  runs, `cj_consRF`'s proof) and `safeThreads_of_links` (`cj_safe`'s, through
  `Module.safeThreads_of_chain_guarded`).
* **Judgements over the SC pool** (`tprog`, the whole memory, the interpreter's semantics), which
  the library does not state: a schedule that reaches UB (`Module.ReachesUBSC`), the exit codes of
  the runs that end (`Module.ExitsWithSC`), deadlock freedom (`Module.DeadlockFreeSC`: no reachable
  configuration where no thread can move with the main thread not finished). Over the guessing
  heap a blocked thread may always wake (`Bind/Guess.lean`, "Wake-up conditions always hold"), so a
  deadlocked run is an infinite run and `Module.SafeThreads` judges none: deadlock is stated over
  the SC pool, whose wake-up conditions read the memory.
* **UB reported by LLVM's judgement** (`Module.ReportsUB`): a report at some redrawable choice
  function (`Pick.Redraw`, the ones the judgement ranges over), which refutes `Module.SafeThreads`
  (`not_safeThreads_of_reportsUB`) but, unlike `¬ SafeThreads`, is not implied by an `unsupported` end (`printf` over the guessing heap). It is a report of the union of
  the readings of what a faulting move keeps, one per move, not the exact verdict: UB under every
  reading is `Module.ThreadsUB` (`IR/Concurrency/Safety.lean`), which a report under every reading
  at one choice function gives (`threadsUB_of_reportsEvery`; from one evaluated run,
  `Kit.Refute.threadsUB_of_runN_step`), and which implies a report here when no reading's UB is a
  parameter's clause across threads (`reportsUB_of_threadsUB`).
* **Adequacy of a scheduled run** (`reachesUBSC_of_runN`, `not_deadlockFreeSC_of_runN`,
  `exit_of_runN`): a bounded pool run (`runN`) that ends so is a witness, through `runN_sound`.
  The run's equation itself is not provable today: the kernel does not reduce `runN` of a parsed
  threaded module past the first steps of a child thread (`dangling_retval`: 9 pool steps reduce,
  10 do not), so the case studies check the runs by `#guard` (compiled evaluation).
* **Evaluators for `#guard`** (`scEnd`, `gEnd`, `rnd`).
-/

namespace CaseStudies.Kit.Threads

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.Memory FVM.Memory.MemModel

/-! ## The chain's links over a module -/

section Chain

variable {O : Type} (m : Module) (f : FnId) (args : List Val)
  (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O) (obs : Event → Option O)
  {σ' μ' ε' E' C' R' : Type} {Blk Cell Info Γ : Type} {Op : Type → Type} {Err' : Type}
  [MemModel μ' Blk ByteLoc Cell Info Γ Op Err']
  (p : Prog σ' μ' ε' E' C' R' (Concurrency.Access ByteLoc Byte ByteMode))
  (k₀' : Cfg σ' μ' E' C' R') (obs' : E' → Option O) (src : Sourceless)
  (RF : List (Ev Event BAcc) → Prop)

/-- **`SeqProof`** (EndToEnd's link of that name, which does not depend on the module): a `PSpec`
of the sequential program `p` with the guard discipline, its error assertion `kindQE`, its
invariant at the start at every oracle, its atomic accesses in one class of modes, no reuse. -/
def SeqProof : Prop :=
  ∃ (X : Type) (sp : PSpec p X) (tp : SEAssn Blk ByteLoc Cell Info ε' σ' E'),
    (∀ i x v c, sp.QE i x v c = kindQE p.kind tp) ∧ (∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀') ∧
    (∃ (Sh : ByteLoc → Prop) (gd : ByteLoc → ByteLoc), sp.Guarded Sh gd) ∧
    (∃ ms : ByteLoc → ByteMode → Prop,
      (∀ l md md', ms l md → ms l md' → ModeClass.apart md md' = false) ∧ sp.AtomIn ms) ∧
    ∀ po, NoReuse p po k₀'

/-- **`Realizes`** (EndToEnd's `CjRealizes` over `m`): `p`'s runs realize every SC execution of
the label functions of the logs the judgement judges at `pick`. -/
def Realizes (pick : Pick) : Prop :=
  ScRealized p k₀' obs' ((llvmBinding sm race obs).LogLabs (m.threadLogs sm race obs {} f args pick))
    src

/-- **`DrfSc`** (EndToEnd's `CjDrfSc` over `m`): DRF-SC for the binding's model over the judged
logs. -/
def DrfSc (pick : Pick) : Prop :=
  (llvmBinding sm race obs).DrfSc (m.threadLogs sm race obs {} f args pick) src
    (fun H => H.RaceFreeA RC11.rs20) RF

/-- **`Sim`** (EndToEnd's `CjSim` over `m`): the guessing heap's consistent race-free runs that
report UB are matched by `p`'s. -/
def Sim (pick : Pick) : Prop :=
  SimUB Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} m) (gThreadsInit pick (entrySetup m f args) m.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **`SimUnsupported`** (EndToEnd's `CjSimUnsupported` over `m`): the guessing heap's consistent
race-free runs that end `unsupported` are matched by `p`'s. With `SeqProof` (`p` has no such run)
it says the guessing heap has none: false for a module whose consistent runs reach `printf`. -/
def SimUnsupported (pick : Pick) : Prop :=
  SimFault .unsupported Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel RF
    (tprogG (H := GMem pick) {} m) (gThreadsInit pick (entrySetup m f args) m.spawns)
    (fun _ => true) (fun _ => true) (fun _ => True) p k₀'

/-- **`NoXLink`** (EndToEnd's `CjNoXViol` over `m`): no consistent run of the guessing heap's
program violates a parameter's clause across threads (`NoXViol`, `Bind/XThread.lean`). -/
def NoXLink (pick : Pick) : Prop :=
  NoXViol sm race obs (tprogG (H := GMem pick) {} m) (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **`NoLocLink`**: no localized run of the guessing heap's program has a read GlobalOpt's
localization can tell (`NoLocUnsup`, `Bind/LocViol.lean`). `noLocUnsup_of_winsApart` gives it when
no two windows of one function overlap across threads. -/
def NoLocLink (pick : Pick) : Prop :=
  NoLocUnsup sm race obs (tprogG (H := GMem pick) {} m) (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **A consistent run that ends `unsupported`** at `pick`: a run of the guessing heap's program
with silenced threads, accepted by LLVM's whole-run judgement (`llvmWhole`: consistent as a whole
under the binding, and accepted by the graph's judgements of address reuse and `nofree`), with a
fault of kind `unsupported` (`printf` over the guessing heap, `wholeMem_gmem`). -/
def UnsupportedRun (pick : Pick) : Prop :=
  ∃ po L A, RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} m) po) (tprogG (H := GMem pick) {} m) po
      (gThreadsInit pick (entrySetup m f args) m.spawns) L A ∧
    llvmWhole sm race obs (.fin L) ∧
    ∃ x ∈ A, x.2.kind (tprogG (H := GMem pick) {} m).kind
      (tprogG (H := GMem pick) {} m).poolKinds = .unsupported

variable {m f args sm race obs p k₀' obs' src RF}

/-- **The consistent runs are race-free** (`cj_consRF`'s proof over `m`): from `SeqProof`,
`Realizes` and `DrfSc` at `pick`. -/
theorem consRF_of_links (hp : SeqProof p k₀') (pick : Pick)
    (hreal : Realizes m f args sm race obs p k₀' obs' src pick)
    (hdrf : DrfSc m f args sm race obs src RF pick) :
    ConsRF Binding.notWrite Binding.notAccess (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) {} m) (gThreadsInit pick (entrySetup m f args) m.spawns) RF :=
  let ⟨_, sp, _, _, h₀, ⟨_, _, hG⟩, ⟨_, hms, hA⟩, hNR⟩ := hp
  Binding.consRF_of_drfSc hdrf (sp.scRaceFreeA_modes hG hms hA h₀ hNR obs' rs20_chain hreal)

/-- **The chain** (`cj_safe`'s proof over `m`): the module conditions, `SeqProof`, and at every
redrawable choice function (`Pick.Redraw`, the ones the claim ranges over) `Realizes`, `DrfSc`,
`Sim`, `SimUnsupported`, `NoXLink` and `NoLocLink`. -/
theorem safeThreads_of_links {T : AATable} (hT : T.noTags = true)
    (hfl : m.noForeignLimits = true) (hpd : m.noProgressDuties = true)
    (hp : SeqProof p k₀')
    (hreal : ∀ pick, Pick.Redraw pick → Realizes m f args sm race obs p k₀' obs' src pick)
    (hdrf : ∀ pick, Pick.Redraw pick → DrfSc m f args sm race obs src RF pick)
    (hsim : ∀ pick, Pick.Redraw pick → Sim m f args sm race obs p k₀' RF pick)
    (hsimU : ∀ pick, Pick.Redraw pick → SimUnsupported m f args sm race obs p k₀' RF pick)
    (hx : ∀ pick, Pick.Redraw pick → NoXLink m f args sm race obs pick)
    (hloc : ∀ pick, Pick.Redraw pick → NoLocLink m f args sm race obs pick)
    (hrule : ∀ l l' k, race.err l l' = some k → k.allowed = true := by intro _ _ _ h; cases h) :
    m.SafeThreads T sm race obs {} f args :=
  let ⟨_, sp, _, hQE, h₀, ⟨_, _, hG⟩, ⟨_, hms, hA⟩, hNR⟩ := hp
  Module.safeThreads_of_chain_guarded (keep' := fun _ => true) (drop' := fun _ => true)
    (Mdl' := fun _ => True) hT hfl hpd sp hQE h₀ hG hms hA hNR rs20_chain hreal hdrf hsim hsimU hx
    hloc hrule

/-- **Such a run refutes the judgement** (its second conjunct, `NoFault .unsupported`), at a
redrawable `pick` (`Pick.Redraw`), the ones the judgement ranges over. -/
theorem not_safeThreads_of_unsupportedRun {T : AATable} {pick : Pick} (hpk : Pick.Redraw pick)
    (h : UnsupportedRun m f args sm race obs pick) : ¬ m.SafeThreads T sm race obs {} f args :=
  fun hs => let ⟨po, L, A, hr, hm, x, hx, hk⟩ := h; (hs.2.2.2 pick hpk).2.1 po L A hr hm x hx hk

/-- **Such a run makes the chain's links inconsistent**: `SeqProof` gives `p` no `unsupported`
end, so `SimUnsupported` with the race freedom of the consistent runs (`Realizes`, `DrfSc`)
gives the guessing heap's program none under the model alone, and the run, which LLVM's judgement
accepts, the model accepts too (`llvmWhole_le`). A theorem of the chain whose module has such a
run holds vacuously. -/
theorem links_refuted (hp : SeqProof p k₀') {pick : Pick}
    (hreal : Realizes m f args sm race obs p k₀' obs' src pick)
    (hdrf : DrfSc m f args sm race obs src RF pick)
    (hsimU : SimUnsupported m f args sm race obs p k₀' RF pick)
    (hrun : UnsupportedRun m f args sm race obs pick) : False := by
  have hrf := consRF_of_links hp pick hreal hdrf
  obtain ⟨_, sp, _, hQE, h₀, -⟩ := hp
  have hno := NoFault.of_sim (sp.noFault hQE h₀ (κ := .unsupported) rfl _ _ _) hsimU hrf
  obtain ⟨po, L, A, hr, hm, x, hx, hk⟩ := hrun
  exact hno po L A hr (llvmWhole_le hm) x hx hk

end Chain

/-! ## UB reported by LLVM's judgement -/

/-- **LLVM's judgement reports UB** for `m`'s call of `f` with `args`: at some redrawable choice
function (`Pick.Redraw`, the ones the judgement ranges over) and oracle, a run over the guessing
heap with silenced threads that LLVM's whole-run judgement accepts (`llvmWhole`) has a fault of kind `ub` (`ReportsJ (Judge.ubAlways notWrite notAccess p po)`, the
first conjunct of `LlvmSafe`). -/
def ReportsUB {O : Type} (m : Module) (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (f : FnId) (args : List Val) : Prop :=
  ∃ pick : Pick, Pick.Redraw pick ∧ ∃ po : POrc,
    ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} m) po)
      (llvmWhole sm race obs) (tprogG (H := GMem pick) {} m) po
      (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **UB under every reading by a fault is reported** (`Module.ThreadsUB`, its reading that keeps
everything): unless that reading's UB is a parameter's clause across threads (`llvmXViol`) at a
redrawable pick (`Pick.Redraw`, the ones `Module.ThreadsUB` names), its report is one of the
union. -/
theorem reportsUB_of_threadsUB {O : Type} {m : Module} {sm : SplitModel ByteMode ByteLoc Byte O}
    {race : LlvmRule O} {obs : Event → Option O} {f : FnId} {args : List Val}
    (h : m.ThreadsUB sm race obs {} f args)
    (hx : ∀ pick : Pick, Pick.Redraw pick → ∀ po L A,
      RunJ (Judge.reading .whole Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) {} m) po) (tprogG (H := GMem pick) {} m) po
        (gThreadsInit pick (entrySetup m f args) m.spawns) L A →
      llvmWhole sm race obs (.fin L) → ¬ llvmXViol sm race obs L) :
    ReportsUB m sm race obs f args := by
  obtain ⟨pick, hpk, po, hr | ⟨L, A, hr, hw, hv⟩⟩ := h.2 .whole
  · exact ⟨pick, hpk, po, ReportsJ.ubAlways_of_reading hr⟩
  · exact absurd hv (hx pick hpk po L A hr hw)

theorem not_safeThreads_of_reportsUB {O : Type} {m : Module} {T : AATable}
    {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : Event → Option O}
    {f : FnId} {args : List Val} (h : ReportsUB m sm race obs f args) :
    ¬ m.SafeThreads T sm race obs {} f args :=
  fun hs => let ⟨pick, hpk, po, hr⟩ := h; (hs.2.2.2 pick hpk).1 po hr

/-! ## Judgements over the SC pool -/

/-- The SC pool's start: the main thread about to set the module up and call `f` with `args`. -/
def scStart (m : Module) (f : FnId) (args : List Val) : Cfg St Heap Event TCtl Ret :=
  haveI : Who := Who.main
  threadsInit (entrySetup m f args)

/-- **A schedule reaches UB** over the SC pool: a reachable configuration where a thread's move
faults with kind `ub`. -/
def ReachesUBSC (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) : Prop :=
  ∃ (po : POrc) (l : List (Ev Event Empty)) (k : Cfg St Heap Event TCtl Ret) (i : Tid)
    (l' : List (Ev Event Empty)) (e : Fault Outcome) (k' : Cfg St Heap Event TCtl Ret),
    Reach (tprog cfg m) po (scStart m f args) l k ∧ MoveFault (tprog cfg m) po k i l' e k' ∧
      e.kind (tprog cfg m).kind (tprog cfg m).poolKinds = .ub

/-- **Every exit of the process has a code in `Q`**, over the SC pool, in every schedule. -/
def ExitsWithSC (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val)
    (Q : BitVec 32 → Prop) : Prop :=
  ∀ (po : POrc) (l : List (Ev Event Empty)) (k : Cfg St Heap Event TCtl Ret) (i : Tid)
    (l' : List (Ev Event Empty)) (c : BitVec 32) (k' : Cfg St Heap Event TCtl Ret),
    Reach (tprog cfg m) po (scStart m f args) l k →
      MoveFault (tprog cfg m) po k i l' (.err (.exit c)) k' → Q c

/-- **Deadlock freedom over the SC pool**: in every schedule, a reachable configuration where no
thread can move (`readyList = []`, the interpreter's `deadlock` stop) has the main thread finished.
In a module that spawns the main thread's return is an `exit` fault (`threadEnd`), never a
finished status, so there it says that no reachable configuration has no thread that can move. -/
def DeadlockFreeSC (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) : Prop :=
  ∀ (po : POrc) (l : List (Ev Event Empty)) (k : Cfg St Heap Event TCtl Ret),
    Reach (tprog cfg m) po (scStart m f args) l k → k.readyList = [] →
      ∃ th v, k.get .root = some th ∧ th.status = .done v

/-! ## Adequacy of a scheduled run -/

theorem reachesUBSC_of_runN {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {po : POrc}
    {n : Nat} {l : List (Ev Event Empty)} {i : Tid} {e : Fault Outcome}
    {k' : Cfg St Heap Event TCtl Ret}
    (h : runN (tprog cfg m) po n (0, scStart m f args) = .ret l (.inr (.error (i, e), k')))
    (hk : e.kind (tprog cfg m).kind (tprog cfg m).poolKinds = .ub) : ReachesUBSC cfg m f args :=
  let ⟨k, l₁, l₂, hr, he, _⟩ := runN_sound _ _ _ _ _ _ _ h
  ⟨po, l₁, k, i, l₂, e, k', hr, he, hk⟩

theorem not_deadlockFreeSC_of_runN {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val}
    {po : POrc} {n : Nat} {l : List (Ev Event Empty)} {k : Cfg St Heap Event TCtl Ret}
    (h : runN (tprog cfg m) po n (0, scStart m f args) = .ret l (.inr (.ok (), k)))
    (hroot : ∀ th v, k.get .root = some th → th.status ≠ .done v) :
    ¬ DeadlockFreeSC cfg m f args := fun hd =>
  let ⟨hr, hready⟩ := runN_sound _ _ _ _ _ _ _ h
  let ⟨th, v, hth, hst⟩ := hd po _ k (by simpa using hr) hready
  hroot th v hth hst

/-! ## Evaluators for `#guard` -/

/-- How a pool run ended. -/
def descr : Except (Tid × Fault Outcome) Unit → String
  | .error (i, .err (.exit c)) => s!"exit {c.toNat} by {i.enc}"
  | .error (i, .err (.ub w)) => s!"ub in {i.enc}: {w}"
  | .error (i, .err (.unsupported w)) => s!"unsupported in {i.enc}: {w}"
  | .error (i, .err _) => s!"other error in {i.enc}"
  | .error (i, .join t _) => s!"join fault {i.enc} {t.enc}"
  | .error (i, .bar b _) => s!"barrier fault {i.enc} {b.enc}"
  | .ok () => "stop"

/-- The end of the SC pool's run of `f` within `n` pool steps under schedule `sch`, every thread's
oracle zero. -/
def scEnd (m : Module) (f : FnId) (sch : Nat → Nat) (n : Nat) : String :=
  match runN (tprog {} m) ⟨fun _ => Orc.zero, sch⟩ n (0, scStart m f []) with
  | .ret _ (.inr (r, _)) => descr r
  | .ret _ (.inl (j, _)) => s!"running at {j}"
  | .div _ => "div"

/-! The compiler specialises the thread step at `GMem pick` once, and charges it to the first
definition that runs there, against that definition's heartbeats. The definitions below take
it a part each (they only stage the compilation), so that each definition here stays well
within the limit. -/

/-- The machine step at `GMem pick`, as the main thread (compilation staged). -/
def gMachMain (pick : Pick) (cfg : SemCfg) (m : Module) (s : MState CallTarget CallFrame Ret) :
    MG (GMem pick) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main; mstep (sem cfg m) s

/-- The sequential step at `GMem pick` (compilation staged). -/
def gSeqStep (pick : Pick) (cfg : SemCfg) (m : Module) (c : TCtlG (GMem pick)) :
    MG (GMem pick) (TCtlG (GMem pick) ⊕ Ret) :=
  haveI : Who := Who.main; sstep cfg m c

/-- Thread `t`'s machine step at `GMem pick` (compilation staged). -/
def gMachThread (pick : Pick) (cfg : SemCfg) (m : Module) (t : Tid)
    (s : MState CallTarget CallFrame Ret) :
    MG (GMem pick) (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.ofTid t; machStep cfg m t s

/-- The same over the guessing heap at `pick`, with the number of memory events logged. -/
def gEnd (pick : Pick) (m : Module) (f : FnId) (sch : Nat → Nat) (n : Nat) : String :=
  match runN (tprogG (H := GMem pick) {} m) ⟨fun _ => Orc.zero, sch⟩ n
      (0, gThreadsInit pick (entrySetup m f []) m.spawns) with
  | .ret l (.inr (r, _)) =>
    descr r ++ s!", {(l.filter fun e => e.2 matches .mem _).length} memory events"
  | .ret _ (.inl (j, _)) => s!"running at {j}"
  | .div _ => "div"

/-- A pseudo-random schedule, seed `s`. -/
def rnd (s n : Nat) : Nat := ((n + 1) * 2654435761 + s * 40503 + (n * s) * 977) / 13 % 7

end CaseStudies.Kit.Threads
