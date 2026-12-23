import LLVM2Lean.IR.Concurrency.Bind.LocViol
import FVM.Libraries.Memory.Binding.Safe
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# LLVM's judgements of threaded runs: the model intersected with the graph's judgements

(docs: memory model and atomic orderings, "The bindings to the memory models")

A binding judges a run by its model alone (`Binding.wholeModel`, `Binding.runModel`). LLVM's
judgements intersect it with the two judgements read off the graph of every prefix of the run
(`Bind/Live.lean`, `Bind/Nofree.lean`):
* **`llvmWhole`** is `wholeModel ⊓ llvmAddrOk ⊓ llvmNofreeOk`: the whole run consistent, address
  reuse consistent with the graph, each `nofree` verdict right;
* **`llvmRun`** is `runModel ⊓ llvmAddrOk ⊓ llvmNofreeOk`, the in-order judgement intersected the
  same way.

Each graph judgement checks every prefix, so it is prefix-closed (`Binding.everyPrefix_prefixClosed`);
so is the in-order judgement, and with it `llvmRun` (`llvmRun_prefixClosed`). The Core's
coincidences of the post-UB rules (`rules_coincide`, `rules_coincide_letterFirst`) therefore hold at
`llvmRun` (`llvmRun_rules_coincide`, `llvmRun_reportsT_coincide`). An intersected judgement accepts
fewer runs, so it reports no more UB than the model alone (`reportsJ_of_le`), and a claim of no UB
under the model alone is one under the intersection. The guessing heap logs the events both graph
judgements read (`Bind/Guess.lean`): the intersection drops the runs whose drawn addresses overlap
alive blocks or whose heap reuse lacks its acquiring read, and those whose `nofree` verdicts are
wrong.

**A parameter's clauses across threads are UB of the graph** (`Bind/XThread.lean`): no event
draws a verdict for them, so intersecting would drop the runs that violate them. LLVM's safety
judgement asks instead that no run the whole-run judgement accepts has a graph that violates one
(`NoXViol`), as a binding whose races are UB asks that no accepted run races
(`Binding.Behaves.race`).

**GlobalOpt's localization across threads is `unsupported` on the graph** (`Bind/LocViol.lean`):
LLVM 23.1.6 turns a global into a local of the one function accessing it, which two activations at
once on two threads do not share. LLVM's safety judgement asks that no localized run
(`llvmWholeLoc`: its armed reads read their window's own last store, and the model accepts it once
they are left out) has an armed read that another thread's store in a window of the same function
can reach (`NoLocUnsup`), as it asks that no run ends `unsupported`.

**UB under one reading** (`LlvmUB r`, `FVM/Libraries/Concurrency/Pool/Readings.lean`). LangRef does
not say whether an instruction whose behaviour is undefined still made the writes it logged before
its check failed, nor whether one that is UB whatever it read still made its reads. A reading
answers both (`Reading`: `wr`, `acc`), uniformly for every faulting move; under reading `r` a run
has UB when it reports a fault of kind `ub` (`ReportsJ` with `Judge.reading`) or its graph violates
a parameter's clause across threads (`llvmXViol`), both on a run `llvmWhole` accepts. `LlvmSafe`
judges each faulting move by any reading, chosen per move, so it excludes UB under every reading
(`LlvmSafe.not_llvmUB`), and is exactly their absence when no faulting move logs a memory access
(`llvmSafe_iff_of_fixed`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory

variable {O E : Type}

/-- **LLVM's whole-run judgement**: `wholeModel ⊓ llvmAddrOk ⊓ llvmNofreeOk`. -/
def llvmWhole (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : RunModel (Ev E BAcc) := fun r =>
  (llvmBinding sm race obs).wholeModel r ∧ llvmAddrOk sm race obs r ∧ llvmNofreeOk sm race obs r

/-- **LLVM's in-order judgement**: `runModel ⊓ llvmAddrOk ⊓ llvmNofreeOk`. -/
def llvmRun (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : RunModel (Ev E BAcc) := fun r =>
  (llvmBinding sm race obs).runModel r ∧ llvmAddrOk sm race obs r ∧ llvmNofreeOk sm race obs r

variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

/-- The whole-run judgement accepts only runs the model accepts as a whole. -/
theorem llvmWhole_le {r : Run (Ev E BAcc)} (h : llvmWhole sm race obs r) :
    (llvmBinding sm race obs).wholeModel r :=
  h.1

/-- The in-order judgement accepts only runs the model accepts in order. -/
theorem llvmRun_le {r : Run (Ev E BAcc)} (h : llvmRun sm race obs r) :
    (llvmBinding sm race obs).runModel r :=
  h.1

/-- **A log the in-order judgement accepts the whole-run judgement accepts** (`runModel_whole`). -/
theorem llvmRun_whole {L : List (Ev E BAcc)} (h : llvmRun sm race obs (.fin L)) :
    llvmWhole sm race obs (.fin L) :=
  ⟨Binding.runModel_whole h.1, h.2⟩

/-- **The in-order judgement is prefix-closed**: each of its three parts is. -/
theorem llvmRun_prefixClosed (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : PrefixClosed fun L => llvmRun sm race obs (.fin L) :=
  fun L L' h =>
    ⟨Binding.prefixClosed_take
      (fun L => (llvmBinding sm race obs).CG (llvmBinding sm race obs).model.toModel L) L L' h.1, llvmAddrOk_prefixClosed sm race obs L L' h.2.1,
      llvmNofreeOk_prefixClosed sm race obs L L' h.2.2⟩

section Coincide

variable {σ μ ε C R : Type}

/-- **Truncation and arbitrary continuation report the same UB under `llvmRun`**
(`rules_coincide`, the judgement being prefix-closed). -/
theorem llvmRun_rules_coincide (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (p : Prog σ μ ε E C R BAcc) (po : POrc) (k₀ : Cfg σ μ E C R) :
    PostUB.Reports (ε := ε) .stop (llvmRun sm race obs) p po k₀ ↔
      PostUB.Reports (ε := ε) .arb (llvmRun sm race obs) p po k₀ :=
  rules_coincide (llvmRun_prefixClosed sm race obs) p po k₀

/-- **Truncation, letter-first and arbitrary continuation report the same UB under `llvmRun`**
(`rules_coincide_letterFirst`). -/
theorem llvmRun_reportsT_coincide (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : E → Option O) (p : Prog σ μ ε E C R BAcc) (po : POrc)
    (k₀ : Cfg σ μ E C R) :
    (PostUB.Reports (ε := ε) .stop (llvmRun sm race obs) p po k₀ ↔
        LetterFirst.Reports (ε := ε) (llvmRun sm race obs) p po k₀) ∧
      (LetterFirst.Reports (ε := ε) (llvmRun sm race obs) p po k₀ ↔
        PostUB.Reports (ε := ε) .arb (llvmRun sm race obs) p po k₀) :=
  rules_coincide_letterFirst (llvmRun_prefixClosed sm race obs) p po k₀

end Coincide

/-! ## A smaller judgement reports less -/

section Mono

variable {σ μ ε E' C R M : Type}

/-- **A judgement that accepts fewer runs reports no more UB**, whatever the judge. -/
theorem reportsJ_of_le {J : Judge σ μ ε E' C R M} {Mdl Mdl' : RunModel (Ev E' M)}
    (hle : ∀ r, Mdl r → Mdl' r) {p : Prog σ μ ε E' C R M} {po : POrc} {k₀ : Cfg σ μ E' C R}
    (h : ReportsJ J Mdl p po k₀) : ReportsJ J Mdl' p po k₀ :=
  let ⟨L, i, f, hk, hr, hm⟩ := h; ⟨L, i, f, hk, hr, hle _ hm⟩

/-- **A judgement that accepts fewer runs has no more faults of a kind.** -/
theorem noFault_of_le {κ : ErrKind} {keep drop : Ev E' M → Bool} {Mdl Mdl' : RunModel (Ev E' M)}
    (hle : ∀ r, Mdl r → Mdl' r) {q : Prog σ μ ε E' C R M} {k₀ : Cfg σ μ E' C R}
    (h : NoFault κ keep drop Mdl' q k₀) : NoFault κ keep drop Mdl q k₀ :=
  fun po L A hr hm => h po L A hr (hle _ hm)

end Mono

/-! ## The safety judgement under LLVM's whole-run judgement -/

section Safe

variable {σ μ ε C R : Type}

/-- **No consistent run violates a parameter's clause across threads** (`llvmXViol`): the log of
every run of `q` from `k₀` with silenced threads, a faulting move's events judged as `NoFault`
judges them, that `llvmWhole` accepts has a graph on which no parameter's exact `noalias`,
`nofreeobj`, `nofree` or `captures` is violated under the model's happens-before. -/
def NoXViol (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (q : Prog σ μ ε E C R BAcc) (k₀ : Cfg σ μ E C R) : Prop :=
  ConsRF Binding.notWrite Binding.notAccess (llvmWhole sm race obs) q k₀ fun L =>
    ¬ llvmXViol sm race obs L

/-- **The event of the log entry `e` after the entries `pre`** in the binding's graph: its model
thread, and its position among that thread's labelled entries in `pre` (`poolGraph`'s numbering). -/
def llvmEidAfter (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (pre : List (Ev E BAcc)) (e : Ev E BAcc) : Eid :=
  ⟨(llvmBinding sm race obs).thr e.1, (pre.filter fun e' =>
    (llvmBinding sm race obs).thr e'.1 == (llvmBinding sm race obs).thr e.1 &&
      ((llvmBinding sm race obs).plab e'.2).isSome).length⟩

/-- **The log `L` with its armed reads left out** (`Armed` on `L`'s graph), those of a kept block
apart (`KeptRd`): each such read logged as a no-op fence (`cutAcc`), so that the model judges the
rest of the run and not the reads GlobalOpt's local answers. GlobalOpt makes no kept global local,
so the model judges its reads. -/
def llvmLocCut (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (L : List (Ev E BAcc)) : List (Ev E BAcc) :=
  L.mapIdx fun i e => match e with
    | (t, .mem a) =>
      let G := (llvmBinding sm race obs).graph L
      let r := llvmEidAfter sm race obs (L.take i) e
      if decide (Armed G r ∧ ¬ KeptRd G r) then (t, .mem (cutAcc a)) else e
    | _ => e

/-- **LLVM's judgement of the localized runs** (`Bind/LocViol.lean`): a run that ends, whose
graph is well formed, whose armed reads of blocks that are not kept read the last store of their
thread to their byte (`LocOwn`, GlobalOpt's local), and whose log with those reads left out
(`llvmLocCut`) the whole-run judgement accepts. An execution of the program GlobalOpt localizes gives one. -/
def llvmWholeLoc (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) : RunModel (Ev E BAcc)
  | .fin L => ((llvmBinding sm race obs).graph L).Wf ∧ LocOwn ((llvmBinding sm race obs).graph L) ∧
      llvmWhole sm race obs (.fin (llvmLocCut sm race obs L))
  | .inf _ => False

/-- **The graph of a log of an LLVM binding has a read GlobalOpt's localization can tell**, of a
global it may localize (`LocViolK`: not a kept block, `KeptBlk`), under the model's happens-before. -/
def llvmLocViol (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (L : List (Ev E BAcc)) : Prop :=
  LocViolK ((llvmBinding sm race obs).graph L)
    ((llvmBinding sm race obs).model.hb ((llvmBinding sm race obs).graph L))

/-- **No localized run has a read GlobalOpt's localization can tell** (`llvmLocViol`): the log of
every run of `q` from `k₀` with silenced threads, a faulting move's events judged as `NoFault`
judges them, that `llvmWholeLoc` accepts has no armed read that another thread's store in a window
of the same function can reach. A run that has one is `unsupported`: LangRef defines it, and LLVM
23.1.6's `-O2` build may read differently (`Bind/LocViol.lean`). -/
def NoLocUnsup (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (q : Prog σ μ ε E C R BAcc) (k₀ : Cfg σ μ E C R) : Prop :=
  ConsRF Binding.notWrite Binding.notAccess (llvmWholeLoc sm race obs) q k₀ fun L =>
    ¬ llvmLocViol sm race obs L

/-- **No localized run whose graph's windows of one function overlap across threads**
(`WinsApart`) and no armed atomic read of mixed own stores (`LocMixed`), under a happens-before that contains program order and is transitive on those
graphs, **has a read GlobalOpt's localization can tell** (`not_locViol_of_winsApart`). -/
theorem noLocUnsup_of_winsApart {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R}
    (h : ConsRF Binding.notWrite Binding.notAccess (llvmWholeLoc sm race obs) q k₀ fun L =>
      let G := (llvmBinding sm race obs).graph L
      let hb := (llvmBinding sm race obs).model.hb G
      (∀ a ∈ G.events, ∀ c ∈ G.events, a.tid = c.tid → a.idx < c.idx → hb a c) ∧
        (∀ a b c, hb a b → hb b c → hb a c) ∧ WinsApart G hb ∧ ¬ LocMixed G) :
    NoLocUnsup sm race obs q k₀ :=
  fun po L A hr hm => let ⟨hpo, htr, hap, hmx⟩ := h po L A hr hm
    fun hv => not_locViol_of_winsApart _ hpo htr hap hmx hv.toLocViol

/-- **The safety judgement under `llvmWhole`** (as `Binding.Safe` under `wholeModel`): at every
oracle, no run of `q` from `k₀` with silenced threads that `llvmWhole` accepts has a fault of kind
`ub`, a faulting move's writes being optional and the accesses of a move that faults with UB
whatever its oracle optional too (`ReportsJ (Judge.ubAlways notWrite notAccess p po)`), none has a
fault of kind `unsupported`, none violates a parameter's clause across threads (`NoXViol`), and no
localized run has a read GlobalOpt's localization can tell (`NoLocUnsup`, an `unsupported`
verdict). -/
def LlvmSafe (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (q : Prog σ μ ε E C R BAcc) (k₀ : Cfg σ μ E C R) : Prop :=
  (∀ po, ¬ ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess q po) (llvmWhole sm race obs) q po k₀) ∧
    NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs) q k₀ ∧
    NoXViol sm race obs q k₀ ∧ NoLocUnsup sm race obs q k₀

/-- **LLVM's UB under reading `r`** of `q` from `k₀`: at some oracle, a run with silenced threads,
each faulting move judged as `r` says (`Judge.reading r notWrite notAccess`), whose log `llvmWhole`
accepts, has a fault of kind `ub` (`ReportsJ` with `Judge.reading`) or a graph that violates a parameter's clause across
threads (`llvmXViol`, UB of the graph that `NoXViol` excludes). -/
def LlvmUB (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : E → Option O) (r : Reading) (q : Prog σ μ ε E C R BAcc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∃ po, ReportsJ (Judge.reading r Binding.notWrite Binding.notAccess q po) (llvmWhole sm race obs) q po k₀ ∨
    ∃ L A, RunJ (Judge.reading r Binding.notWrite Binding.notAccess q po) q po k₀ L A ∧
      llvmWhole sm race obs (.fin L) ∧ llvmXViol sm race obs L

/-- **The safety judgement excludes UB under every reading**: it judges each faulting move by any
reading, chosen per move (`ReportsJ.ubAlways_of_reading`, `RunJ.ubAlways_of_reading`). -/
theorem LlvmSafe.not_llvmUB {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R}
    (h : LlvmSafe sm race obs q k₀) (r : Reading) : ¬ LlvmUB sm race obs r q k₀ := by
  rintro ⟨po, hr | ⟨L, A, hr, hw, hx⟩⟩
  · exact h.1 po (ReportsJ.ubAlways_of_reading hr)
  · exact h.2.2.1 po L A (RunJ.ubAlways_of_reading hr) hw hx

/-- **When no faulting move logs a memory access, the safety judgement is the absence of UB under
every reading**, with no `unsupported` end: every reading, and the union, judges each faulting move
by its events whole (`Pool/Readings.lean`, `FaultsFixed`), and no localized run has a read
GlobalOpt's localization can tell (`NoLocUnsup`). -/
theorem llvmSafe_iff_of_fixed {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R}
    (hfix : ∀ po, FaultsFixed Binding.notWrite Binding.notAccess q po) :
    LlvmSafe sm race obs q k₀ ↔ (∀ r, ¬ LlvmUB sm race obs r q k₀) ∧
      NoFault .unsupported Binding.notWrite Binding.notAccess (llvmWhole sm race obs) q k₀ ∧
      NoLocUnsup sm race obs q k₀ := by
  refine ⟨fun h => ⟨h.not_llvmUB, h.2.1, h.2.2.2⟩, fun ⟨h, hu, hl⟩ => ⟨fun po hr => ?_, hu, ?_, hl⟩⟩
  · exact h .whole ⟨po, .inl ((reportsJ_reading_iff_of_fixed (hfix po) _).mpr
      ((reportsJ_ubAlways_iff_of_fixed (hfix po)).mp hr))⟩
  · exact fun po L A hr hw hx =>
      h .whole ⟨po, .inr ⟨L, A, RunJ.reading_of_fixed (hfix po) _ hr, hw, hx⟩⟩

/-- **Safety under the model alone, with no run violating a parameter's clause across threads and
no localized run GlobalOpt's localization can tell, is safety under `llvmWhole`**: the intersection
accepts fewer runs. -/
theorem LlvmSafe.of_safe {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R}
    (h : (llvmBinding sm race obs).Safe q k₀) (hx : NoXViol sm race obs q k₀)
    (hl : NoLocUnsup sm race obs q k₀) : LlvmSafe sm race obs q k₀ :=
  ⟨fun po hr => h.1 po (reportsJ_of_le (fun _ hm => hm.1) hr),
    noFault_of_le (fun _ hm => hm.1) h.2.1, hx, hl⟩

end Safe

end LLVM2Lean.IR
