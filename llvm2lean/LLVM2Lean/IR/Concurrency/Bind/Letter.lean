import LLVM2Lean.IR.Concurrency.Bind.Lawful
import LLVM2Lean.IR.Concurrency.Bind.LetterU

/-!
# LLVM's runs judged letter-first

(docs: memory model and atomic orderings, "What follows undefined behaviour")

The race rule judges whole runs, and LLVM's threads run over the guessing heap (`tprogG` at `GMem
pick`, `IR/Concurrency/Bind/Guess.lean`), whose logs the LLVM bindings judge (`Binding.wholeModel`
of `llvmBinding`). What follows a thread's UB is judged letter-first: the thread stops, the others
go on (`LetterFirst.Reports`, `FVM/Libraries/Concurrency/Pool/LetterFirst.lean`). Over the guessing
heap a faulting step logs events before its error: the reads of a content request that then fails,
and the writes of a step that then fails. A call's return frees its `byval` copies (their end bytes)
before its result's checks, and before a later argument's `returned` check (`callResult`). A call's
arguments write nothing before their checks: the write pass runs once every argument is checked
(`evalCallArgs`) and makes the copies and the store-backs in turn, a store-back its read, then its
write (`gStoreBack`); there only a later copy's placement can still fail (`oom`, `unsupported`).

**LangRef's letter** is LLVM's reference after UB: a
thread whose operation is UB makes no move after it, the others go on, and the operation "does not
execute at all" (`LangRef c46feed:5484-5488`): what it would have written is no "(defined) write"
(`:4123-4126`), and what it read is no "(defined) read operation" unless its fault depends on it.
LLVM's reading of it is the Core's judgement with each faulting operation unexecuted
(`Judge.unexec`, `FVM/Libraries/Concurrency/Pool/LetterFirst.lean`), with `keep` =
`Binding.notWrite` (the operation's writes and updates removed, its reads kept) and `drop` =
`Binding.notAccess` (every access removed, for a move that is UB whatever its oracle). The Core's
rule asks the judgement to report no less UB than the language's reference; that these filters meet
it, with LangRef as the reference, is argued, not proved: LangRef has no formal semantics.

* **LLVM's safety judgement** is `ReportsJ (Judge.ubAlways notWrite notAccess p po)
  (llvmBinding sm race obs).wholeModel p po k₀` at `p = tprogG (H := GMem pick) cfg m`, through
  `Binding.Safe` and the facade
  `Module.SafeThreads` (`IR/Concurrency/Safety.lean`). A faulting move's writes and updates may be
  dropped, its reads stay (`Binding.notWrite`), and a move that faults whatever its oracle
  (`UBAlways`: whatever values its reads take, it is UB) may have every access dropped
  (`Binding.notAccess`). It reports all that LangRef's letter reports (`llvm_letter_toU`), the
  reads of class 1 removed, and a claim of UB-freedom under it is one under
  `ReportsJ (Judge.keep notWrite)` and under letter-first (`llvm_no_ub_u`). It needs no run-side
  proof for class 1: the letter drops a faulting move's reads only when the move is UB whatever its
  oracle (`Judge.unexec` with `drop` = `notAccess`), and `Judge.ubAlways` drops them for those
  moves with nothing asked of the run.
  Over the guessing heap a load, a `byval` read, a copy and a read-modify-write that the records
  refuse throw one error whatever `pick` returns (`IR/Concurrency/Bind/LetterU.lean`), and a move
  of every program at a non-volatile load, `cmpxchg` or `atomicrmw` the records refuse, its
  operands locals or constants (`OpdAt`) and, for the last two, no live activation of the thread
  tracking accesses (`Act.quiet`), is UB whatever its
  oracle (`IR/Concurrency/Bind/UBAlways.lean`: `tprogG_load_ubAlways`, `tprogG_cmpxchg_ubAlways`,
  `tprogG_atomicrmw_ubAlways`; an access only the exemption of another thread's stack block could
  allow is `unsupported` only at the step's end, after that UB). A move is also shown UB whatever its oracle by evaluating it with
  the oracle a variable (`ubAlways_of_ubMove`; the tests do it for a null load, an out-of-bounds
  load, and a partly out-of-bounds load whose in-bounds byte another thread writes,
  `LLVM2Lean/Tests/IR/Concurrency/Bind/Letter.lean`).
* **The weaker judgement `ReportsJ (Judge.keep notWrite)`** keeps every faulting move's reads. The
  facade may be weakened to it once LLVM proves that it covers the letter
  (`ReportsJ (Judge.unexec notWrite notAccess p po)` within `ReportsJ (Judge.keep notWrite)`: open,
  *Where class 1 stays open*). It reports all that letter-first reports (`llvm_reportsTK`) and all
  that the letter with every faulting move's reads kept reports
  (`ReportsJ (Judge.unexec notWrite notWrite p po)`, `llvm_letter_toK`); a claim of UB-freedom under
  it is one under letter-first (`llvm_no_ub_t`).
* **The model's part of keeping those reads** (class 1 of the note, §3.1): when the letter's log
  `L₁ ++ L₂` is consistent as a whole under SC or RC11, every request of the silenced thread `t`
  has a choice whose accesses, inserted where its faulting move logged them, keep it consistent
  (`llvmSC_wcons_insert`, `llvmRC11_wcons_insert`, from `llvm_wcons_insert` for a model extensible
  by groups): each read takes the coherence-maximal write of its byte in the letter's graph, or
  poison where no write is, and names its key (`exists_group`), the accesses being sinks of every
  relation of the model at the end of a thread no event joins (`Binding.wcons_insert_group`).

**Where class 1 stays open.**
* **Under `ReportsJ (Judge.keep notWrite)`** (the reads kept), that a run gives the
  faulting reads the model's choices: the choice function must give them (`pick q n log` at some
  answer `n`; `pickSC` reads the log's last writes, `lastByte`, whatever `n`), and the rest of the
  run must stay a run when the faulting thread's oracle changes at that answer (the other
  threads' later moves read the log through `pick`, which sees the faulting reads' choices, so
  their choices may change: a simulation of `tprogG`'s steps over logs that differ in one read's
  choices is not built).
* **Under `ReportsJ (Judge.ubAlways notWrite notAccess p po)`**, the same obligation for the moves
  whose fault depends on something they
  draw (`¬ UBAlways`: a value read, a weak `cmpxchg`'s spurious failure, an address), whose reads
  it keeps.
* **`UBAlways` of a move at a call is shown per program**: a `byval` argument whose source the
  records refuse is UB from every state that keeps them (`checkAbi_byval_fails`), but the call's
  frame step around it (the callee, and the earlier arguments' check pass) is not characterised; nor are the memory intrinsics' copies (the request's part
  is proved, `gAccess_copy_run_error`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

variable {E O : Type}

/-! ## The safety judgement -/

section Judgement
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : Event → Option O} {pick : Pick} {cfg : SemCfg} {m : Module} {po : POrc}
  {k₀ : Cfg (StG (GMem pick)) (GSh) Event (TCtlG (GMem pick)) Ret}

/-- **`ReportsJ (Judge.keep notWrite)` reports all that letter-first reports**: a faulting step's
writes optional (`Binding.reports_keep_whole`). -/
theorem llvm_reportsTK
    (h : LetterFirst.Reports (llvmBinding sm race obs).wholeModel (tprogG (H := GMem pick) cfg m) po k₀) :
    ReportsJ (Judge.keep Binding.notWrite) (llvmBinding sm race obs).wholeModel (tprogG (H := GMem pick) cfg m)
      po k₀ :=
  Binding.reports_keep_whole h

/-- **And all that LangRef's letter reports with every faulting move's writes removed and its
reads kept**: the letter read as `ReportsJ (Judge.unexec notWrite notWrite p po)`, related to
`ReportsJ (Judge.keep notWrite)` by `ReportsJ.keep_of_unexec`. -/
theorem llvm_letter_toK
    (h : ReportsJ (Judge.unexec Binding.notWrite Binding.notWrite (tprogG (H := GMem pick) cfg m) po) (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) cfg m) po k₀) :
    ReportsJ (Judge.keep Binding.notWrite) (llvmBinding sm race obs).wholeModel (tprogG (H := GMem pick) cfg m)
      po k₀ :=
  h.keep_of_unexec

/-- **With the accesses of a move that faults whatever its oracle optional, all that LangRef's
letter reports**: the letter read as `ReportsJ (Judge.unexec notWrite notAccess p po)`, the reads
of class 1 removed, related to `ReportsJ (Judge.ubAlways notWrite notAccess p po)` by
`ReportsJ.ubAlways_of_unexec`. -/
theorem llvm_letter_toU
    (h : ReportsJ (Judge.unexec Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po) (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) cfg m) po k₀) :
    ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po) (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) cfg m) po k₀ :=
  h.ubAlways_of_unexec

/-- **A claim of UB-freedom under `ReportsJ (Judge.keep notWrite)` is one under letter-first**
(`reportsJ_keep_sound`). -/
theorem llvm_no_ub_t
    (h : ¬ ReportsJ (Judge.keep Binding.notWrite) (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) cfg m) po k₀) :
    ¬ LetterFirst.Reports (llvmBinding sm race obs).wholeModel (tprogG (H := GMem pick) cfg m) po k₀ :=
  (reportsJ_keep_sound h).2

/-- **A claim of UB-freedom under the safety judgement
(`ReportsJ (Judge.ubAlways notWrite notAccess p po)`, the accesses of the moves that fault whatever
their oracle optional) is one under `ReportsJ (Judge.keep notWrite)` and under letter-first**
(`reportsJ_ubAlways_sound`): it needs no run-side proof of class 1, `Judge.ubAlways` reporting at
least what `Judge.keep` does (`ReportsJ.ubAlways_of_keep`). -/
theorem llvm_no_ub_u
    (h : ¬ ReportsJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po) (llvmBinding sm race obs).wholeModel
      (tprogG (H := GMem pick) cfg m) po k₀) :
    ¬ ReportsJ (Judge.keep Binding.notWrite) (llvmBinding sm race obs).wholeModel
        (tprogG (H := GMem pick) cfg m) po k₀ ∧
      ¬ LetterFirst.Reports (llvmBinding sm race obs).wholeModel (tprogG (H := GMem pick) cfg m) po k₀ :=
  (reportsJ_ubAlways_sound h).2

end Judgement

/-! ## A move UB whatever its oracle, by evaluation -/

section Always
variable {σ μ ε E C R M : Type}

/-- **Whether a move's result is a fault of kind `ub`**, the program's classifier reading it. -/
def ubMove (p : Prog σ μ ε E C R M) : Option (MoveT σ μ ε E C R M) → Bool
  | some (.ret _ (.error f, _)) => f.kind p.kind p.poolKinds == .ub
  | _ => false

/-- **A move is UB whatever its oracle when its result at every oracle of its thread is a fault
of kind `ub`**: the form a test decides by evaluating the move with the oracle a variable. -/
theorem ubAlways_of_ubMove {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R} {i : Tid}
    (h : ∀ o, ubMove p (move p (po.setThr i o) k i) = true) : UBAlways p po k i := fun o => by
  have h1 := h o
  generalize hm : move p (po.setThr i o) k i = r at h1
  match r, hm, h1 with
  | some (.ret l (.error f, k')), hm, h1 => exact ⟨l, f, k', hm, beq_iff_eq.mp h1⟩
  | some (.ret _ (.ok _, _)), _, h1 => cases h1
  | some (.div _), _, h1 => cases h1
  | none, _, h1 => cases h1

end Always

/-! ## The model's part of class 1 -/

section Insert
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- **The writing entries of a log of normal accesses carry keys**, at most `bkmax`
(`keyed_of_greaches`, from normality alone: it holds of every part of a reached log). -/
theorem keyed_of_norm {H : BLog E} (hn : ∀ e ∈ H, ∀ a, e.2 = .mem a → a.norm = a) :
    ∀ e ∈ H, ((bL).plab e.2).any Lab.isW = true →
      ∃ k, PoolEv.key (bL).wkey e.2 = some k ∧ k ≤ bkmax H := by
  intro e he hW
  obtain ⟨u, p⟩ := e
  cases p with
  | mem a =>
    obtain ⟨k, hk⟩ := key_of_norm (E := E) (hn _ he a rfl)
      (by simpa [Binding.plab, PoolEv.labVia, Binding.alab] using hW)
    exact ⟨k, hk, le_bkmax he hk⟩
  | ev e' => cases ho : obs e' <;> simp [Binding.plab, PoolEv.labVia, ho, Lab.isW] at hW
  | badJoin u' why =>
    cases why <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | rdv r e => cases e <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | test b n m d => cases m <;> simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW
  | _ => simp [Binding.plab, PoolEv.labVia, Lab.isW] at hW

/-- **The writes of the graph of a log of normal accesses carry keys.** -/
theorem keyAt_of_norm {H : BLog E} (hn : ∀ e ∈ H, ∀ a, e.2 = .mem a → a.norm = a) {w : Eid}
    (hw : ((bL).graph H).isW w) :
    ∃ k, keyAt (bL).plab (PoolEv.key (bL).wkey) ((bL).mlog H) w = some k := by
  obtain ⟨q, hq, hqW, hqk⟩ := keyAt_of_isW (bL).plab (PoolEv.key (bL).wkey) hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  obtain ⟨k, hk, -⟩ := keyed_of_norm hn e he hqW
  exact ⟨k, hqk.trans hk⟩

/-- **A request of a thread whose events end has a choice keeping a log consistent as a whole**,
inserted after the thread's other events, for a model whose consistency is extensible by groups of
byte events at initial value poison (`hext`): the log `L₁ ++ L₂` is consistent as a whole, its
accesses are normal (as those of every reached log, `norm_of_greaches`), thread `t` is not joined
in it and has no event in `L₂`. The choice reads at each byte the coherence-maximal write of the
log's graph, or poison where no write is, and writes above every key (`exists_group`); its
accesses then extend the graph (`ExtList.of_distinct`), and the log with them inserted is
consistent (`Binding.wcons_insert_group`). -/
theorem llvm_wcons_insert
    (hext : ∀ (t : Nat) (G : Graph ByteMode ByteLoc Byte O) (es : List (BLab O × Option Eid)),
      ExtList llvmInit t G es → G.Wf → sm.cons G → (∀ a, G.lab a ≠ some (.join t)) →
        (G.snocs t es).Wf ∧ sm.cons (G.snocs t es))
    {L₁ L₂ : BLog E} (hn : ∀ e ∈ L₁ ++ L₂, ∀ a, e.2 = .mem a → a.norm = a)
    (hw : (bL).WCons (L₁ ++ L₂)) {t : Tid} (hJ : (bL).NotJoined (L₁ ++ L₂) t)
    (h2 : ∀ e ∈ L₂, (bL).thr e.1 ≠ (bL).thr t) {β : Type} (q : BReq β) :
    ∃ c, (bL).WCons (L₁ ++ tagAccs t (q.accs c) ++ L₂) := by
  obtain ⟨f, hf⟩ := exists_readSrc_fun hw.1
  obtain ⟨c, n, A, S, hacc, hd, hx, hs0, hs, hk, -⟩ :=
    exists_group (sm := sm) (race := race) (obs := obs) (bkmax (L₁ ++ L₂) + 1) hf
      (fun w hw => keyAt_of_norm hn hw) q
  refine ⟨c, ?_⟩
  rw [hacc]
  have hE : ExtList llvmInit ((bL).thr t) ((bL).graph (L₁ ++ L₂))
      ((List.range n).map fun i => ((bL).alab (A i), S i)) := by
    refine ExtList.of_distinct ?_ fun e he => ?_
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun hi hj hij => ?_)
      exact hd _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) (Nat.ne_of_lt hij)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact hx i (List.mem_range.mp hi)
  exact (bL).wcons_insert_group (fun k => Nat.lt_irrefl k) (fun _ _ _ => Nat.lt_trans)
    (fun G es hE hw hc hl => hext _ G es hE hw hc hl) hw hJ h2 A S hE hs0 hs
    fun i hi hW => by
      obtain ⟨j, hj⟩ := hk i hi hW
      refine ⟨bkmax (L₁ ++ L₂) + 1 + j, hj, fun e he heW => ?_,
        fun i' hi' _ hloc => absurd hloc (hd i' (by omega) i hi (Nat.ne_of_lt hi'))⟩
      obtain ⟨k, hk', hle⟩ := keyed_of_norm hn e he heW
      have hle' : (k : Nat) ≤ bkmax (L₁ ++ L₂) := hle
      exact ⟨k, hk', Nat.lt_of_le_of_lt hle'
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩

end Insert

/-- **Under SC, a silenced thread's request has a choice keeping the letter's log consistent as a
whole** (`llvm_wcons_insert`; SC with initial values is extensible by groups,
`ExtList.snocs_pre`, and has no whole-run part). -/
theorem llvmSC_wcons_insert {race : LlvmRule O} {obs : E → Option O} {L₁ L₂ : BLog E}
    (hn : ∀ e ∈ L₁ ++ L₂, ∀ a, e.2 = .mem a → a.norm = a)
    (hw : (llvmBinding llvmSCModel race obs).WCons (L₁ ++ L₂)) {t : Tid}
    (hJ : (llvmBinding llvmSCModel race obs).NotJoined (L₁ ++ L₂) t)
    (h2 : ∀ e ∈ L₂, (llvmBinding llvmSCModel race obs).thr e.1 ≠
      (llvmBinding llvmSCModel race obs).thr t) {β : Type} (q : BReq β) :
    ∃ c, (llvmBinding llvmSCModel race obs).WCons (L₁ ++ tagAccs t (q.accs c) ++ L₂) :=
  llvm_wcons_insert (fun _ _ _ hE hw hc hl =>
    have h := hE.snocs_pre hw hc.1 hl; ⟨h.1, h.2, trivial⟩) hn hw hJ h2 q

/-- **So under RC11**, for a release sequence that only loops at a sink of program order
(`ExtList.snocs_pre_rc11`). -/
theorem llvmRC11_wcons_insert {rs : RE ByteMode ByteLoc Byte O} (hrs : RC11.RsLoops rs)
    {race : LlvmRule O} {obs : E → Option O} {L₁ L₂ : BLog E}
    (hn : ∀ e ∈ L₁ ++ L₂, ∀ a, e.2 = .mem a → a.norm = a)
    (hw : (llvmBinding (llvmRC11Model rs) race obs).WCons (L₁ ++ L₂)) {t : Tid}
    (hJ : (llvmBinding (llvmRC11Model rs) race obs).NotJoined (L₁ ++ L₂) t)
    (h2 : ∀ e ∈ L₂, (llvmBinding (llvmRC11Model rs) race obs).thr e.1 ≠
      (llvmBinding (llvmRC11Model rs) race obs).thr t) {β : Type} (q : BReq β) :
    ∃ c, (llvmBinding (llvmRC11Model rs) race obs).WCons (L₁ ++ tagAccs t (q.accs c) ++ L₂) :=
  llvm_wcons_insert (fun _ _ _ hE hw hc hl =>
    have h := hE.snocs_pre_rc11 hrs hw hc.1 hl; ⟨h.1, h.2, trivial⟩) hn hw hJ h2 q

end LLVM2Lean.IR
