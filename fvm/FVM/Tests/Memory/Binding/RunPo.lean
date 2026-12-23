import FVM.Libraries.Memory.Binding.RunPo
import FVM.Tests.Memory.Binding.Bridge

/-!
# Tests of `FVM.Libraries.Memory.Binding.RunPo`: the bridge on the pool's runs

* **A program with a spawn, a join and a failed join** (`sjj`): the main thread spawns `[0]`,
  which writes `x := 1`; the main thread joins `[0]`, then joins it again, a failed join (`[0]` was
  joined already), a fault. The pool computes the run (`run_faultJ`); its log is in program order
  between its entries about a common thread (`commonPo_logJ`, from `Binding.stop_commonPo`: the
  spawn before `[0]`'s write and before the joins, the write before the join, the join before the
  failed one), so the bridge re-orders it (`logJ_reordered`), and the two judgements report the
  same undefined behaviour on `sjj` (`Binding.reports_stop_whole_iff`): the failed join, reported
  as a whole under truncation (`reports_stop_whole`), is reported in order (`reports_in_order`).
* **The bridge over whole steps under truncation** (`Binding.reports_stop_whole_iff_blocks`) on
  `sjj`: its moves emit at most one event each, so their blocks are acyclic along `po ∪ rf`
  (`Binding.blockAcyclic_of_one`), and the failed join is reported in order through it
  (`reports_in_order_blocks`).
* **Two copies, one in each thread** (`ccj`): each step reads, then writes, and the main thread's
  copy reads from the child's write, which the run logs after it. The log is consistent as a
  whole and not in its own order (`not_cons_logCC`); the steps' shape makes the moves' blocks
  acyclic (`blockAcyclic_msCC`, `Binding.blockAcyclic_of_readsFirst`), and the failed join is
  reported in order through the group form `Binding.reports_stop_whole_iff_grpReadsFirst`, whose
  hypotheses steps that read before they write meet (`Binding.grpAcyclic_blkUpd_of_readsFirst`;
  `reports_in_order_cc`).
* **Arbitrary continuation is outside the bridge** (`not_hP`, `not_hP_blocks`): on `badJ`
  (`FVM.Tests.Memory.Binding.Pool`), a run with the bad join under `arb` may go on with a barrier
  created by the faulted main thread, an unlabelled entry about the barrier, so `UnlabOwn` fails of
  a run of arbitrary continuation with a `ub` fault, and of the moves of one consistent as a whole:
  a bridge whose hypothesis covered them would hold of no program with a reachable fault.
* **Barrier events** (`logA`, `logD`; logs, as the toy language has no barrier request):
  - two arrivals at one phase are about the barrier and unordered by the graph, so `CommonPo`
    fails (`not_commonPo_logA`);
  - a member's drop is labelled with its kind: `[1]` reads `x = 1` from `[2]`'s write, then drops
    out of the barrier, which lets `[2]`'s arrival complete the phase, after which `[2]` leaves and
    writes, so in every run the drop, hence the read, comes before the write. A synchronising drop
    (C++'s `arrive_and_drop`) precedes the leave in the graph, so the whole-run judgement rejects
    the log (`not_wcons_logD_sync`); an unsynchronised drop (a GPU thread's exit) gives no
    program-order edge, but a causal edge orders it before the leave, and SC with the causal axiom
    rejects the log too (`not_wcons_logD_silent`).
* **What the bridge that keeps a log order cannot have on the pool's logs** (logs a pool run emits;
  not shown in Lean to be runs, the toy language having no barrier request):
  - a barrier's creation is unlabelled and about the barrier, so `UnlabOwn` fails
    (`not_unlabOwn_logA`); the bridges for logs that create barriers ask fresh creations instead
    (`Binding.FreshUnlab`, `Binding.stopMoves_freshUnlab`);
  - a test that found its phase open is unlabelled and about its barrier, so `UnlabOwn` fails
    (`logT`, `not_unlabOwn_logT`), while a true test is the leave of its phase, labelled
    (`unlabOwn_logT_true`): the bridges ask for no open test (`NoOpenTest`), which a log with a
    true test meets though it has a test (`noOpenTest_logT`);
  - a failed join for another join of its thread pending is unlabelled and about every thread
    (`PoolEv.global`), so `UnlabOwn` fails of a log that ends with one (`logPd`,
    `not_unlabOwn_logPd`), though not of the log before it (`unlabOwn_logPd_init`); the bridges keep
    it last (`Binding.global_last`, `Binding.prefixReachable_whole_dep_last`);
  - a failed join of a barrier's id (`logJB`) is labelled and about the barrier, and the graph
    orders it with no arrival, so `CommonPo` fails (`not_commonPo_logJB`); the log has the pool's
    shape and one failed join (`shape_logJB`) but not `BarApart` (`not_barApart_logJB`), and the
    bridge keeps the pair in log order (`keptLog_logJB`);
  - the acyclicity of `po ∪ rf ∪ KeptLog` fails on logs consistent as a whole with no unsynchronised
    drop: a synchronising drop after an arrival, the dropper then writing what the arriving member
    read before it arrived, at a barrier that is not strict (`logDS`: `wcons_logDS`,
    `not_acyclic_logDS`); and a thread arriving at phase `1` with no part in phase `0`, then writing
    what phase `0`'s member read before it arrived (`logF`, no drop, a run also at a strict barrier
    of one member: `wcons_logF`, `not_acyclic_logF`); and, with no drop and every arrival at phase
    `1` by a thread that left phase `0`, a leave logged after another thread's arrival at the next
    phase (`FVM.Tests.Memory.Binding.BarAcyclic`, `logLA`). It holds when the barrier events follow
    the phases and are logged in phase order, and no labelled entry is kept for another reason
    (`Binding.acyclic_keptLog`).
* **The events that order nothing** (logs): a spawn that orders nothing, a detach, an arrival that
  synchronises with nothing and a failed join of a detached thread are labelled, so a log with
  each has `UnlabOwn` (`logK`, `unlabOwn_logK`); the graph orders a spawn that orders nothing with
  none of its child's events (`logAg`, `not_commonPo_logAg`) and a detach with none of the detached
  thread's (`logDt`, `not_commonPo_logDt`), so `CommonPo` fails. A thread that reads `x = 1`, then
  starts with a spawn that orders nothing a thread that writes `x := 1`, has a log with no
  `po ∪ rf` cycle and not consistent in order (`not_cons_logAg`): no run reads the write in order,
  since the spawn precedes it, and SC with its causal axiom rejects it as a whole too
  (`not_wcons_logAg`). The bridge that keeps a log order does not accept it either: the kept order
  of the spawn before the write closes a cycle with `po ∪ rf` (`not_acyclic_logAg`). Along
  `po ∪ rf ∪ cau` the spawn is ordered with its child's write by a causal edge
  (`commonPoCau_logAg`), and the causal axiom rejects the graph (`not_causal_logAg`), so SC with
  the axiom does (`not_scC_logAg`): the whole-run judgement then reports no fault either. A detach
  gives the same (`logDtR`): a read before a spawn, a write after a detach of the spawned thread,
  the read taking the write; no `po ∪ rf` cycle closes, but the causal axiom rejects the graph
  (`not_causal_logDtR`, `not_scC_logDtR`), so SC does (`not_wcons_logDtR`), and the entries about a
  common facet are joined along `po ∪ rf ∪ cau` (`commonPoF_logDtR`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.RunPoTests

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Memory.Binding Graph
open FVM.Tests.Memory.Binding.Toy FVM.Tests.Memory.Binding.ToyLang
open FVM.Tests.Memory.Binding.BridgeTests FVM.Tests.Memory.Binding.Reorder
open FVM.Concurrency.Check (consB_iff coOf_iff)

/-! ## A spawn, a join, a failed join -/

/-- The controls of `sjj`. -/
inductive JC where
  /-- the main thread, before the spawn -/
  | m0
  /-- before the join -/
  | m1
  /-- before the second join -/
  | m2
  /-- after it (never reached) -/
  | m3
  /-- the child, before its write -/
  | c0
  /-- the child, after it -/
  | c1

/-- The main thread spawns `[0]`, which writes `x := 1`, joins it, then joins it again. -/
def sjj : RProg (Req Mode) JC Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .join [0] fun _ => .m2
    | .m2 => .join [0] fun _ => .m3
    | .m3 => .done 0
    | .c0 => .req (.write .plain 0 1) fun _ => .c1
    | .c1 => .done 0

/-- The child's write takes key `1`; the schedule runs the child to its end after the spawn. -/
def poJ : POrc := ⟨fun _ => ⟨fun _ => 1, fun _ => 0⟩, fun n => [0, 1, 1, 0, 0, 0, 0].getD n 0⟩

/-- The pool program of `sjj`. -/
abbrev BJ := B.prog sjj pick

/-- The log of the run: the spawn, the child's write, the join, the failed join. -/
def logJ : Lg :=
  [([], .spawn [0]), ([0], .mem (.write 0 1 (.plain, some 1))), ([], .join [0]),
    ([], .badJoin [0] .joined)]

/-- The log and the faulting thread of a run that ends in a fault. -/
def faultLogJ :
    T (Ev Empty (Access Nat Nat (AM Mode)))
      ((Nat × Cfg B.TSt B.LMem Empty JC Nat) ⊕ Out B.TSt B.LMem Empty Empty JC Nat) →
    Option (Lg × Tid)
  | .ret l (.inr (.error (i, _), _)) => some (l, i)
  | _ => none

theorem run_faultJ : faultLogJ (runN BJ poJ 7 (0, B.initCfg .m0)) = some (logJ, []) := by
  decide +kernel

theorem faultRun_logJ : ∃ f, PostUB.FaultRun (ε := Empty) .stop BJ poJ (B.initCfg .m0) logJ .root f := by
  have h := run_faultJ
  cases hr : runN BJ poJ 7 (0, B.initCfg .m0) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound BJ poJ (B.initCfg .m0) 0 7 l r hr
    match r, hs, h with
    | .inr (.error (i, f), k'), hs, h =>
      simp only [faultLogJ, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨f, l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inl _, _, h => simp [faultLogJ] at h
    | .inr (.ok (), _), _, h => simp [faultLogJ] at h

/-- **The run's labelled entries about a common thread are in program order**, and its unlabelled
entries are about their own thread: the pool's shape of a run that ends at its first fault, not a
global one (its fault is a second join). -/
theorem commonPo_logJ : B.CommonPo logJ ∧ B.UnlabOwn logJ :=
  let ⟨_, h⟩ := faultRun_logJ
  Binding.stop_commonPo h (by decide)

/-- The log is consistent as a whole (and in order). -/
theorem wcons_logJ : B.WCons logJ := cg_of_cgB (by decide +kernel)

/-- The main thread spawns `[0]` and `[1]`; `[1]` waits to join `[0]`, and the main thread's join
of `[0]`, which has not finished, faults: another join of it is pending. -/
def logPd : Lg := [([], .spawn [0]), ([], .spawn [1]), ([], .badJoin [0] .pending)]

/-- **The pending join's fault is unlabelled and about every thread**, `[1]` included, so the log
has no `UnlabOwn`. -/
theorem not_unlabOwn_logPd : ¬ B.UnlabOwn logPd := fun h => by
  have := h ([], .badJoin [0] .pending) (by simp [logPd]) rfl [1] rfl
  simp at this

/-- **The log before the fault has `UnlabOwn`**: its entries are labelled (`Binding.global_last`
splits the global fault off a log with no barrier event and its failed join last). -/
theorem unlabOwn_logPd_init : B.UnlabOwn (logPd.take 2) := by
  intro x hx hl
  simp [logPd] at hx
  rcases hx with rfl | rfl <;> simp [Binding.lab, Binding.plab, PoolEv.labVia] at hl

/-- **The bridge on the run**: a common-thread re-ordering of it is consistent in order. -/
theorem logJ_reordered : ∃ L', SameCommon logJ L' ∧ B.Cons L' :=
  Binding.prefixReachable_whole (SC.truncExact_init _) (Cat.readsEvents_init _ _ _) thr_inj
    commonPo_logJ.2 commonPo_logJ.1 wcons_logJ

/-- **The failed join is reported as a whole under truncation.** -/
theorem reports_stop_whole : PostUB.Reports (ε := Empty) .stop B.wholeModel BJ poJ (B.initCfg .m0) :=
  let ⟨f, hf⟩ := faultRun_logJ
  ⟨logJ, .root, f, kind_ub_of_stop (fun _ => rfl) hf, hf,
    wcons_logJ⟩

/-- **The two judgements report the same undefined behaviour on `sjj`.** -/
theorem reports_iff_sjj : PostUB.Reports (ε := Empty) .stop B.wholeModel BJ poJ (B.initCfg .m0) ↔
    PostUB.Reports (ε := Empty) .arb B.runModel BJ poJ (B.initCfg .m0) :=
  Binding.reports_stop_whole_iff hμ hacc (fun _ => rfl) (SC.truncExact_init _)
    (Cat.readsEvents_init _ _ _) thr_inj

/-- So the failed join is reported in order. -/
theorem reports_in_order : PostUB.Reports (ε := Empty) .arb B.runModel BJ poJ (B.initCfg .m0) :=
  reports_iff_sjj.mp reports_stop_whole

/-- **The generic form on `sjj`**: its pool program never requests a barrier, its runs with a
`ub` fault are closed under re-orderings that keep each facet's order
(`Binding.reinterleaveClosedF`), which is all `Binding.reports_stop_whole_iff_of` asks of a
program. -/
theorem reports_iff_sjj_of : PostUB.Reports (ε := Empty) .stop B.wholeModel BJ poJ (B.initCfg .m0) ↔
    PostUB.Reports (ε := Empty) .arb B.runModel BJ poJ (B.initCfg .m0) :=
  Binding.reports_stop_whole_iff_of (Binding.prog_noBarReq (b := B) sjj pick)
    (Binding.reinterleaveClosedF hμ hacc (fun _ => rfl) sjj pick poJ .m0) (SC.truncExact_init _)
    (Cat.readsEvents_init _ _ _) thr_inj

/-- **A report in order is one as a whole**, for every program (`reports_whole_of_runModel`). -/
example (h : PostUB.Reports (ε := Empty) .arb B.runModel BJ poJ (B.initCfg .m0)) :
    PostUB.Reports (ε := Empty) .stop B.wholeModel BJ poJ (B.initCfg .m0) :=
  Binding.reports_whole_of_runModel h

/-! ## Whole steps -/

/-- **The bridge over whole steps on `sjj`**: the moves of each of its runs that end at their first
fault emit at most one event each (`StopMoves.oneEvent`), so their blocks are acyclic along
`po ∪ rf` when the log is consistent as a whole (`Binding.blockAcyclic_of_one`), which is all
`Binding.reports_stop_whole_iff_blocks` asks beyond the binding. -/
theorem reports_iff_sjj_blocks : PostUB.Reports (ε := Empty) .stop B.wholeModel BJ poJ (B.initCfg .m0) ↔
    PostUB.Reports (ε := Empty) .arb B.runModel BJ poJ (B.initCfg .m0) :=
  Binding.reports_stop_whole_iff_blocks hμ (SC.truncExact_init _) (Cat.readsEvents_init _ _ _)
    thr_inj fun _ hs ⟨hW, hc⟩ => Binding.blockAcyclic_of_one (SC.truncExact_init _)
      (hs.oneEvent (Binding.prog_oneEvent hacc sjj pick)) hW hc

/-- So the failed join is reported in order through it. -/
theorem reports_in_order_blocks : PostUB.Reports (ε := Empty) .arb B.runModel BJ poJ (B.initCfg .m0) :=
  reports_iff_sjj_blocks.mp reports_stop_whole

/-! ## Steps that read before they write

`B2`: the toy with one more request, a copy of a register to another in one step (`Req2.copy`),
which logs a read, then a write; bound to SC as the toy (`B`'s model, labels, threads and keys). Its
operations log more than one access (`not_oneAccess`), so `Binding.reports_stop_whole_iff` does not
apply, but their accesses read before they write (`readsFirst_acc`), so the moves of every run that
ends at its first fault are acyclic along `po ∪ rf` when consistent as a whole
(`Binding.stopMoves_blockAcyclic`), which is the last hypothesis of
`Binding.reports_stop_whole_iff_blocks` (`reports_iff_cp_blocks`; `reports_iff_cp` through the group
form `Binding.reports_stop_whole_iff_grpReadsFirst`, its hypotheses from the shape of the accesses:
`Lab.ReadsFirst.grpReadsFirst`, `Binding.grpAcyclic_blkUpd_of_readsFirst`). On `cpj`, `sjj` with the
child's write a copy of `x` to `y` in one step, the failed join is reported as a whole
(`reports_stop_cp`), so in order (`reports_in_order_cp`). -/

/-- The requests: the toy's, and a copy of a register to another. -/
inductive Req2 : Type → Type where
  /-- read register `x` -/
  | read (m : Mode) (x : Nat) : Req2 Nat
  /-- write `v` to register `x` -/
  | write (m : Mode) (x v : Nat) : Req2 Unit
  /-- copy register `x` to register `y`, in one step -/
  | copy (m : Mode) (x y : Nat) : Req2 Unit

/-- The guessing memory's operations. -/
inductive GOp2 : Type → Type where
  /-- read `a` at `x` from the write of key `s` (none: the initial value) -/
  | read (m : Mode) (x a : Nat) (s : Option Nat) : GOp2 Nat
  /-- write `v` at `x` with key `k` -/
  | write (m : Mode) (x v k : Nat) : GOp2 Unit
  /-- read `a` at `x` from the write of key `s`, then write it at `y` with key `k` -/
  | copy (m : Mode) (x y a : Nat) (s : Option Nat) (k : Nat) : GOp2 Unit

/-- The oracle choices of a request. -/
def Req2.Ch : {β : Type} → Req2 β → Type
  | _, .read .. => Nat × Option Nat
  | _, .write .. => Nat
  | _, .copy .. => (Nat × Option Nat) × Nat

/-- A request with its choices. -/
def Req2.dec : {β : Type} → (q : Req2 β) → q.Ch → GOp2 β
  | _, .read m x, c => .read m x c.1 c.2
  | _, .write m x v, k => .write m x v k
  | _, .copy m x y, c => .copy m x y c.1.1 c.1.2 c.2

/-- The request of an operation. -/
def GOp2.erase : {β : Type} → GOp2 β → Req2 β
  | _, .read m x _ _ => .read m x
  | _, .write m x v _ => .write m x v
  | _, .copy m x y _ _ _ => .copy m x y

/-- How the guessing memory carries the choices. -/
def decode2 : Decode Req2 GOp2 where
  Ch := Req2.Ch
  dec := Req2.dec
  erase := GOp2.erase
  erase_dec q _ := by cases q <;> rfl

/-- The guessing memory: no state; a read returns its choice. -/
def grun2 : {β : Type} → GOp2 β → Unit → Except Empty (β × Unit)
  | _, .read _ _ a _, _ => .ok (a, ())
  | _, .write .., _ => .ok ((), ())
  | _, .copy .., _ => .ok ((), ())

/-- The accesses of an operation: a copy's read, then its write. -/
def gacc2 : {β : Type} → GOp2 β → Unit → β → Unit → List (Access Nat Nat (AM Mode))
  | _, .read m x a s, _, _, _ => [.read x a (m, s)]
  | _, .write m x v k, _, _, _ => [.write x v (m, some k)]
  | _, .copy m x y a s k, _, _, _ => [.read x a (m, s), .write y a (m, some k)]

/-- The sequential memory: registers. -/
def srun2 : {β : Type} → Req2 β → (Nat → Nat) → Except Empty (β × (Nat → Nat))
  | _, .read _ x, s => .ok (s x, s)
  | _, .write _ x v, s => .ok ((), upd s x v)
  | _, .copy _ x y, s => .ok ((), upd s y (s x))

/-- **The toy with copies, bound to SC**: `B`'s model, labels, threads and keys; no decoder, and no
claim of lawfulness, which the bridge does not use. -/
abbrev B2 : Binding Req2 Empty Empty Mode Nat Nat Empty where
  model := B.model
  obs := B.obs
  thr := B.thr
  Op := GOp2
  μ := Unit
  D := decode2
  run := grun2
  init := ()
  AMd := B.AMd
  mode := B.mode
  K := B.K
  rsrc := B.rsrc
  wkey := B.wkey
  acc := gacc2
  σ := Nat → Nat
  runSeq := srun2
  initSeq := fun _ => 0
  qlab := fun _ _ => []
  choose := fun _ _ _ _ _ => True
  rule := B.rule

theorem hμ2 : ∀ m m' : B2.μ, m = m' := fun _ _ => rfl

/-- **An operation logs up to two accesses**: a copy logs two. -/
theorem not_oneAccess : ¬ ∀ {β : Type} (o : B2.Op β) m v m', (B2.acc o m v m').length ≤ 1 :=
  fun h => absurd (h (GOp2.copy .plain 0 1 0 none 1) () () ()) (by decide)

/-- **The operations' accesses read before they write**: a copy reads, then writes. -/
theorem readsFirst_acc :
    ∀ {β : Type} (o : B2.Op β) m v m', Lab.ReadsFirst ((B2.acc o m v m').map B2.alab) := by
  intro β o m v m'
  cases o <;> simp [B2, gacc2, Binding.alab, Access.lab, Lab.mapMd, Lab.ReadsFirst, Lab.leaving]

/-- The oracle choice of a request: a read takes the value `n / 10` from key `n % 10` (none for
`0`); a write the key `n`; a copy reads the value `n / 100` from key `n / 10 % 10` and writes with
key `n % 10`. -/
def pick2 : {β : Type} → (q : Req2 β) → Nat → q.Ch
  | _, .read .., n => (n / 10, if n % 10 = 0 then none else some (n % 10))
  | _, .write .., n => n
  | _, .copy .., n => ((n / 100, if n / 10 % 10 = 0 then none else some (n / 10 % 10)), n % 10)

/-- `sjj` with the child's write a copy of `x` to `y`. -/
def cpj : RProg Req2 JC Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .join [0] fun _ => .m2
    | .m2 => .join [0] fun _ => .m3
    | .m3 => .done 0
    | .c0 => .req (.copy .plain 0 1) fun _ => .c1
    | .c1 => .done 0

/-- The pool program of `cpj`. -/
abbrev P2 := B2.prog cpj pick2

/-- The log of the run under `poJ`: the spawn, the child's copy (it reads `x = 0`, the initial
value, and writes it to `y` with key `1`, one step), the join, the failed join. -/
def logCp : Lg :=
  [([], .spawn [0]), ([0], .mem (.read 0 0 (.plain, none))), ([0], .mem (.write 1 0 (.plain, some 1))),
    ([], .join [0]), ([], .badJoin [0] .joined)]

/-- The log and the faulting thread of a run of `P2` that ends in a fault. -/
def faultLogCp :
    T (Ev Empty (Access Nat Nat (AM Mode)))
      ((Nat × Cfg B2.TSt B2.LMem Empty JC Nat) ⊕ Out B2.TSt B2.LMem Empty Empty JC Nat) →
    Option (Lg × Tid)
  | .ret l (.inr (.error (i, _), _)) => some (l, i)
  | _ => none

theorem run_faultCp : faultLogCp (runN P2 poJ 7 (0, B2.initCfg .m0)) = some (logCp, []) := by
  decide +kernel

theorem faultRun_logCp :
    ∃ f, PostUB.FaultRun (ε := Empty) .stop P2 poJ (B2.initCfg .m0) logCp .root f := by
  have h := run_faultCp
  cases hr : runN P2 poJ 7 (0, B2.initCfg .m0) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound P2 poJ (B2.initCfg .m0) 0 7 l r hr
    match r, hs, h with
    | .inr (.error (i, f), k'), hs, h =>
      simp only [faultLogCp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨f, l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inl _, _, h => simp [faultLogCp] at h
    | .inr (.ok (), _), _, h => simp [faultLogCp] at h

/-- The log is consistent as a whole (`B2`'s graphs are `B`'s). -/
theorem wcons_logCp : B2.WCons logCp := cg_of_cgB (by decide +kernel)

/-- **The failed join is reported as a whole under truncation.** -/
theorem reports_stop_cp : PostUB.Reports (ε := Empty) .stop B2.wholeModel P2 poJ (B2.initCfg .m0) :=
  let ⟨f, hf⟩ := faultRun_logCp
  ⟨logCp, .root, f, kind_ub_of_stop (fun _ => rfl) hf, hf,
    wcons_logCp⟩

/-- **The bridge over whole steps on `cpj`**, its last hypothesis from the shape of the steps:
a run's moves, the child's copy a move of two events, are acyclic along `po ∪ rf` when consistent
as a whole (`Binding.stopMoves_blockAcyclic`, from `Binding.prog_readsFirst`). -/
theorem reports_iff_cp_blocks : PostUB.Reports (ε := Empty) .stop B2.wholeModel P2 poJ (B2.initCfg .m0) ↔
    PostUB.Reports (ε := Empty) .arb B2.runModel P2 poJ (B2.initCfg .m0) :=
  Binding.reports_stop_whole_iff_blocks hμ2 (SC.truncExact_init _) (Cat.readsEvents_init _ _ _)
    thr_inj fun _ hs hw => Binding.stopMoves_blockAcyclic
      (Binding.prog_readsFirst readsFirst_acc cpj pick2) (SC.truncExact_init _) hs hw

/-- **The same, through the group form `Binding.reports_stop_whole_iff_grpReadsFirst`**: accesses
that read before they write do but for one update group (`Lab.ReadsFirst.grpReadsFirst`), and the
graphs of the runs, consistent as a whole, are acyclic up to the groups
(`Binding.grpAcyclic_blkUpd_of_readsFirst`). -/
theorem reports_iff_cp : PostUB.Reports (ε := Empty) .stop B2.wholeModel P2 poJ (B2.initCfg .m0) ↔
    PostUB.Reports (ε := Empty) .arb B2.runModel P2 poJ (B2.initCfg .m0) :=
  Binding.reports_stop_whole_iff_grpReadsFirst hμ2 (SC.truncExact_init _)
    (Cat.readsEvents_init _ _ _) thr_inj (fun o m v m' => (readsFirst_acc o m v m').grpReadsFirst)
    fun _ hms hw => Binding.grpAcyclic_blkUpd_of_readsFirst (SC.truncExact_init _)
      (hms.emitsOk (Binding.prog_readsFirst readsFirst_acc cpj pick2)
        fun _ h => Binding.readsFirst_of_length h) hw.1 hw.2

/-- So the failed join is reported in order. -/
theorem reports_in_order_cp : PostUB.Reports (ε := Empty) .arb B2.runModel P2 poJ (B2.initCfg .m0) :=
  reports_iff_cp_blocks.mp reports_stop_cp

/-! ## Two copies, one in each thread

`ccj`: the main thread spawns `[0]`, which copies `x` to `y`; the main thread copies `y` to `x`,
joins `[0]`, then joins it again, a failed join. Under `poCC` the main thread's copy reads `y` from
the child's write (key `1`), the child's copy reads `x`'s initial value, and the schedule runs the
main thread's copy first. Each step's two accesses read before they write, and the steps of the two
threads are related by `rf` across blocks. The run's log (`logCC`) is consistent as a whole
(`wcons_logCC`), not in its own order (`not_cons_logCC`: the main thread's read names a write that
comes later), so the bridge must move the child's step, both its accesses, before the main
thread's. The moves read before they write (`readsFirst_msCC`), so their blocks are acyclic along
`po ∪ rf` (`blockAcyclic_msCC`, through `Binding.blockAcyclic_of_readsFirst`) and a re-ordering of
the blocks is consistent in order (`msCC_reordered`); the failed join, reported as a whole under
truncation (`reports_stop_cc`), is reported in order (`reports_in_order_cc`, through the group form
`Binding.reports_stop_whole_iff_grpReadsFirst`). -/

/-- The main thread spawns `[0]` (which copies `x` to `y`), copies `y` to `x`, joins `[0]`, then
joins it again. -/
def ccj : RProg Req2 JC Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .req (.copy .plain 1 0) fun _ => .m2
    | .m2 => .join [0] fun _ => .m3
    | .m3 => .join [0] fun _ => .m3
    | .c0 => .req (.copy .plain 0 1) fun _ => .c1
    | .c1 => .done 0

/-- The pool program of `ccj`. -/
abbrev PC := B2.prog ccj pick2

/-- The child's copy reads `x`'s initial value and writes `y` with key `1` (choice `1`); the main
thread's reads `y = 0` from key `1` and writes `x` with key `2` (choice `12`). The schedule runs the
spawn, the main thread's copy, then the child to its end. -/
def poCC : POrc :=
  ⟨fun t => if t = [0] then ⟨fun _ => 1, fun _ => 0⟩ else ⟨fun _ => 12, fun _ => 0⟩,
    fun n => [0, 0, 1, 1, 0, 0, 0, 0].getD n 0⟩

/-- The moves of the run: the spawn, the main thread's copy, the child's copy, the child's end,
the main thread's join (its blocking step, then the join), its second join (the blocking step, then
the failed join). -/
def msCC : List (Tid × Lg) :=
  [(.root, [([], .spawn [0])]),
    (.root, [([], .mem (.read 1 0 (.plain, some 1))), ([], .mem (.write 0 0 (.plain, some 2)))]),
    ([0], [([0], .mem (.read 0 0 (.plain, none))), ([0], .mem (.write 1 0 (.plain, some 1)))]),
    ([0], []), (.root, []), (.root, [([], .join [0])]), (.root, []),
    (.root, [([], .badJoin [0] .joined)])]

/-- The run's log. -/
abbrev logCC : Lg := logOf msCC

theorem run_faultCC : faultLogCp (runN PC poCC 8 (0, B2.initCfg .m0)) = some (logCC, []) := by
  decide +kernel

theorem faultRun_logCC :
    ∃ f, PostUB.FaultRun (ε := Empty) .stop PC poCC (B2.initCfg .m0) logCC .root f := by
  have h := run_faultCC
  cases hr : runN PC poCC 8 (0, B2.initCfg .m0) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound PC poCC (B2.initCfg .m0) 0 8 l r hr
    match r, hs, h with
    | .inr (.error (i, f), k'), hs, h =>
      simp only [faultLogCp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨f, l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inl _, _, h => simp [faultLogCp] at h
    | .inr (.ok (), _), _, h => simp [faultLogCp] at h

/-- The log is consistent as a whole: the child's copy, then the main thread's, in SC order. -/
theorem wcons_logCC : B2.WCons logCC := cg_of_cgB (by decide +kernel)

/-- **Not consistent in its own order**: the main thread's read names key `1`, which no write
before it has. -/
theorem not_cons_logCC : ¬ B2.Cons logCC := fun h =>
  not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc) (key := PoolEv.key B.wkey)
    (r := ⟨0, 1⟩) (by decide +kernel) (h 2).1

/-- The run's shape: the pool's, as every run that ends at its first fault. -/
theorem commonPo_logCC : B2.CommonPo logCC ∧ B2.UnlabOwn logCC :=
  let ⟨_, h⟩ := faultRun_logCC
  Binding.stop_commonPo h (by decide)

/-- **The moves read before they write**: each copy reads, then writes; the other moves have at
most one event. -/
theorem readsFirst_msCC : B2.ReadsFirst msCC := by unfold Binding.ReadsFirst; decide

/-- **The blocks of the run's moves are acyclic along `po ∪ rf`**, from the shape of its steps
(`Binding.blockAcyclic_of_readsFirst`): the child's block comes before the main thread's along
`rf`, and nothing leads back. -/
theorem blockAcyclic_msCC : B2.BlockAcyclic msCC (numThr (B2.mlog logCC)) :=
  Binding.blockAcyclic_of_readsFirst (SC.truncExact_init _) (by unfold Tagged; decide)
    readsFirst_msCC (fun _ hq => lt_nthr hq) wcons_logCC.1 wcons_logCC.2

/-- **The bridge over whole steps on the run**: a re-ordering of its moves, each copy's two
accesses kept together, is consistent in order. -/
theorem msCC_reordered : ∃ ms', SameBlocks msCC ms' ∧ B2.Cons (logOf ms') :=
  Binding.prefixReachable_wholeB (SC.truncExact_init _) (Cat.readsEvents_init _ _ _) thr_inj
    (by unfold Tagged; decide) commonPo_logCC.2 commonPo_logCC.1 blockAcyclic_msCC wcons_logCC

/-- **The failed join is reported as a whole under truncation.** -/
theorem reports_stop_cc : PostUB.Reports (ε := Empty) .stop B2.wholeModel PC poCC (B2.initCfg .m0) :=
  let ⟨f, hf⟩ := faultRun_logCC
  ⟨logCC, .root, f, kind_ub_of_stop (fun _ => rfl) hf, hf,
    wcons_logCC⟩

/-- **The two judgements report the same undefined behaviour on `ccj`**, through the group form
`Binding.reports_stop_whole_iff_grpReadsFirst`: the operations' accesses read before they write. -/
theorem reports_iff_cc : PostUB.Reports (ε := Empty) .stop B2.wholeModel PC poCC (B2.initCfg .m0) ↔
    PostUB.Reports (ε := Empty) .arb B2.runModel PC poCC (B2.initCfg .m0) :=
  Binding.reports_stop_whole_iff_grpReadsFirst hμ2 (SC.truncExact_init _)
    (Cat.readsEvents_init _ _ _) thr_inj (fun o m v m' => (readsFirst_acc o m v m').grpReadsFirst)
    fun _ hms hw => Binding.grpAcyclic_blkUpd_of_readsFirst (SC.truncExact_init _)
      (hms.emitsOk (Binding.prog_readsFirst readsFirst_acc ccj pick2)
        fun _ h => Binding.readsFirst_of_length h) hw.1 hw.2

/-- So the failed join is reported in order, though the run's own order is not consistent. -/
theorem reports_in_order_cc : PostUB.Reports (ε := Empty) .arb B2.runModel PC poCC (B2.initCfg .m0) :=
  reports_iff_cc.mp reports_stop_cc

/-- **Re-labelled oracles on a program over requests**: its per-move oracles assemble
(`Binding.prog_assembles`), so `PostUB.Reports.of_relabelOn` applies, every control admitted; on a trivial
guessing state it draws nothing from the memory (`Binding.prog_blind`), and with no re-ordering the
report carries over. -/
example : ∃ po', PostUB.Reports (ε := Empty) .stop B2.wholeModel PC po' (B2.initCfg .m0) :=
  PostUB.Reports.of_relabelOn (Binding.prog_blind hμ2 ccj pick2).keyBlind.keyRelabelOn (Cfg.ctlOk_true _)
    (Cfg.init_waitsOk _ _ _ []) (Binding.prog_assembles (b := B2) ccj pick2 _)
    (fun ms _ _ hm => ⟨ms, fun _ => rfl, hm⟩) reports_stop_cc

/-! ## Arbitrary continuation -/

/-- The start's configuration of `badJ`. -/
abbrev k0 : BCfg := B.initCfg .m0

/-- **After its bad join, the main thread may create a barrier** under arbitrary continuation: the
run with the fault, then a `newBar` of the main thread, is a run with that fault under `arb`. -/
theorem arb_newBar_logB :
    ∃ f b, b ≠ Tid.root ∧
      PostUB.FaultRun (ε := Empty) .arb BP poB (B.initCfg .m0) (logB ++ [(.root, .newBar b)]) .root f := by
  obtain ⟨f, l, k, l', k', hr, he, hl⟩ := faultRun_logB
  have hk : f.kind BP.kind BP.poolKinds = .ub :=
    kind_ub_of_stop (fun _ => rfl) ⟨l, k, l', k', hr, he, hl⟩
  have hU : PostUB.Reach .arb BP poB (B.initCfg .m0) (l ++ l') k' [(.root, f)] :=
    .fault rfl hk hr.toPostUB (fun _ h => by cases h) he
  -- the faulted main thread has not finished
  obtain ⟨th, hth, hid, hnd⟩ : ∃ th, k'.get .root = some th ∧ th.id = .root ∧
      ∀ r, th.status ≠ .done r := by
    cases f with
    | err e => exact e.elim
    | join t =>
      rcases he.join with ⟨th, c, l₁, s', _, hth, hst, _, _, _, rfl⟩ |
        ⟨th, hth, ⟨g, hst⟩ | ⟨g, hst⟩, _, rfl⟩
      · exact ⟨{ th with st := s', hist := th.hist ++ l₁, status := th.status },
          by rw [Cfg.get_save _ _ hth]; simp, by simpa using Cfg.get_id hth, by simp [hst]⟩
      · exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
      · exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
    | bar b why =>
      obtain ⟨th, r, hth, hst, _, _, rfl⟩ := he.bar
      exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
  obtain ⟨k₂, h2⟩ := hU.arb_newBar (List.mem_singleton_self _) hth hnd
    (fun m => Logged.delta_self m) .m0
  have hb : th.next ≠ Tid.root := by simp only [Thr.next, hid]; exact Tid.child_ne_root _ _
  refine ⟨f, th.next, hb, [(.root, f)], ArbRun.reach (k := k₂) ?_, List.mem_singleton_self _⟩
  rw [hl]
  exact h2

/-- **On a program with a reachable fault, the runs under `arb` break `UnlabOwn`**: after `badJ`'s
bad join, the faulted main thread creates a barrier (`FVM.Libraries.Concurrency.Pool.Shape`'s
`arb_newBar_logB`), an unlabelled entry about the barrier. So a bridge whose hypothesis asks
`UnlabOwn` of every run of arbitrary continuation with a `ub` fault holds of no program with a
reachable one; the bridges are stated under truncation (`Binding.reports_stop_whole_iff_of`). -/
theorem not_hP :
    ¬ ∀ L i f, PostUB.FaultRun (ε := Empty) .arb BP poB (B.initCfg .m0) L i f →
      B.CommonPo L ∧ B.UnlabOwn L := by
  intro h
  obtain ⟨f, b, hb, hf⟩ := arb_newBar_logB
  exact hb ((h _ _ _ hf).2 (.root, .newBar b) (by simp) rfl b
    (by simp [about, PoolEv.names]))

/-- `logB` is consistent as a whole. -/
theorem wcons_logB : B.WCons logB := cg_of_cgB (by decide +kernel)

/-- `logB` with an unlabelled `newBar` of the main thread appended has the same graph. -/
theorem wcons_logB_newBar (b : Tid) : B.WCons (logB ++ [(.root, .newBar b)]) := by
  have hn : numThr (B.mlog (logB ++ [(.root, .newBar b)])) = numThr (B.mlog logB) := by
    rw [show B.mlog (logB ++ [(.root, .newBar b)]) = B.mlog logB ++ [(B.thr .root, .newBar b)] by
      simp [Binding.mlog], nthr_snoc]
    have : B.thr .root + 1 ≤ numThr (B.mlog logB) := by decide +kernel
    omega
  have hg : B.graph (logB ++ [(.root, .newBar b)]) = B.graph logB := by
    show B.graphN _ (numThr _) = B.graphN _ (numThr _)
    rw [hn]
    have := Binding.graphN_erase_unlab (b := B) (A := logB) (B := [])
      (x := ((.root : Tid), (.newBar b : PoolEv Empty _))) rfl (numThr (B.mlog logB))
    simpa using this
  unfold Binding.WCons Binding.CG
  rw [hg]
  exact wcons_logB

/-- **The moves of the runs under `arb` break `UnlabOwn` too, with their log consistent as a
whole**: the run of `not_hP`, read as the moves of the move system (`arbSys`), has the log of
`logB` and the barrier's creation, which has `logB`'s graph. So a whole-step bridge whose
hypothesis asks `UnlabOwn` of the moves of every run of arbitrary continuation consistent as a
whole holds of no program with a reachable fault; it is stated over the moves of the runs that end
at their first fault (`StopMoves`, `Binding.reports_stop_whole_iff_blocks`). -/
theorem not_hP_blocks :
    ¬ ∀ ms, (∃ t, (arbSys (B.prog badJ pick) poB (Binding.prog_blind hμ badJ pick)
        (Binding.prog_extFree badJ pick)).Runs (B.initCfg .m0, []) ms t) → B.WCons (logOf ms) →
      B.UnlabOwn (logOf ms) := by
  intro h
  obtain ⟨f, l, k, l', k', hr, he, hl⟩ := faultRun_logB
  have hk : f.kind BP.kind BP.poolKinds = .ub :=
    kind_ub_of_stop (fun _ => rfl) ⟨l, k, l', k', hr, he, hl⟩
  have hU : PostUB.Reach .arb BP poB (B.initCfg .m0) (l ++ l') k' [(.root, f)] :=
    .fault rfl hk hr.toPostUB (fun _ h => by cases h) he
  obtain ⟨th, hth, hid, hnd⟩ : ∃ th, k'.get .root = some th ∧ th.id = .root ∧
      ∀ r, th.status ≠ .done r := by
    cases f with
    | err e => exact e.elim
    | join t =>
      rcases he.join with ⟨th, c, l₁, s', _, hth, hst, _, _, _, rfl⟩ |
        ⟨th, hth, ⟨g, hst⟩ | ⟨g, hst⟩, _, rfl⟩
      · exact ⟨{ th with st := s', hist := th.hist ++ l₁, status := th.status },
          by rw [Cfg.get_save _ _ hth]; simp, by simpa using Cfg.get_id hth, by simp [hst]⟩
      · exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
      · exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
    | bar b why =>
      obtain ⟨th, r, hth, hst, _, _, rfl⟩ := he.bar
      exact ⟨th, hth, Cfg.get_id hth, by simp [hst]⟩
  obtain ⟨k₂, h2⟩ := hU.arb_newBar (List.mem_singleton_self _) hth hnd
    (fun m => Logged.delta_self m) .m0
  have hb : th.next ≠ Tid.root := by simp only [Thr.next, hid]; exact Tid.child_ne_root _ _
  obtain ⟨ms, hms, hlog⟩ := PostUB.Reach.runs (Binding.prog_blind hμ badJ pick)
    (Binding.prog_extFree badJ pick) h2
  rw [← hl] at hlog
  have hw : B.WCons (logOf ms) := by rw [hlog]; exact wcons_logB_newBar _
  have hown := h ms ⟨_, hms⟩ hw
  rw [hlog] at hown
  exact hb (hown (.root, .newBar th.next) (by simp) rfl th.next
    (by simp [about, PoolEv.names]))

/-! ## Barrier events -/

/-- The main thread creates barrier `[0]` and spawns `[1]`; both arrive at its phase `0`. -/
def logA : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .arrive [0] 0), ([1], .arrive [0] 0)]

/-- **Two arrivals at one phase are not ordered by the graph**: the main thread's, its thread's
last event, has no program-order successor. -/
theorem not_commonPo_logA : ¬ B.CommonPo logA := by
  intro h
  have hpo := h [([], .newBar [0]), ([], .spawn [1])] ([], .arrive [0] 0) []
    ([1], .arrive [0] 0) [] rfl (by decide) (by decide) (by decide)
  have he : B.evAfter [([], .newBar [0]), ([], .spawn [1])] ([], .arrive [0] 0) = ⟨0, 1⟩ := by
    decide +kernel
  rw [he] at hpo
  obtain ⟨c, hc⟩ := transGen_head hpo
  change (B.graph logA).poStep ⟨0, 1⟩ c at hc
  have hl : (B.graph logA).lab ⟨0, 1⟩ = some (.arrive (Tid.enc [0]) 0) := by decide +kernel
  have hlen : (B.graph logA).len 0 = 2 := by decide +kernel
  have hnoJ : ∀ c ∈ (B.graph logA).events, (B.graph logA).lab c ≠ some (.join 0) := by
    decide +kernel
  have hnoL : ∀ c ∈ (B.graph logA).events, ∀ d,
      (B.graph logA).lab c ≠ some (.leave (Tid.enc [0]) 0 d) := by
    have hall : (B.graph logA).events.all (fun c => match (B.graph logA).lab c with
        | some (.leave b n _) => !(b == Tid.enc [0] && n == 0)
        | _ => true) = true := by decide +kernel
    intro c hc d h
    have := List.all_eq_true.mp hall c hc
    simp [h] at this
  have hev : ∀ c l, (B.graph logA).lab c = some l → c ∈ (B.graph logA).events := fun c l hcl =>
    (Graph.mem_events c).mpr (Graph.mem_of_lab hcl)
  rcases Graph.poStep_iff_union.mp hc with ⟨ht, hi, hm⟩ | ⟨hs, -⟩ | ⟨hj, -⟩ | ⟨u, hs, -⟩ | (⟨u, he', hs⟩ | ⟨u, hj, -⟩) |
    ⟨β, n, ⟨ha, d, hb⟩ | ⟨ha, -⟩⟩
  · have := (Graph.mem_iff c).mp hm
    change 1 < c.idx at hi
    rw [← ht] at this
    change c.idx < (B.graph logA).len 0 at this
    omega
  · rw [hl] at hs; cases hs
  · exact hnoJ c (hev _ _ hj) hj
  · rw [hl] at hs; cases hs
  · rw [hl] at he'; cases he'
  · rw [hl] at hj; cases hj
  · rw [hl] at ha
    simp only [Option.some.injEq, Lab.arrive.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact hnoL c (hev _ _ hb) _ hb
  · rw [hl] at ha; cases ha

/-- The main thread creates barrier `[0]` (two members) and spawns `[1]` and `[2]`; `[1]` reads
`x = 1` from `[2]`'s write, then drops out of the barrier, a drop of kind `k`; `[2]` arrives at
phase `0`, which the drop completes, leaves it and writes `x := 1`. -/
def logD (k : DropKind) : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .mem (.read 0 1 (.plain, some 1))),
    ([1], .drop [0] 0 k), ([2], .arrive [0] 0), ([2], .leave [0] 0 (some 0)),
    ([2], .mem (.write 0 1 (.plain, some 1)))]

/-- **An unsynchronised drop: the log is not consistent as a whole either.** The drop gives the
graph no program-order edge to the leave, but a causal edge (`Lab.cauEdge`), which SC's causal axiom
keeps acyclic with program order and reads-from, so the read cannot take its value from the write
after the leave. -/
theorem not_wcons_logD_silent : ¬ B.WCons (logD .unsync) := by
  intro h
  have hW : (graphL (logD .unsync)).Wf := graph_eq _ ▸ h.1
  have hc : (SC.cat : Cat Mode Nat Nat Empty).cons .anyValue (graphL (logD .unsync)) :=
    graph_eq _ ▸ h.2.1.1
  have hb := (consB_iff rfl hW coOf_iff (fun e he => (mem_events e).mpr he)
    (by decide +kernel)).mpr hc
  revert hb
  decide +kernel

/-- **A synchronising drop: the log is not consistent as a whole.** The drop precedes the leave as
an arrival does, so the read comes before the write it reads from in program order. -/
theorem not_wcons_logD_sync : ¬ B.WCons (logD .sync) := by
  intro h
  have hW : (graphL (logD .sync)).Wf := graph_eq _ ▸ h.1
  have hc : (SC.cat : Cat Mode Nat Nat Empty).cons .anyValue (graphL (logD .sync)) :=
    graph_eq _ ▸ h.2.1.1
  have hb := (consB_iff rfl hW coOf_iff (fun e he => (mem_events e).mpr he)
    (by decide +kernel)).mpr hc
  revert hb
  decide +kernel

/-! ## What the barrier bridge's hypotheses cannot be on the pool's logs -/

/-- **A barrier's creation is an unlabelled entry about the barrier**, so `UnlabOwn` fails on every
log with one. -/
theorem not_unlabOwn_logA : ¬ B.UnlabOwn logA := fun h =>
  absurd (h ([], .newBar [0]) (by simp [logA]) rfl [0] (by decide)) (by decide)

/-- From a start that holds barrier `[0]` at phase `1`: `[1]` tests it and finds phase `0`
completed, then `[2]` tests it and finds phase `1` open. -/
def logT : Lg := [([1], .test [0] 1 (some 0) (some 0)), ([2], .test [0] 1 none none)]

/-- **The bridges take a true test and no open one** (`NoOpenTest`): the log of the true test alone
has no open test, though it has a test (`NoTest` fails), and the whole log has an open one. -/
theorem noOpenTest_logT :
    NoOpenTest (logT.take 1) ∧ ¬ NoTest (logT.take 1) ∧ ¬ NoOpenTest logT :=
  ⟨fun e he b n d => by simp [logT] at he; subst he; simp,
    fun h => h ([1], .test [0] 1 (some 0) (some 0)) (by simp [logT]) [0] 1 (some 0) (some 0) rfl,
    fun h => h ([2], .test [0] 1 none none) (by simp [logT]) [0] 1 none rfl⟩

/-- **A true test is labelled**, as the leave of the phase it found completed, so the log of the
true test alone has `UnlabOwn`. -/
theorem unlabOwn_logT_true : B.UnlabOwn (logT.take 1) := by
  intro x hx hl
  simp [logT] at hx
  subst hx; simp [Binding.lab, Binding.plab, PoolEv.labVia] at hl

/-- **A test that found its phase open is an unlabelled entry about its barrier**, so `UnlabOwn`
fails on the whole log. -/
theorem not_unlabOwn_logT : ¬ B.UnlabOwn logT := fun h =>
  absurd (h ([2], .test [0] 1 none none) (by simp [logT]) rfl [0] (by decide)) (by decide)

/-- The main thread creates barrier `[0]` and spawns `[1]`, which arrives at its phase `0`; the
main thread then joins `[0]`, which is no thread: a failed join (`absent`), a fault. -/
def logJB : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([1], .arrive [0] 0), ([], .badJoin [0] .absent)]

/-- **`logJB` has the pool's shape from a start with the main thread alone, and one failed join**:
it meets every hypothesis of `Binding.commonPoNK_of_shape` but `BarApart`, which the failed join of
the barrier's id breaks (`not_barApart_logJB`). -/
theorem shape_logJB : LogShape k0 logJB ∧ FailOnce logJB := by
  refine ⟨?_, failOnce_of_badJoins (by decide)⟩
  have step : ∀ (L : Lg) e, LogShape k0 L → EvOk k0 L e →
      LogShape k0 (L ++ [e]) := fun L e hL he => hL.append fun A e' B' h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using he
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases A <;> simp at h
  show LogShape k0 ((([] ++ [_]) ++ [_]) ++ [_] ++ [_])
  refine step _ _ (step _ _ (step _ _ (step _ _ (LogShape.nil _) ?_) ?_) ?_) ?_ <;>
    simp (config := { decide := true }) [EvOk, TagOk, PeOk, JoinFail.Holds]

/-- **A failed join naming a barrier is about the barrier and unordered with its arrivals**: the
arrival, its thread's last event, has no program-order successor, so `CommonPo` fails. -/
theorem not_commonPo_logJB : ¬ B.CommonPo logJB := by
  intro h
  have hpo := h [([], .newBar [0]), ([], .spawn [1])] ([1], .arrive [0] 0) []
    ([], .badJoin [0] .absent) [] rfl (by decide) (by decide) (by decide)
  have he : B.evAfter [([], .newBar [0]), ([], .spawn [1])] ([1], .arrive [0] 0) = ⟨2, 0⟩ := by
    decide +kernel
  rw [he] at hpo
  obtain ⟨c, hc⟩ := transGen_head hpo
  change (B.graph logJB).poStep ⟨2, 0⟩ c at hc
  have hl : (B.graph logJB).lab ⟨2, 0⟩ = some (.arrive 1 0) := by decide +kernel
  have hlen : (B.graph logJB).len 2 = 1 := by decide +kernel
  have hnoJ : ∀ c ∈ (B.graph logJB).events, (B.graph logJB).lab c ≠ some (.join 2) := by
    decide +kernel
  have hnoL : ∀ c ∈ (B.graph logJB).events, ∀ d, (B.graph logJB).lab c ≠ some (.leave 1 0 d) := by
    have hall : (B.graph logJB).events.all (fun c => match (B.graph logJB).lab c with
        | some (.leave b n _) => !(b == 1 && n == 0)
        | _ => true) = true := by decide +kernel
    intro c hc d h
    have := List.all_eq_true.mp hall c hc
    simp [h] at this
  have hev : ∀ c l, (B.graph logJB).lab c = some l → c ∈ (B.graph logJB).events := fun c l hcl =>
    (Graph.mem_events c).mpr (Graph.mem_of_lab hcl)
  rcases Graph.poStep_iff_union.mp hc with ⟨ht, hi, hm⟩ | ⟨hs, -⟩ | ⟨hj, -⟩ | ⟨u, hs, -⟩ | (⟨u, he', hs⟩ | ⟨u, hj, -⟩) |
    ⟨β, n, ⟨ha, d, hb⟩ | ⟨ha, -⟩⟩
  · have := (Graph.mem_iff c).mp hm
    change 0 < c.idx at hi
    rw [← ht] at this
    change c.idx < (B.graph logJB).len 2 at this
    omega
  · rw [hl] at hs; cases hs
  · exact hnoJ c (hev _ _ hj) hj
  · rw [hl] at hs; cases hs
  · rw [hl] at he'; cases he'
  · rw [hl] at hj; cases hj
  · rw [hl] at ha
    simp only [Option.some.injEq, Lab.arrive.injEq, and_true] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact hnoL c (hev _ _ hb) _ hb
  · rw [hl] at ha; cases ha

/-- **The failed join of the barrier's id breaks `BarApart`**: it names the barrier, and is no
barrier event. -/
theorem not_barApart_logJB : ¬ BarApart logJB := fun h =>
  absurd ((h ([], .newBar [0]) (by simp [logJB]) [0] rfl ([], .badJoin [0] .absent)
    (by simp [logJB])).2 rfl) (by decide)

/-- **The bridge that keeps a log order keeps the arrival before the failed join**: a failed join
is an entry whose order it takes from the log (`PoolEv.logKept`). -/
theorem keptLog_logJB : B.KeptLog logJB ⟨2, 0⟩ ⟨0, 1⟩ :=
  ⟨[([], .newBar [0]), ([], .spawn [1])], ([1], .arrive [0] 0), [], ([], .badJoin [0] .absent), [],
    rfl, .inr (.inr rfl), by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- The main thread creates barrier `[0]` (two members, not strict) and spawns `[1]` and `[2]`;
`[1]` reads `x = 1`, then arrives at phase `0`; `[2]` drops out of the barrier, a synchronising
drop, which completes the phase, then writes `x := 1`, the write `[1]` read; `[1]` leaves the
phase. At a strict barrier the drop after an arrival is a fault (`Bar.drop`), so the log is a run
only at a barrier that is not strict. -/
def logDS : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .mem (.read 0 1 (.plain, some 1))),
    ([1], .arrive [0] 0), ([2], .drop [0] 0 .sync), ([2], .mem (.write 0 1 (.plain, some 1))),
    ([1], .leave [0] 0 (some 0))]

/-- **A synchronising drop does not block**: the log is consistent as a whole. -/
theorem wcons_logDS : B.WCons logDS := cg_of_cgB (by decide +kernel)

/-- **The barrier's log order closes a cycle with no unsynchronised drop**: `[1]`'s arrival is
before `[2]`'s drop in the log, the drop before `[2]`'s write in program order, the write before
`[1]`'s read in reads-from, and the read before the arrival in program order. So the acyclicity the
barrier bridge asks (`prefixReachable_wholeB_bar`) fails on a log consistent as a whole with no
unsynchronised drop; an in-order run of the same moves drops first, which the barrier's order
forbids. -/
theorem not_acyclic_logDS : ¬ Acyclic (fun a c => ((B.graph logDS).porfStep a c ∨
    B.KeptLog logDS a c) ∧ (B.graph logDS).mem a ∧ (B.graph logDS).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logDS).events → (B.graph logDS).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have sb : ∀ a c : Eid, a.tid = c.tid → a.idx < c.idx → a ∈ (B.graph logDS).events →
      c ∈ (B.graph logDS).events → ((B.graph logDS).porfStep a c ∨ B.KeptLog logDS a c) ∧
        (B.graph logDS).mem a ∧ (B.graph logDS).mem c :=
    fun a c ht hi ha hc => ⟨.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm c hc⟩))), hm a ha, hm c hc⟩
  have hbar : B.KeptLog logDS ⟨2, 1⟩ ⟨4, 0⟩ :=
    ⟨[([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
      ([1], .mem (.read 0 1 (.plain, some 1)))], ([1], .arrive [0] 0), [], ([2], .drop [0] 0 .sync),
      [([2], .mem (.write 0 1 (.plain, some 1))), ([1], .leave [0] 0 (some 0))], rfl, .inl ⟨rfl, rfl⟩,
      by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
  have hrf : (B.graph logDS).rfE ⟨4, 1⟩ ⟨2, 0⟩ := by decide +kernel
  apply h ⟨2, 1⟩
  refine .trans (.single ⟨.inr hbar, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single (sb ⟨4, 0⟩ ⟨4, 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  refine .trans (.single ⟨.inl (.inr hrf), hm _ (by decide +kernel),
    hm _ (by decide +kernel)⟩) ?_
  exact .single (sb ⟨2, 0⟩ ⟨2, 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))

/-- The main thread creates barrier `[0]` (one member) and spawns `[1]` and `[2]`; `[1]` reads
`x = 1`, arrives at phase `0`, which its arrival completes, and leaves it; `[2]`, which took no
part in phase `0`, arrives at phase `1`, leaves it and writes `x := 1`, the write `[1]` read. -/
def logF : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .mem (.read 0 1 (.plain, some 1))),
    ([1], .arrive [0] 0), ([1], .leave [0] 0 (some 0)), ([2], .arrive [0] 1), ([2], .leave [0] 1 (some 1)),
    ([2], .mem (.write 0 1 (.plain, some 1)))]

/-- **A thread may arrive at a phase it took no part in before**: the log is consistent as a
whole. -/
theorem wcons_logF : B.WCons logF := cg_of_cgB (by decide +kernel)

/-- **The barrier's log order closes a cycle with no drop at all**: `[1]`'s arrival at phase `0`
is before `[2]`'s at phase `1` in the log, and `[2]`'s leave and write, then `[1]`'s read, lead
back to it; no program-order edge joins the two phases, since `[2]` took no part in phase `0`. -/
theorem not_acyclic_logF : ¬ Acyclic (fun a c => ((B.graph logF).porfStep a c ∨
    B.KeptLog logF a c) ∧ (B.graph logF).mem a ∧ (B.graph logF).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logF).events → (B.graph logF).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have sb : ∀ a c : Eid, a.tid = c.tid → a.idx < c.idx → a ∈ (B.graph logF).events →
      c ∈ (B.graph logF).events → ((B.graph logF).porfStep a c ∨ B.KeptLog logF a c) ∧
        (B.graph logF).mem a ∧ (B.graph logF).mem c :=
    fun a c ht hi ha hc => ⟨.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm c hc⟩))), hm a ha, hm c hc⟩
  have hbar : B.KeptLog logF ⟨2, 1⟩ ⟨4, 0⟩ :=
    ⟨[([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
      ([1], .mem (.read 0 1 (.plain, some 1)))], ([1], .arrive [0] 0), [([1], .leave [0] 0 (some 0))],
      ([2], .arrive [0] 1), [([2], .leave [0] 1 (some 1)), ([2], .mem (.write 0 1 (.plain, some 1)))],
      rfl, .inl ⟨rfl, rfl⟩, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
  have hrf : (B.graph logF).rfE ⟨4, 2⟩ ⟨2, 0⟩ := by decide +kernel
  apply h ⟨2, 1⟩
  refine .trans (.single ⟨.inr hbar, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single (sb ⟨4, 0⟩ ⟨4, 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  refine .trans (.single (sb ⟨4, 1⟩ ⟨4, 2⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  refine .trans (.single ⟨.inl (.inr hrf), hm _ (by decide +kernel),
    hm _ (by decide +kernel)⟩) ?_
  exact .single (sb ⟨2, 0⟩ ⟨2, 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))

/-! ## The events that order nothing

A spawn that orders nothing, a detach, an arrival that synchronises with nothing and a failed join
of a detached thread are labelled, with no edge of their own: a log with each has `UnlabOwn`, and
`CommonPo` fails when one of them is paired with an event of the thread it names. -/

/-- **An event whose label orders nothing across threads, last in its thread, has no program-order
successor**: no edge of its own leaves it (`Lab.syncs`), no event of its thread comes after it, and
no join of its thread follows it. -/
theorem not_poStep_of_last {Md X V O : Type} {G : Graph Md X V O} {a c : Eid} {l : Lab Md X V O}
    (hl : G.lab a = some l) (hs : l.syncs = false) (hlen : G.len a.tid ≤ a.idx + 1)
    (hj : ∀ c ∈ G.events, G.lab c ≠ some (.join a.tid)) : ¬ G.poStep a c := by
  intro h
  rcases Graph.poStep_iff_union.mp h with ⟨ht, hi, hm⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨u, h1, -⟩ |
    (⟨u, h1, -⟩ | ⟨u, h1, -⟩) | ⟨β, n, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · have := (Graph.mem_iff c).mp hm
    rw [← ht] at this
    omega
  · rw [hl] at h1; cases h1; simp [Lab.syncs] at hs
  · exact hj c ((Graph.mem_events c).mpr (Graph.mem_of_lab h1)) h1
  all_goals (rw [hl] at h1; cases h1; simp [Lab.syncs] at hs)

/-- The main thread starts `[0]` with a spawn that orders nothing; `[0]` writes `x := 1`; the main
thread detaches `[0]`, arrives at phase `0` of barrier `[1]` with an arrival that synchronises with
nothing, then joins `[0]`, which fails, `[0]` being detached. -/
def logK : Lg :=
  [([], .spawn [0] .unsync), ([0], .mem (.write 0 1 (.plain, some 1))), ([], .detach [0]),
    ([], .arrive [1] 0 .unsync), ([], .badJoin [0] .detached)]

/-- **Every entry of `logK` is labelled.** -/
theorem labelled_logK : ∀ e ∈ logK, (B.lab e).isSome := by decide

/-- `logK` has the pool's shape from a start with the main thread alone. -/
theorem shape_logK : LogShape k0 logK := by
  have step : ∀ (L : Lg) e, LogShape k0 L → EvOk k0 L e →
      LogShape k0 (L ++ [e]) := fun L e hL he => hL.append fun A e' B' h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using he
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases A <;> simp at h
  show LogShape k0 ((([] ++ [_]) ++ [_]) ++ [_] ++ [_] ++ [_])
  refine step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (LogShape.nil _) ?_) ?_) ?_) ?_) ?_ <;>
    simp (config := { decide := true }) [EvOk, TagOk, PeOk, JoinFail.Holds]

/-- **A log with a spawn that orders nothing, a detach, an arrival that synchronises with nothing
and a failed join of a detached thread has `UnlabOwn`**: all are labelled
(`Binding.unlabOwn_of_labBar`). -/
theorem unlabOwn_logK : B.UnlabOwn logK :=
  Binding.unlabOwn_of_labBar shape_logK (fun e he _ => labelled_logK e he)
    fun e he => Binding.global_of_lab (labelled_logK e he)

/-- The main thread reads `x = 1`, then starts `[0]` with a spawn that orders nothing; `[0]` writes
`x := 1`, the write the read takes. -/
def logAg : Lg :=
  [([], .mem (.read 0 1 (.plain, some 1))), ([], .spawn [0] .unsync),
    ([0], .mem (.write 0 1 (.plain, some 1)))]

/-- **A spawn that orders nothing is unordered with its child's events**: the spawn, its thread's
last event, has no program-order successor, so `CommonPo` fails. -/
theorem not_commonPo_logAg : ¬ B.CommonPo logAg := by
  intro h
  have hpo := h [([], .mem (.read 0 1 (.plain, some 1)))] ([], .spawn [0] .unsync) []
    ([0], .mem (.write 0 1 (.plain, some 1))) [] rfl (by decide) (by decide) (by decide)
  have he : B.evAfter [([], .mem (.read 0 1 (.plain, some 1)))] ([], .spawn [0] .unsync) =
      ⟨0, 1⟩ := by decide +kernel
  rw [he] at hpo
  obtain ⟨c, hc⟩ := transGen_head hpo
  change (B.graph logAg).poStep ⟨0, 1⟩ c at hc
  exact not_poStep_of_last (l := .spawn 1 .unsync) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) hc

/-- **The log is not consistent as a whole**: no `po ∪ rf` cycle closes, since no program-order
edge leaves the spawn, but the causal edge from the spawn to the child's write closes one with the
read, which SC's causal axiom rejects. -/
theorem not_wcons_logAg : ¬ B.WCons logAg := by
  intro h
  have hW : (graphL logAg).Wf := graph_eq _ ▸ h.1
  have hc : (SC.cat : Cat Mode Nat Nat Empty).cons .anyValue (graphL logAg) :=
    graph_eq _ ▸ h.2.1.1
  have hb := (consB_iff rfl hW coOf_iff (fun e he => (mem_events e).mpr he)
    (by decide +kernel)).mpr hc
  revert hb
  decide +kernel

/-- **Not consistent in its own order**: the read names key `1`, which no write before it has; no
run of the log's events orders the write before the read, the spawn preceding the write. -/
theorem not_cons_logAg : ¬ B.Cons logAg := fun h =>
  not_wf_of_srcOf_missing (lab := B.plab) (src := PoolEv.src B.rsrc) (key := PoolEv.key B.wkey)
    (r := ⟨0, 0⟩) (by decide +kernel) (h 1).1

/-- **The kept order closes a cycle**: the read before the spawn in program order, the spawn before
the child's write in the kept log order (a spawn that orders nothing, `PoolEv.logKept`), the write
before the read in reads-from. So the bridge that keeps a log order does not cover the log, as no
interleaving reads the write in order. -/
theorem not_acyclic_logAg : ¬ Acyclic (fun a c => ((B.graph logAg).porfStep a c ∨
    B.KeptLog logAg a c) ∧ (B.graph logAg).mem a ∧ (B.graph logAg).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logAg).events → (B.graph logAg).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have hkept : B.KeptLog logAg ⟨0, 1⟩ ⟨1, 0⟩ :=
    ⟨[([], .mem (.read 0 1 (.plain, some 1)))], ([], .spawn [0] .unsync), [],
      ([0], .mem (.write 0 1 (.plain, some 1))), [], rfl, .inr (.inl rfl), by decide, by decide,
      by decide, by decide +kernel, by decide +kernel⟩
  have hrf : (B.graph logAg).rfE ⟨1, 0⟩ ⟨0, 0⟩ := by decide +kernel
  have hsb : (B.graph logAg).porfStep ⟨0, 0⟩ ⟨0, 1⟩ :=
    .inl (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, hm _ (by decide +kernel)⟩))
  apply h ⟨0, 0⟩
  refine .trans (.single ⟨.inl hsb, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single ⟨.inr hkept, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  exact .single ⟨.inl (.inr hrf), hm _ (by decide +kernel), hm _ (by decide +kernel)⟩

/-- `logAg` has the pool's shape from a start with the main thread alone. -/
theorem shape_logAg : LogShape k0 logAg := by
  have step : ∀ (L : Lg) e, LogShape k0 L → EvOk k0 L e →
      LogShape k0 (L ++ [e]) := fun L e hL he => hL.append fun A e' B' h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using he
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases A <;> simp at h
  show LogShape k0 ((([] ++ [_]) ++ [_]) ++ [_])
  refine step _ _ (step _ _ (step _ _ (LogShape.nil _) ?_) ?_) ?_ <;>
    simp (config := { decide := true }) [EvOk, TagOk, PeOk]

/-- **Along `po ∪ rf ∪ cau` the spawn that orders nothing is ordered with its child's write**: the
causal edge from the spawn to the write joins them (`Binding.commonPoCau_of_shape`), where program
order does not (`not_commonPo_logAg`). -/
theorem commonPoCau_logAg :
    B.CommonPoVia (B.graph logAg).porfcStep logAg (numThr (B.mlog logAg)) :=
  Binding.commonPoCau_of_shape (fun t => Cfg.init_joinedB _ _ _ t) shape_logAg
    (failOnce_of_badJoins (by decide))
    (fun e he => by simp [logAg] at he; rcases he with rfl | rfl | rfl <;> rfl)
    (by intro e he t; simp [logAg] at he; rcases he with rfl | rfl | rfl <;> simp)

/-- **The causal axiom rejects the graph of `logAg`**: the read before the spawn in program order,
the spawn before the child's write by a causal edge, the write before the read in reads-from. -/
theorem not_causal_logAg : ¬ (Cat.causalAx : Ax Mode Nat Nat Empty).holds (B.graph logAg) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logAg).events → (B.graph logAg).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have hcau : (B.graph logAg).cau ⟨0, 1⟩ ⟨1, 0⟩ := by decide +kernel
  have hrf : (B.graph logAg).rfE ⟨1, 0⟩ ⟨0, 0⟩ := by decide +kernel
  have hsb : (B.graph logAg).po ⟨0, 0⟩ ⟨0, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, hm _ (by decide +kernel)⟩))
  exact Graph.causalAx_iff.mp h _ _ hcau
    (.inr ((Relation.TransGen.single (.inl (.inr hrf))).tail (.inl (.inl hsb))))

/-- **SC with the causal axiom rejects it**, so a binding to such a model judges the run as a whole
with no fault, as it does in order (`not_cons_logAg`); SC now ends with the axiom
(`not_wcons_logAg`). -/
theorem not_scC_logAg (src : Sourceless) :
    ¬ ({ SC.cat with axs := SC.cat.axs ++ [Cat.causalAx] } : Cat Mode Nat Nat Empty).cons src
      (B.graph logAg) :=
  fun h => not_causal_logAg (h.2.2 _ (by simp))

/-- **Along facets the spawn that orders nothing is kept on no pair**: its entries about a common
facet are joined along `po ∪ rf ∪ cau` and the edges into the log's last failed join
(`Binding.commonPoF_of_shape`), the spawn's pair with the child's write by a causal edge, and the
barrier pairs the bridges along facets keep are none (`Binding.KeptBar`). The kept log order's
cycle (`not_acyclic_logAg`) is then a cycle of `po ∪ rf ∪ cau`, which the causal axiom rejects
(`not_causal_logAg`): no hypothesis on the other labelled entries is left
(`Binding.acyclic_keptBar`). -/
theorem commonPoF_logAg : B.CommonPoDep aboutF (fun a c => (B.graph logAg).porfcStep a c ∨
    B.IntoFail logAg a c) logAg (numThr (B.mlog logAg)) ∧ ∀ a c, ¬ B.KeptBar logAg a c := by
  refine ⟨Binding.commonPoF_of_shape shape_logAg
    (fun e he => by simp [logAg] at he; rcases he with rfl | rfl | rfl <;> rfl)
    (fun A e C h hj => ?_), fun a c ⟨A, d, Bl, e, C, hL, hd, _⟩ => ?_⟩
  · have he : e ∈ logAg := by rw [h]; simp
    simp [logAg] at he
    rcases he with rfl | rfl | rfl <;> simp [PoolEv.isBadJoin] at hj
  · have hdL : d ∈ logAg := by rw [hL]; simp
    simp [logAg] at hdL
    rcases hdL with rfl | rfl | rfl <;> simp [PoolEv.isBarOrRdv] at hd

/-- The main thread spawns `[0]`, then detaches it; `[0]` writes `x := 1`. -/
def logDt : Lg :=
  [([], .spawn [0]), ([], .detach [0]), ([0], .mem (.write 0 1 (.plain, some 1)))]

/-- **A detach is unordered with the detached thread's later events**: the detach, its thread's
last event, has no program-order successor, so `CommonPo` fails. -/
theorem not_commonPo_logDt : ¬ B.CommonPo logDt := by
  intro h
  have hpo := h [([], .spawn [0])] ([], .detach [0]) [] ([0], .mem (.write 0 1 (.plain, some 1)))
    [] rfl (by decide) (by decide) (by decide)
  have he : B.evAfter [([], .spawn [0])] ([], .detach [0]) = ⟨0, 1⟩ := by decide +kernel
  rw [he] at hpo
  obtain ⟨c, hc⟩ := transGen_head hpo
  change (B.graph logDt).poStep ⟨0, 1⟩ c at hc
  exact not_poStep_of_last (l := .detach 1) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) hc

/-- The main thread spawns `[0]`, reads `x = 1`, then spawns `[1]`; `[0]` detaches `[1]`, then
writes `x := 1`, the write the read takes. The detach succeeds only once `[1]` exists, so every run
puts the read before the write. -/
def logDtR : Lg :=
  [([], .spawn [0]), ([], .mem (.read 0 1 (.plain, some 1))), ([], .spawn [1]),
    ([0], .detach [1]), ([0], .mem (.write 0 1 (.plain, some 1)))]

/-- `logDtR` has the pool's shape from a start with the main thread alone. -/
theorem shape_logDtR : LogShape k0 logDtR := by
  have step : ∀ (L : Lg) e, LogShape k0 L → EvOk k0 L e →
      LogShape k0 (L ++ [e]) := fun L e hL he => hL.append fun A e' B' h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using he
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases A <;> simp at h
  show LogShape k0 ((((([] ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_])
  refine step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (LogShape.nil _) ?_) ?_) ?_) ?_) ?_ <;>
    simp (config := { decide := true }) [EvOk, TagOk, PeOk]

/-- **SC rejects it, through its causal axiom**: no edge of `po ∪ rf` orders the read after the
write, the detach ordering nothing with the spawn in program order, but the causal edge from the
spawn to the detach does. -/
theorem not_wcons_logDtR : ¬ B.WCons logDtR := by
  intro h
  have hW : (graphL logDtR).Wf := graph_eq _ ▸ h.1
  have hc : (SC.cat : Cat Mode Nat Nat Empty).cons .anyValue (graphL logDtR) :=
    graph_eq _ ▸ h.2.1.1
  have hb := (consB_iff rfl hW coOf_iff (fun e he => (mem_events e).mpr he)
    (by decide +kernel)).mpr hc
  revert hb
  decide +kernel

/-- **Along facets and `po ∪ rf ∪ cau` its entries about a common facet are joined**
(`Binding.commonPoF_of_shape`): the detach of `[1]` is about `[1]`'s claim, after `[1]`'s spawn by
a causal edge, and about no facet `[1]`'s own events are about. -/
theorem commonPoF_logDtR : B.CommonPoDep aboutF (fun a c => (B.graph logDtR).porfcStep a c ∨
    B.IntoFail logDtR a c) logDtR (numThr (B.mlog logDtR)) :=
  Binding.commonPoF_of_shape shape_logDtR
    (fun e he => by simp [logDtR] at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun A e B h he => by
      have : e ∈ logDtR := by rw [h]; simp
      simp only [logDtR, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [PoolEv.isBadJoin] at he)

/-- **The causal axiom rejects its graph**: the read before `[1]`'s spawn in program order, the
spawn before the detach by a causal edge, the detach before the write in program order, the write
before the read in reads-from. -/
theorem not_causal_logDtR : ¬ (Cat.causalAx : Ax Mode Nat Nat Empty).holds (B.graph logDtR) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logDtR).events → (B.graph logDtR).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have hcau : (B.graph logDtR).cau ⟨0, 2⟩ ⟨1, 0⟩ := by decide +kernel
  have hrf : (B.graph logDtR).rfE ⟨1, 1⟩ ⟨0, 1⟩ := by decide +kernel
  have hsb₀ : (B.graph logDtR).po ⟨0, 1⟩ ⟨0, 2⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, hm _ (by decide +kernel)⟩))
  have hsb₁ : (B.graph logDtR).po ⟨1, 0⟩ ⟨1, 1⟩ :=
    .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, hm _ (by decide +kernel)⟩))
  exact Graph.causalAx_iff.mp h _ _ hcau (.inr (((Relation.TransGen.single (.inl (.inl hsb₁))).tail
    (.inl (.inr hrf))).tail (.inl (.inl hsb₀))))

/-- **SC with the causal axiom rejects it**, as no run reads the write in order. -/
theorem not_scC_logDtR (src : Sourceless) :
    ¬ ({ SC.cat with axs := SC.cat.axs ++ [Cat.causalAx] } : Cat Mode Nat Nat Empty).cons src
      (B.graph logDtR) :=
  fun h => not_causal_logDtR (h.2.2 _ (by simp))

end FVM.Tests.Memory.Binding.RunPoTests
