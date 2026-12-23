import FVM.Libraries.Memory.Binding.Behave
import FVM.Libraries.Memory.WeakModels.Extension.RC11
import FVM.Libraries.Memory.WeakModels.Infinite
import FVM.Tests.Memory.Binding.ToyLang
import FVM.Libraries.Memory.Binding.Check
import FVM.Tests.Memory.Binding.Pool
import FVM.Tests.Memory.WeakModels.Sink

/-!
# A toy language with access modes bound to RC11, lawful on many threads

A test-support module, with its tests. The toy language of `FVM.Tests.Memory.Binding.ToyLang`
(registers read and written, `ToyLang.Req`), with five access modes (`Mode`: plain, relaxed,
release, acquire, SC). Bound to RC11 over registers that start at `0`
(`RC11.splitInit (fun _ => 0) rs`), for a release sequence `rs` that only loops at a sink
(`RC11.RsLoops`: the C++11 and the C++20 ones); races are `ub` (a rule of C11's shape,
`RaceRule.c11`, that makes every race, such as a data race between a plain access and another
access, undefined behaviour).

`toy rs` reads the pool's threads as the model's, and its decoder answers with the choices that
keep the log `pre`-consistent (`ToyLang.binding`). RC11 is fit for the toy (`model_ok`): extensible
by a sink (`RC11.snoc_pre`), and a one-thread consistent graph makes every read see the latest
earlier write (`RC11.seesLatest_of_graph`). Hence `toy_lawful` (`ToyLang.binding_lawful`), and the
instances `toy11_lawful` and `toy20_lawful`.

**Message passing** (`mp mw mr`): the main thread spawns the child `[0]`, which writes the data
`x := 1` relaxed and the flag `y := 1` with mode `mw`; the main thread reads the flag with mode
`mr`, then the data relaxed. The pool computes the run where the child `[0]` runs first and the main
thread reads the flag `1` and the data `0` (`run_rlx`, `run_ra`).
* Relaxed (`mw = mr = rlx`): RC11 accepts it in order, so the weak outcome is a behaviour of the
  program under the binding (`rlx_weak`, `rlx_weak20`), and the decoder offers the data read `0`.
* Release/acquire: RC11 rejects every log whose graph has the program's threads with the weak
  values (`mp_ra`, `ra_not_cons`): the flag read reads the release write, which synchronises with
  it, so the data write happens before the data read and is seen; and the decoder offers the data
  read only `1` (`ra_choose`).
* **The runs the pool reaches** (`mpInv_reach`): under every schedule, oracle and decoder of the
  oracle's choices (`pick`, not only the tests' `mpPick`, which names no source key above `9`), the
  log's thread projections are what the threads' statuses say (`MpInv`): the main thread the spawn,
  then its reads as far as it got, the child `[0]` its writes as far as it got. So a run in which
  the main thread has read has the graph of the main thread's labels and a prefix of the child's
  (`graph_of_reach`), and RC11 rejects the weak values on every such graph (`mp_ra_take`: the flag
  read needs the child's second write). Hence **the weak outcome is not a behaviour**: no run the
  pool reaches with outcome `(1, 0)` is accepted (`ra_outcome`, `ra_weak_not`). The pool reaches the
  outcome under both modes (`out_rlx`, `out_ra`); relaxed, it is accepted.

The tests of the extension lemmas (`RC11.snoc_pre`, `SC.snoc_pre_of_sink`,
`RC11.seesLatest_of_graph`) on the model tests' graph `G0` are in
`FVM.Tests.Memory.WeakModels.Extension.RC11`.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.ToyRC11

open FVM.Concurrency Graph FVM.Tests.Memory.Binding.ToyLang

/-! ## The language -/

/-- Access modes: plain (not atomic), relaxed, release, acquire, sequentially consistent. -/
inductive Mode where
  | plain
  | rlx
  | rel
  | acq
  | sc
  deriving DecidableEq, Repr

instance : ModeClass Mode where
  atomic | .plain => false | _ => true
  rel | .rel | .sc => true | _ => false
  acq | .acq | .sc => true | _ => false
  sc | .sc => true | _ => false

variable {O : Type}

/-- The model: RC11 over the release sequence `rs`, on registers that start at `0`. -/
abbrev model (rs : RE Mode Nat Nat O) : SplitModel Mode Nat Nat O := RC11.splitInit (fun _ => 0) rs

/-- **RC11 with initial values is fit for the toy**, for a release sequence that only loops at a
sink: extensible by a sink (`RC11.snoc_pre`), and a one-thread consistent graph makes every read
see the latest earlier write (`RC11.seesLatest_of_graph`). -/
theorem model_ok {rs : RE Mode Nat Nat O} (hrs : RC11.RsLoops rs) : ModelOk (model rs) where
  fin_of_pre _ _ := trivial
  pre_empty G _ hm := ⟨Cat.cons_empty _ _ ‹_› hm, fun r _ _ _ _ hv => by
    cases hl : G.lab r with
    | none => rw [hl] at hv; cases hv
    | some l => exact absurd (mem_of_lab hl) (hm r)⟩
  snoc_pre := RC11.snoc_pre hrs
  seesLatest := RC11.seesLatest_of_graph
  trunc_exact := RC11.truncExact_init _ _

/-! ## The toy on many threads is lawful -/

/-- **The toy bound to RC11 on many threads**, over the release sequence `rs`, races undefined
behaviour (a rule of C11's shape over `rs` whose racing reads get the model's value, every race an
error of kind `ub`). -/
abbrev toy (rs : RE Mode Nat Nat O) : Binding (Req Mode) Empty O Mode Nat Nat O :=
  binding (model rs) (RaceRule.c11 rs .model fun _ _ => some .ub)

/-- **The toy bound to RC11 on many threads is lawful**, for a release sequence that only loops at
a sink. -/
theorem toy_lawful {rs : RE Mode Nat Nat O} (hrs : RC11.RsLoops rs) : (toy rs).Lawful :=
  binding_lawful (model_ok hrs)

/-- **The toy bound to RC11 with the C++11 release sequence is lawful.** -/
instance toy11_lawful : (toy (O := O) RC11.rs11).Lawful := toy_lawful RC11.rs11_loops

/-- **The toy bound to RC11 with the C++20 release sequence is lawful.** -/
instance toy20_lawful : (toy (O := O) RC11.rs20).Lawful := toy_lawful RC11.rs20_loops

/-! ## One-thread agreement on a sequence -/

section OneThreadTests

abbrev TB : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := toy RC11.rs11
abbrev TB20 : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := toy RC11.rs20

/-- `x := 1; r := x`, relaxed, the read answered `v`. -/
def tr (v : Nat) : List (ReqAns (Req Mode)) :=
  [⟨Unit, .write .rlx 0 1, ()⟩, ⟨Nat, .read .rlx 0, v⟩]

theorem seq1 : ∃ s, TB.SeqRun TB.initSeq (tr 1) s := ⟨_, .cons rfl (.cons rfl (.nil _))⟩

theorem not_seq2 : ¬ ∃ s, TB.SeqRun TB.initSeq (tr 2) s := fun h =>
  absurd ((seqRun_iff (O := Empty) (tr 2) (fun _ => 0)).mp h 1 (by decide) .rlx 0 2 rfl)
    (by decide)

/-- **One-thread agreement**: a consistent guessing run answers `1`, under either release
sequence. -/
example : ∃ m H, TB.GRun .root TB.init [] (tr 1) m H ∧ TB.Cons H :=
  (toy11_lawful.one_thread (tr 1)).mp seq1

example : ∃ m H, TB20.GRun .root TB20.init [] (tr 1) m H ∧ TB20.Cons H :=
  (toy20_lawful.one_thread (tr 1)).mp seq1

/-- **No RC11-consistent guessing run answers `2`.** -/
example : ¬ ∃ m H, TB.GRun .root TB.init [] (tr 2) m H ∧ TB.Cons H :=
  fun h => not_seq2 ((toy11_lawful.one_thread (tr 2)).mpr h)

/-- The binding declares races undefined behaviour and truncates after it. -/
example : (∀ l l', TB.rule.err l l' = some .ub) ∧ TB.postUB = .stop := ⟨fun _ _ => rfl, rfl⟩

end OneThreadTests

/-! ## Message passing through the binding -/

section MP

open FVM FVM.Memory
open FVM.Concurrency.Check (mkG wfB okB consB coOf coOf_iff wfB_iff cons_of_check consB_iff)

/-- The toy bound to RC11 over `rs`, with no own events. -/
abbrev B (rs : RE Mode Nat Nat Empty) : Binding (Req Mode) Empty Empty Mode Nat Nat Empty :=
  toy rs

abbrev Lg := TLog Mode Empty

instance (rs : RE Mode Nat Nat Empty) : DecidableEq (Access Nat Nat (B rs).AMd) :=
  inferInstanceAs (DecidableEq (Access Nat Nat (AM Mode)))

/-! ### Deciding the in-order judgement of a toy log under RC11 -/

section Decide

variable (rs : RE Mode Nat Nat Empty)

/-- The graph of a toy log, as lists. -/
def graphL (L : Lg) : Graph Mode Nat Nat Empty :=
  mkG (poolLabels (B rs).plab ((B rs).mlog L) (numThr ((B rs).mlog L))).thr
    (rfList (B rs).plab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) ((B rs).mlog L)
      (numThr ((B rs).mlog L)))
    (coList (B rs).plab (PoolEv.key Prod.snd) ((B rs).mlog L) (numThr ((B rs).mlog L)))

theorem graph_eq (L : Lg) : (B rs).graph L = graphL rs L :=
  poolGraph_eq_mkG _ _ _ fun _ h => lt_nthr h

/-- RC11 over `rs` with initial values accepts the graph of the log, decided. -/
def cgB (L : Lg) : Bool :=
  let thr := (poolLabels (B rs).plab ((B rs).mlog L) (numThr ((B rs).mlog L))).thr
  let rfL := rfList (B rs).plab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) ((B rs).mlog L)
    (numThr ((B rs).mlog L))
  let coL := coList (B rs).plab (PoolEv.key Prod.snd) ((B rs).mlog L) (numThr ((B rs).mlog L))
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    (RC11.cat rs) && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      .anyValue (RC11.cat rs) && initB (mkG thr rfL coL))

theorem cg_of_cgB {L : Lg} (h : cgB rs L = true) : (B rs).CG (B rs).model.toModel L := by
  simp only [cgB, Bool.and_eq_true] at h
  obtain ⟨hw, ⟨hok, hc⟩, hi⟩ := h
  rw [Binding.CG, graph_eq]
  exact ⟨wfB_iff.mp hw, ⟨cons_of_check hw (by rw [FVM.Concurrency.Check.checkB_eq, hok, hc]; rfl),
    initVal_of_initB hi⟩, trivial⟩

/-- The in-order judgement of a toy log, decided on each prefix. -/
def consB' (L : Lg) : Bool := (List.range (L.length + 1)).all fun n => cgB rs (L.take n)

theorem cons_of_consB {L : Lg} (h : consB' rs L = true) : (B rs).Cons L := by
  intro n
  by_cases hn : n ≤ L.length
  · exact cg_of_cgB rs (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  · rw [List.take_of_length_le (by omega)]
    have := cg_of_cgB rs (List.all_eq_true.mp h L.length (List.mem_range.mpr (by omega)))
    rwa [List.take_length] at this

end Decide

/-! ### The program and its runs -/

/-- The controls of `mp`. -/
inductive MCtl where
  | m0 | m1 | m2 (a : Nat) | fin (a b : Nat) | c0 | c1 | c2

/-- **Message passing**: the main thread spawns the child `[0]`, then reads the flag `y` (`1`) with
mode `mr` and the data `x` (`0`) relaxed; the child `[0]` writes `x := 1` relaxed, then `y := 1`
with mode `mw`. The main thread returns the values it read, `(flag, data)`: the weak outcome is
`(1, 0)`. -/
def mp (mw mr : Mode) : RProg (Req Mode) MCtl (Nat × Nat) where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .req (.read mr 1) fun a => .m2 a
    | .m2 a => .req (.read .rlx 0) fun b => .fin a b
    | .fin a b => .done (a, b)
    | .c0 => .req (.write .rlx 0 1) fun _ => .c1
    | .c1 => .req (.write mw 1 1) fun _ => .c2
    | .c2 => .done (0, 0)

/-- The oracle choice of a request: a read takes the value `n / 10` from key `n % 10` (none for
`0`), a write the key `n`. -/
def mpPick : {β : Type} → (q : Req Mode β) → Nat → q.Ch
  | _, .read .., n => (n / 10, if n % 10 = 0 then none else some (n % 10))
  | _, .write .., n => n

/-- **The schedule and oracles of the weak outcome**: the child `[0]` runs to its end right after
the spawn (both writes key `1`), then the main thread reads the flag `1` from key `1` and the data
`0` from no write (the initial value). -/
def mpOrc : POrc :=
  ⟨fun i => ⟨fun n => if i = .root then [11, 0].getD n 0 else [1, 1].getD n 0, fun _ => 0⟩,
    fun n => [0, 1, 1, 1].getD n 0⟩

/-- The log of a message-passing run: the spawn, the child's two writes (keys `1`), the main
thread's flag read returning `a` (from key `1` when `a = 1`) and data read returning `0` from no
write. -/
def logMP (mw mr : Mode) (a : Nat) : Lg :=
  [([], .spawn [0]), ([0], .mem (.write 0 1 (.rlx, some 1))),
    ([0], .mem (.write 1 1 (mw, some 1))),
    ([], .mem (.read 1 a (mr, if a = 0 then none else some 1))),
    ([], .mem (.read 0 0 (.rlx, none)))]

/-- **The pool computes the weak run**, relaxed. -/
theorem run_rlx :
    okLog (runN ((B RC11.rs11).prog (mp .rlx .rlx) mpPick) mpOrc 10
      (0, (B RC11.rs11).initCfg .m0)) = some (logMP .rlx .rlx 1) := by
  decide +kernel

theorem reach_rlx : ∃ k, Reach ((B RC11.rs11).prog (mp .rlx .rlx) mpPick) mpOrc
    ((B RC11.rs11).initCfg .m0) (logMP .rlx .rlx 1) k :=
  reach_of_okLog run_rlx

/-- The pool computes the same run of release/acquire message passing. -/
theorem run_ra :
    okLog (runN ((B RC11.rs11).prog (mp .rel .acq) mpPick) mpOrc 10
      (0, (B RC11.rs11).initCfg .m0)) = some (logMP .rel .acq 1) := by
  decide +kernel

/-! ### The runs the pool reaches -/

/-- **The main thread of `mp` at status `st` has the projection `P`**: after the spawn, at `m1`;
after the flag read returned `a`, at `m2 a`; after the data read returned `b`, at `fin a b` or
done with `(a, b)`. -/
def Mp0 {μ : Type} (mr : Mode) : Status μ MCtl (Nat × Nat) → Lg → Prop
  | .run .m1, P => P = [([], .spawn [0])]
  | .run (.m2 a), P => ∃ s, P = [([], .spawn [0]), ([], .mem (.read 1 a (mr, s)))]
  | .run (.fin a b), P => ∃ s s', P = [([], .spawn [0]), ([], .mem (.read 1 a (mr, s))),
      ([], .mem (.read 0 b (.rlx, s')))]
  | .done (a, b), P => ∃ s s', P = [([], .spawn [0]), ([], .mem (.read 1 a (mr, s))),
      ([], .mem (.read 0 b (.rlx, s')))]
  | _, _ => False

/-- **The child `[0]` of `mp` at status `st` has the projection `P`**: nothing at `c0`, the data
write at `c1`, both writes at `c2` and once done. -/
def Mp1 {μ : Type} (mw : Mode) : Status μ MCtl (Nat × Nat) → Lg → Prop
  | .run .c0, P => P = []
  | .run .c1, P => ∃ k, P = [([0], .mem (.write 0 1 (.rlx, some k)))]
  | .run .c2, P => ∃ k k', P = [([0], .mem (.write 0 1 (.rlx, some k))),
      ([0], .mem (.write 1 1 (mw, some k')))]
  | .done _, P => ∃ k k', P = [([0], .mem (.write 0 1 (.rlx, some k))),
      ([0], .mem (.write 1 1 (mw, some k')))]
  | _, _ => False

/-- The pool program of `mp`, over the guessing memory of `B rs`, its oracle choices decoded by
`pick` (the tests' `mpPick`, or any other). -/
abbrev MpProg (rs : RE Mode Nat Nat Empty) (mw mr : Mode)
    (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) :=
  (B rs).prog (mp mw mr) pick

/-- The pool configurations of `MpProg`. -/
abbrev MpCfg (rs : RE Mode Nat Nat Empty) := Cfg (B rs).TSt (B rs).LMem Empty MCtl (Nat × Nat)

/-- The thread entries of `MpProg`. -/
abbrev MpEntry (rs : RE Mode Nat Nat Empty) := Thr (B rs).TSt (B rs).LMem Empty MCtl (Nat × Nat)

/-- **The invariant of `mp`'s runs**: before the spawn, the main thread alone at `m0`, no child
spawned, and an empty log; after it, the main thread and its child `[0]`, each with the projection
its status says (`Mp0`, `Mp1`), and no event of another thread. -/
def MpInv (rs : RE Mode Nat Nat Empty) (mw mr : Mode) (L : Lg) (k : MpCfg rs) : Prop :=
  (L = [] ∧ ∃ th, k.thr = [th] ∧ th.id = .root ∧ th.kids = 0 ∧ th.status = .run .m0) ∨
  (∃ th0 th1, k.thr = [th0, th1] ∧ th0.id = .root ∧ th1.id = [0] ∧
    Mp0 mr th0.status (projThr Prod.fst L .root) ∧ Mp1 mw th1.status (projThr Prod.fst L [0]) ∧
    ∀ e ∈ L, e.1 = .root ∨ e.1 = [0])

section Reach

variable {rs : RE Mode Nat Nat Empty} {mw mr : Mode} {pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch}

/-- A step of `MpProg` runs `stepRes` and emits no thread event. -/
theorem mp_run {po : POrc} {k : MpCfg rs} {i : Tid} {th : MpEntry rs} {c : MCtl} {l : List Empty}
    {nx : Next (B rs).TSt (B rs).LMem MCtl (Nat × Nat)} {s' : (B rs).TSt}
    (h : ((MpProg rs mw mr pick).step i c).run (po.thr i) (k.stateOf (MpProg rs mw mr pick) th) =
      .ret l (.ok nx, s')) :
    l = [] ∧ (B rs).stepRes pick (po.thr i) (k.stateOf (MpProg rs mw mr pick) th)
      ((mp mw mr).step i c) = (.ok nx, s') := by
  have h2 : T.ret [] ((B rs).stepRes pick (po.thr i) (k.stateOf (MpProg rs mw mr pick) th)
      ((mp mw mr).step i c)) = T.ret l (Except.ok nx, s') := h
  injection h2 with h3 h4
  exact ⟨h3.symm, h4⟩

/-- A request step answers with the oracle's choice and logs its accesses. -/
theorem stepRes_req {β : Type} (q : Req Mode β) (kk : β → MCtl) (orc : Orc) (s : (B rs).TSt) :
    (B rs).stepRes (C := MCtl) (R := Nat × Nat) pick orc s (.req q kk) =
      (.ok (.cont (kk (gans q (pick q (orc.int s.tick))))),
        ⟨⟨(), s.mem.log ++ accOf q (pick q (orc.int s.tick))⟩, s.tick + 1⟩) := by
  cases q <;> rfl

/-- The events of a request step: its accesses. -/
theorem evs_req (km : (B rs).LMem) (kt : List (MpEntry rs)) (kb : List Bar) (kr : List Rdv)
    (th : MpEntry rs) (i : Tid)
    {β : Type} (q : Req Mode β) (ch : q.Ch) (t : Nat) (c' : MCtl) (n : Tid) :
    (tagEv i [] ++ tagMem (MpProg rs mw mr pick) i km ((MpProg rs mw mr pick).L.get
      (⟨⟨(), (Cfg.stateOf (MpProg rs mw mr pick) ⟨km, kt, kb, kr⟩ th).mem.log ++ accOf q ch⟩, t⟩ :
        (B rs).TSt)) ++
      Next.evs i n (Next.cont c' : Next (B rs).TSt (B rs).LMem MCtl (Nat × Nat)) : Lg) =
      tagAccs i (accOf q ch) := by
  show [] ++ tagAccs i (Logged.delta km ⟨(), km.log ++ accOf q ch⟩) ++ [] = _
  rw [Logged.delta_append]; simp

/-- The events of a final step: none. -/
theorem evs_done (km : (B rs).LMem) (kt : List (MpEntry rs)) (kb : List Bar) (kr : List Rdv)
    (th : MpEntry rs) (i : Tid)
    (r : Nat × Nat) (n : Tid) :
    (tagEv i [] ++ tagMem (MpProg rs mw mr pick) i km ((MpProg rs mw mr pick).L.get
      (Cfg.stateOf (MpProg rs mw mr pick) ⟨km, kt, kb, kr⟩ th)) ++
      Next.evs i n (Next.done r : Next (B rs).TSt (B rs).LMem MCtl (Nat × Nat)) : Lg) =
      [] := by
  show [] ++ tagAccs i (Logged.delta km km) ++ [] = _
  rw [Logged.delta_self]; rfl

/-- A request step of the main thread or its child keeps every event in those threads. -/
theorem in_two {L : Lg} (hlt : ∀ e ∈ L, e.1 = .root ∨ e.1 = [0]) {i : Tid} (hi : i = .root ∨ i = [0])
    {β : Type} (q : Req Mode β) (ch : q.Ch) :
    ∀ e ∈ L ++ tagAccs i (accOf q ch), e.1 = .root ∨ e.1 = [0] := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hlt e he
  · simp only [tagAccs, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    exact hi

/-- The projection of one thread's accesses. -/
theorem proj_tag (i j : Tid) (as : List (Access Nat Nat (AM Mode))) :
    projThr Prod.fst (tagAccs i as : Lg) j = if i = j then tagAccs i as else [] := by
  induction as with
  | nil => simp [tagAccs, projThr]
  | cons a as ih =>
    simp only [tagAccs, List.map_cons, projThr, List.filter_cons, beq_iff_eq] at ih ⊢
    by_cases h : i = j <;> simp [h] at ih ⊢ <;> exact ih

/-- The thread a step of a two-thread configuration moves: the main thread or its child. -/
theorem get_two {km : (B rs).LMem} {kb : List Bar} {kr : List Rdv} {th0 th1 th : MpEntry rs}
    {i : Tid} (h0 : th0.id = .root) (h1 : th1.id = [0])
    (h : ({ mem := km, thr := [th0, th1], bars := kb, rdvs := kr } : MpCfg rs).get i = some th) :
    (th = th0 ∧ i = .root) ∨ (th = th1 ∧ i = [0]) := by
  have hm := Cfg.get_mem h
  have hid := Cfg.get_id h
  rcases (show th = th0 ∨ th = th1 by simpa using hm) with rfl | rfl
  · exact .inl ⟨rfl, hid ▸ h0⟩
  · exact .inr ⟨rfl, hid ▸ h1⟩

/-- **A step keeps the invariant**: a running thread takes the step its control says, with the
oracle's choice; no thread blocks. -/
theorem mpInv_step {po : POrc} {L l' : Lg} {k k' : MpCfg rs} {i : Tid} (hI : MpInv rs mw mr L k)
    (hs : MoveOk (MpProg rs mw mr pick) po k i l' k') : MpInv rs mw mr (L ++ l') k' := by
  rcases hs.cases with @⟨th, c, l, nx, s', hth, hst, hrun, hf⟩ | ⟨hth, hst, -, -, -⟩ |
    ⟨hth, hst, -⟩ | ⟨hth, hst, -⟩ | ⟨hth, hst, -, -, -⟩
  · obtain ⟨rfl, hres⟩ := mp_run hrun
    clear hrun hs hf
    obtain ⟨km, kt, kb, kr⟩ := k
    rcases hI with ⟨rfl, th0, hk, hi0, hk0, h0⟩ | ⟨th0, th1, hk, hi0, hi1, h0, h1, hlt⟩
    · dsimp only at hk; subst hk
      have hm := Cfg.get_mem hth
      have hid := Cfg.get_id hth
      simp only [List.mem_singleton] at hm; subst hm
      rw [h0] at hst; cases hst
      simp only [mp, Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have hnext : th.next = [0] := by simp [Thr.next, hi0, hk0, Tid.child, Tid.root]
      have hev : (tagEv i [] ++ tagMem (MpProg rs mw mr pick) i km ((MpProg rs mw mr pick).L.get
          (Cfg.stateOf (MpProg rs mw mr pick) ⟨km, [th], kb, kr⟩ th)) ++ Next.evs i th.next
          (Next.spawn .c0 ⟨(Cfg.stateOf (MpProg rs mw mr pick) ⟨km, [th], kb, kr⟩ th).mem, 0⟩
            fun _ => .m1 :
            Next (B rs).TSt (B rs).LMem MCtl (Nat × Nat)) : Lg) = [([], .spawn [0])] := by
        show [] ++ tagAccs i (Logged.delta km km) ++ _ = _
        rw [Logged.delta_self, hnext, ← hid, hi0]; rfl
      refine .inr ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · subst hid; simp [hi0]
      · simp [hnext]
      · simp only [hid, ite_true, Next.status]
        show Mp0 mr (.run .m1) _
        rw [hev]; rfl
      · show Mp1 mw (.run .c0) _
        rw [hev]; rfl
      · rw [hev]; intro e he; simp at he; rw [he]; exact .inl rfl
    · dsimp only at hk; subst hk
      have hab : th0.id ≠ th1.id := by rw [hi0, hi1]; simp [Tid.root]
      rcases get_two hi0 hi1 hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hst] at h0
        have hmap : ∀ th' : MpEntry rs, th'.id = .root →
            ([th, th1].map fun u => if u.id = .root then th' else u) = [th', th1] := by
          intro th' _; simp [hi0, hi1, Tid.root]
        cases c with
        | m1 =>
          rw [show (mp mw mr).step .root .m1 = .req (.read mr 1) (fun a => .m2 a) from rfl,
            stepRes_req] at hres
          simp only [Prod.mk.injEq, Except.ok.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          refine .inr ⟨_, _, by
              simp only [Cfg.after, Cfg.save, Cfg.upd, Next.child, List.append_nil]
              exact hmap _ hi0, ?_, hi1, ?_, ?_, ?_⟩
          · exact hi0
          · show Mp0 mr (.run (.m2 _)) _
            rw [evs_req, proj_append, h0, proj_tag]; exact ⟨_, rfl⟩
          · rw [evs_req, proj_append, proj_tag]; simpa [Tid.root] using h1
          · rw [evs_req]; exact in_two hlt (.inl rfl) _ _
        | m2 a =>
          obtain ⟨s, hs0⟩ := h0
          rw [show (mp mw mr).step .root (.m2 a) = .req (.read .rlx 0) (fun b => .fin a b) from rfl,
            stepRes_req] at hres
          simp only [Prod.mk.injEq, Except.ok.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          refine .inr ⟨_, _, by
              simp only [Cfg.after, Cfg.save, Cfg.upd, Next.child, List.append_nil]
              exact hmap _ hi0, ?_, hi1, ?_, ?_, ?_⟩
          · exact hi0
          · show Mp0 mr (.run (.fin _ _)) _
            rw [evs_req, proj_append, hs0, proj_tag]; exact ⟨_, _, rfl⟩
          · rw [evs_req, proj_append, proj_tag]; simpa [Tid.root] using h1
          · rw [evs_req]; exact in_two hlt (.inl rfl) _ _
        | fin a b =>
          obtain ⟨s, s₁, hs0⟩ := h0
          simp only [mp, Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          refine .inr ⟨_, _, by
              simp only [Cfg.after, Cfg.save, Cfg.upd, Next.child, List.append_nil]
              exact hmap _ hi0, ?_, hi1, ?_, ?_, ?_⟩
          · exact hi0
          · show Mp0 mr (.done (a, b)) _
            rw [evs_done, List.append_nil, hs0]; exact ⟨_, _, rfl⟩
          · rw [evs_done, List.append_nil]; exact h1
          · rw [evs_done, List.append_nil]; exact hlt
        | m0 => exact h0.elim
        | c0 => exact h0.elim
        | c1 => exact h0.elim
        | c2 => exact h0.elim
      · rw [hst] at h1
        have hmap : ∀ th' : MpEntry rs, th'.id = [0] →
            ([th0, th].map fun u => if u.id = [0] then th' else u) = [th0, th'] := by
          intro th' _; simp [hi0, hi1, Tid.root]
        cases c with
        | c0 =>
          rw [show (mp mw mr).step [0] .c0 = .req (.write .rlx 0 1) (fun _ => .c1) from rfl,
            stepRes_req] at hres
          simp only [Prod.mk.injEq, Except.ok.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          refine .inr ⟨_, _, by
              simp only [Cfg.after, Cfg.save, Cfg.upd, Next.child, List.append_nil]
              exact hmap _ hi1, hi0, ?_, ?_, ?_, ?_⟩
          · exact hi1
          · rw [evs_req, proj_append, proj_tag]; simpa [Tid.root] using h0
          · show Mp1 mw (.run .c1) _
            rw [evs_req, proj_append, show projThr Prod.fst L [0] = [] from h1, proj_tag]
            exact ⟨_, rfl⟩
          · rw [evs_req]; exact in_two hlt (.inr rfl) _ _
        | c1 =>
          obtain ⟨k1, hs1⟩ := h1
          rw [show (mp mw mr).step [0] .c1 = .req (.write mw 1 1) (fun _ => .c2) from rfl,
            stepRes_req] at hres
          simp only [Prod.mk.injEq, Except.ok.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          refine .inr ⟨_, _, by
              simp only [Cfg.after, Cfg.save, Cfg.upd, Next.child, List.append_nil]
              exact hmap _ hi1, hi0, ?_, ?_, ?_, ?_⟩
          · exact hi1
          · rw [evs_req, proj_append, proj_tag]; simpa [Tid.root] using h0
          · show Mp1 mw (.run .c2) _
            rw [evs_req, proj_append, hs1, proj_tag]; exact ⟨_, _, rfl⟩
          · rw [evs_req]; exact in_two hlt (.inr rfl) _ _
        | c2 =>
          obtain ⟨k1, k2, hs1⟩ := h1
          simp only [mp, Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
          obtain ⟨rfl, rfl⟩ := hres
          refine .inr ⟨_, _, by
              simp only [Cfg.after, Cfg.save, Cfg.upd, Next.child, List.append_nil]
              exact hmap _ hi1, hi0, ?_, ?_, ?_, ?_⟩
          · exact hi1
          · rw [evs_done, List.append_nil]; exact h0
          · show Mp1 mw (.done (0, 0)) _
            rw [evs_done, List.append_nil, hs1]; exact ⟨_, _, rfl⟩
          · rw [evs_done, List.append_nil]; exact hlt
        | m0 => exact h1.elim
        | m1 => exact h1.elim
        | m2 _ => exact h1.elim
        | fin _ _ => exact h1.elim
  · obtain ⟨km, kt, kb, kr⟩ := k
    rcases hI with ⟨-, th0, hk, hi0, -, h0⟩ | ⟨th0, th1, hk, hi0, hi1, h0, h1, -⟩
    · dsimp only at hk; subst hk
      have hm := Cfg.get_mem hth
      simp only [List.mem_singleton] at hm; subst hm
      rw [h0] at hst; cases hst
    · dsimp only at hk; subst hk
      rcases get_two hi0 hi1 hth with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hst] at h0; exact h0.elim
      · rw [hst] at h1; exact h1.elim
  · obtain ⟨km, kt, kb, kr⟩ := k
    rcases hI with ⟨-, th0, hk, hi0, -, h0⟩ | ⟨th0, th1, hk, hi0, hi1, h0, h1, -⟩
    · dsimp only at hk; subst hk
      have hm := Cfg.get_mem hth
      simp only [List.mem_singleton] at hm; subst hm
      rw [h0] at hst; cases hst
    · dsimp only at hk; subst hk
      rcases get_two hi0 hi1 hth with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hst] at h0; exact h0.elim
      · rw [hst] at h1; exact h1.elim
  · obtain ⟨km, kt, kb, kr⟩ := k
    rcases hI with ⟨-, th0, hk, hi0, -, h0⟩ | ⟨th0, th1, hk, hi0, hi1, h0, h1, -⟩
    · dsimp only at hk; subst hk
      have hm := Cfg.get_mem hth
      simp only [List.mem_singleton] at hm; subst hm
      rw [h0] at hst; cases hst
    · dsimp only at hk; subst hk
      rcases get_two hi0 hi1 hth with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hst] at h0; exact h0.elim
      · rw [hst] at h1; exact h1.elim
  · obtain ⟨km, kt, kb, kr⟩ := k
    rcases hI with ⟨-, th0, hk, hi0, -, h0⟩ | ⟨th0, th1, hk, hi0, hi1, h0, h1, -⟩
    · dsimp only at hk; subst hk
      have hm := Cfg.get_mem hth
      simp only [List.mem_singleton] at hm; subst hm
      rw [h0] at hst; cases hst
    · dsimp only at hk; subst hk
      rcases get_two hi0 hi1 hth with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rw [hst] at h0; exact h0.elim
      · rw [hst] at h1; exact h1.elim

/-- **The invariant holds of every run the pool reaches**, under every schedule and oracle. -/
theorem mpInv_reach {po : POrc} {L : Lg} {k : MpCfg rs}
    (h : Reach (MpProg rs mw mr pick) po ((B rs).initCfg .m0) L k) : MpInv rs mw mr L k := by
  induction h with
  | refl => exact .inl ⟨rfl, _, rfl, rfl, rfl, rfl⟩
  | tail _ hs ih => exact mpInv_step ih hs

/-- The labels of each thread of a log's graph: the labels of the projection of the log, its
threads numbered by their codes (`numLog`), on the graph's thread. -/
theorem graph_lab (L : Lg) (e : Eid) :
    ((B rs).graph L).lab e =
      ((projThr Prod.fst (numLog L) e.tid).filterMap fun x => (B rs).plab x.2)[e.idx]? := by
  rw [Graph.lab_getD]
  show ((poolLabels (B rs).plab ((B rs).mlog L) (numThr ((B rs).mlog L))).thr[e.tid]?.getD
    [])[e.idx]? = _
  rw [thr_poolLabels_nthr]
  rfl

/-- The threads of a message-passing run whose flag read returned `a` and data read `b`, the
child having made its first `n` writes: the main thread at code `0`, the child at code `1`. -/
def mpThrN (mw mr : Mode) (a b n : Nat) : List (List (Lab Mode Nat Nat Empty)) :=
  [[.spawn 1, .rd mr 1 a, .rd .rlx 0 b], [.wr .rlx 0 1, .wr mw 1 1].take n]

/-- **The graph of a reached log once the main thread has read**: its labels and a prefix of the
child's. -/
theorem graph_of_reach {po : POrc} {L : Lg} {k : MpCfg rs}
    (h : Reach (MpProg rs mw mr pick) po ((B rs).initCfg .m0) L k) {th : MpEntry rs}
    (h0 : k.get .root = some th)
    {a b : Nat} (hst : th.status = .run (.fin a b) ∨ th.status = .done (a, b)) :
    ∃ n, ∀ e, ((B rs).graph L).lab e = (mpThrN mw mr a b n)[e.tid]?.bind (·[e.idx]?) := by
  obtain ⟨km, kt, kb, kr⟩ := k
  rcases mpInv_reach h with ⟨-, th', hk, hi', -, hs⟩ | ⟨th0, th1, hk, hi0, hi1, hP0, hP1, hlt⟩
  · dsimp only at hk; subst hk
    have hm := Cfg.get_mem h0
    simp only [List.mem_singleton] at hm; subst hm
    rcases hst with hst | hst <;> rw [hst] at hs <;> cases hs
  · dsimp only at hk; subst hk
    rcases get_two hi0 hi1 h0 with ⟨rfl, -⟩ | ⟨rfl, h'⟩
    rotate_left
    · simp [Tid.root] at h'
    have hP0' : ∃ s s', projThr Prod.fst L .root = [([], .spawn [0]), ([], .mem (.read 1 a (mr, s))),
        ([], .mem (.read 0 b (.rlx, s')))] := by
      rcases hst with hst | hst <;> rw [hst] at hP0 <;> exact hP0
    obtain ⟨s, s', hL0⟩ := hP0'
    have hL1 : ∃ n, (projThr Prod.fst L [0]).filterMap (fun x => (B rs).plab x.2) =
        [.wr .rlx 0 1, .wr mw 1 1].take n := by
      revert hP1
      cases th1.status with
      | run c =>
        cases c <;> simp only [Mp1, false_implies, forall_exists_index]
        · intro h1; exact ⟨0, by rw [h1]; rfl⟩
        · intro k1 h1; exact ⟨1, by rw [h1]; rfl⟩
        · intro k1 k2 h1; exact ⟨2, by rw [h1]; rfl⟩
      | done r =>
        simp only [Mp1, forall_exists_index]
        intro k1 k2 h1; exact ⟨2, by rw [h1]; rfl⟩
      | blocked w => simp [Mp1]
    obtain ⟨n, hn⟩ := hL1
    have hnum : ∀ (t : Tid) (q : Nat), t.enc = q →
        (projThr Prod.fst (numLog L) q).filterMap (fun x => (B rs).plab x.2) =
          (projThr Prod.fst L t).filterMap (fun x => (B rs).plab x.2) := by
      intro t q hq
      subst hq
      rw [proj_numLog, numLog, List.filterMap_map]; rfl
    refine ⟨n, fun e => ?_⟩
    rw [graph_lab]
    obtain ⟨t, i⟩ := e
    match t with
    | 0 => rw [hnum .root 0 rfl, hL0]; rfl
    | 1 => rw [hnum [0] 1 rfl, hn]; rfl
    | t + 2 =>
      rw [show projThr Prod.fst (numLog L) (t + 2) = [] from List.filter_eq_nil_iff.mpr fun q hq => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        rcases hlt e he with h | h <;> simp [numEv, h, Tid.enc, Tid.root, Tid.pair, Tid.tri]]
      simp [mpThrN]

end Reach

/-- The main thread's result in a configuration, once it has one. -/
def res0 {σ μ C R E : Type} (k : Cfg σ μ E C R) : Option R :=
  match (k.get .root : Option (Thr σ μ E C R)).map Thr.status with
  | some (.done r) => some r
  | _ => none

theorem res0_eq {σ μ C R E : Type} {k : Cfg σ μ E C R} {r : R} (h : res0 k = some r) :
    ∃ th, k.get .root = some th ∧ th.status = .done r := by
  unfold res0 at h
  cases h0 : k.get .root with
  | none => rw [h0] at h; cases h
  | some th =>
    rw [h0, Option.map_some] at h
    refine ⟨th, rfl, ?_⟩
    split at h
    · rename_i r' heq; cases h; exact Option.some.inj heq
    · cases h

/-- The log of a run that is still going or ended without a fault, with the main thread's result. -/
def okOut {E M μ σ C R ε : Type} :
    T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R) →
      Option (List (Ev E M) × Option R)
  | .ret l (.inl (_, k)) => some (l, res0 k)
  | .ret l (.inr (.ok (), k)) => some (l, res0 k)
  | _ => none

theorem reach_of_okOut {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {n : Nat} {l : List (Ev E M)} {r : R}
    (h : okOut (runN p po n (0, k₀)) = some (l, some r)) :
    ∃ k th, Reach p po k₀ l k ∧ k.get .root = some th ∧ th.status = .done r := by
  cases hr : runN p po n (0, k₀) with
  | div s => rw [hr] at h; cases h
  | ret l' x =>
    rw [hr] at h
    have hs := runN_sound p po k₀ 0 n l' x hr
    match x, hs, h with
    | .inl (_, k), hs, h' =>
      simp only [okOut, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, h2⟩ := h'
      obtain ⟨th, h0, hst⟩ := res0_eq h2
      exact ⟨k, th, by simpa [StepResultSound] using hs, h0, hst⟩
    | .inr (.ok (), k), hs, h' =>
      simp only [okOut, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, h2⟩ := h'
      obtain ⟨th, h0, hst⟩ := res0_eq h2
      exact ⟨k, th, by simpa [StepResultSound] using hs.1, h0, hst⟩
    | .inr (.error _, _), _, h' => simp [okOut] at h'

/-! ### Relaxed message passing: the weak outcome is a behaviour -/

/-- **RC11 accepts the relaxed weak run in order**, under either release sequence. -/
theorem cons_rlx11 : (B RC11.rs11).Cons (logMP .rlx .rlx 1) := cons_of_consB _ (by decide +kernel)

theorem cons_rlx20 : (B RC11.rs20).Cons (logMP .rlx .rlx 1) := cons_of_consB _ (by decide +kernel)

/-- **The weak outcome of relaxed message passing is a behaviour** of the program under the
binding (C++11 release sequence): the flag read returns `1` and the data read `0`. -/
theorem rlx_weak : (B RC11.rs11).Behaves (mp .rlx .rlx) mpPick mpOrc .m0 (logMP .rlx .rlx 1) .run :=
  let ⟨_, h⟩ := reach_rlx; .run h cons_rlx11

theorem run_rlx20 :
    okLog (runN ((B RC11.rs20).prog (mp .rlx .rlx) mpPick) mpOrc 10
      (0, (B RC11.rs20).initCfg .m0)) = some (logMP .rlx .rlx 1) := by
  decide +kernel

/-- The same under the C++20 release sequence. -/
theorem rlx_weak20 :
    (B RC11.rs20).Behaves (mp .rlx .rlx) mpPick mpOrc .m0 (logMP .rlx .rlx 1) .run :=
  let ⟨_, h⟩ := reach_of_okLog run_rlx20; .run h cons_rlx20

/-! ### Release/acquire message passing: the weak outcome is not a behaviour -/

/-- The threads of the graph of a message-passing run with outcome `a`, `b`. -/
def mpThr (mw mr : Mode) (a b : Nat) : List (List (Lab Mode Nat Nat Empty)) :=
  [[.spawn 1, .rd mr 1 a, .rd .rlx 0 b], [.wr .rlx 0 1, .wr mw 1 1]]

/-- **RC11 forbids the weak outcome of release/acquire message passing**, on any graph with its
labels, for a release sequence that starts at every atomic write: the flag read reads the
release write (the only write of `1`), which synchronises with it, so the data write happens
before the data read (`RC11.hb_of_mp`), which sees it (`RC11.sees_of_hb`) and returns `1`. -/
theorem mp_ra_lab {rs : RE Mode Nat Nat Empty}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    {G : Graph Mode Nat Nat Empty} {b : Nat}
    (hlab : ∀ e, G.lab e = (mpThr .rel .acq 1 b)[e.tid]?.bind (·[e.idx]?)) (hw : G.Wf)
    (hc : (model rs).pre G) : b = 1 := by
  have l01 : G.lab ⟨0, 1⟩ = some (.rd .acq 1 1) := hlab _
  have l02 : G.lab ⟨0, 2⟩ = some (.rd .rlx 0 b) := hlab _
  have l10 : G.lab ⟨1, 0⟩ = some (.wr .rlx 0 1) := hlab _
  have l11 : G.lab ⟨1, 1⟩ = some (.wr .rel 1 1) := hlab _
  -- the write to `x` is thread `1`'s event `x`
  have hW : ∀ w l, G.lab w = some l → l.isW = true → ∀ x, l.loc? = some x → w = ⟨1, x⟩ := by
    intro w l hl hWl x hx
    rw [hlab] at hl
    obtain ⟨t, i⟩ := w
    match t, i, hl with
    | 0, 0, hl | 0, 1, hl | 0, 2, hl =>
      simp only [mpThr] at hl; cases hl; simp [Lab.isW] at hWl
    | 1, 0, hl | 1, 1, hl =>
      simp only [mpThr] at hl; cases hl; simp only [Lab.loc?, Option.some.injEq] at hx; rw [← hx]
    | 0, _ + 3, hl | 1, _ + 2, hl | _ + 2, _, hl => simp [mpThr] at hl
  have wloc : ∀ w, G.isW w → ∀ x, G.loc? w = some x → w = ⟨1, x⟩ := fun w ⟨l, hl, hWl⟩ x hx =>
    hW w l hl hWl x (by simpa [Graph.loc?, hl] using hx)
  -- the flag read reads the release write
  have hrf1 : G.rf ⟨0, 1⟩ = some ⟨1, 1⟩ := by
    cases h : G.rf ⟨0, 1⟩ with
    | none =>
      have := hc.2 ⟨0, 1⟩ 1 1 h (by simp [Graph.loc?, l01, Lab.loc?]) (by simp [l01, Lab.rval?])
      cases this
    | some w =>
      obtain ⟨_, hWw, y, hy1, hy2⟩ := hw.rf_dom _ _ h
      simp only [Graph.loc?, l01, Lab.loc?, Option.bind_some, Option.some.injEq] at hy1
      subst hy1
      rw [wloc w hWw 1 hy2]
  have hsw : (RC11.sw rs).den G ⟨1, 1⟩ ⟨0, 1⟩ :=
    RC11.sw_of_rf (hrs G _ _ l11 rfl) l11 rfl l01 rfl rfl hrf1 rfl
  have hmem : ∀ e l, G.lab e = some l → G.mem e := fun _ _ h => mem_of_lab h
  have po1 : G.po ⟨1, 0⟩ ⟨1, 1⟩ := .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, hmem _ _ l11⟩))
  have po2 : G.po ⟨0, 1⟩ ⟨0, 2⟩ := .single (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, hmem _ _ l02⟩))
  have hhb : (RC11.hb rs).den G ⟨1, 0⟩ ⟨0, 2⟩ := RC11.hb_of_mp po1 hsw po2
  -- the data read sees the data write
  obtain ⟨w', hrf, hw'⟩ := RC11.sees_of_hb hw (RC11.irrefl_hb_eco hc.1) hhb ⟨_, l02, rfl⟩
    ⟨_, l10, rfl⟩ ⟨0, by simp [Graph.loc?, l02, Lab.loc?], by simp [Graph.loc?, l10, Lab.loc?]⟩
  have hw0 : w' = ⟨1, 0⟩ := by
    rcases hw' with rfl | hco
    · rfl
    · obtain ⟨_, hWw, y, hy1, hy2⟩ := hw.co_dom _ _ hco
      simp only [Graph.loc?, l10, Lab.loc?, Option.bind_some, Option.some.injEq] at hy1
      subst hy1
      exact absurd (wloc w' hWw 0 hy2 ▸ hco) (hw.co_irrefl _)
  subst hw0
  have := hc.1.1 _ _ hrf
  simp only [l02, l10, Option.bind_some, Lab.rval?, Lab.wval?, Option.some.injEq] at this
  exact this

/-- **The same on any graph with its threads.** -/
theorem mp_ra {rs : RE Mode Nat Nat Empty}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    {G : Graph Mode Nat Nat Empty} {b : Nat} (hthr : G.thr = mpThr .rel .acq 1 b) (hw : G.Wf)
    (hc : (model rs).pre G) : b = 1 :=
  mp_ra_lab hrs (fun e => by rw [Graph.lab, hthr]) hw hc

/-- **The same with thread `1` cut after any number of writes**: the flag read reads `1`, so from
a write of `y`, which is thread `1`'s second; so thread `1` has made both writes. -/
theorem mp_ra_take {rs : RE Mode Nat Nat Empty}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    {G : Graph Mode Nat Nat Empty} {b n : Nat}
    (hlab : ∀ e, G.lab e = (mpThrN .rel .acq 1 b n)[e.tid]?.bind (·[e.idx]?)) (hw : G.Wf)
    (hc : (model rs).pre G) : b = 1 := by
  have l01 : G.lab ⟨0, 1⟩ = some (.rd .acq 1 1) := hlab _
  have hn : 2 ≤ n := by
    cases h : G.rf ⟨0, 1⟩ with
    | none =>
      have := hc.2 ⟨0, 1⟩ 1 1 h (by simp [Graph.loc?, l01, Lab.loc?]) (by simp [l01, Lab.rval?])
      cases this
    | some w =>
      obtain ⟨_, ⟨lw, hlw, hWl⟩, y, hy1, hy2⟩ := hw.rf_dom _ _ h
      simp only [Graph.loc?, l01, Lab.loc?, Option.bind_some, Option.some.injEq] at hy1
      subst hy1
      rw [Graph.loc?, hlw] at hy2
      rw [hlab] at hlw
      obtain ⟨t, i⟩ := w
      match t, i, hlw with
      | 0, 0, hlw | 0, 1, hlw | 0, 2, hlw =>
        simp only [mpThrN] at hlw; cases hlw; simp [Lab.isW] at hWl
      | 1, 0, hlw =>
        simp only [mpThrN, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          List.getElem?_take] at hlw
        split at hlw
        · cases hlw; simp [Lab.loc?] at hy2
        · cases hlw
      | 1, 1, hlw =>
        simp only [mpThrN, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          List.getElem?_take] at hlw
        split at hlw
        · omega
        · cases hlw
      | 0, _ + 3, hlw | _ + 2, _, hlw => simp [mpThrN] at hlw
      | 1, _ + 2, hlw => simp [mpThrN, List.getElem?_take] at hlw
  have hthr : mpThrN .rel .acq 1 b n = mpThr .rel .acq 1 b := by
    simp only [mpThrN, mpThr]
    rw [List.take_of_length_le (by simp; omega)]
  exact mp_ra_lab hrs (fun e => by rw [hlab, hthr]) hw hc

/-- The C++11 and the C++20 release sequences start at every atomic write. -/
theorem rs11_starts (G : Graph Mode Nat Nat Empty) (w : Eid) (lw : Lab Mode Nat Nat Empty)
    (hl : G.lab w = some lw) (h : (lw.isW && lw.md ModeClass.atomic) = true) :
    (RC11.rs11 : RE Mode Nat Nat Empty).den G w w :=
  RC11.rs11_refl hl h

theorem rs20_starts (G : Graph Mode Nat Nat Empty) (w : Eid) (lw : Lab Mode Nat Nat Empty)
    (hl : G.lab w = some lw) (h : (lw.isW && lw.md ModeClass.atomic) = true) :
    (RC11.rs20 : RE Mode Nat Nat Empty).den G w w :=
  RC11.rs20_refl hl h

/-- **The binding rejects every log whose graph is release/acquire message passing with the flag
read `1` and the data read other than `1`.** -/
theorem ra_not_cons {rs : RE Mode Nat Nat Empty}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    {L : Lg} {b : Nat} (hthr : ((B rs).graph L).thr = mpThr .rel .acq 1 b) (hL : (B rs).Cons L) :
    b = 1 := by
  obtain ⟨hw, hc⟩ := hL L.length
  rw [List.take_length] at hw hc
  exact mp_ra hrs hthr hw hc.1

/-- **No accepted run has a graph with the threads of the weak outcome**, whatever the schedule,
the oracles and the decoder. -/
theorem ra_weak_not_thr {rs : RE Mode Nat Nat Empty}
    {pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    (po : POrc) (L : Lg) (hthr : ((B rs).graph L).thr = mpThr .rel .acq 1 0) :
    ¬ (B rs).Behaves (mp .rel .acq) pick po .m0 L .run := by
  intro h
  cases h with
  | run _ hm => exact absurd (ra_not_cons hrs hthr hm) (by decide)

/-- **The outcomes of release/acquire message passing**: in a run the pool reaches, under any
schedule, oracles and decoder, whose log the binding accepts, a the main thread that read the flag
`1` returns the data `1`. The run's graph has the main thread's labels and a prefix of the child's
(`graph_of_reach`, from the invariant `mpInv_reach`), so `mp_ra_take` applies. -/
theorem ra_outcome {rs : RE Mode Nat Nat Empty}
    {pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    {po : POrc} {L : Lg} {k : MpCfg rs}
    (h : Reach (MpProg rs .rel .acq pick) po ((B rs).initCfg .m0) L k)
    (hL : (B rs).Cons L) {th : MpEntry rs} (h0 : k.get .root = some th) {b : Nat}
    (hst : th.status = .done (1, b)) : b = 1 := by
  obtain ⟨n, hlab⟩ := graph_of_reach h h0 (.inr hst)
  obtain ⟨hw, hc⟩ := hL L.length
  rw [List.take_length] at hw hc
  exact mp_ra_take hrs hlab hw hc.1

/-- **The weak outcome of release/acquire message passing is not a behaviour** of the program
under the binding: no run the pool reaches with outcome `(1, 0)`, whatever the schedule, the
oracles and the decoder of the oracles' choices (`pick`), is accepted. -/
theorem ra_weak_not {rs : RE Mode Nat Nat Empty}
    {pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    {po : POrc} {L : Lg} {k : MpCfg rs}
    (h : Reach (MpProg rs .rel .acq pick) po ((B rs).initCfg .m0) L k)
    {th : MpEntry rs} (h0 : k.get .root = some th) (hst : th.status = .done (1, 0)) :
    ¬ (B rs).Behaves (mp .rel .acq) pick po .m0 L .run := by
  intro hb
  cases hb with
  | run _ hm => exact absurd (ra_outcome hrs h hm h0 hst) (by decide)

/-- The weak run's graphs: release/acquire message passing with outcome `1`, `0`, and its relaxed
counterpart. -/
theorem thr_ra : ((B RC11.rs11).graph (logMP .rel .acq 1)).thr = mpThr .rel .acq 1 0 := by
  decide +kernel

theorem thr_rlx : ((B RC11.rs11).graph (logMP .rlx .rlx 1)).thr = mpThr .rlx .rlx 1 0 := by
  decide +kernel

/-- **The pool's weak run of release/acquire message passing is not a behaviour**, under either
release sequence. -/
example : ¬ (B RC11.rs11).Behaves (mp .rel .acq) mpPick mpOrc .m0 (logMP .rel .acq 1) .run :=
  ra_weak_not_thr rs11_starts _ _ thr_ra

example : ¬ (B RC11.rs20).Behaves (mp .rel .acq) mpPick mpOrc .m0 (logMP .rel .acq 1) .run :=
  ra_weak_not_thr rs20_starts _ _ thr_ra

/-! ### The outcome theorem, instantiated -/

/-- **The pool reaches the outcome `(1, 0)`**, relaxed and release/acquire: the child `[0]` runs to
its end first, then the main thread reads the flag `1` and the data `0`. -/
theorem out_rlx :
    okOut (runN (MpProg RC11.rs11 .rlx .rlx mpPick) mpOrc 10 (0, (B RC11.rs11).initCfg .m0)) =
      some (logMP .rlx .rlx 1, some (1, 0)) := by
  decide +kernel

theorem out_ra :
    okOut (runN (MpProg RC11.rs11 .rel .acq mpPick) mpOrc 10 (0, (B RC11.rs11).initCfg .m0)) =
      some (logMP .rel .acq 1, some (1, 0)) := by
  decide +kernel

/-- **Relaxed: the outcome `(1, 0)` is reached and accepted**, so the hypotheses of `ra_weak_not`
are met by a run, and only the modes make the difference. -/
example : ∃ L k th,
    Reach (MpProg RC11.rs11 .rlx .rlx mpPick) mpOrc ((B RC11.rs11).initCfg .m0) L k ∧
    k.get .root = some th ∧ th.status = .done (1, 0) ∧ (B RC11.rs11).Cons L :=
  let ⟨k, th, h, h0, hst⟩ := reach_of_okOut out_rlx
  ⟨_, k, th, h, h0, hst, cons_rlx11⟩

/-- **Release/acquire: the outcome `(1, 0)` is reached, and not accepted**, under either release
sequence. -/
example : ∃ L k th,
    Reach (MpProg RC11.rs11 .rel .acq mpPick) mpOrc ((B RC11.rs11).initCfg .m0) L k ∧
    k.get .root = some th ∧ th.status = .done (1, 0) ∧
    ¬ (B RC11.rs11).Behaves (mp .rel .acq) mpPick mpOrc .m0 L .run :=
  let ⟨k, th, h, h0, hst⟩ := reach_of_okOut out_ra
  ⟨_, k, th, h, h0, hst, ra_weak_not rs11_starts h h0 hst⟩

/-- **No outcome `(1, b)` with `b ≠ 1` is accepted**, under the C++20 release sequence, for every
schedule and oracle. -/
example (po : POrc) (L : Lg) (k : MpCfg RC11.rs20)
    (h : Reach (MpProg RC11.rs20 .rel .acq mpPick) po ((B RC11.rs20).initCfg .m0) L k)
    (hL : (B RC11.rs20).Cons L) (th : MpEntry RC11.rs20) (h0 : k.get .root = some th) (b : Nat)
    (hst : th.status = .done (1, b)) : b = 1 :=
  ra_outcome rs20_starts h hL h0 hst

/-! ### The decoder before the data read -/

/-- The log before thread `0`'s data read: the spawn, thread `1`'s writes, the flag read `1`. -/
def logH (mw mr : Mode) : Lg := (logMP mw mr 1).take 4

/-- **Relaxed: the decoder offers the data read `0`**, the initial value, though the flag read
has seen the write after the data write. -/
example : (B RC11.rs11).choose (logH .rlx .rlx) .root (Req.read .rlx 0) ((0 : Nat), none) :=
  (cons_of_consB _ (by decide +kernel)).pre

/-- **Release/acquire: every answer the decoder offers to the data read is `1`**, under either
release sequence (for C++11 shown; `rs20_starts` gives C++20). -/
theorem ra_choose {rs : RE Mode Nat Nat Empty}
    (hrs : ∀ (G : Graph Mode Nat Nat Empty) w (lw : Lab Mode Nat Nat Empty), G.lab w = some lw →
      (lw.isW && lw.md ModeClass.atomic) = true → rs.den G w w)
    (c : (Req.read Mode.rlx 0).Ch) (h : (B rs).choose (logH .rel .acq) .root (Req.read .rlx 0) c) :
    c.1 = 1 := by
  obtain ⟨v, s⟩ := c
  have hthr : ((B rs).graph (logH .rel .acq ++ tagAccs .root (accOf (Req.read Mode.rlx 0) (v, s)))).thr =
      mpThr .rel .acq 1 v := rfl
  obtain ⟨hw, hc⟩ := h (logH .rel .acq ++ tagAccs .root (accOf (Req.read Mode.rlx 0) (v, s))).length
  rw [List.take_length] at hw hc
  exact mp_ra hrs hthr hw hc

example (c : (Req.read Mode.rlx 0).Ch)
    (h : (B RC11.rs20).choose (logH .rel .acq) .root (Req.read .rlx 0) c) : c.1 = 1 :=
  ra_choose rs20_starts c h

end MP

end FVM.Tests.Memory.Binding.ToyRC11
