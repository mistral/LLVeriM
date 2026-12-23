import FVM.Libraries.Memory.Binding.BarAcyclic
import FVM.Libraries.Concurrency.Pool.Barrier.Indep
import FVM.Tests.Memory.Binding.Pool
import FVM.Tests.Memory.Binding.Bridge
import FVM.Tests.Memory.Binding.RunPo

/-!
# Tests of `FVM.Libraries.Memory.Binding.BarAcyclic`: when the kept log order is acyclic

Decidable checks of the barrier conditions of `Binding.acyclic_keptLog` on a toy log (`barChainB`,
`barApartB`, `phaseSortedB`, each with its soundness; the toy logs have no detach, failed join or
spawn that orders nothing, decided directly), and logs consistent as a whole (logs, as the toy
language has no barrier request): two of the same moves at a strict barrier of two members, and one
whose barrier its creation does not reach:

* **`logLA`**: `[1]` and `[2]` arrive at phase `0`; `[2]` leaves it, reads `x = 1` and arrives at
  phase `1`; then `[1]` leaves phase `0` and writes `x := 1`, the write `[2]` read. No drop, every
  arrival at phase `1` by a thread that left phase `0`, the barrier events follow the phases
  (`barChain_logLA`) and the barrier is no thread (`barApart_logLA`), but the leave is logged after
  the next phase's arrival (`not_phaseSorted_logLA`), and `po ∪ rf ∪ KeptLog` has a cycle
  (`not_acyclic_logLA`): no drop and phase-chained arrivals do not suffice.
* **`logLB`**: the same moves with `[1]`'s leave logged before `[2]`'s arrival at phase `1`, in
  phase order; `Binding.acyclic_keptLog` applies (`acyclic_logLB`).
* **`logNG`**: the main thread spawns `[0]`, reads `x = 1`, then creates a barrier; `[0]` arrives
  at it, leaves it and writes `x := 1`. Its kept log order is acyclic (`acyclic_logNG`), but
  the order across the creation (`Binding.UnlabLog`) closes a cycle (`not_acyclic_logNG`): `[0]`
  names the barrier with no `po ∪ rf` path from its creation, so the bridge for logs that create
  barriers asks a hypothesis this log consistent as a whole fails.
* **Arrivals that synchronise with nothing**: `logUA`, one logged after another arrival at its
  phase, closes a cycle with `KeptBar` (`not_acyclic_logUA`) but none with `KeptBarU`
  (`acyclic_keptBarU_logUA`). `logUAc`, the same with the unsynchronised arrival naming a count:
  `KeptBarU` leaves out its pair with the earlier arrival, which does not commute in the pool, the
  graph's labels not carrying the count. `logUA1`, one at the next phase by a thread that took no
  part in the phase before, fails only the chain condition (`not_barChainUnsync_logUA1`,
  `chainAtU_logUA1`) and closes a cycle with `KeptBarU` through the arrival that completed the
  phase before (`not_acyclic_logUA1`), on a log consistent as a whole with no cycle of
  `po ∪ rf ∪ cau`. `logP`, a producer that signals two phases without waiting, fails the chain
  condition too (`not_barChainUnsync_logP`).
* **Rendezvous** (`logR`): a meeting's arrival and leave have a phase's keys (`phaseKey_meet`,
  `phaseKey_gathered`); a log that creates a rendezvous, meets at it twice and leaves the first
  meeting keeps its objects apart (`barApart_logR`, decided) and its meetings in number order
  (`phaseSorted_logR`); a thread at the rendezvous's id breaks `BarApart` (`not_barApart_logRT`).
* **The bridge for logs that create barriers applies** (`msLB_reordered`): `logLB` as moves of one
  event each (`msLB`) creates its barrier, so `UnlabOwn` fails (`not_unlabOwn_logLB`), but the
  creation is fresh (`freshUnlab_msLB`, by the check `freshUnlabB`), the log has the pool's shape
  (`shape_logLB`, hence `commonPoNK_logLB`), and nothing labelled precedes the creation
  (`not_unlabLog_logLB`): `Binding.prefixReachable_wholeB_bar_fresh` gives a re-ordering of the
  moves consistent in order.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.BarAcyclicTests

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Memory.Binding Graph

/-! ## Decidable checks -/

section Checks

variable {Md X V O : Type} [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O]

/-- Whether the event is a leave of phase `n` of barrier `b`, whatever drops it follows. -/
def leaveAt (G : Graph Md X V O) (e : Eid) (b n : Nat) : Bool :=
  match G.lab e with
  | some (.leave b' n' _) => b' == b && n' == n
  | _ => false

omit [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O] in
theorem leaveAt_iff {G : Graph Md X V O} {e : Eid} {b n : Nat} :
    leaveAt G e b n = true ↔ ∃ d, G.lab e = some (.leave b n d) := by
  unfold leaveAt
  split
  next b' n' d h =>
    constructor
    · intro hh
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact ⟨d, h⟩
    · rintro ⟨d', h'⟩
      rw [h] at h'
      simp only [Option.some.injEq, Lab.leave.injEq] at h'
      obtain ⟨rfl, rfl, -⟩ := h'
      simp
  next hne =>
    constructor
    · intro hh; cases hh
    · rintro ⟨d', h'⟩; exact (hne _ _ _ h').elim

/-- The conditions of `Graph.BarChain` at one event of a graph. -/
def chainAt (G : Graph Md X V O) (e : Eid) : Bool :=
  match G.lab e with
  | some (.drop ..) => false
  | some (.arrive _ _ .unsync) => false
  | some (.arrive b n) =>
    (!(G.lab ⟨e.tid, e.idx + 1⟩).isSome || leaveAt G ⟨e.tid, e.idx + 1⟩ b n) &&
      (G.events.all fun a => G.lab a != some (.join e.tid) || (G.lab ⟨e.tid, e.idx + 1⟩).isSome) &&
      (match n with
        | 0 => true
        | m + 1 => (List.range e.idx).any fun j => leaveAt G ⟨e.tid, j⟩ b m)
  | some (.leave b n _) =>
    match e.idx with
    | 0 => false
    | j + 1 => G.lab ⟨e.tid, j⟩ == some (.arrive b n)
  | _ => true

/-- **A decidable check of `Graph.BarChain`**: its conditions at every event. -/
def barChainB (G : Graph Md X V O) : Bool := G.events.all (chainAt G)

theorem barChain_of_check {G : Graph Md X V O} (h : barChainB G = true) : G.BarChain := by
  have hat : ∀ e l, G.lab e = some l → chainAt G e = true := fun e l he =>
    List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_lab he))
  refine ⟨fun e b n k he => ?_, fun e b n he => ?_, fun e b n he hm => ?_,
    fun a e b n ha he => ?_, fun e b n d he => ?_, fun e b m he => ?_⟩
  · have := hat e _ he
    simp [chainAt, he] at this
  · have := hat e _ he
    simp [chainAt, he] at this
  · have := hat e _ he
    simp only [chainAt, he, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.isSome_eq_false_iff, leaveAt_iff] at this
    rcases this.1.1 with h1 | h1
    · exact absurd hm (by simp [mem, h1])
    · exact h1
  · have := hat e _ he
    simp only [chainAt, he, Bool.and_eq_true, List.all_eq_true] at this
    have h2 := this.1.2 a ((mem_events a).mpr (mem_of_lab ha))
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ha, not_true_eq_false, false_or] at h2
    simpa [mem] using h2
  · have := hat e _ he
    obtain ⟨t, i⟩ := e
    cases i with
    | zero => simp [chainAt, he] at this
    | succ j =>
      simp only [chainAt, he, beq_iff_eq] at this
      exact ⟨j, rfl, this⟩
  · have := hat e _ he
    simp only [chainAt, he, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      leaveAt_iff] at this
    exact this.2

/-- The conditions of `Graph.BarChainUnsync` at one event: those of `Graph.BarChain` (`chainAt`),
but an arrival that synchronises with nothing at a phase after the first follows its thread's leave
of the phase before. -/
def chainAtU (G : Graph Md X V O) (e : Eid) : Bool :=
  match G.lab e with
  | some (.arrive b n .unsync) =>
    match n with
    | 0 => true
    | m + 1 => (List.range e.idx).any fun j => leaveAt G ⟨e.tid, j⟩ b m
  | _ => chainAt G e

/-- **A decidable check of `Graph.BarChainUnsync`**: its conditions at every event. -/
def barChainUnsyncB (G : Graph Md X V O) : Bool := G.events.all (chainAtU G)

theorem barChainUnsync_of_check {G : Graph Md X V O} (h : barChainUnsyncB G = true) :
    G.BarChainUnsync := by
  have hat : ∀ e l, G.lab e = some l → chainAtU G e = true := fun e l he =>
    List.all_eq_true.mp h e ((mem_events e).mpr (mem_of_lab he))
  refine ⟨fun e b n k he => ?_, fun e b n he hm => ?_, fun a e b n ha he => ?_,
    fun e b n d he => ?_, fun e b m he => ?_, fun e b m he => ?_⟩
  · have := hat e _ he
    simp [chainAtU, chainAt, he] at this
  · have := hat e _ he
    simp only [chainAtU, chainAt, he, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Option.isSome_eq_false_iff, leaveAt_iff] at this
    rcases this.1.1 with h1 | h1
    · exact absurd hm (by simp [mem, h1])
    · exact h1
  · have := hat e _ he
    simp only [chainAtU, chainAt, he, Bool.and_eq_true, List.all_eq_true] at this
    have h2 := this.1.2 a ((mem_events a).mpr (mem_of_lab ha))
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ha, not_true_eq_false, false_or] at h2
    simpa [mem] using h2
  · have := hat e _ he
    obtain ⟨t, i⟩ := e
    cases i with
    | zero => simp [chainAtU, chainAt, he] at this
    | succ j =>
      simp only [chainAtU, chainAt, he, beq_iff_eq] at this
      exact ⟨j, rfl, this⟩
  · have := hat e _ he
    simp only [chainAtU, chainAt, he, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      leaveAt_iff] at this
    exact this.2
  · have := hat e _ he
    simp only [chainAtU, he, List.any_eq_true, List.mem_range, leaveAt_iff] at this
    exact this

end Checks

section LogChecks

variable {E M : Type}

/-- **A decidable check of `BarApart`.** -/
def barApartB (L : List (Ev E M)) : Bool :=
  L.all fun x => match x.2.objOk? with
    | some c => L.all fun y => y.1 != c && (y.2.isBarOrRdv || !y.2.names c)
    | none => true

theorem barApart_of_check {L : List (Ev E M)} (h : barApartB L = true) : BarApart L := by
  intro x hx c hc y hy
  have h1 := List.all_eq_true.mp h x hx
  simp only [hc, List.all_eq_true] at h1
  have h2 := h1 y hy
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at h2
  refine ⟨h2.1, fun hb _ => ?_⟩
  rcases h2.2 with h3 | h3
  · rw [hb] at h3; cases h3
  · exact h3

/-- The phase order of two entries, decided. -/
def phaseLeB (d e : Ev E M) : Bool :=
  match d.2.phaseKey?, e.2.phaseKey? with
  | some (c, k), some (c', k') => c != c' || decide (k ≤ k')
  | _, _ => true

/-- **A decidable check of `PhaseSorted`.** -/
def phaseSortedB (L : List (Ev E M)) : Bool :=
  match L with
  | [] => true
  | d :: L => L.all (phaseLeB d) && phaseSortedB L

theorem phaseSorted_of_check : ∀ {L : List (Ev E M)}, phaseSortedB L = true → PhaseSorted L
  | [], _ => List.Pairwise.nil
  | d :: L, h => by
    simp only [phaseSortedB, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons (fun e he c k k' hd hee => ?_) (phaseSorted_of_check h.2)
    have := h.1 e he
    simp only [phaseLeB, hd, hee, Bool.or_eq_true, bne_iff_ne, ne_eq, not_true_eq_false,
      decide_eq_true_eq, false_or] at this
    exact this

end LogChecks

/-! ## Rendezvous: meetings keyed as phases -/

/-- An arrival at meeting `n` has the key of an arrival at phase `n`. -/
theorem phaseKey_meet {E M : Type} (r : Tid) (n : Nat) (kd : DropKind) :
    (PoolEv.rdv r (.meet n kd) : PoolEv E M).phaseKey? = some (r, 2 * n) := rfl

/-- The leave of meeting `n` has the key of the leave of phase `n`. -/
theorem phaseKey_gathered {E M : Type} (r : Tid) (n : Nat) :
    (PoolEv.rdv r (.gathered n) : PoolEv E M).phaseKey? = some (r, 2 * n + 1) := rfl

/-- The main thread creates rendezvous `[0]` and spawns `[1]`; both arrive at meeting `0`, `[1]`
by an arrival that synchronises with nothing; both leave it; then `[1]` arrives at meeting `1`. -/
def logR : Lg :=
  [([], .rdv [0] .new), ([], .spawn [1]), ([], .rdv [0] (.meet 0 .sync)),
    ([1], .rdv [0] (.meet 0 .unsync)), ([], .rdv [0] (.gathered 0)),
    ([1], .rdv [0] (.gathered 0)), ([1], .rdv [0] (.meet 1 .sync))]

/-- Its rendezvous is no thread, and only rendezvous events name it. -/
theorem barApart_logR : BarApart logR := barApart_of_check (by decide)

/-- Its meetings are logged in number order. -/
theorem phaseSorted_logR : PhaseSorted logR := phaseSorted_of_check (by decide)

/-- `logR` with a thread `[0]`, at the rendezvous's id. -/
def logRT : Lg := logR ++ [([0], .mem (.read 0 0 (.plain, none)))]

/-- **A thread at the rendezvous's id breaks `BarApart`**: the rendezvous's events are its
objects' (`PoolEv.objOk?`), as a barrier's are. -/
theorem not_barApart_logRT : ¬ BarApart logRT := fun h =>
  (h ([], .rdv [0] .new) (by simp [logRT, logR]) [0] rfl ([0], .mem (.read 0 0 (.plain, none)))
    (by simp [logRT])).1 rfl

/-! ## A leave logged after the next phase's arrival -/

/-- The main thread creates barrier `[0]` and spawns `[1]` and `[2]`; both arrive at phase `0`;
`[2]` leaves it, reads `x = 1` and arrives at phase `1`; `[1]` leaves phase `0` and writes `x := 1`,
the write `[2]` read. A run at a strict barrier of two members. -/
def logLA : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .arrive [0] 0),
    ([2], .arrive [0] 0), ([2], .leave [0] 0 (some 0)), ([2], .mem (.read 0 1 (.plain, some 1))),
    ([2], .arrive [0] 1), ([1], .leave [0] 0 (some 0)), ([1], .mem (.write 0 1 (.plain, some 1)))]

/-- The log is consistent as a whole. -/
theorem wcons_logLA : B.WCons logLA := cg_of_cgB (by decide +kernel)

/-- Its barrier events follow the phases: no drop, every arrival at phase `1` by a thread that
left phase `0`. -/
theorem barChain_logLA : (B.graph logLA).BarChain := barChain_of_check (by decide +kernel)

/-- Its barrier is no thread. -/
theorem barApart_logLA : BarApart logLA := barApart_of_check (by decide)

/-- **`[1]`'s leave of phase `0` is logged after `[2]`'s arrival at phase `1`.** -/
theorem not_phaseSorted_logLA : ¬ PhaseSorted logLA := fun h => by
  have := Binding.pairwise_of_split (L := logLA)
    (A := [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .arrive [0] 0),
      ([2], .arrive [0] 0), ([2], .leave [0] 0 (some 0)), ([2], .mem (.read 0 1 (.plain, some 1)))])
    (d := ([2], .arrive [0] 1)) (B := []) (e := ([1], .leave [0] 0 (some 0)))
    (C := [([1], .mem (.write 0 1 (.plain, some 1)))]) h rfl [0] 2 1 rfl rfl
  omega

/-- **The kept log order closes a cycle with no drop and phase-chained arrivals**: `[2]`'s
arrival at phase `1` is before `[1]`'s leave of phase `0` in the log, the leave before `[1]`'s write
in program order, the write before `[2]`'s read in reads-from, and the read before the arrival in
program order. -/
theorem not_acyclic_logLA : ¬ Acyclic (fun a c => ((B.graph logLA).porfStep a c ∨
    B.KeptLog logLA a c) ∧ (B.graph logLA).mem a ∧ (B.graph logLA).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logLA).events → (B.graph logLA).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have sb : ∀ a c : Eid, a.tid = c.tid → a.idx < c.idx → a ∈ (B.graph logLA).events →
      c ∈ (B.graph logLA).events → ((B.graph logLA).porfStep a c ∨ B.KeptLog logLA a c) ∧
        (B.graph logLA).mem a ∧ (B.graph logLA).mem c :=
    fun a c ht hi ha hc =>
      ⟨.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm c hc⟩))), hm a ha, hm c hc⟩
  have hbar : B.KeptLog logLA ⟨4, 3⟩ ⟨2, 1⟩ :=
    ⟨[([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .arrive [0] 0),
      ([2], .arrive [0] 0), ([2], .leave [0] 0 (some 0)), ([2], .mem (.read 0 1 (.plain, some 1)))],
      ([2], .arrive [0] 1), [], ([1], .leave [0] 0 (some 0)), [([1], .mem (.write 0 1 (.plain, some 1)))],
      rfl, .inl ⟨rfl, rfl⟩, by decide, by decide, by decide, by decide +kernel,
      by decide +kernel⟩
  have hrf : (B.graph logLA).rfE ⟨2, 2⟩ ⟨4, 2⟩ := by decide +kernel
  apply h ⟨4, 3⟩
  refine .trans (.single ⟨.inr hbar, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single (sb ⟨2, 1⟩ ⟨2, 2⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  refine .trans (.single ⟨.inl (.inr hrf), hm _ (by decide +kernel),
    hm _ (by decide +kernel)⟩) ?_
  exact .single (sb ⟨4, 2⟩ ⟨4, 3⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))

/-! ## The same moves in phase order -/

/-- `logLA` with `[1]`'s leave of phase `0` logged before `[2]`'s arrival at phase `1`. -/
def logLB : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]), ([1], .arrive [0] 0),
    ([2], .arrive [0] 0), ([2], .leave [0] 0 (some 0)), ([2], .mem (.read 0 1 (.plain, some 1))),
    ([1], .leave [0] 0 (some 0)), ([2], .arrive [0] 1), ([1], .mem (.write 0 1 (.plain, some 1)))]

/-- The log is consistent as a whole. -/
theorem wcons_logLB : B.WCons logLB := cg_of_cgB (by decide +kernel)

/-- **In phase order, the kept log order is acyclic** (`Binding.acyclic_keptLog`). -/
theorem acyclic_logLB : Acyclic (fun a c => ((B.graph logLB).porfStep a c ∨
    B.KeptLog logLB a c) ∧ (B.graph logLB).mem a ∧ (B.graph logLB).mem c) :=
  Binding.acyclic_keptLog wcons_logLB.1 (Binding.porf_acyclic_of_cons (SC.truncExact_init _)
    wcons_logLB.1 wcons_logLB.2) (barChain_of_check (by decide +kernel))
    (barApart_of_check (by decide)) (phaseSorted_of_check (by decide)) (by decide +kernel)

/-! ## Along facets: the barrier pairs kept -/

section Rank

variable {Md X V O : Type} [DecidableEq Md] [DecidableEq X] [DecidableEq V] [DecidableEq O]

/-- **A rank of a graph's events that every step of `po ∪ rf ∪ cau` between them increases**,
decided: the position in a list of the events. -/
def rankOk (G : Graph Md X V O) (ord : List Eid) : Bool :=
  G.events.all fun a => G.events.all fun c =>
    !(decide (G.poStep a c ∨ G.rfE a c ∨ G.cau a c)) || decide (ord.idxOf a < ord.idxOf c)

/-- A well-formed graph with such a rank has no cycle of `po ∪ rf ∪ cau`. -/
theorem acyclic_porfc_of_rank (G : Graph Md X V O) (hW : G.Wf) (ord : List Eid)
    (h : rankOk G ord = true) : ∀ a, ¬ Relation.TransGen G.porfcStep a a :=
  acyclic_of_rank (fun e => ord.idxOf e) fun a c hac => by
    have hm : G.mem a ∧ G.mem c := hac.elim (Graph.mem_of_porfStep hW) Graph.mem_of_cau
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h a ((Graph.mem_events a).mpr hm.1)) c
      ((Graph.mem_events c).mpr hm.2)
    have h2 : G.poStep a c ∨ G.rfE a c ∨ G.cau a c := by
      rcases hac with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    simpa [h2] using h1

end Rank

/-- `logLB` with `[2]` started by a spawn that orders nothing (an agent). -/
def logLBg : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2] .unsync), ([1], .arrive [0] 0),
    ([2], .arrive [0] 0), ([2], .leave [0] 0 (some 0)), ([2], .mem (.read 0 1 (.plain, some 1))),
    ([1], .leave [0] 0 (some 0)), ([2], .arrive [0] 1), ([1], .mem (.write 0 1 (.plain, some 1)))]

/-- The log is consistent as a whole. -/
theorem wcons_logLBg : B.WCons logLBg := cg_of_cgB (by decide +kernel)

/-- **A labelled spawn that orders nothing**: `Binding.acyclic_keptLog`'s condition on the other
labelled entries fails. -/
theorem not_hK_logLBg : ¬ ∀ x ∈ logLBg, (B.lab x).isSome → x.2.logKept = false := by
  decide +kernel

/-- **The barrier pairs and `po ∪ rf ∪ cau` are acyclic** (`Binding.acyclic_keptBar`): the
spawn that orders nothing is kept on no pair, its order with `[2]`'s events a causal edge. -/
theorem acyclic_logLBg : Acyclic (fun a c => ((B.graph logLBg).porfcStep a c ∨
    B.KeptBar logLBg a c) ∧ (B.graph logLBg).mem a ∧ (B.graph logLBg).mem c) :=
  Binding.acyclic_keptBar wcons_logLBg.1
    (acyclic_porfc_of_rank _ wcons_logLBg.1
      [⟨B.thr [], 0⟩, ⟨B.thr [], 1⟩, ⟨B.thr [1], 0⟩, ⟨B.thr [2], 0⟩, ⟨B.thr [1], 1⟩,
        ⟨B.thr [2], 1⟩, ⟨B.thr [1], 2⟩, ⟨B.thr [2], 2⟩, ⟨B.thr [2], 3⟩] (by decide +kernel))
    (barChain_of_check (by decide +kernel)) (barApart_of_check (by decide))
    (phaseSorted_of_check (by decide))

/-- `[1]` reads `x = 1` and arrives at phase `0`; `[2]` arrives at it with an arrival that
synchronises with nothing, then writes `x := 1`, the write `[1]` read; `[1]` leaves phase `0`. -/
def logUA : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
    ([1], .mem (.read 0 1 (.plain, some 1))), ([1], .arrive [0] 0), ([2], .arrive [0] 0 .unsync),
    ([2], .mem (.write 0 1 (.plain, some 1))), ([1], .leave [0] 0 (some 0))]

/-- The log is consistent as a whole. -/
theorem wcons_logUA : B.WCons logUA := cg_of_cgB (by decide +kernel)

/-- **Its graph has no cycle of `po ∪ rf ∪ cau`**: the unsynchronised arrival is before the leave
of its phase by a causal edge, the write before the read, the read before `[1]`'s arrival. -/
theorem acyclic_porfc_logUA : ∀ a, ¬ Relation.TransGen (B.graph logUA).porfcStep a a :=
  acyclic_porfc_of_rank _ wcons_logUA.1
    [⟨B.thr [], 0⟩, ⟨B.thr [], 1⟩, ⟨B.thr [2], 0⟩, ⟨B.thr [2], 1⟩, ⟨B.thr [1], 0⟩,
      ⟨B.thr [1], 1⟩, ⟨B.thr [1], 2⟩] (by decide +kernel)

/-- Its barrier is no thread, and its barrier events are logged in phase order. -/
theorem barApart_phaseSorted_logUA : BarApart logUA ∧ PhaseSorted logUA :=
  ⟨barApart_of_check (by decide), phaseSorted_of_check (by decide)⟩

/-- **An arrival that synchronises with nothing, kept after another arrival at its phase, closes a
cycle**: `[1]`'s arrival before `[2]`'s in the log (`Binding.KeptBar`), `[2]`'s arrival before its
write in program order, the write before `[1]`'s read in reads-from, the read before `[1]`'s
arrival in program order. The causal edge from the unsynchronised arrival reaches the leaves of its
phase, not its thread's next event, so `Graph.BarChain.noUnsync` stays in `Binding.acyclic_keptBar`:
every re-ordering that keeps the barrier's order puts the read before the write it reads. -/
theorem not_acyclic_logUA : ¬ Acyclic (fun a c => ((B.graph logUA).porfcStep a c ∨
    B.KeptBar logUA a c) ∧ (B.graph logUA).mem a ∧ (B.graph logUA).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logUA).events → (B.graph logUA).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have sb : ∀ a c : Eid, a.tid = c.tid → a.idx < c.idx → a ∈ (B.graph logUA).events →
      c ∈ (B.graph logUA).events → ((B.graph logUA).porfcStep a c ∨ B.KeptBar logUA a c) ∧
        (B.graph logUA).mem a ∧ (B.graph logUA).mem c :=
    fun a c ht hi ha hc =>
      ⟨.inl (.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm c hc⟩)))), hm a ha, hm c hc⟩
  have hbar : B.KeptBar logUA ⟨B.thr [1], 1⟩ ⟨B.thr [2], 0⟩ :=
    ⟨[([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
      ([1], .mem (.read 0 1 (.plain, some 1)))], ([1], .arrive [0] 0), [],
      ([2], .arrive [0] 0 .unsync),
      [([2], .mem (.write 0 1 (.plain, some 1))), ([1], .leave [0] 0 (some 0))],
      rfl, rfl, rfl, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
  have hrf : (B.graph logUA).rfE ⟨B.thr [2], 1⟩ ⟨B.thr [1], 0⟩ := by decide +kernel
  apply h ⟨B.thr [1], 1⟩
  refine .trans (.single ⟨.inr hbar, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single (sb ⟨B.thr [2], 0⟩ ⟨B.thr [2], 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  refine .trans (.single ⟨.inl (.inl (.inr hrf)), hm _ (by decide +kernel),
    hm _ (by decide +kernel)⟩) ?_
  exact .single (sb ⟨B.thr [1], 0⟩ ⟨B.thr [1], 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))

/-- **With the arrival that synchronises with nothing allowed, the barrier events follow the
phases** (`Graph.BarChainUnsync`): it arrives at phase `0`. -/
theorem barChainUnsync_logUA : (B.graph logUA).BarChainUnsync :=
  barChainUnsync_of_check (by decide +kernel)

/-- **`po ∪ rf ∪ cau ∪ KeptBarU` is acyclic for `logUA`** (`Binding.acyclic_keptBarU`): the pair of
`[1]`'s arrival and `[2]`'s unsynchronised arrival at phase `0`, which closes the cycle with
`KeptBar`, is not kept. -/
theorem acyclic_keptBarU_logUA : Acyclic (fun a c => ((B.graph logUA).porfcStep a c ∨
    B.KeptBarU logUA a c) ∧ (B.graph logUA).mem a ∧ (B.graph logUA).mem c) :=
  Binding.acyclic_keptBarU wcons_logUA.1 acyclic_porfc_logUA barChainUnsync_logUA
    barApart_phaseSorted_logUA.1 barApart_phaseSorted_logUA.2

/-- `[1]` reads `x = 1`, arrives at phase `0` and leaves it; `[2]`, which took no part in phase
`0`, arrives at phase `1` with an arrival that synchronises with nothing, then writes `x := 1`, the
write `[1]` read. In the pool, with a barrier expecting one member, `[1]`'s arrival completes phase
`0` and `[2]`'s arrival can only come after it: before, it would be an arrival at phase `0`. -/
def logUA1 : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
    ([1], .mem (.read 0 1 (.plain, some 1))), ([1], .arrive [0] 0), ([1], .leave [0] 0 (some 0)),
    ([2], .arrive [0] 1 .unsync), ([2], .mem (.write 0 1 (.plain, some 1)))]

/-- The log is consistent as a whole. -/
theorem wcons_logUA1 : B.WCons logUA1 := cg_of_cgB (by decide +kernel)

/-- **Its graph has no cycle of `po ∪ rf ∪ cau`**: the unsynchronised arrival's causal edges reach
only the leaves of phase `1`, of which there is none. -/
theorem acyclic_porfc_logUA1 : ∀ a, ¬ Relation.TransGen (B.graph logUA1).porfcStep a a :=
  acyclic_porfc_of_rank _ wcons_logUA1.1
    [⟨B.thr [], 0⟩, ⟨B.thr [], 1⟩, ⟨B.thr [2], 0⟩, ⟨B.thr [2], 1⟩, ⟨B.thr [1], 0⟩,
      ⟨B.thr [1], 1⟩, ⟨B.thr [1], 2⟩] (by decide +kernel)

/-- Its barrier is no thread, and its barrier events are logged in phase order. -/
theorem barApart_phaseSorted_logUA1 : BarApart logUA1 ∧ PhaseSorted logUA1 :=
  ⟨barApart_of_check (by decide), phaseSorted_of_check (by decide)⟩

/-- **The chain condition fails**: `[2]` arrives at phase `1` with no leave of phase `0` before. -/
theorem not_barChainUnsync_logUA1 : ¬ (B.graph logUA1).BarChainUnsync := fun h => by
  obtain ⟨j, hj, -⟩ := h.unsync_chain ⟨B.thr [2], 0⟩ (B.thr [0]) 0 (by decide +kernel)
  exact Nat.not_lt_zero _ hj

/-- **The chain condition is the only one `logUA1` fails**: every event but `[2]`'s unsynchronised
arrival meets the conditions of `Graph.BarChainUnsync` (`chainAtU`, which at an unsynchronised
arrival checks only the chain). -/
theorem chainAtU_logUA1 :
    (B.graph logUA1).events.filter (fun e => !chainAtU (B.graph logUA1) e) = [⟨B.thr [2], 0⟩] := by
  decide +kernel

/-- **Without the chain condition, `po ∪ rf ∪ cau ∪ KeptBarU` has a cycle**: `[1]`'s arrival at
phase `0`, which completes it, before `[2]`'s arrival at phase `1` in the log (`Binding.KeptBarU`:
phases `0` and `1`, no `Lab.UnsyncPair`), `[2]`'s arrival before its write in program order, the
write before `[1]`'s read in reads-from, the read before `[1]`'s arrival in program order. Every
run of the pool orders the two arrivals so, since `[2]`'s records phase `1` only after phase `0`
completed, and no edge of the graph does. So the chain condition replaces
`Graph.BarChain.noUnsync`, rather than dropping it. -/
theorem not_acyclic_logUA1 : ¬ Acyclic (fun a c => ((B.graph logUA1).porfcStep a c ∨
    B.KeptBarU logUA1 a c) ∧ (B.graph logUA1).mem a ∧ (B.graph logUA1).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logUA1).events → (B.graph logUA1).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have sb : ∀ a c : Eid, a.tid = c.tid → a.idx < c.idx → a ∈ (B.graph logUA1).events →
      c ∈ (B.graph logUA1).events → ((B.graph logUA1).porfcStep a c ∨ B.KeptBarU logUA1 a c) ∧
        (B.graph logUA1).mem a ∧ (B.graph logUA1).mem c :=
    fun a c ht hi ha hc =>
      ⟨.inl (.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm c hc⟩)))), hm a ha, hm c hc⟩
  have hl1 : (B.graph logUA1).lab ⟨B.thr [1], 1⟩ = some (.arrive (B.thr [0]) 0) := by
    decide +kernel
  have hl2 : (B.graph logUA1).lab ⟨B.thr [2], 0⟩ = some (.arrive (B.thr [0]) 1 .unsync) := by
    decide +kernel
  have hbar : B.KeptBarU logUA1 ⟨B.thr [1], 1⟩ ⟨B.thr [2], 0⟩ :=
    ⟨⟨[([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
      ([1], .mem (.read 0 1 (.plain, some 1)))], ([1], .arrive [0] 0), [([1], .leave [0] 0 (some 0))],
      ([2], .arrive [0] 1 .unsync), [([2], .mem (.write 0 1 (.plain, some 1)))],
      rfl, rfl, rfl, by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩,
      fun hp => by rw [hl1, hl2] at hp; exact absurd hp.2 (by decide)⟩
  have hrf : (B.graph logUA1).rfE ⟨B.thr [2], 1⟩ ⟨B.thr [1], 0⟩ := by decide +kernel
  apply h ⟨B.thr [1], 1⟩
  refine .trans (.single ⟨.inr hbar, hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single (sb ⟨B.thr [2], 0⟩ ⟨B.thr [2], 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  refine .trans (.single ⟨.inl (.inl (.inr hrf)), hm _ (by decide +kernel),
    hm _ (by decide +kernel)⟩) ?_
  exact .single (sb ⟨B.thr [1], 0⟩ ⟨B.thr [1], 1⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))

/-- `logUA`, with `[2]`'s unsynchronised arrival naming the count `1` at a barrier of two members:
counted first, it completes phase `0` alone (`FVM.Tests.Concurrency.Pool.Barrier.Commute`, an
arrival naming `1` at a barrier expecting two), so it does not commute with `[1]`'s arrival. -/
def logUAc : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
    ([1], .mem (.read 0 1 (.plain, some 1))), ([1], .arrive [0] 0),
    ([2], .arrive [0] 0 .unsync { key := [], need := some 1 }),
    ([2], .mem (.write 0 1 (.plain, some 1))), ([1], .leave [0] 0 none)]

/-- The log is consistent as a whole. -/
theorem wcons_logUAc : B.WCons logUAc := cg_of_cgB (by decide +kernel)

/-- **`acyclic_keptBarU` accepts `logUAc`**: its graph is `logUA`'s, the count not being in the
labels. -/
theorem acyclic_keptBarU_logUAc : Acyclic (fun a c => ((B.graph logUAc).porfcStep a c ∨
    B.KeptBarU logUAc a c) ∧ (B.graph logUAc).mem a ∧ (B.graph logUAc).mem c) :=
  Binding.acyclic_keptBarU wcons_logUAc.1
    (acyclic_porfc_of_rank _ wcons_logUAc.1
      [⟨B.thr [], 0⟩, ⟨B.thr [], 1⟩, ⟨B.thr [2], 0⟩, ⟨B.thr [2], 1⟩, ⟨B.thr [1], 0⟩,
        ⟨B.thr [1], 1⟩, ⟨B.thr [1], 2⟩] (by decide +kernel))
    (barChainUnsync_of_check (by decide +kernel)) (barApart_of_check (by decide))
    (phaseSorted_of_check (by decide))

/-- **`KeptBarU` leaves out the pair of `[1]`'s arrival and `[2]`'s** (`Lab.UnsyncPair`), though
their events are not independent: the arrivals name different counts. A bridge leaving the pair
out needs the log to say that each unsynchronised arrival names its phase's count. -/
example : Lab.UnsyncPair ((B.graph logUAc).lab ⟨B.thr [1], 1⟩)
      ((B.graph logUAc).lab ⟨B.thr [2], 0⟩) ∧
    ¬ (PoolEv.arrive (E := Nat) (M := Unit) [0] 0 .sync { key := [] }).BarIndep
      (.arrive [0] 0 .unsync { key := [], need := some 1 }) := by
  have h1 : (B.graph logUAc).lab ⟨B.thr [1], 1⟩ = some (.arrive (B.thr [0]) 0) := by
    decide +kernel
  have h2 : (B.graph logUAc).lab ⟨B.thr [2], 0⟩ = some (.arrive (B.thr [0]) 0 .unsync) := by
    decide +kernel
  rw [h1, h2]
  exact ⟨⟨rfl, rfl⟩, fun ⟨_, _, h⟩ => by cases h⟩

/-- A producer `[2]` arrives at phases `0` and `1` without waiting, synchronising with nothing; a
consumer `[1]` waits at both. -/
def logP : Lg :=
  [([], .newBar [0]), ([], .spawn [1]), ([], .spawn [2]),
    ([2], .arrive [0] 0 .unsync), ([1], .arrive [0] 0), ([1], .leave [0] 0 (some 0)),
    ([2], .arrive [0] 1 .unsync), ([1], .arrive [0] 1), ([1], .leave [0] 1 (some 1))]

/-- The log is consistent as a whole. -/
theorem wcons_logP : B.WCons logP := cg_of_cgB (by decide +kernel)

/-- **A producer fails the chain condition**: its arrival at phase `1` follows no leave of phase `0`
in its thread. -/
theorem not_barChainUnsync_logP : ¬ (B.graph logP).BarChainUnsync := fun h => by
  obtain ⟨j, hj, d, hl⟩ := h.unsync_chain ⟨B.thr [2], 1⟩ (B.thr [0]) 0 (by decide +kernel)
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  have ha : (B.graph logP).lab ⟨B.thr [2], 0⟩ = some (.arrive (B.thr [0]) 0 .unsync) := by
    decide +kernel
  rw [ha] at hl
  cases hl

/-! ## A barrier used with no path from its creation -/

/-- The main thread spawns `[0]`, reads `x = 1`, then creates barrier `[1]` (one member); `[0]`
arrives at its phase `0`, leaves it and writes `x := 1`, the write the main thread read. `[0]`
names the barrier with no `po ∪ rf` path from its creation (in the pool, a thread may name a
barrier by its id). -/
def logNG : Lg :=
  [([], .spawn [0]), ([], .mem (.read 0 1 (.plain, some 1))), ([], .newBar [1]),
    ([0], .arrive [1] 0), ([0], .leave [1] 0 (some 0)), ([0], .mem (.write 0 1 (.plain, some 1)))]

/-- The log is consistent as a whole. -/
theorem wcons_logNG : B.WCons logNG := cg_of_cgB (by decide +kernel)

/-- **Its kept log order is acyclic** (`Binding.acyclic_keptLog`). -/
theorem acyclic_logNG : Acyclic (fun a c => ((B.graph logNG).porfStep a c ∨
    B.KeptLog logNG a c) ∧ (B.graph logNG).mem a ∧ (B.graph logNG).mem c) :=
  Binding.acyclic_keptLog wcons_logNG.1 (Binding.porf_acyclic_of_cons (SC.truncExact_init _)
    wcons_logNG.1 wcons_logNG.2) (barChain_of_check (by decide +kernel))
    (barApart_of_check (by decide)) (phaseSorted_of_check (by decide)) (by decide +kernel)

/-- **The order across the creation closes a cycle**: the main thread's read is before the creation
and `[0]`'s arrival after it (`Binding.UnlabLog`), the arrival before `[0]`'s write in program
order, and the write before the read in reads-from. So the barrier bridge for logs that create
barriers (`Binding.prefixReachable_wholeB_bar_fresh`) asks a hypothesis this log consistent as a
whole fails; every re-ordering that keeps the creation after the read and before the arrival puts
the read before the write it reads. -/
theorem not_acyclic_logNG : ¬ Acyclic (fun a c => ((B.graph logNG).porfStep a c ∨
    B.KeptLog logNG a c ∨ B.UnlabLog logNG a c) ∧ (B.graph logNG).mem a ∧
    (B.graph logNG).mem c) := by
  intro h
  have hm : ∀ e : Eid, e ∈ (B.graph logNG).events → (B.graph logNG).mem e := fun e he =>
    (Graph.mem_events e).mp he
  have sb : ∀ a c : Eid, a.tid = c.tid → a.idx < c.idx → a ∈ (B.graph logNG).events →
      c ∈ (B.graph logNG).events → ((B.graph logNG).porfStep a c ∨ B.KeptLog logNG a c ∨
        B.UnlabLog logNG a c) ∧ (B.graph logNG).mem a ∧ (B.graph logNG).mem c :=
    fun a c ht hi ha hc =>
      ⟨.inl (.inl (Graph.poStep_iff_union.mpr (.inl ⟨ht, hi, hm c hc⟩))), hm a ha, hm c hc⟩
  have hun : B.UnlabLog logNG ⟨B.thr [], 1⟩ ⟨B.thr [0], 0⟩ :=
    ⟨[([], .spawn [0])], ([], .mem (.read 0 1 (.plain, some 1))), [([], .newBar [1])],
      ([0], .arrive [1] 0), [([0], .leave [1] 0 (some 0)), ([0], .mem (.write 0 1 (.plain, some 1)))],
      rfl, ⟨([], .newBar [1]), by simp, rfl, by decide, by decide⟩, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hrf : (B.graph logNG).rfE ⟨B.thr [0], 2⟩ ⟨B.thr [], 1⟩ := by decide +kernel
  apply h ⟨B.thr [], 1⟩
  refine .trans (.single ⟨.inr (.inr hun), hm _ (by decide +kernel), hm _ (by decide +kernel)⟩) ?_
  refine .trans (.single (sb ⟨B.thr [0], 0⟩ ⟨B.thr [0], 2⟩ rfl (by decide) (by decide +kernel)
    (by decide +kernel))) ?_
  exact .single ⟨.inl (.inr hrf), hm _ (by decide +kernel), hm _ (by decide +kernel)⟩

/-! ## The bridge for logs that create barriers -/

section Fresh

variable {E M : Type} [DecidableEq E] [DecidableEq M]

/-- The thread or barrier a pool event names, if one. -/
def named? : PoolEv E M → Option Tid
  | .spawn u _ | .join u | .badJoin u _ | .detach u | .newBar u | .arrive u _ _ _ | .leave u _ _
  | .drop u _ _ | .badBar u _ | .test u _ _ _ | .free u | .rdv u _ => some u
  | _ => none

omit [DecidableEq E] [DecidableEq M] in
theorem named?_of_names {pe : PoolEv E M} {t : Tid} (hg : pe.global = false)
    (h : pe.names t = true) : named? pe = some t := by
  cases pe with
  | badBar u why => cases why <;> simp_all [named?, PoolEv.names, PoolEv.global]
  | badJoin u why => cases why <;> simp_all [named?, PoolEv.names, PoolEv.global, JoinFail.global]
  | _ => simp_all [named?, PoolEv.names]

/-- The fresh-creation conditions at the block at position `i`. -/
def freshAt (lab : Ev E M → Bool) (ms : List (Tid × List (Ev E M))) (i : Nat) : Bool :=
  match ms[i]? with
  | none => true
  | some β => β.2.all fun x => lab x || (!x.2.global && match named? x.2 with
    | none => true
    | some t => t == x.1 || (β.2 == [x] && ms.all (·.1 != t) &&
        (logOf (ms.take i)).all (fun y => !about t y) &&
        (logOf (ms.drop (i + 1))).all fun y => lab y || !about t y))

end Fresh

/-- **A decidable check of `Binding.FreshUnlab`** for the toy binding. -/
def freshUnlabB (ms : List (Tid × Lg)) : Bool :=
  (List.range ms.length).all (freshAt (fun x => (B.lab x).isSome) ms)

theorem freshUnlab_of_check {ms : List (Tid × Lg)} (h : freshUnlabB ms = true) :
    B.FreshUnlab ms := by
  intro P β Q hms x hx hxl t ht hne
  have hi : P.length < ms.length := by rw [hms]; simp
  have h1 := List.all_eq_true.mp h P.length (List.mem_range.mpr hi)
  have hget : ms[P.length]? = some β := by rw [hms]; simp
  have htake : ms.take P.length = P := by rw [hms]; simp
  have hdrop : ms.drop (P.length + 1) = Q := by rw [hms]; simp
  simp only [freshAt, hget, htake, hdrop, List.all_eq_true] at h1
  have h2 := h1 x hx
  rw [hxl] at h2
  simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h2
  obtain ⟨hg, h3⟩ := h2
  have hn : x.2.names t = true := by
    simp only [about, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.resolve_left fun h => hne h.symm
  rw [named?_of_names hg hn] at h3
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', beq_iff_eq] at h3
  rcases h3 with h3 | ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩
  · exact absurd h3 hne
  · refine ⟨h4, fun γ hγ => h5 γ hγ, fun y hy => h6 y hy, fun y hy hyl => ?_⟩
    have := h7 y hy
    rw [hyl] at this
    simpa using this

/-- `logLB` as moves of one event each. -/
def msLB : List (Tid × Lg) :=
  [([], [([], .newBar [0])]), ([], [([], .spawn [1])]), ([], [([], .spawn [2])]),
    ([1], [([1], .arrive [0] 0)]), ([2], [([2], .arrive [0] 0)]), ([2], [([2], .leave [0] 0 (some 0))]),
    ([2], [([2], .mem (.read 0 1 (.plain, some 1)))]), ([1], [([1], .leave [0] 0 (some 0))]),
    ([2], [([2], .arrive [0] 1)]), ([1], [([1], .mem (.write 0 1 (.plain, some 1)))])]

theorem logOf_msLB : logOf msLB = logLB := by decide

/-- **The creation is no unlabelled entry about its own thread only**: `UnlabOwn` fails. -/
theorem not_unlabOwn_logLB : ¬ B.UnlabOwn logLB := fun h => by
  have := h ([], .newBar [0]) (by simp [logLB]) rfl [0] (by simp [about, PoolEv.names])
  simp at this

/-- **The creation is fresh** (`Binding.FreshUnlab`). -/
theorem freshUnlab_msLB : B.FreshUnlab msLB := freshUnlab_of_check (by decide +kernel)

/-- The log has the pool's shape from the start. -/
theorem shape_logLB : LogShape RunPoTests.k0 logLB := by
  have step : ∀ (L : Lg) e, LogShape RunPoTests.k0 L → EvOk RunPoTests.k0 L e →
      LogShape RunPoTests.k0 (L ++ [e]) := fun L e hL he => hL.append fun A e' B' h => by
    cases A with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using he
    | cons x A =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h⟩ := h
      cases A <;> simp at h
  show LogShape RunPoTests.k0 ((((((((([] ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++ [_]) ++
    [_]) ++ [_] ++ [_])
  refine step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _ (step _ _
    (step _ _ (LogShape.nil _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    simp (config := { decide := true }) [EvOk, TagOk, PeOk]

/-- **Entries about a common thread or barrier, not both barrier events, are in program order**,
from the shape (`Binding.commonPoNK_of_shape`). -/
theorem commonPoNK_logLB : B.CommonPoNK logLB (numThr (B.mlog logLB)) :=
  Binding.commonPoNK_of_shape shape_logLB (barApart_of_check (by decide))

/-- No unlabelled entry of `logLB` has a labelled one before it: the order across the creation is
empty. -/
theorem not_unlabLog_logLB (a c : Eid) : ¬ B.UnlabLog logLB a c := by
  rintro ⟨A, d, Bl, e, C, hL, ⟨x, hx, hxl, -, -⟩, -⟩
  have hxt : x ∈ logLB.tail := by
    rw [hL]
    cases A with
    | nil => simp [hx]
    | cons y A => simp [hx]
  have : ∀ y ∈ logLB.tail, (B.lab y).isSome := by decide
  have h1 := this x hxt
  rw [hxl] at h1
  cases h1

/-- **The bridge for logs that create barriers applies**
(`Binding.prefixReachable_wholeB_bar_fresh`):
`msLB` has a re-ordering of its moves, each thread's and the barrier's order kept, consistent in
order, though `UnlabOwn` fails on it. -/
theorem msLB_reordered : ∃ ms', SameBlocks msLB ms' ∧ B.Cons (logOf ms') := by
  have hac : Acyclic (fun a c => ((B.graph (logOf msLB)).porfStep a c ∨ B.KeptLog (logOf msLB) a c ∨
      B.UnlabLog (logOf msLB) a c) ∧ (B.graph (logOf msLB)).mem a ∧
      (B.graph (logOf msLB)).mem c) := by
    rw [logOf_msLB]
    exact Acyclic.mono (fun a c h => ⟨h.1.elim .inl fun h => h.elim .inr fun h =>
      absurd h (not_unlabLog_logLB a c), h.2⟩) acyclic_logLB
  refine Binding.prefixReachable_wholeB_bar_fresh (SC.truncExact_init _)
    (Cat.readsEvents_init _ _ _) BridgeTests.thr_inj (by unfold Tagged; decide) freshUnlab_msLB
    (by rw [logOf_msLB]; exact commonPoNK_logLB) hac ?_ (by rw [logOf_msLB]; exact wcons_logLB)
  exact Binding.blockStepVia_acyclic_of_one (by decide) (fun _ hq => lt_nthr hq) hac

end FVM.Tests.Memory.Binding.BarAcyclicTests
