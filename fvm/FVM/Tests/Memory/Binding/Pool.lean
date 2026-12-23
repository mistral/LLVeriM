import FVM.Libraries.Memory.Binding.Behave
import FVM.Libraries.Memory.Binding.Reorder
import FVM.Tests.Memory.Binding.Toy
import FVM.Libraries.Memory.Binding.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.Pool` and `.Behave`: the toy binding on programs
that spawn, join, race and fault

`race`: the main thread writes `x := 1`, spawns thread `[0]`, reads `x`, joins thread `[0]` and
reads `x` again; thread `[0]` writes `x := 2`. The main thread's first read races with thread
`[0]`'s write. The pool runs it over the toy's guessing memory with logging (`toy.prog race pick`):
the oracle gives the writes the keys `1` and `2`, and the main thread's reads the value `1` from key
`1`, then `2` from key `2`; the schedule runs thread `[0]` before the main thread's first read.

* The pool computes the run's log (`run_log`); the guessing memory reaches it
  (`Binding.reaches_of_reach`).
* SC accepts it in order (`cons_logR`, decided on the graph of each prefix): the racy read returns
  the older write `1`, coherence-before `2`, and the read after the join returns `2`.
* Before the racy read, `toy`'s decoder has an answer to the running thread's request
  (`answer_of_reach`), and both racing values are chosen answers (`choose_onto`).
* **Races** (`Binding.Behave`): under a rule that measures races with SC's happens-before and
  makes every race undefined behaviour (`ubRule`), the run is racy and the toy under that rule has
  a race behaviour ending in `ub` (`race_ub`); the toy itself, with no race (`RaceRule.none`), has
  none, though the same run is racy under the other rule.
* **Undefined behaviour under truncation and arbitrary continuation** (`badJ`): the main thread
  spawns a thread that writes `x := 2`, then joins thread `[5]`, which does not exist, a fault of
  kind `ub` with the join's event.
  Truncation reports it on a consistent log of two threads, and so does arbitrary continuation
  (`Binding.rules_coincide`, i.e. `rules_coincide'` with the identity, the in-order judgement being
  prefix-closed).
* **A bad join as a defined end** (`BTrap`, the toy with its join faults of kind `trap`,
  `Binding.poolKinds`): the same run of `badJ` ends in the bad join as a behaviour `ends`
  (`badJ_ends`), and no program over requests has undefined behaviour over it under truncation
  (`trap_no_ub`).
* **A defined end is not undefined behaviour** (`exitW`, over `BX`, a binding whose memory exits on
  a write of `99`, classified `trap`): the run that exits is a behaviour `ends`, and the program has
  no `ub` behaviour (`exitW_no_ub`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Memory.Binding.Toy
  Graph
open FVM.Tests.Memory.Binding.ToyLang
open FVM.Concurrency.Check (mkG wfB okB consB coOf coOf_iff wfB_iff isWB isWB_iff sameLocB
  sameLocB_iff ev_spec consB_iff)

/-- The toy bound to SC, with no own events. -/
abbrev B : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := toy

/-- The toy's logs. -/
abbrev Lg := TLog Mode Empty

instance : DecidableEq (Access Nat Nat B.AMd) :=
  inferInstanceAs (DecidableEq (Access Nat Nat (AM Mode)))

/-! ## Deciding the in-order judgement of a toy log -/

/-- The graph of a toy log, as lists. -/
def graphL (L : Lg) : Graph Mode Nat Nat Empty :=
  mkG (poolLabels B.plab (B.mlog L) (numThr (B.mlog L))).thr
    (rfList B.plab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) (B.mlog L) (numThr (B.mlog L)))
    (coList B.plab (PoolEv.key Prod.snd) (B.mlog L) (numThr (B.mlog L)))

theorem graph_eq (L : Lg) : B.graph L = graphL L :=
  poolGraph_eq_mkG _ _ _ fun _ h => lt_nthr h

/-- SC with initial values accepts the graph of the log, decided. -/
def cgB (L : Lg) : Bool :=
  let thr := (poolLabels B.plab (B.mlog L) (numThr (B.mlog L))).thr
  let rfL := rfList B.plab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) (B.mlog L) (numThr (B.mlog L))
  let coL := coList B.plab (PoolEv.key Prod.snd) (B.mlog L) (numThr (B.mlog L))
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    SC.cat && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      .anyValue SC.cat && initB (mkG thr rfL coL))

theorem cg_of_cgB {L : Lg} (h : cgB L = true) : B.CG B.model.toModel L := by
  simp only [cgB, Bool.and_eq_true] at h
  have := sc_of_checks h.1 (by simp [h.2.1.1, h.2.1.2, h.2.2])
  rw [Binding.CG, graph_eq]; exact this

/-- The in-order judgement of a toy log, decided on each prefix. -/
def consB' (L : Lg) : Bool := (List.range (L.length + 1)).all fun n => cgB (L.take n)

theorem cons_of_consB {L : Lg} (h : consB' L = true) : B.Cons L := by
  intro n
  by_cases hn : n ≤ L.length
  · exact cg_of_cgB (List.all_eq_true.mp h n (List.mem_range.mpr (by omega)))
  · rw [List.take_of_length_le (by omega)]
    have := cg_of_cgB (List.all_eq_true.mp h L.length (List.mem_range.mpr (by omega)))
    rwa [List.take_length] at this

/-! ## The program and its run -/

/-- The controls of `race`. -/
inductive Ctl where
  /-- the main thread before its write -/
  | m0
  /-- before the spawn -/
  | m1
  /-- before the racy read -/
  | m2
  /-- before the join, having read `a` -/
  | m3 (a : Nat)
  /-- before the second read -/
  | m4 (a : Nat)
  /-- finished, having read `a` and `b` -/
  | fin (a b : Nat)
  /-- thread `[0]` before its write -/
  | c0
  /-- thread `[0]` after it -/
  | c1

/-- The racy program. -/
def race : RProg (Req Mode) Ctl Nat where
  step _ c := match c with
    | .m0 => .req (.write .plain 0 1) fun _ => .m1
    | .m1 => .spawn .c0 fun _ => .m2
    | .m2 => .req (.read .plain 0) fun a => .m3 a
    | .m3 a => .join [0] fun _ => .m4 a
    | .m4 a => .req (.read .plain 0) fun b => .fin a b
    | .fin a b => .done (10 * a + b)
    | .c0 => .req (.write .plain 0 2) fun _ => .c1
    | .c1 => .done 0

/-- The oracle choice of a request: a read takes the value `n / 10` from key `n % 10` (none for
`0`), a write the key `n`. -/
def pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch
  | _, .read .., n => (n / 10, if n % 10 = 0 then none else some (n % 10))
  | _, .write .., n => n

/-- The main thread's oracle gives its write key `1` and its reads `1` from key `1`, then `2` from
key `2`; thread `[0]`'s gives its write key `2`; the schedule runs thread `[0]` (index `1` among the
ready threads) right after the spawn. -/
def po : POrc :=
  ⟨fun i => ⟨fun n => if i = .root then [1, 11, 22].getD n 0 else [2].getD n 0, fun _ => 0⟩,
    fun n => [0, 0, 1, 1].getD n 0⟩

/-- The pool program. -/
abbrev P := B.prog race pick

/-- The log of a run that is still going or has stopped without a fault. -/
def okLog {E M μ σ C R ε : Type} :
    T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R) → Option (List (Ev E M))
  | .ret l (.inl _) => some l
  | .ret l (.inr (.ok (), _)) => some l
  | _ => none

theorem reach_of_okLog {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {n : Nat} {l : List (Ev E M)} (h : okLog (runN p po n (0, k₀)) = some l) :
    ∃ k, Reach p po k₀ l k := by
  cases hr : runN p po n (0, k₀) with
  | div s => rw [hr] at h; cases h
  | ret l' r =>
    rw [hr] at h
    have hs := runN_sound p po k₀ 0 n l' r hr
    match r, hs, h with
    | .inl (_, k), hs, h =>
      simp only [okLog, Option.some.injEq] at h; subst h; exact ⟨k, by simpa [StepResultSound] using hs⟩
    | .inr (.ok (), k), hs, h =>
      simp only [okLog, Option.some.injEq] at h; subst h; exact ⟨k, by simpa [StepResultSound] using hs.1⟩
    | .inr (.error _, _), _, h => simp [okLog] at h

/-- Whether a thread is running. -/
def isRun {σ μ C R E : Type} : Option (Thr σ μ E C R) → Bool
  | some ⟨_, _, .run _, _, _, _, _⟩ => true
  | _ => false

/-- The log of a run that is still going with thread `i` running. -/
def runAt {E M μ σ C R ε : Type} (i : Tid) :
    T (Ev E M) ((Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R) → Option (List (Ev E M))
  | .ret l (.inl (_, k)) => if isRun (k.get i) then some l else none
  | _ => none

theorem reach_runAt {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {po : POrc}
    {k₀ : Cfg σ μ E C R} {n : Nat} {i : Tid} {l : List (Ev E M)}
    (h : runAt i (runN p po n (0, k₀)) = some l) :
    ∃ k th c, Reach p po k₀ l k ∧ k.get i = some th ∧ th.status = .run c := by
  cases hr : runN p po n (0, k₀) with
  | div s => rw [hr] at h; cases h
  | ret l' r =>
    rw [hr] at h
    have hs := runN_sound p po k₀ 0 n l' r hr
    match r, hs, h with
    | .inl (_, k), hs, h =>
      simp only [runAt] at h
      split at h
      · rename_i hrun
        simp only [Option.some.injEq] at h; subst h
        cases ht : k.get i with
        | none => rw [ht] at hrun; cases hrun
        | some th =>
          rw [ht] at hrun
          obtain ⟨id, st, status, hist, joined, kids⟩ := th
          cases status with
          | run c => exact ⟨k, _, c, by simpa [StepResultSound] using hs, ht, rfl⟩
          | done _ => cases hrun
          | blocked _ => cases hrun
      · cases h
    | .inr _, _, h => simp [runAt] at h

/-- The run's log: `x := 1` (key `1`), `spawn 1`, thread `[0]`'s `x := 2` (key `2`), the racy read
of `1` from key `1`, `join 1`, the read of `2` from key `2`. -/
def logR : Lg :=
  [([], .mem (.write 0 1 (.plain, some 1))), ([], .spawn [0]), ([0], .mem (.write 0 2 (.plain, some 2))),
    ([], .mem (.read 0 1 (.plain, some 1))), ([], .join [0]), ([], .mem (.read 0 2 (.plain, some 2)))]

/-- **The pool computes it**, to the end of every thread. -/
theorem run_log : okLog (runN P po 10 (0, B.initCfg .m0)) = some logR := by decide +kernel

/-- Its first three entries, before the racy read. -/
def logH : Lg := logR.take 3

theorem run_logH : okLog (runN P po 3 (0, B.initCfg .m0)) = some logH := by decide +kernel

/-- **The guessing memory reaches the run's log.** -/
theorem reaches_logR : ∃ m, B.GReaches logR m :=
  let ⟨_, h⟩ := reach_of_okLog run_log; ⟨_, Binding.reaches_of_reach h⟩

theorem reaches_logH : ∃ m, B.GReaches logH m :=
  let ⟨_, h⟩ := reach_of_okLog run_logH; ⟨_, Binding.reaches_of_reach h⟩

/-- **Pool events extend what the guessing memory reaches** (`Binding.greaches_pools`): the run's
log followed by a spawn and a join. -/
example : ∃ m, B.GReaches (logR ++ [([], .spawn [0]), ([], .join [0])]) m :=
  let ⟨m, h⟩ := reaches_logR
  ⟨m, B.greaches_pools h _ (by simp)⟩

/-! ## Consistency of the run -/

/-- **SC accepts the run in order**: the graph of each prefix is well formed and consistent. -/
theorem cons_logR : B.Cons logR := cons_of_consB (by decide +kernel)

/-- The run's graph: the racy read reads `x := 1`, coherence-before `x := 2`. -/
example : (B.graph logR).rf ⟨0, 2⟩ = some ⟨0, 0⟩ ∧ (B.graph logR).rf ⟨0, 4⟩ = some ⟨1, 0⟩ := by
  rw [graph_eq]; decide +kernel

/-- **The judgement is prefix-closed**: the re-interleaving it gives a log is the log. -/
example : ∀ n, B.Cons (logR.take n) := fun n => B.cons_prefixClosed _ (logR.drop n) (by
  rw [List.take_append_drop]; exact cons_logR)

/-- A log that reads `x = 1` from key `1` before any write is not accepted: the read names a
source the log does not have yet. -/
example : ¬ B.Cons [([], .mem (.read 0 1 (.plain, some 1))), ([], .mem (.write 0 1 (.plain, some 1)))] := by
  intro h
  have := (h 1).1
  rw [graph_eq] at this
  exact absurd (wfB_iff.mpr this) (by decide +kernel)

/-- `x := 1` with key `2`, then `x := 2` with key `1`, then a read of `2` naming key `1`, on one
thread. -/
def logK : Lg := [([], .mem (.write 0 1 (.plain, some 2))), ([], .mem (.write 0 2 (.plain, some 1))),
    ([], .mem (.read 0 2 (.plain, some 1)))]

/-- **The keys are judged** (the reviewers' witness of two judgements disagreeing): with reads-from
and coherence left free a consistent graph fits `logK` (coherence in log order); read off the keys,
coherence puts `x := 2` first, against program order, and SC rejects the log. -/
example : ¬ B.Cons logK := by
  intro h
  have h3 := h 3
  rw [List.take_of_length_le (by decide), Binding.CG, graph_eq] at h3
  obtain ⟨hW, hc⟩ := h3
  have hok : okB (graphL logK) (graphL logK)
      (coOf (coList B.plab (PoolEv.key Prod.snd) (B.mlog logK) (numThr (B.mlog logK))))
      (graphL logK).events SC.cat = true := by decide +kernel
  have := (consB_iff rfl hW coOf_iff (fun e he => (mem_events e).mpr he) hok).mpr hc.1.1
  exact absurd this (by decide +kernel)

/-! ## The decoder before the racy read -/

theorem pre_logH : B.Pre logH := (cons_of_consB (by decide +kernel)).pre

/-- **The decoder answers the running thread's request after the pool's log** (`answer_of_reach`):
the main thread is running after the first three moves, and the log is `pre`-consistent. -/
example : ∃ ch, B.choose logH .root (Req.read .plain 0) ch := by
  obtain ⟨k, th, c, hr, hi, hc⟩ :=
    reach_runAt (by decide +kernel : runAt .root (runN P po 3 (0, B.initCfg .m0)) = some logH)
  obtain ⟨ch, hch, -⟩ := Binding.answer_of_reach (fun _ _ h => Tid.enc_inj h) hr pre_logH hi hc
    (Req.read .plain 0)
  exact ⟨ch, hch⟩

/-- The read after `logH` returning `v` from key `k`: a `pre`-consistent extension. -/
theorem preExt_logH (v k : Nat) (h : (v, k) = (1, 1) ∨ (v, k) = (2, 2)) :
    B.PreExt logH .root (qlab (Req.read .plain 0) v) := by
  refine ⟨[.read 0 v (.plain, some k)], rfl, ?_, trivial⟩
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact (cons_of_consB (by decide +kernel)).pre
  · exact (cons_of_consB (by decide +kernel)).pre

/-- **Both racing values are chosen answers** (`choose_onto`): the race has two consistent
outcomes. -/
theorem race_both : ∀ v ∈ [1, 2], ∃ m, ∃ c m', B.choose logH .root (Req.read .plain 0) c ∧
    B.run (B.D.dec (Req.read .plain 0) c) m = .ok (v, m') := by
  obtain ⟨m, hm⟩ := reaches_logH
  intro v hv
  have hext : B.PreExt logH .root (qlab (Req.read .plain 0) v) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact preExt_logH 1 1 (.inl rfl)
    · exact preExt_logH 2 2 (.inr rfl)
  obtain ⟨c, v', m', hc, hr, hq⟩ :=
    toy_lawful.choose_onto logH m hm .root (Req.read .plain 0) v ⟨((0 : Nat), none), 0, (), rfl⟩ hext
  have hv : v' = v := by
    have h' : [(Lab.rd Mode.plain 0 v' : Lab Mode Nat Nat Empty)] = [Lab.rd Mode.plain 0 v] := hq
    simpa using h'
  exact ⟨m, c, m', hc, hv ▸ hr⟩

/-! ## Data races -/

/-- **Races as undefined behaviour**, measured with SC's happens-before `(po ∪ rf)⁺`, the toy's
model's: two accesses act together when both are atomic, a racing read gets the model's value, and
every race ends the run in UB. -/
def ubRule : RaceRule Mode Nat Nat Empty where
  hb := B.model.hb
  together _ l _ l' := l.md ModeClass.atomic && l'.md ModeClass.atomic
  read := .model
  err _ _ := some .ub

/-- The toy, declaring that races are undefined behaviour. -/
abbrev BU : Binding (Req Mode) Empty Empty Mode Nat Nat Empty := { B with rule := ubRule }

/-- Its model is the toy's: the rule leaves the model to give racing reads their values. -/
example : (B.ofRule ubRule).model = B.model := SplitModel.underRule_model B.model (r := ubRule) rfl

instance : DecidableEq (Access Nat Nat BU.AMd) :=
  inferInstanceAs (DecidableEq (Access Nat Nat (AM Mode)))

/-- **The run is racy**: the racy read and thread `[0]`'s write, both plain, are unordered by SC's
happens-before `(po ∪ rf)⁺`, and the rule makes their race UB. -/
theorem raceErr_logR : (BU.graph logR).RaceErr BU.rule .ub := by
  rw [show BU.graph logR = graphL logR from graph_eq logR]
  have hW : (graphL logR).Wf := by
    have := (cons_logR logR.length).1; rwa [List.take_length, graph_eq] at this
  have hspec := ev_spec (Gs := graphL logR) (G := graphL logR)
    (coB := coOf (coList B.plab (PoolEv.key Prod.snd) (B.mlog logR) (numThr (B.mlog logR))))
    (evs := (graphL logR).events) rfl hW coOf_iff (fun e he => (mem_events e).mpr he)
    (SC.cat (Md := Mode) (X := Nat) (V := Nat) (O := Empty)).hb (by decide +kernel)
  have e2 : FVM.Concurrency.Check.evAt (graphL logR).events 2 = ⟨0, 2⟩ := by
    decide +kernel
  have e5 : FVM.Concurrency.Check.evAt (graphL logR).events 5 = ⟨1, 0⟩ := by
    decide +kernel
  have h25 := hspec 2 5 (by decide +kernel) (by decide +kernel)
  have h52 := hspec 5 2 (by decide +kernel) (by decide +kernel)
  rw [e2, e5] at h25 h52
  refine ⟨⟨0, 2⟩, ⟨1, 0⟩, _, _, ⟨by decide, sameLocB_iff.mp (by decide +kernel),
    .inr (isWB_iff.mp (by decide +kernel)), ⟨_, _, rfl, rfl, rfl⟩, fun h => ?_, fun h => ?_⟩,
    rfl, rfl, rfl⟩
  · exact absurd (h25.mpr h) (by decide +kernel)
  · exact absurd (h52.mpr h) (by decide +kernel)

theorem racy_logR : BU.Racy logR :=
  raceErr_logR.raceR

/-- The pool computes the same log over the binding whose races are UB. -/
theorem run_logU : okLog (runN (BU.prog race pick) po 10 (0, BU.initCfg .m0)) = some logR := by
  decide +kernel

/-- **Under a binding whose races are UB, the racy run ends in undefined behaviour.** -/
theorem race_ub : ∃ L, BU.Behaves race pick po .m0 L (.race .ub) := by
  obtain ⟨k, hk⟩ := reach_of_okLog run_logU
  exact ⟨logR, .race hk cons_logR raceErr_logR⟩

/-- **The toy itself, with no race, has no race behaviour.** -/
example (L : Lg) (k : ErrKind) : ¬ B.Behaves race pick po .m0 L (.race k) :=
  B.no_race_of_err fun _ _ => rfl

/-- **Nor a flag behaviour**: it maps no flag to an error. -/
example (L : Lg) (k : ErrKind) : ¬ B.Behaves race pick po .m0 L (.flag k) :=
  fun h => B.flag_err h

/-! ## A fault, under truncation and arbitrary continuation -/

/-- The controls of `badJ`. -/
inductive BC where
  /-- the main thread before the spawn -/
  | m0
  /-- before the bad join -/
  | m1
  /-- after it (never reached) -/
  | m2
  /-- the child before its write -/
  | c0
  /-- the child after it -/
  | c1

/-- The main thread spawns a child that writes `x := 2`, then joins thread `[5]`, which does not
exist: the join blocks, and its wake-up faults (the toy's guessing memory never errors, so a bad
join is its only fault). -/
def badJ : RProg (Req Mode) BC Nat where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .join [5] fun _ => .m2
    | .m2 => .done 0
    | .c0 => .req (.write .plain 0 2) fun _ => .c1
    | .c1 => .done 0

/-- The child's write takes key `1`. -/
def poB : POrc := ⟨fun _ => ⟨fun _ => 1, fun _ => 0⟩, fun n => [0, 1, 0].getD n 0⟩

/-- The pool program of `badJ`. -/
abbrev BP := B.prog badJ pick
/-- Its configurations. -/
abbrev BCfg := Cfg B.TSt B.LMem Empty BC Nat

/-- The log and the faulting thread of a run that ends in a fault, over any binding's states. -/
def faultLog {S σ μ : Type} :
    T (Ev Empty (Access Nat Nat (AM Mode))) (S ⊕ Out σ μ Empty Empty BC Nat) → Option (Lg × Tid)
  | .ret l (.inr (.error (i, _), _)) => some (l, i)
  | _ => none

/-- **A run the pool computes into a fault is a run that ends there.** -/
theorem faultRun_of_faultLog {σ μ : Type}
    {p : Prog σ μ Empty Empty BC Nat (Access Nat Nat (AM Mode))} {po : POrc}
    {k₀ : Cfg σ μ Empty BC Nat} {n : Nat} {L : Lg} {i : Tid}
    (h : faultLog (runN p po n (0, k₀)) = some (L, i)) :
    ∃ f, PostUB.FaultRun (ε := Empty) .stop p po k₀ L i f := by
  cases hr : runN p po n (0, k₀) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound p po k₀ 0 n l r hr
    match r, hs, h with
    | .inr (.error (i, f), k'), hs, h =>
      simp only [faultLog, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨f, l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inl _, _, h => simp [faultLog] at h
    | .inr (.ok (), _), _, h => simp [faultLog] at h

/-- The log of the run that ends in the fault: the spawn, the child's write, and the bad join's
event. -/
def logB : Lg := [([], .spawn [0]), ([0], .mem (.write 0 2 (.plain, some 1))), ([], .badJoin [5] .absent)]

theorem run_faultB : faultLog (runN BP poB 4 (0, B.initCfg .m0)) = some (logB, []) := by
  decide +kernel

theorem faultRun_logB : ∃ f, PostUB.FaultRun (ε := Empty) .stop BP poB (B.initCfg .m0) logB .root f :=
  faultRun_of_faultLog run_faultB

/-- **The fault that ends a run of a program over requests is a join fault, of the binding's kind
of one** (`Binding.poolKinds`), when the binding has no error: a program over requests faults on no
barrier (`PostUB.FaultRun.stop_not_bar`). -/
theorem kind_of_stop {Q : Type → Type} {E Md X V O C R : Type}
    {b : Binding Q Empty E Md X V O} {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Empty}
    (h : PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f) :
    ∃ why, f.kind (b.prog p pick).kind (b.prog p pick).poolKinds = b.poolKinds.join why := by
  cases f with
  | err e => exact e.elim
  | join _ why => exact ⟨why, rfl⟩
  | bar _ _ =>
    exact (PostUB.FaultRun.stop_not_bar (Binding.prog_noBarReq p pick) h (Cfg.init_noBarWait _ _ _)).elim

/-- **The fault that ends a run of a program over requests is undefined behaviour** when the
binding has no error and makes a join fault `ub`, as the default kinds do. -/
theorem kind_ub_of_stop {Q : Type → Type} {E Md X V O C R : Type}
    {b : Binding Q Empty E Md X V O} {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    {L : List (Ev E (Access X V b.AMd))} {i : Tid} {f : Fault Empty}
    (hj : ∀ why, b.poolKinds.join why = .ub)
    (h : PostUB.FaultRun .stop (b.prog p pick) po (b.initCfg c₀) L i f) :
    f.kind (b.prog p pick).kind (b.prog p pick).poolKinds = .ub :=
  let ⟨why, hk⟩ := kind_of_stop h
  hk.trans (hj why)

/-- **Truncation reports the fault** on a consistent log of two threads: a bad join, which is
undefined behaviour (the toy's memory has no error at all). -/
theorem reports_stop : PostUB.Reports (ε := Empty) .stop B.runModel BP poB (B.initCfg .m0) :=
  let ⟨f, hf⟩ := faultRun_logB
  ⟨logB, .root, f, kind_ub_of_stop (fun _ => rfl) hf, hf, cons_of_consB (by decide +kernel)⟩

/-- **So does arbitrary continuation**: `rules_coincide'` with the identity, on the in-order
judgement. -/
example : PostUB.Reports (ε := Empty) .arb B.runModel BP poB (B.initCfg .m0) :=
  (rules_coincide' B.runModel_prefixReachable ReinterleaveClosed.eq).mp reports_stop

/-- The bad join is undefined behaviour of the program (`reports_iff`, under the toy's rule,
truncation). -/
example : ∃ L i f, B.Behaves badJ pick poB .m0 L (.ub i f) :=
  (B.reports_iff).mp reports_stop

/-! ## A bad join as a defined end

`BTrap`: the toy with its join faults of kind `trap` (`Binding.poolKinds`), as a language whose
definition makes a bad join a defined error gives them. The pool runs `badJ` over it into the same
bad join (`run_faultBTrap`), which ends the run as a defined end (`badJ_ends`), and no program over
requests has undefined behaviour over it under truncation (`trap_no_ub`), its only possible fault
being a join fault. Under the toy's default kinds the same bad join is undefined behaviour
(`reports_stop`). -/

/-- The toy, its join faults traps. -/
abbrev BTrap : Binding (Req Mode) Empty Empty Mode Nat Nat Empty :=
  { B with poolKinds := { join := fun _ => .trap } }

/-- The toy gives no kinds of its own: its memory's errors have FVM's default classifier
(`Prog.defaultKind`) and the pool's faults FVM's default kinds (`PoolKinds.default`), which its pool
program reads (`Binding.prog_poolKinds`). -/
example : B.kind = Prog.defaultKind := rfl
example : B.poolKinds = .default := rfl
example : (B.prog badJ pick).poolKinds = .default := rfl

/-- The toy's model raises no flag that ends a run, FVM's default (`Binding.defaultFlagErr`). The
toy is judged under truncation (`postUB := .stop`), not FVM's default post-UB rule, arbitrary
continuation (`Binding.defaultPostUB`). -/
example : B.flagErr = Binding.defaultFlagErr := rfl
example : B.postUB = .stop ∧ Binding.defaultPostUB = .arb := ⟨rfl, rfl⟩

-- `BTrap`'s join faults are traps whatever their reason; the toy's are `ub`
#guard [JoinFail.self, .absent, .joined, .detached, .pending].map BTrap.poolKinds.join =
  [.trap, .trap, .trap, .trap, .trap]
#guard [JoinFail.self, .absent, .joined, .detached, .pending].all (B.poolKinds.join · == .ub)

/-- The pool computes the same run of `badJ` over it, into the bad join. -/
theorem run_faultBTrap :
    faultLog (runN (BTrap.prog badJ pick) poB 4 (0, BTrap.initCfg .m0)) = some (logB, []) := by
  decide +kernel

/-- **The bad join is a defined end** of `badJ` over it, not undefined behaviour. -/
theorem badJ_ends : ∃ f, BTrap.Behaves badJ pick poB .m0 logB (.ends .root f) :=
  let ⟨f, hf⟩ := faultRun_of_faultLog run_faultBTrap
  ⟨f, .ends
    (fun h => let ⟨_, hk⟩ := kind_of_stop hf; absurd (hk.symm.trans h) (fun h' => by cases h')) hf
    (cons_of_consB (by decide +kernel))⟩

/-- **No program over requests has undefined behaviour over it under truncation**, for every
judgement: the toy's memory has no error, a program over requests faults on no barrier, and a join
fault is a trap. -/
theorem trap_no_ub {C R : Type} (p : RProg (Req Mode) C R) (po : POrc) (c₀ : C)
    (Mdl : RunModel (Ev Empty (Access Nat Nat BTrap.AMd))) :
    ¬ PostUB.Reports (ε := Empty) .stop Mdl (BTrap.prog p pick) po (BTrap.initCfg c₀) :=
  fun ⟨_, _, _, hk, hf, _⟩ =>
    let ⟨_, hk'⟩ := kind_of_stop hf
    absurd (hk'.symm.trans hk) (fun h' => by cases h')

/-- So `badJ` has no `ub` behaviour over it (`reports_iff`, the toy truncating at UB). -/
example (L : Lg) (i : Tid) (f : Fault Empty) : ¬ BTrap.Behaves badJ pick poB .m0 L (.ub i f) :=
  fun h => trap_no_ub badJ poB .m0 BTrap.runModel ((BTrap.reports_iff).mpr ⟨L, i, f, h⟩)

/-! ## A defined end is not undefined behaviour

`BX`: the toy bound to SC with errors, its classifier (`Binding.kind`) making the exit `false` a
`trap` and `true` UB. `exitW` writes `x := 1`, then `x := 99`, which exits. Its run that ends in the
exit is a behaviour `ends`, of a kind other than `ub` (`exitW_ends`, `Binding.ends_kind`), and the
program has no undefined behaviour for any judgement (`exitW_no_ub`): no step blocks, so no join
faults, and its one error is the exit. -/

/-- The toy's guessing memory with errors: a write of `99` exits (`false`), a write of `98` has UB
(`true`). -/
def xrun : {β : Type} → GOp Mode β → Unit → Except Bool (β × Unit)
  | _, .read _ _ a _, _ => .ok (a, ())
  | _, .write _ _ v _, _ =>
    if v = 99 then .error false else if v = 98 then .error true else .ok ((), ())

/-- The toy bound to SC with these errors: `false` is a `trap`, `true` UB. -/
abbrev BX : Binding (Req Mode) Bool Empty Mode Nat Nat Empty where
  model := model
  obs := some
  Op := GOp Mode
  μ := Unit
  D := ToyLang.decode
  run := xrun
  init := ()
  AMd := AM Mode
  mode := Prod.fst
  K := Nat
  rsrc := Prod.snd
  wkey := Prod.snd
  acc := gacc
  σ := Nat → Nat
  runSeq q s := (srun q s).mapError Empty.elim
  initSeq := fun _ => 0
  qlab := qlab
  choose _ _ _ _ _ := True
  rule := RaceRule.none
  kind e := if e then .ub else .trap

/-- The controls of `exitW`. -/
inductive XCtl where
  /-- before the first write -/
  | m0
  /-- before the write that exits -/
  | m1
  /-- after it (never reached) -/
  | m2

/-- The main thread writes `x := 1`, then `x := 99`, which exits. -/
def exitW : RProg (Req Mode) XCtl Nat where
  step _ c := match c with
    | .m0 => .req (.write .plain 0 1) fun _ => .m1
    | .m1 => .req (.write .plain 0 99) fun _ => .m2
    | .m2 => .done 0

/-- Writes take key `1`. -/
def poX : POrc := ⟨fun _ => ⟨fun _ => 1, fun _ => 0⟩, fun _ => 0⟩

/-- The log before the exit. -/
def logX : Lg := [([], .mem (.write 0 1 (.plain, some 1)))]

/-- The log and fault of a run that ends in a fault. -/
def faultOf :
    T (Ev Empty (Access Nat Nat (AM Mode))) ((Nat × Cfg BX.TSt BX.LMem Empty XCtl Nat) ⊕
      Out BX.TSt BX.LMem Bool Empty XCtl Nat) → Option (Lg × Tid × Fault Bool)
  | .ret l (.inr (.error (i, f), _)) => some (l, i, f)
  | _ => none

/-- The pool runs `exitW` into its exit. -/
theorem run_exitW : faultOf (runN (BX.prog exitW pick) poX 3 (0, BX.initCfg .m0)) =
    some (logX, [], .err false) := by decide +kernel

/-- The run that ends in the exit. -/
theorem faultRun_exitW :
    PostUB.FaultRun .stop (BX.prog exitW pick) poX (BX.initCfg .m0) logX .root (.err false) := by
  have h := run_exitW
  cases hr : runN (BX.prog exitW pick) poX 3 (0, BX.initCfg .m0) with
  | div s => rw [hr] at h; cases h
  | ret l r =>
    rw [hr] at h
    have hs := runN_sound (BX.prog exitW pick) poX (BX.initCfg .m0) 0 3 l r hr
    match r, hs, h with
    | .inr (.error (i, f), k'), hs, h =>
      simp only [faultOf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨k, l₁, l₂, hk, he, hl⟩ := hs
      exact ⟨l₁, k, l₂, k', hk, he, by simpa using hl⟩
    | .inl _, _, h => simp [faultOf] at h
    | .inr (.ok (), _), _, h => simp [faultOf] at h

/-- **The exit is a defined end of the program**, not undefined behaviour. -/
theorem exitW_ends : BX.Behaves exitW pick poX .m0 logX (.ends .root (.err false)) :=
  .ends (by decide) faultRun_exitW (cons_of_consB (by decide +kernel))

/-- The exit is not `ub`, and its run is one of arbitrary continuation that ends there. -/
example : (Fault.err false).kind BX.kind BX.poolKinds ≠ .ub ∧
    PostUB.FaultRun .arb (BX.prog exitW pick) poX (BX.initCfg .m0) logX .root (.err false) :=
  BX.ends_kind exitW_ends

/-- No thread of a configuration is blocked. -/
def NoBlock {μ σ C R E : Type} (k : Cfg σ μ E C R) : Prop :=
  ∀ (j : Tid) (th : Thr σ μ E C R), k.get j = some th → ∀ w, th.status ≠ .blocked w

/-- A step's end that does not block keeps every thread unblocked. -/
theorem noBlock_after {σ μ ε E C R M : Type} {p : Prog σ μ ε E C R M} {k : Cfg σ μ E C R} {i : Tid}
    {th : Thr σ μ E C R} {l : List E} {s' : σ} {nx : Next σ μ C R} (hth : k.get i = some th)
    (hk : NoBlock k) (hnx : ∀ w, nx ≠ .block w) : NoBlock (k.after p i th l s' nx) := by
  intro j th' hj w hw
  rw [Cfg.get_after p k hth] at hj
  split at hj
  · cases hj
    cases nx with
    | block w' => exact hnx w' rfl
    | _ => cases hw
  · cases hg : k.get j with
    | some v => rw [hg] at hj; cases hj; exact hk j _ hg w hw
    | none =>
      rw [hg, Option.none_or] at hj
      have hm := (Next.find?_child hj).2
      cases nx <;> simp [Next.child] at hm
      subst hm; cases hw

/-- No step of `exitW` blocks. -/
theorem noBlock_step {k k' : Cfg BX.TSt BX.LMem Empty XCtl Nat} {i : Tid} {l : Lg}
    (hk : NoBlock k) (h : MoveOk (BX.prog exitW pick) poX k i l k') : NoBlock k' := by
  rcases h.cases with @⟨th, c, l₁, nx, s', hth, hst, hrun, hf⟩ | @⟨th, u, t, f, r, hth, hst⟩ |
    @⟨th, q, c, hth, hst⟩ | ⟨hth, hst, -⟩ | ⟨hth, hst⟩
  · refine noBlock_after hth hk fun w hw => ?_
    subst hw
    cases c <;> simp [Binding.prog, Binding.stepRes, exitW, SemM.run] at hrun <;>
      (obtain ⟨-, hrun⟩ := hrun; split at hrun <;> simp at hrun)
  · exact absurd hst (hk _ _ hth _)
  · exact absurd hst (hk _ _ hth _)
  · exact absurd hst (hk _ _ hth _)
  · exact absurd hst (hk _ _ hth _)

/-- No reachable configuration has a blocked thread. -/
theorem noBlock_reach {k₀ k : Cfg BX.TSt BX.LMem Empty XCtl Nat} {l : Lg} (h₀ : NoBlock k₀)
    (h : Reach (BX.prog exitW pick) poX k₀ l k) : NoBlock k := by
  induction h with
  | refl => exact h₀
  | tail _ hs ih => exact noBlock_step ih hs

/-- Every fault of `exitW` from such a configuration is the exit. -/
theorem exitW_fault {k k' : Cfg BX.TSt BX.LMem Empty XCtl Nat} {i : Tid} {l : Lg} {f : Fault Bool}
    (hk : NoBlock k) (h : MoveFault (BX.prog exitW pick) poX k i l f k') : f = .err false := by
  unfold MoveFault move at h
  cases hth : k.get i with
  | none => simp [hth] at h
  | some th =>
    cases hst : th.status with
    | done r => simp [hth, hst] at h
    | blocked w => exact absurd hst (hk _ _ hth _)
    | run c =>
      simp only [hth, hst, Option.some.injEq] at h
      cases c <;> simp [Binding.prog, Binding.stepRes, exitW, SemM.run, Cfg.answerT, Binding.lrun,
        xrun, ToyLang.decode, Req.dec, Cfg.answer, Next.fault] at h
      exact h.2.1.symm

/-- **The program has no undefined behaviour**, for every judgement: its one fault is the exit. -/
theorem exitW_no_ub (Mdl : RunModel (Ev Empty (Access Nat Nat BX.AMd))) :
    ¬ PostUB.Reports .arb Mdl (BX.prog exitW pick) poX (BX.initCfg .m0) := by
  intro h
  obtain ⟨_, _, f, _, hk, ⟨_, _, _, _, hr, he, -⟩, -⟩ := h.first_ub
  have hb : NoBlock (BX.initCfg (R := Nat) (C := XCtl) .m0) := fun j th hj w hw => by
    have hm := Cfg.get_mem hj
    simp [Binding.initCfg, Cfg.init] at hm
    subst hm; cases hw
  cases exitW_fault (noBlock_reach hb hr) he
  cases hk

/-- So the binding's post-UB rule reports nothing for it (`reports_iff`): no `ub` behaviour. -/
example (L : Lg) (i : Tid) (f : Fault Bool) : ¬ BX.Behaves exitW pick poX .m0 L (.ub i f) :=
  fun h => exitW_no_ub BX.runModel ((BX.reports_iff).mpr ⟨L, i, f, h⟩)

/-! ## Logs that agree on what their graphs read -/

/-- A write with no key, alone at its location, then a read of another location's initial value. -/
def logNK : Lg := [([], .mem (.write 0 1 (.plain, none))), ([], .mem (.read 1 0 (.plain, none)))]

theorem pre_logNK : B.Pre logNK := (cons_of_consB (by decide +kernel)).pre

/-- Key a keyless write `5`. -/
def key5 : Access Nat Nat B.AMd → Access Nat Nat B.AMd
  | .write x v (m, none) => .write x v (m, some 5)
  | a => a

/-- **A keyless write keyed keeps the log `pre`-consistent** (`Binding.pre_rekey`): the only
write at its location, it is in no coherence edge, and no read names it. -/
example :
    B.Pre [([], .mem (.write 0 1 (.plain, some 5))), ([], .mem (.read 1 0 (.plain, none)))] := by
  have h := B.pre_rekey (fun k => Nat.lt_irrefl k) key5
    (fun a => by
      rcases a with ⟨x, v, m, _ | k⟩ | ⟨x, v, m, _ | k⟩ | ⟨x, v, w, m, _ | k⟩ | ⟨m, _ | k⟩ <;> rfl)
    (fun a => by
      rcases a with ⟨x, v, m, _ | k⟩ | ⟨x, v, m, _ | k⟩ | ⟨x, v, w, m, _ | k⟩ | ⟨m, _ | k⟩ <;> rfl)
    (fun a => by
      rcases a with ⟨x, v, m, _ | k⟩ | ⟨x, v, m, _ | k⟩ | ⟨x, v, w, m, _ | k⟩ | ⟨m, _ | k⟩ <;>
        simp [PoolEv.key, key5])
    pre_logNK
  simpa [logNK, PoolEv.mapMem, key5] using h

/-- **Logs that agree on what their graphs read are `pre`-consistent together**
(`Binding.pre_congr`): a log and its re-labelled copy. -/
example {L : Lg} (h : B.Pre L) : B.Pre (L.map id) := (B.pre_congr (by simp)).mp h

end FVM.Tests.Memory.Binding
