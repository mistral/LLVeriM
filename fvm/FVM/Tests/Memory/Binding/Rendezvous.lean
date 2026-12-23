import FVM.Libraries.Memory.Binding.Check

/-!
# Tests of `PoolEv.labVia` on a rendezvous: a synchronising meeting orders its members

A binding labels a rendezvous's meeting as a barrier's phase (`PoolEv.labVia`, the binding's
labelling `Binding.plab`): an arrival at meeting `n` of rendezvous `r`, of its kind, as an arrival
at phase `n` of `r`, and the leave of the meeting as the leave of that phase; a creation and a quit
have no label. So the graph of a log (`Binding.graph`) orders every synchronising arrival at a
meeting before every leave of it (`Graph.barE`), and with it its members' accesses before the
meeting before their accesses after it.

**Before and after.** Before this labelling a rendezvous event had no label (`oldPlab`), so the
graph of a log was the graph of the log without its rendezvous events (`oldGraph_eq`, decided on
each log below). Each verdict is read twice: *before*, on the graph of the log without its
rendezvous events (`withoutRdv`); *after*, on the graph of the log itself.

The toy binding `b` binds no request: its logs are written by hand. Its model is SC over locations
that start at `0` (`SC.splitInit`); its accesses are plain, each of a size in bytes (`Sz`), two
accesses of different sizes apart; its race rule (`rule`) is of C11's shape, and a race between two
accesses of different sizes, which overlap partially at their one location, ends the run in an
error of kind `unsupported`. In each log the main thread spawns `[0]` and `[1]` and creates the
rendezvous `[2]`; `[0]` accesses `x` (location `0`) and arrives at meeting `0`; `[1]` arrives at
it, leaves it and accesses `x`.

* **A stale read** (`logS`): `[0]` writes `x := 1`, `[1]` reads `x = 0`, the initial value. After,
  the meeting orders the write before the read, which reads from no write, and SC rejects the graph
  (`not_cg_logS`); before, nothing orders them and SC accepts it (`cg_logS_before`). With `[0]`'s
  arrival unsynchronised (`logSU`), no edge leaves it, and SC accepts the stale read after too
  (`cg_logSU`).
* **A race** (`logR`): `[0]` writes `x := 1`, `[1]` reads `x = 1` from it, and SC accepts both
  graphs (`cg_logR`). Before, the write and the read race (`race_logR_before`); after, the meeting
  orders them and no two events race (`no_race_logR`).
* **A race of two sizes** (`logM`): `[0]` writes four bytes at `x`, `[1]` two. Before, their race
  ends the run `unsupported` (`raceErr_logM_before`); after, no race error is left
  (`no_raceErr_logM`).

The verdicts are decided by evaluation on the graph's lists (`poolGraph_eq_mkG`): SC's checks
(`sc_of_checks`, `Check.not_cons_of_checkPair`) and RC11's happens-before as rows
(`RaceVal.hb_spec`), off which `raceAtB` reads a race.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Rendezvous

open FVM FVM.Memory FVM.Concurrency Graph
open FVM.Concurrency.Check (mkG wfB okB consB coOf evAt bget allBelow allBelow_iff isWB isWB_iff
  sameLocB sameLocB_iff not_cons_of_checkPair exists_evAt)
open FVM.Memory.Binding.RaceVal (hbRows hbOk hb_spec evs_spec)

/-! ## The toy -/

/-- The toy's access modes: a plain access of `bytes` bytes. -/
structure Sz where
  /-- the size of the access, in bytes -/
  bytes : Nat
  deriving DecidableEq, Repr

/-- Every access is plain; two accesses of different sizes are apart. -/
instance : ModeClass Sz where
  atomic _ := false
  rel _ := false
  acq _ := false
  sc _ := false
  apart m m' := m.bytes != m'.bytes

/-- An access mode of the toy's memory: the size, with the coherence key a write carries or the key
of the write a read reads from. -/
abbrev AMd := Sz × Option Nat

/-- **The toy's race rule**: C11's shape, a racing read read as the model says, and a race between
two accesses of different sizes an error of kind `unsupported`. -/
def rule : RaceRule Sz Nat Nat Empty :=
  RaceRule.c11 RC11.rs11 .model fun l l' => if l.apart l' then some .unsupported else none

/-- **A binding that binds no request**: SC over locations that start at `0`, the race rule
`rule`; the keys ride on the accesses' modes. -/
def b : Binding (fun _ => Empty) Empty Empty Sz Nat Nat Empty where
  model := SC.splitInit fun _ => 0
  obs := Empty.elim
  Op := fun _ => Empty
  μ := Unit
  D := { Ch := fun q => q.elim, dec := fun q _ => q, erase := fun o => o,
         erase_dec := fun _ _ => rfl }
  run o _ := o.elim
  init := ()
  AMd := AMd
  mode := Prod.fst
  K := Nat
  rsrc := Prod.snd
  wkey := Prod.snd
  acc o _ _ _ := o.elim
  σ := Unit
  runSeq q _ := q.elim
  initSeq := ()
  qlab q _ := q.elim
  choose _ _ _ q _ := q.elim
  rule := rule

/-- The toy's logs. -/
abbrev Lg := List (Ev Empty (Access Nat Nat AMd))

/-- A rendezvous event. -/
def isRdv : Ev Empty (Access Nat Nat AMd) → Bool
  | (_, .rdv _ _) => true
  | _ => false

/-- **The log before**: `L` without its rendezvous events. -/
def withoutRdv (L : Lg) : Lg := L.filter fun e => !isRdv e

/-- **The binding's labelling before the change**: a rendezvous event had no label. -/
def oldPlab : PoolEv Empty (Access Nat Nat AMd) → Option (Lab Sz Nat Nat Empty)
  | .rdv _ _ => none
  | e => b.plab e

/-- The graph of a log under the labelling before the change. -/
def oldGraph (L : Lg) : Graph Sz Nat Nat Empty :=
  poolGraph oldPlab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) (b.mlog L) (numThr (b.mlog L))

/-- **The labels of a rendezvous's events** (`[2]`, the model's thread `4`): an arrival at meeting
`0` as an arrival at phase `0`, of its kind; the leave of the meeting as the leave of the phase; the
creation and a quit none. Before the change, none had a label. -/
example : b.plab (.rdv [2] (.meet 0 .sync)) = some (.arrive 4 0 .sync) ∧
    b.plab (.rdv [2] (.meet 0 .unsync)) = some (.arrive 4 0 .unsync) ∧
    b.plab (.rdv [2] (.gathered 0)) = some (.leave 4 0 (some 0)) ∧ b.plab (.rdv [2] .new) = none ∧
    b.plab (.rdv [2] (.quit .sync)) = none ∧ oldPlab (.rdv [2] (.meet 0 .sync)) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Only a race of two sizes is an error**: four bytes against two `unsupported`, four against
four none. -/
example : rule.err (.wr ⟨4⟩ 0 1) (.wr ⟨2⟩ 0 2) = some .unsupported ∧
    rule.err (.wr ⟨4⟩ 0 1) (.rd ⟨4⟩ 0 1) = none := ⟨rfl, rfl⟩

/-! ## Deciding the graph of a log -/

/-- The threads of the graph of a log under the labelling `lab`. -/
abbrev thrOf (lab : PoolEv Empty (Access Nat Nat AMd) → Option (Lab Sz Nat Nat Empty)) (L : Lg) :
    List (List (Lab Sz Nat Nat Empty)) :=
  (poolLabels lab (b.mlog L) (numThr (b.mlog L))).thr

/-- The reads-from pairs of the graph of a log under the labelling `lab`. -/
abbrev rfOfL (lab : PoolEv Empty (Access Nat Nat AMd) → Option (Lab Sz Nat Nat Empty)) (L : Lg) :
    List (Eid × Eid) :=
  rfList lab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) (b.mlog L) (numThr (b.mlog L))

/-- The coherence pairs of the graph of a log under the labelling `lab`. -/
abbrev coOfL (lab : PoolEv Empty (Access Nat Nat AMd) → Option (Lab Sz Nat Nat Empty)) (L : Lg) :
    List (Eid × Eid) :=
  coList lab (PoolEv.key Prod.snd) (b.mlog L) (numThr (b.mlog L))

/-- **The graph of a log under `lab` is the graph of its lists** (`poolGraph_eq_mkG`). -/
theorem poolGraph_lists (lab : PoolEv Empty (Access Nat Nat AMd) → Option (Lab Sz Nat Nat Empty))
    (L : Lg) : poolGraph lab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) (b.mlog L)
      (numThr (b.mlog L)) = mkG (thrOf lab L) (rfOfL lab L) (coOfL lab L) :=
  poolGraph_eq_mkG _ _ _ fun _ h => lt_nthr h

/-- The graph of a log is the graph of its lists. -/
theorem graph_eq (L : Lg) : b.graph L = mkG (thrOf b.plab L) (rfOfL b.plab L) (coOfL b.plab L) :=
  poolGraph_lists b.plab L

/-- **The graph of a log under the old labelling is that of the log without its rendezvous
events** when their lists agree. -/
theorem oldGraph_eq_of {L : Lg}
    (h : (thrOf oldPlab L, rfOfL oldPlab L, coOfL oldPlab L) =
      (thrOf b.plab (withoutRdv L), rfOfL b.plab (withoutRdv L), coOfL b.plab (withoutRdv L))) :
    oldGraph L = b.graph (withoutRdv L) := by
  simp only [Prod.mk.injEq] at h
  rw [graph_eq, oldGraph, ← h.1, ← h.2.1, ← h.2.2]
  exact poolGraph_lists oldPlab L

/-- SC with initial values `0` accepts the graph of the log, decided. -/
def cgB (L : Lg) : Bool :=
  let thr := thrOf b.plab L
  let rfL := rfOfL b.plab L
  let coL := coOfL b.plab L
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    SC.cat && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      .anyValue SC.cat && initB (mkG thr rfL coL))

/-- **SC accepts the graph of the log** when the check says so (`sc_of_checks`). -/
theorem cg_of_cgB {L : Lg} (h : cgB L = true) : b.CG b.model.toModel L := by
  simp only [cgB, Bool.and_eq_true] at h
  have := sc_of_checks h.1 (by simp [h.2.1.1, h.2.1.2, h.2.2])
  rw [← graph_eq] at this
  exact this

/-- SC rejects the graph of the log, decided: its closures check and SC's consistency check
fails. -/
def notCgB (L : Lg) : Bool :=
  let thr := thrOf b.plab L
  let rfL := rfOfL b.plab L
  let coL := coOfL b.plab L
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    SC.cat, consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
      .anyValue SC.cat) == (true, false)

/-- **SC rejects the graph of the log** when the check says so (`Check.not_cons_of_checkPair`). -/
theorem not_cg_of_notCgB {L : Lg} (h : notCgB L = true) : ¬ b.CG b.model.toModel L := by
  simp only [notCgB, Bool.and_eq_true, beq_iff_eq] at h
  rintro ⟨-, hc⟩
  rw [graph_eq] at hc
  exact not_cons_of_checkPair h.1 h.2 hc.1.1

/-! ## Deciding races -/

/-- **No two accesses act together under `rule`**: every access is plain. -/
theorem together_false (t : Nat) (l : Lab Sz Nat Nat Empty) (t' : Nat)
    (l' : Lab Sz Nat Nat Empty) : rule.together t l t' l' = false := by
  cases l <;> rfl

/-- **Whether the listed events `i` and `j` race under `rule`**, happens-before read off the rows
`H`: two events at one location, one a write, that happens-before orders neither way. -/
def raceAtB (G : Graph Sz Nat Nat Empty) (H : List Nat) (i j : Nat) : Bool :=
  evAt G.events i != evAt G.events j && sameLocB G (evAt G.events i) (evAt G.events j) &&
    (isWB G (evAt G.events i) || isWB G (evAt G.events j)) && !bget H i j && !bget H j i

/-- **The check decides a race** on a well-formed graph from lists, when happens-before's closures
check. -/
theorem raceAtB_iff {thr : List (List (Lab Sz Nat Nat Empty))} {rfL coL : List (Eid × Eid)}
    (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL RC11.rs11 = true) {i j : Nat}
    (hi : i < (mkG thr rfL coL).events.length) (hj : j < (mkG thr rfL coL).events.length) :
    raceAtB (mkG thr rfL coL) (hbRows thr rfL coL RC11.rs11) i j = true ↔
      (mkG thr rfL coL).RaceR rule (evAt (mkG thr rfL coL).events i)
        (evAt (mkG thr rfL coL).events j) := by
  have h1 := hb_spec hw hok i j hi hj
  have h2 := hb_spec hw hok j i hj hi
  simp only [raceAtB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, Bool.or_eq_true,
    sameLocB_iff, isWB_iff]
  constructor
  · rintro ⟨⟨⟨⟨hne, ⟨x, ha, hc⟩⟩, hW⟩, hb1⟩, hb2⟩
    obtain ⟨la, hla, -⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨lc, hlc, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨hne, ⟨x, ha, hc⟩, hW, ⟨la, lc, hla, hlc, together_false ..⟩,
      fun h => Bool.noConfusion ((h1.mpr h).symm.trans hb1),
      fun h => Bool.noConfusion ((h2.mpr h).symm.trans hb2)⟩
  · rintro ⟨hne, hl, hW, -, hn1, hn2⟩
    refine ⟨⟨⟨⟨hne, hl⟩, hW⟩, ?_⟩, ?_⟩
    · cases h : bget (hbRows thr rfL coL RC11.rs11) i j
      · rfl
      · exact absurd (h1.mp h) hn1
    · cases h : bget (hbRows thr rfL coL RC11.rs11) j i
      · rfl
      · exact absurd (h2.mp h) hn2

/-- **Two events race** when the check says so of their indices. -/
theorem raceR_of_check {thr : List (List (Lab Sz Nat Nat Empty))} {rfL coL : List (Eid × Eid)}
    (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL RC11.rs11 = true) {a c : Eid}
    {i j : Nat} (hi : i < (mkG thr rfL coL).events.length)
    (hj : j < (mkG thr rfL coL).events.length) (ha : evAt (mkG thr rfL coL).events i = a)
    (hc : evAt (mkG thr rfL coL).events j = c)
    (h : raceAtB (mkG thr rfL coL) (hbRows thr rfL coL RC11.rs11) i j = true) :
    (mkG thr rfL coL).RaceR rule a c :=
  ha ▸ hc ▸ (raceAtB_iff hw hok hi hj).mp h

/-- **No two events race** when the check says so of every two indices. -/
theorem not_raceR_of_check {thr : List (List (Lab Sz Nat Nat Empty))}
    {rfL coL : List (Eid × Eid)} (hw : wfB thr rfL coL = true)
    (hok : hbOk thr rfL coL RC11.rs11 = true)
    (h : allBelow (mkG thr rfL coL).events.length (fun i =>
      allBelow (mkG thr rfL coL).events.length fun j =>
        !raceAtB (mkG thr rfL coL) (hbRows thr rfL coL RC11.rs11) i j) = true) :
    ∀ a c, ¬ (mkG thr rfL coL).RaceR rule a c := by
  intro a c hr
  obtain ⟨-, -, -, ⟨la, lc, hla, hlc, -⟩, -⟩ := id hr
  obtain ⟨i, hi, rfl⟩ := exists_evAt (evs_spec _ (mem_of_lab hla))
  obtain ⟨j, hj, rfl⟩ := exists_evAt (evs_spec _ (mem_of_lab hlc))
  have := allBelow_iff.mp (allBelow_iff.mp h i hi) j hj
  rw [(raceAtB_iff hw hok hi hj).mpr hr] at this
  exact absurd this (by decide)

/-! ## A stale read -/

/-- `[0]` writes `x := 1` (key `1`) and arrives at meeting `0` of `[2]`; `[1]` arrives at it,
leaves it, and reads `x = 0` from no write. -/
def logS : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([], .rdv [2] .new),
    ([0], .mem (.write 0 1 (⟨4⟩, some 1))), ([0], .rdv [2] (.meet 0 .sync)),
    ([1], .rdv [2] (.meet 0 .sync)), ([1], .rdv [2] (.gathered 0)),
    ([1], .mem (.read 0 0 (⟨4⟩, none)))]

/-- **Before, SC accepts the stale read**: nothing orders the write before the read. -/
theorem cg_logS_before : b.CG b.model.toModel (withoutRdv logS) := cg_of_cgB (by decide +kernel)

/-- **After, SC rejects it**: the meeting orders the write before the read, which reads from no
write, so the read is before the write in SC's order too. -/
theorem not_cg_logS : ¬ b.CG b.model.toModel logS := not_cg_of_notCgB (by decide +kernel)

/-- `logS` with `[0]`'s arrival unsynchronised. -/
def logSU : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([], .rdv [2] .new),
    ([0], .mem (.write 0 1 (⟨4⟩, some 1))), ([0], .rdv [2] (.meet 0 .unsync)),
    ([1], .rdv [2] (.meet 0 .sync)), ([1], .rdv [2] (.gathered 0)),
    ([1], .mem (.read 0 0 (⟨4⟩, none)))]

/-- **An unsynchronised arrival orders nothing**: no edge leaves it, and SC accepts the stale read
after too. -/
theorem cg_logSU : b.CG b.model.toModel logSU := cg_of_cgB (by decide +kernel)

/-! ## A race -/

/-- `[0]` writes `x := 1` (key `1`) and arrives at meeting `0` of `[2]`; `[1]` arrives at it,
leaves it, and reads `x = 1` from the write. -/
def logR : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([], .rdv [2] .new),
    ([0], .mem (.write 0 1 (⟨4⟩, some 1))), ([0], .rdv [2] (.meet 0 .sync)),
    ([1], .rdv [2] (.meet 0 .sync)), ([1], .rdv [2] (.gathered 0)),
    ([1], .mem (.read 0 1 (⟨4⟩, some 1)))]

/-- SC accepts the graph before and after. -/
theorem cg_logR : b.CG b.model.toModel (withoutRdv logR) ∧ b.CG b.model.toModel logR :=
  ⟨cg_of_cgB (by decide +kernel), cg_of_cgB (by decide +kernel)⟩

/-- **Before, the write and the read race** (events `⟨1, 0⟩` and `⟨2, 0⟩`): nothing orders
them. -/
theorem race_logR_before : (b.graph (withoutRdv logR)).RaceR b.rule ⟨1, 0⟩ ⟨2, 0⟩ := by
  rw [graph_eq]
  exact raceR_of_check (i := 2) (j := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **After, no two events race**: the meeting orders the write before the read. -/
theorem no_race_logR : ∀ a c, ¬ (b.graph logR).RaceR b.rule a c := by
  rw [graph_eq]
  exact not_raceR_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## A race of two sizes -/

/-- `[0]` writes four bytes `x := 1` (key `1`) and arrives at meeting `0` of `[2]`; `[1]` arrives
at it, leaves it, and writes two bytes `x := 2` (key `2`). -/
def logM : Lg :=
  [([], .spawn [0]), ([], .spawn [1]), ([], .rdv [2] .new),
    ([0], .mem (.write 0 1 (⟨4⟩, some 1))), ([0], .rdv [2] (.meet 0 .sync)),
    ([1], .rdv [2] (.meet 0 .sync)), ([1], .rdv [2] (.gathered 0)),
    ([1], .mem (.write 0 2 (⟨2⟩, some 2)))]

/-- **Before, the two writes race and end the run `unsupported`**. -/
theorem raceErr_logM_before : (b.graph (withoutRdv logM)).RaceErr b.rule .unsupported := by
  refine ⟨⟨1, 0⟩, ⟨2, 0⟩, .wr ⟨4⟩ 0 1, .wr ⟨2⟩ 0 2, ?_, by decide +kernel, by decide +kernel, rfl⟩
  rw [graph_eq]
  exact raceR_of_check (i := 2) (j := 3) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **After, no race error is left**: the meeting orders the two writes, and no two events
race. -/
theorem no_raceErr_logM (k : ErrKind) : ¬ (b.graph logM).RaceErr b.rule k := by
  rintro ⟨a, c, -, -, hr, -⟩
  rw [graph_eq] at hr
  exact not_raceR_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) a c hr

/-! ## Before is the old labelling -/

/-- **On each log, the graph before is the old labelling's**: the graph of the log under the
labelling that gave rendezvous events no label is the graph of the log without them. -/
theorem oldGraph_eq : oldGraph logS = b.graph (withoutRdv logS) ∧
    oldGraph logSU = b.graph (withoutRdv logSU) ∧ oldGraph logR = b.graph (withoutRdv logR) ∧
    oldGraph logM = b.graph (withoutRdv logM) :=
  ⟨oldGraph_eq_of (by decide +kernel), oldGraph_eq_of (by decide +kernel),
    oldGraph_eq_of (by decide +kernel), oldGraph_eq_of (by decide +kernel)⟩

end FVM.Tests.Memory.Binding.Rendezvous
