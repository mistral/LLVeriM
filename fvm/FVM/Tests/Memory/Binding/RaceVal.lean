import FVM.Libraries.Memory.Binding.RaceVal
import FVM.Libraries.Memory.Binding.Check
import FVM.Libraries.Memory.WeakModels.Extension.Coh
import FVM.Tests.Memory.Binding.RC11
import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.RaceVal`: a racing read gets the instance's value

The toy language with five access modes bound to RC11 (`ToyRC11.B`) under the race rule, races
measured with RC11's happens-before (C++11 release sequence), a racing read's label one that reads
`7` (`Lab.ReadsVal 7`): the toy has no poison, and `7` stands for it (`Br`).

* **A race with a later write** (`logA`): the main thread reads `x`, then `[0]` writes `x`. The read
  races with the write, which comes after it in the log, so it reads `7` with no source
  (`a_whole`), not the initial value (`a_init`) nor the write's value (`a_src`, which the binding
  without the rule accepts). The in-order judgement cannot say it (`a_not_cons`): the prefix that
  ends at the read has no race, and there the read's value is the model's.
* **Message passing with plain data** (`mpp`): the main thread reads the flag `y`, then the data
  `x`, plainly; `[0]` writes the data plainly, then the flag. With a relaxed flag the data read
  races with the data write though it reads after it in the log (RC11's happens-before, not
  `po ∪ rf`): the run where it reads `7` is a behaviour of the program (`rlx_behaviour`), the run
  where it reads the data is not (`rlx_src`). With a release flag and an acquire flag read, the
  log has no race and the rule is the model (`ra_iff`, `Binding.raceVal_wcons_iff`): the data
  read reads `1` (`ra_data`), not `7` (`ra_poison`).
* **No race behaviour** under the rule (`Binding.raceVal_no_race`).
* **Two readers, judged letter-first** (`twoR`; docs: pool, "Letter-first"): the main
  thread spawns `[0]`, each thread reads `x` plainly and joins itself (a bad join, the toy's UB)
  if it read `7`. With silenced threads no thread writes, so no read races and every consistent
  read returns `0`: no UB judged letter-first, for every oracle and choice of values
  (`twoReaders_no_ub_letter`, through the invariant `TrInv` and `no_seven`), and every such run
  is race-free (`twoReaders_letter_raceFree`). Under arbitrary continuation each thread writes `x`
  after its UB, both reads race and read `7`, and the run is consistent: UB is reported
  (`twoReaders_arb`), as the graph-level `twoReaders_rejected` says
  (`FVM.Tests.Memory.Binding.DRF.Binding`).

The check of racing reads on a graph from lists (`racyReadB`, `racyReadB_iff`), with RC11's
happens-before read off the model checker's rows, is in the library
(`FVM.Libraries.Memory.Binding.Check`, namespace `FVM.Memory.Binding.RaceVal`); this namespace exports
it under its old names.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.RaceVal

open FVM FVM.Memory FVM.Concurrency Graph
  FVM.Tests.Memory.Binding.ToyLang
open FVM.Tests.Memory.Binding.ToyRC11 (Mode mpPick MCtl)
open FVM.Tests.Memory.Binding (okLog reach_of_okLog)
open FVM.Concurrency.Check (mkG wfB okB consB coOf coOf_iff wfB_iff cons_of_check ev evOk ev_spec
  bget evAt exists_evAt anyBelow allBelow anyBelow_iff allBelow_iff isRB isWB sameLocB isRB_iff
  isWB_iff sameLocB_iff)
open _root_.FVM.Memory.Binding.DRF (raceB atomicB atomicB_iff raceFree_of_check racyChk)

open _root_.FVM.Memory.Binding.RaceVal (mayseeB racyReadB racyOkB raceB_iff mayseeB_iff
  racyReadB_iff racyOk_of_racyOkB hbRows hbOk hb_spec evs_spec racyRead_of_check
  not_racyRead_of_check racyOk_of_check setLab lab_setLab revalAt_setLab)

/-! ## The toy under the race rule -/

/-- **The toy bound to RC11 under the race rule**: races by RC11's happens-before, a racing read
reads `7`. -/
abbrev Br : Binding (Req Mode) Empty Empty Mode Nat Nat Empty :=
  (ToyRC11.B RC11.rs11).raceVal RC11.rs11 (Lab.ReadsVal 7)

instance : DecidableEq (Access Nat Nat Br.AMd) :=
  inferInstanceAs (DecidableEq (Access Nat Nat (AM Mode)))

/-- The threads of the graph of a toy log. -/
abbrev thrOf (L : ToyRC11.Lg) : List (List (Lab Mode Nat Nat Empty)) :=
  (poolLabels (ToyRC11.B RC11.rs11).plab ((ToyRC11.B RC11.rs11).mlog L) (numThr ((ToyRC11.B RC11.rs11).mlog L))).thr

/-- The reads-from pairs of the graph of a toy log. -/
abbrev rfOfL (L : ToyRC11.Lg) : List (Eid × Eid) :=
  rfList (ToyRC11.B RC11.rs11).plab (PoolEv.src Prod.snd) (PoolEv.key Prod.snd) ((ToyRC11.B RC11.rs11).mlog L)
    (numThr ((ToyRC11.B RC11.rs11).mlog L))

/-- The coherence pairs of the graph of a toy log. -/
abbrev coOfL (L : ToyRC11.Lg) : List (Eid × Eid) :=
  coList (ToyRC11.B RC11.rs11).plab (PoolEv.key Prod.snd) ((ToyRC11.B RC11.rs11).mlog L)
    (numThr ((ToyRC11.B RC11.rs11).mlog L))

theorem graph_lists (L : ToyRC11.Lg) : (ToyRC11.B RC11.rs11).graph L = mkG (thrOf L) (rfOfL L) (coOfL L) :=
  ToyRC11.graph_eq RC11.rs11 L

theorem graph_listsR (L : ToyRC11.Lg) : Br.graph L = mkG (thrOf L) (rfOfL L) (coOfL L) :=
  ToyRC11.graph_eq RC11.rs11 L

/-- RC11 with initial values `0` accepts a graph from lists, decided. -/
abbrev rc11B (thr : List (List (Lab Mode Nat Nat Empty))) (rfL coL : List (Eid × Eid)) : Bool :=
  wfB thr rfL coL && (okB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL) (mkG thr rfL coL).events
    (RC11.cat RC11.rs11) && consB (mkG thr rfL coL) (mkG thr rfL coL) (coOf coL)
      (mkG thr rfL coL).events .anyValue (RC11.cat RC11.rs11) && initB (mkG thr rfL coL))

theorem rc11_of_rc11B {thr : List (List (Lab Mode Nat Nat Empty))} {rfL coL : List (Eid × Eid)}
    (h : rc11B thr rfL coL = true) :
    (mkG thr rfL coL).Wf ∧ (ToyRC11.B RC11.rs11).model.cons (mkG thr rfL coL) := by
  simp only [rc11B, Bool.and_eq_true] at h
  obtain ⟨hw, ⟨hok, hc⟩, hi⟩ := h
  exact ⟨wfB_iff.mp hw, ⟨cons_of_check hw (by rw [FVM.Concurrency.Check.checkB_eq, hok, hc]; rfl),
    initVal_of_initB hi⟩, trivial⟩

/-- **A log with one racing read is consistent as a whole under the rule** when the checks pass:
its graph is well formed, every racing read reads `7` with no source, and RC11 accepts the graph
with the racing read `r` reading `v`. -/
theorem wcons_of_checks {L : ToyRC11.Lg} {r : Eid} {lr : Lab Mode Nat Nat Empty} (v : Nat)
    (hw : wfB (thrOf L) (rfOfL L) (coOfL L) = true)
    (hok : hbOk (thrOf L) (rfOfL L) (coOfL L) RC11.rs11 = true)
    (hrok : racyOkB (mkG (thrOf L) (rfOfL L) (coOfL L)) (mkG (thrOf L) (rfOfL L) (coOfL L)).events
      (hbRows (thrOf L) (rfOfL L) (coOfL L) RC11.rs11) (fun l => decide (Lab.ReadsVal 7 l)) = true)
    (hr : anyBelow (mkG (thrOf L) (rfOfL L) (coOfL L)).events.length (fun i =>
      decide (evAt (mkG (thrOf L) (rfOfL L) (coOfL L)).events i = r) &&
        racyReadB (mkG (thrOf L) (rfOfL L) (coOfL L)) (mkG (thrOf L) (rfOfL L) (coOfL L)).events
          (hbRows (thrOf L) (rfOfL L) (coOfL L) RC11.rs11) i) = true)
    (hlr : (mkG (thrOf L) (rfOfL L) (coOfL L)).lab r = some lr)
    (hc : rc11B (setLab (thrOf L) r (lr.setRval v)) (rfOfL L) (coOfL L) = true) :
    Br.WCons L := by
  refine Binding.raceVal_wcons.mpr ⟨?_, show _ ∧ _ from ⟨?_, ?_⟩⟩ <;> rw [graph_lists]
  · exact wfB_iff.mp hw
  · exact racyOk_of_check (fun l => decide_eq_true_iff) hw hok hrok
  · exact ⟨_, (rc11_of_rc11B hc).1, revalAt_setLab hlr (racyRead_of_check hw hok hr) v,
      (rc11_of_rc11B hc).2⟩

/-- A racing read of a log consistent as a whole under the rule reads `7` with no source. -/
theorem racy_seven {L : ToyRC11.Lg} (h : Br.WCons L) {r : Eid}
    (hw : wfB (thrOf L) (rfOfL L) (coOfL L) = true)
    (hok : hbOk (thrOf L) (rfOfL L) (coOfL L) RC11.rs11 = true)
    (hr : anyBelow (mkG (thrOf L) (rfOfL L) (coOfL L)).events.length (fun i =>
      decide (evAt (mkG (thrOf L) (rfOfL L) (coOfL L)).events i = r) &&
        racyReadB (mkG (thrOf L) (rfOfL L) (coOfL L)) (mkG (thrOf L) (rfOfL L) (coOfL L)).events
          (hbRows (thrOf L) (rfOfL L) (coOfL L) RC11.rs11) i) = true) :
    (mkG (thrOf L) (rfOfL L) (coOfL L)).rf r = none ∧
      ∃ l, (mkG (thrOf L) (rfOfL L) (coOfL L)).lab r = some l ∧ l.rval? = some 7 := by
  have := Binding.WCons.racy_ok h (r := r) (by rw [graph_lists]; exact racyRead_of_check hw hok hr)
  rw [graph_lists] at this
  exact this

/-! ## A race with a later write -/

/-- The main thread spawns `[0]` and reads `x` plainly, returning `v` from the source `s`; then
`[0]` writes `x := 1` plainly, with key `1`. -/
def logA (v : Nat) (s : Option Nat) : ToyRC11.Lg :=
  [([], .spawn [0]), ([], .mem (.read 0 v (.plain, s))), ([0], .mem (.write 0 1 (.plain, some 1)))]

/-- **The read races with the later write, so it reads `7`**, with no source; the model sees it
reading the initial value. -/
theorem a_whole : Br.WCons (logA 7 none) :=
  wcons_of_checks (r := ⟨0, 1⟩) (lr := .rd .plain 0 7) 0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **It does not read the initial value.** -/
theorem a_init : ¬ Br.WCons (logA 0 none) := fun h => by
  obtain ⟨-, l, hl, hv⟩ := racy_seven h (r := ⟨0, 1⟩) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have : (mkG (thrOf (logA 0 none)) (rfOfL (logA 0 none)) (coOfL (logA 0 none))).lab ⟨0, 1⟩ =
      some (.rd .plain 0 0) := by decide +kernel
  rw [this, Option.some.injEq] at hl
  subst hl
  cases hv

/-- **It does not read the write's value from the write**, which the binding without the rule
accepts. -/
theorem a_src : ¬ Br.WCons (logA 1 (some 1)) ∧ (ToyRC11.B RC11.rs11).WCons (logA 1 (some 1)) := by
  refine ⟨fun h => ?_, ToyRC11.cg_of_cgB _ (by decide +kernel)⟩
  obtain ⟨hrf, -⟩ := racy_seven h (r := ⟨0, 1⟩) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have : (mkG (thrOf (logA 1 (some 1))) (rfOfL (logA 1 (some 1))) (coOfL (logA 1 (some 1)))).rf
      ⟨0, 1⟩ = some ⟨1, 0⟩ := by decide +kernel
  rw [this] at hrf
  cases hrf

/-- The prefix of `logA 7 none` that ends at the read. -/
def logA2 : ToyRC11.Lg := [([], .spawn [0]), ([], .mem (.read 0 7 (.plain, none)))]

/-- **The in-order judgement cannot say it**: the prefix that ends at the read has no race, so the
read's value is the model's, the initial value `0`. -/
theorem a_not_cons : ¬ Br.Cons (logA 7 none) := fun h => by
  have h2 : Br.CG Br.model.toModel logA2 := h 2
  obtain ⟨-, G', -, ⟨-, hrf, hl⟩, hc⟩ := SplitModel.raceVal_cons_iff.mp h2.2
  rw [graph_listsR] at hrf hl
  have hn : ¬ (mkG (thrOf logA2) (rfOfL logA2) (coOfL logA2)).RacyRead
      ((RC11.hb RC11.rs11).den (mkG (thrOf logA2) (rfOfL logA2) (coOfL logA2))) ⟨0, 1⟩ :=
    not_racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hl1 : G'.lab ⟨0, 1⟩ = some (.rd .plain 0 7) := by
    rcases hl ⟨0, 1⟩ with h1 | ⟨hs, -⟩
    · rw [h1]; decide +kernel
    · exact absurd hs hn
  have hrf1 : G'.rf ⟨0, 1⟩ = none := by rw [hrf _ hn]; decide +kernel
  have := hc.1.2 ⟨0, 1⟩ 0 7 hrf1 (by simp [Graph.loc?, hl1, Lab.loc?])
    (by simp [hl1, Lab.rval?])
  cases this

/-! ## Message passing with plain data -/

/-- **Message passing with plain data**: the main thread spawns `[0]`, reads the flag `y` with mode
`mr`, then the data `x` plainly; `[0]` writes `x := 1` plainly, then `y := 1` with mode `mw`. -/
def mpp (mw mr : Mode) : RProg (Req Mode) MCtl (Nat × Nat) where
  step _ c := match c with
    | .m0 => .spawn .c0 fun _ => .m1
    | .m1 => .req (.read mr 1) fun a => .m2 a
    | .m2 a => .req (.read .plain 0) fun b => .fin a b
    | .fin a b => .done (a, b)
    | .c0 => .req (.write .plain 0 1) fun _ => .c1
    | .c1 => .req (.write mw 1 1) fun _ => .c2
    | .c2 => .done (0, 0)

/-- `[0]` runs to its end first (keys `1`); the main thread reads the flag `1` from key `1`, then
the data with the choice `d` (`mpPick`: `70` reads `7` from no write, `11` reads `1` from key
`1`). -/
def mppOrc (d : Nat) : POrc :=
  ⟨fun i => ⟨fun n => if i = .root then [11, d].getD n 0 else [1, 1].getD n 0, fun _ => 0⟩,
    fun n => [0, 1, 1, 1].getD n 0⟩

/-- The log of a run of `mpp`: the data read returns `v` from the source `s`. -/
def logP (mw mr : Mode) (v : Nat) (s : Option Nat) : ToyRC11.Lg :=
  [([], .spawn [0]), ([0], .mem (.write 0 1 (.plain, some 1))),
    ([0], .mem (.write 1 1 (mw, some 1))), ([], .mem (.read 1 1 (mr, some 1))),
    ([], .mem (.read 0 v (.plain, s)))]

theorem run_rlx7 : okLog (runN (Br.prog (mpp .rlx .rlx) mpPick) (mppOrc 70) 10
    (0, Br.initCfg .m0)) = some (logP .rlx .rlx 7 none) := by
  decide +kernel

theorem run_rlx1 : okLog (runN (Br.prog (mpp .rlx .rlx) mpPick) (mppOrc 11) 10
    (0, Br.initCfg .m0)) = some (logP .rlx .rlx 1 (some 1)) := by
  decide +kernel

/-- **With a relaxed flag the data read races, and the run where it reads `7` is a behaviour**,
though the data write comes before it in the log: RC11's happens-before does not order them. -/
theorem rlx_behaviour : Br.BehavesW (mpp .rlx .rlx) mpPick (mppOrc 70) .m0
    (logP .rlx .rlx 7 none) .run :=
  let ⟨_, h⟩ := reach_of_okLog run_rlx7
  .run h (wcons_of_checks (r := ⟨0, 2⟩) (lr := .rd .plain 0 7) 0 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel))

/-- **The run where the racing data read reads the data is reached but not accepted.** -/
theorem rlx_src : (∃ k, Reach (Br.prog (mpp .rlx .rlx) mpPick) (mppOrc 11) (Br.initCfg .m0)
    (logP .rlx .rlx 1 (some 1)) k) ∧ ¬ Br.WCons (logP .rlx .rlx 1 (some 1)) := by
  refine ⟨reach_of_okLog run_rlx1, fun h => ?_⟩
  obtain ⟨hrf, -⟩ := racy_seven h (r := ⟨0, 2⟩) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have : (mkG (thrOf (logP .rlx .rlx 1 (some 1))) (rfOfL (logP .rlx .rlx 1 (some 1)))
      (coOfL (logP .rlx .rlx 1 (some 1)))).rf ⟨0, 2⟩ = some ⟨1, 0⟩ := by decide +kernel
  rw [this] at hrf
  cases hrf

/-- **With a release flag write and an acquire flag read the log has no race**, so the rule is the
model on it. -/
theorem ra_iff (v : Nat) (s : Option Nat)
    (hfree : racyChk (thrOf (logP .rel .acq v s)) (rfOfL (logP .rel .acq v s))
      (coOfL (logP .rel .acq v s)) RC11.rs11 = (true, false))
    (hw : wfB (thrOf (logP .rel .acq v s)) (rfOfL (logP .rel .acq v s))
      (coOfL (logP .rel .acq v s)) = true) :
    Br.WCons (logP .rel .acq v s) ↔ (ToyRC11.B RC11.rs11).WCons (logP .rel .acq v s) :=
  Binding.raceVal_wcons_iff (Cat.readsEvents_init _ _ _)
    (by rw [ToyRC11.graph_eq]; exact raceFree_of_check hw hfree) (Graph.apartFree_of (fun _ _ => rfl) _)

/-- **The race-free data read reads the data.** -/
theorem ra_data : Br.WCons (logP .rel .acq 1 (some 1)) :=
  (ra_iff 1 (some 1) (by decide +kernel) (by decide +kernel)).mpr
    (ToyRC11.cg_of_cgB _ (by decide +kernel))

/-- **The race-free data read does not read `7`**: its value is the model's. -/
theorem ra_poison : ¬ Br.WCons (logP .rel .acq 7 none) := fun h => by
  obtain ⟨-, ⟨⟨-, hi⟩, -⟩⟩ := (ra_iff 7 none (by decide +kernel) (by decide +kernel)).mp h
  rw [ToyRC11.graph_eq] at hi
  have := hi ⟨0, 2⟩ 0 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  cases this

/-- **No race behaviour under the rule.** -/
example (L : ToyRC11.Lg) (k : ErrKind) : ¬ Br.BehavesW (mpp .rlx .rlx) mpPick (mppOrc 70) .m0 L (.race k) :=
  Binding.raceVal_no_race

/-- Races under the rule are RC11's: the relaxed run is racy. -/
example : Br.Racy (logP .rlx .rlx 7 none) :=
  Binding.raceVal_racy_iff.mpr (by
    rw [ToyRC11.graph_eq]
    exact fun h =>
      FVM.Memory.Binding.DRF.racy_of_check (by decide +kernel) (by decide +kernel) h.raceFree)

/-! ## One thread -/

/-- The main thread writes `x := 1` plainly, with key `1`, then reads it back: one thread. -/
def logM : ToyRC11.Lg :=
  [([], .mem (.write 0 1 (.plain, some 1))), ([], .mem (.read 0 1 (.plain, some 1)))]

/-- **A one-thread log is race-free** (`RaceFree.of_oneThread`): its events are all in thread `0`,
so program order orders every two of them. -/
theorem m_raceFree : (Br.graph logM).RaceFree RC11.rs11 :=
  RaceFree.of_oneThread (t := 0) _ fun e he => by
    rw [graph_listsR] at he
    have h1 : (thrOf logM).length = 1 := by decide +kernel
    have : e.tid < (thrOf logM).length := by
      refine Nat.lt_of_not_le fun hc => ?_
      simp [Graph.mem, Graph.lab, mkG, List.getElem?_eq_none hc] at he
    omega

/-- **So the rule is the model on it**: its read reads the write, as RC11 says. -/
theorem m_iff : Br.WCons logM ↔ (ToyRC11.B RC11.rs11).WCons logM :=
  Binding.raceVal_wcons_iff (Cat.readsEvents_init _ _ _) m_raceFree
    (Graph.apartFree_of (fun _ _ => rfl) _)

/-! ## Two readers, judged letter-first -/

/-- The controls of the two readers. -/
inductive RCtl where
  /-- the main thread, before its spawn -/
  | m0
  /-- about to read `x` -/
  | rd
  /-- the read returned `7`: about to join itself -/
  | bad
  /-- about to end -/
  | fin

/-- **Two readers**: the main thread spawns `[0]`, and each thread reads `x` (`0`) plainly; a
thread that reads `7` (the toy's stand-in for poison, `Br`) joins itself, a bad join, which is UB
(the toy's stand-in for a branch on poison); otherwise it ends. No thread writes. -/
def twoR : RProg (Req Mode) RCtl Nat where
  step i c := match c with
    | .m0 => .spawn .rd fun _ => .rd
    | .rd => .req (.read .plain 0) fun v => if v = 7 then .bad else .fin
    | .bad => .join i fun _ => .fin
    | .fin => .done 0

/-- The configurations of `twoR` under `Br`. -/
abbrev TrCfg := Cfg Br.TSt Br.LMem Empty RCtl Nat

/-- The thread entries of `twoR` under `Br`. -/
abbrev TrEntry := Thr Br.TSt Br.LMem Empty RCtl Nat

/-- Thread `j` read `7` from `x` in the log. -/
def Seven (L : ToyRC11.Lg) (j : Tid) : Prop :=
  ∃ s, (j, PoolEv.mem (Access.read 0 7 (Mode.plain, s))) ∈ L

theorem Seven.app {L : ToyRC11.Lg} {j : Tid} (h : Seven L j) (l : ToyRC11.Lg) : Seven (L ++ l) j :=
  let ⟨s, hs⟩ := h; ⟨s, List.mem_append_left _ hs⟩

/-- **The invariant of `twoR`'s runs with silenced threads**: no thread blocks; every memory event
is a plain read of `x`; a thread about to join itself, and a silenced one, read `7`. -/
structure TrInv (L : ToyRC11.Lg) (k : TrCfg) (A : List (Tid × Fault Empty)) : Prop where
  /-- no thread is blocked -/
  noBlock : NoBlock k
  /-- every memory event is a plain read of `x` -/
  reads : ∀ e ∈ L, ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s)
  /-- a thread about to join itself read `7` -/
  bad : ∀ j th, k.get j = some th → th.status = .run .bad → Seven L j
  /-- a silenced thread read `7` -/
  faults : ∀ x ∈ A, Seven L x.1

/-- The pool program of `twoR` under `Br`, its oracle choices decoded by `pick`. -/
abbrev TP (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) :=
  Br.prog twoR pick

section Inv

variable {pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch}

/-- A step of `twoR` runs `stepRes` and emits no thread event. -/
theorem tr_run {po : POrc} {k : TrCfg} {i : Tid} {th : TrEntry} {c : RCtl} {l : List Empty}
    {r : Except Empty (Next Br.TSt Br.LMem RCtl Nat)} {s' : Br.TSt}
    (h : ((TP pick).step i c).run (po.thr i) (k.stateOf (TP pick) th) = .ret l (r, s')) :
    l = [] ∧ Br.stepRes pick (po.thr i) (k.stateOf (TP pick) th) (twoR.step i c) = (r, s') := by
  have h2 : T.ret [] (Br.stepRes pick (po.thr i) (k.stateOf (TP pick) th)
      (twoR.step i c)) = T.ret l (r, s') := h
  injection h2 with h3 h4
  exact ⟨h3.symm, h4⟩

/-- The read step answers with the oracle's choice and logs the read. -/
theorem stepRes_rd (orc : Orc) (s : Br.TSt) (kk : Nat → RCtl) :
    Br.stepRes (C := RCtl) (R := Nat) pick orc s (.req (.read .plain 0) kk) =
      (.ok (.cont (kk (pick (.read .plain 0) (orc.int s.tick)).1)),
        ⟨⟨(), s.mem.log ++ [.read 0 (pick (.read .plain 0) (orc.int s.tick)).1
          (.plain, (pick (.read .plain 0) (orc.int s.tick)).2)]⟩, s.tick + 1⟩) := rfl

/-- The events of a step that keeps the memory: its end's. -/
theorem evs_same (k : TrCfg) (i : Tid) (th : TrEntry) (nx : Next Br.TSt Br.LMem RCtl Nat) :
    (tagEv i [] ++ tagMem (TP pick) i k.mem ((TP pick).L.get (k.stateOf (TP pick) th)) ++
      nx.evs i th.next : ToyRC11.Lg) = nx.evs i th.next := by
  show [] ++ tagAccs i (Logged.delta k.mem k.mem) ++ _ = _
  rw [Logged.delta_self]; rfl

/-- The events of the read step: the read. -/
theorem evs_rd (k : TrCfg) (i : Tid) (th : TrEntry) (a : Access Nat Nat Br.AMd) (t : Nat)
    (c' : RCtl) :
    (tagEv i [] ++ tagMem (TP pick) i k.mem ((TP pick).L.get
      (⟨⟨(), (k.stateOf (TP pick) th).mem.log ++ [a]⟩, t⟩ : Br.TSt)) ++
      (Next.cont c' : Next Br.TSt Br.LMem RCtl Nat).evs i th.next : ToyRC11.Lg) =
      [(i, .mem a)] := by
  show [] ++ tagAccs i (Logged.delta k.mem ⟨(), k.mem.log ++ [a]⟩) ++ [] = _
  rw [Logged.delta_append]; rfl

/-- After a step, a thread about to join itself read `7`, given the stepping thread's and the
children's statuses. -/
theorem bad_after {k : TrCfg} {i : Tid} {th : TrEntry} {s' : Br.TSt}
    {nx : Next Br.TSt Br.LMem RCtl Nat} {L L' : ToyRC11.Lg} (hth : k.get i = some th)
    (hk : ∀ j th, k.get j = some th → th.status = .run .bad → Seven L j)
    (hL : ∀ j, Seven L j → Seven L' j) (hi : nx.status th.next = .run .bad → Seven L' i)
    (hc : ∀ u ∈ nx.child (E := Empty) th.next, u.status ≠ .run .bad) :
    ∀ j th', (k.after (TP pick) i th [] s' nx).get j = some th' →
      th'.status = .run .bad → Seven L' j := by
  intro j th' hj hb
  rw [Cfg.get_after _ k hth] at hj
  split at hj
  · rename_i hji; subst hji; cases hj; exact hi hb
  · cases hg : k.get j with
    | some v => rw [hg] at hj; cases hj; exact hL _ (hk j _ hg hb)
    | none =>
      rw [hg, Option.none_or] at hj
      exact absurd hb (hc _ (List.mem_of_find?_eq_some hj))

/-- Memory events of a step's events that are plain reads of `x` keep every memory event of the
log so. -/
theorem reads_app {L l' : ToyRC11.Lg}
    (hL : ∀ e ∈ L, ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s))
    (hl : ∀ e ∈ l', ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s)) :
    ∀ e ∈ L ++ l', ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hL e he
  · exact hl e he

/-- **A step keeps the invariant.** -/
theorem trInv_step {po : POrc} {L l' : ToyRC11.Lg} {k k' : TrCfg} {i : Tid}
    {A : List (Tid × Fault Empty)} (hI : TrInv L k A)
    (hs : MoveOk (TP pick) po k i l' k') : TrInv (L ++ l') k' A := by
  rcases hs.cases with @⟨th, c, l, nx, s', hth, hst, hrun, hf⟩ | ⟨hth, hst, -⟩ |
    ⟨hth, hst, -⟩ | ⟨hth, hst, -⟩ | ⟨hth, hst, -⟩
  rotate_left
  · exact absurd hst (hI.noBlock _ _ hth _)
  · exact absurd hst (hI.noBlock _ _ hth _)
  · exact absurd hst (hI.noBlock _ _ hth _)
  · exact absurd hst (hI.noBlock _ _ hth _)
  obtain ⟨rfl, hres⟩ := tr_run hrun
  clear hrun
  cases c with
  | m0 =>
    rw [show twoR.step i .m0 = .spawn .rd (fun _ => .rd) from rfl] at hres
    simp only [Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    rw [evs_same]
    refine ⟨noBlock_after hth hI.noBlock (fun w h => by cases h), reads_app hI.reads ?_,
      bad_after hth hI.bad (fun j h => h.app _) (fun h => by cases h) ?_,
      fun x hx => (hI.faults x hx).app _⟩
    · intro e he a ha; simp only [Next.evs, List.mem_singleton] at he; subst he; cases ha
    · intro u hu; simp only [Next.child, List.mem_singleton] at hu; subst hu; intro h; cases h
  | rd =>
    rw [show twoR.step i .rd = .req (.read .plain 0) (fun v => if v = 7 then .bad else .fin)
      from rfl, stepRes_rd] at hres
    simp only [Prod.mk.injEq, Except.ok.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    rw [evs_rd]
    refine ⟨noBlock_after hth hI.noBlock (fun w h => by cases h), reads_app hI.reads ?_,
      bad_after hth hI.bad (fun j h => h.app _) (fun h => ?_) (fun u hu => by cases hu),
      fun x hx => (hI.faults x hx).app _⟩
    · intro e he a ha
      simp only [List.mem_singleton] at he; subst he
      cases ha; exact ⟨_, _, rfl⟩
    · simp only [Next.status] at h
      split at h
      · rename_i h7
        exact ⟨_, List.mem_append_right _ (by rw [← h7]; exact List.mem_singleton_self _)⟩
      · cases h
  | bad =>
    rw [show twoR.step i .bad = .join i (fun _ => .fin) from rfl] at hres
    simp only [Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    simp [Next.fault] at hf
  | fin =>
    rw [show twoR.step i .fin = .done 0 from rfl] at hres
    simp only [Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    rw [evs_same]
    refine ⟨noBlock_after hth hI.noBlock (fun w h => by cases h), reads_app hI.reads ?_,
      bad_after hth hI.bad (fun j h => h.app _) (fun h => by cases h) (fun u hu => by cases hu),
      fun x hx => (hI.faults x hx).app _⟩
    intro e he; cases he

/-- A thread entry after a fault that keeps the thread's status: the faulting thread with its
status, or as before. -/
theorem get_save {k : TrCfg} {i : Tid} {th : TrEntry} (hth : k.get i = some th) (s' : Br.TSt)
    {j : Tid} {th' : TrEntry} (h : (k.save (TP pick) i th [] s' th.status).get j = some th') :
    (j = i ∧ th'.status = th.status) ∨ k.get j = some th' := by
  have h' : (k.upd i { th with st := s', hist := th.hist ++ [], status := th.status }).get j =
      some th' := h
  rw [Cfg.get_upd _ (by simpa using Cfg.get_id hth)] at h'
  split at h'
  · rename_i hji; subst hji; rw [hth] at h'; cases h'; exact .inl ⟨rfl, rfl⟩
  · exact .inr h'

/-- **A fault keeps the invariant, the faulting thread silenced**: the only fault is a thread's
join of itself, after it read `7`. -/
theorem trInv_fault {po : POrc} {L l' : ToyRC11.Lg} {k k' : TrCfg} {i : Tid} {f : Fault Empty}
    {A : List (Tid × Fault Empty)} (hI : TrInv L k A)
    (he : MoveFault (TP pick) po k i l' f k') : TrInv (L ++ l') k' ((i, f) :: A) := by
  cases f with
  | err e => exact e.elim
  | bar b why =>
    obtain ⟨th, r, hth, hst, -⟩ := MoveFault.bar he
    exact absurd hst (hI.noBlock _ _ hth _)
  | join t =>
    rcases MoveFault.join he with ⟨th, c, l₁, s', g, hth, hst, hrun, ht, rfl, rfl⟩ |
      ⟨th, hth, ⟨g, hst⟩ | ⟨g, hst⟩, -⟩
    · subst t
      obtain ⟨rfl, hres⟩ := tr_run hrun
      clear hrun
      cases c with
      | m0 =>
        rw [show twoR.step i .m0 = .spawn .rd (fun _ => .rd) from rfl] at hres
        simp [Binding.stepRes] at hres
      | rd =>
        rw [show twoR.step i .rd = .req (.read .plain 0) (fun v => if v = 7 then .bad else .fin)
          from rfl, stepRes_rd] at hres
        simp at hres
      | fin =>
        rw [show twoR.step i .fin = .done 0 from rfl] at hres
        simp [Binding.stepRes] at hres
      | bad =>
        rw [show twoR.step i .bad = .join i (fun _ => .fin) from rfl] at hres
        simp only [Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at hres
        obtain ⟨-, rfl⟩ := hres
        have h7 : Seven L i := hI.bad i th hth hst
        have hev : (tagEv i [] ++ tagMem (TP pick) i k.mem ((TP pick).L.get
            (k.stateOf (TP pick) th)) ++ [(i, .badJoin i .self)] : ToyRC11.Lg) =
            [(i, .badJoin i .self)] := by
          show [] ++ tagAccs i (Logged.delta k.mem k.mem) ++ _ = _
          rw [Logged.delta_self]; rfl
        rw [hev]
        refine ⟨fun j th' hj w hw => ?_, reads_app hI.reads ?_, fun j th' hj hb => ?_,
          fun x hx => ?_⟩
        · rcases get_save hth _ hj with ⟨-, hs⟩ | hj
          · rw [hs] at hw; exact hI.noBlock _ _ hth w hw
          · exact hI.noBlock _ _ hj w hw
        · intro e he' a ha
          simp only [List.mem_singleton] at he'; subst he'; cases ha
        · rcases get_save hth _ hj with ⟨rfl, -⟩ | hj
          · exact h7.app _
          · exact (hI.bad j th' hj hb).app _
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact h7.app _
          · exact (hI.faults x hx).app _
    · exact absurd hst (hI.noBlock _ _ hth _)
    · exact absurd hst (hI.noBlock _ _ hth _)

/-- **Every run of `twoR` with silenced threads keeps the invariant.** -/
theorem trInv_reachS {po : POrc} {L : ToyRC11.Lg} {k : TrCfg} {A : List (Tid × Fault Empty)}
    (h : LetterFirst.Reach (TP pick) po (Br.initCfg .m0) L k A) : TrInv L k A := by
  induction h with
  | refl =>
    refine ⟨fun j th hj w hw => ?_, fun e he => (by cases he), fun j th hj hb => ?_,
      fun x hx => (by cases hx)⟩
    · have hm := Cfg.get_mem hj
      simp [Binding.initCfg, Cfg.init] at hm
      subst hm; cases hw
    · have hm := Cfg.get_mem hj
      simp [Binding.initCfg, Cfg.init] at hm
      subst hm; cases hb
  | step _ _ hs ih => exact trInv_step ih hs
  | fault _ _ _ he hl ih => subst hl; exact trInv_fault ih he

end Inv

/-- **A log whose memory events are plain reads of `x` has a graph with no write.** -/
theorem noWrite_of_reads {L : ToyRC11.Lg}
    (hR : ∀ e ∈ L, ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s)) :
    ∀ e, ¬ ((ToyRC11.B RC11.rs11).graph L).isW e := by
  rintro e ⟨l, hl, hw⟩
  obtain ⟨⟨t, q⟩, hq, hql⟩ := lab_poolGraph_mem _ _ _ hl
  obtain ⟨⟨i, q'⟩, hi, he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  cases q' with
  | mem a =>
    obtain ⟨v, s, rfl⟩ := hR _ hi a rfl
    simp [Binding.plab, PoolEv.labVia, Binding.alab, Access.lab, Lab.mapMd] at hql
    subst hql; simp [Lab.isW] at hw
  | ev e => exact e.elim
  | spawn u kd =>
    cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hw
  | join u => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hw
  | badJoin u why =>
    cases why <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hw
  | newBar u => simp [Binding.plab, PoolEv.labVia] at hql
  | detach u => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hw
  | arrive u n kd =>
    cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hw
  | leave u n => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hw
  | drop u n kd => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hw
  | badBar u why => simp [Binding.plab, PoolEv.labVia] at hql
  | test u n m =>
    cases m <;> simp [Binding.plab, PoolEv.labVia] at hql
    subst hql; simp [Lab.isW] at hw
  | free u => simp [Binding.plab, PoolEv.labVia] at hql
  | rdv u e =>
    cases e with
    | meet n kd =>
      cases kd <;> simp [Binding.plab, PoolEv.labVia] at hql <;> subst hql <;> simp [Lab.isW] at hw
    | gathered n => simp [Binding.plab, PoolEv.labVia] at hql; subst hql; simp [Lab.isW] at hw
    | _ => simp [Binding.plab, PoolEv.labVia] at hql

/-- **A graph with no write is race-free**: a race needs a write. -/
theorem raceFree_of_noWrite {L : ToyRC11.Lg} (hnw : ∀ e, ¬ ((ToyRC11.B RC11.rs11).graph L).isW e) :
    ((ToyRC11.B RC11.rs11).graph L).RaceFree RC11.rs11 := by
  rintro ⟨a, b, -, -, hw, -⟩
  exact hw.elim (hnw a) (hnw b)

/-- **A log consistent as a whole under the rule whose memory events are plain reads of `x` has
no read of `7`**: with no write, no read races (`Graph.RacyRead` needs a write), so the rule is the
model on it, and a read with no source returns the initial value `0`. -/
theorem no_seven {L : ToyRC11.Lg}
    (hR : ∀ e ∈ L, ∀ a, e.2 = .mem a → ∃ v s, a = .read 0 v (.plain, s))
    (h : Br.WCons L) {j : Tid} (h7 : Seven L j) : False := by
  obtain ⟨s, hs⟩ := h7
  obtain ⟨hW, -, G', hW', ⟨hco, hrf, hl⟩, hc⟩ := Binding.raceVal_wcons.mp h
  have hnw := noWrite_of_reads hR
  -- so no read races
  have hnr : ∀ r, ¬ ((ToyRC11.B RC11.rs11).graph L).RacyRead
      ((RC11.hb RC11.rs11).den ((ToyRC11.B RC11.rs11).graph L)) r := by
    rintro r ⟨-, a, c, ha, hc, hr⟩
    have hw : ∀ x, x = r ∨ ((ToyRC11.B RC11.rs11).graph L).MaySee
        ((RC11.hb RC11.rs11).den ((ToyRC11.B RC11.rs11).graph L)) r x → x = r :=
      fun x hx => hx.elim id fun hm => absurd hm.1 (hnw x)
    obtain rfl := hw a ha
    obtain rfl := hw c hc
    rcases hr with hr | hr
    · exact hr.1 rfl
    · exact hr.1 rfl
  -- the read of `7` in the graph
  obtain ⟨n, hn⟩ : ∃ n, ((ToyRC11.B RC11.rs11).graph L).lab ⟨j.enc, n⟩ =
      some (.rd .plain 0 7) := by
    have hm : (Lab.rd Mode.plain 0 7 : Lab Mode Nat Nat Empty) ∈
        (Concurrency.projThr Prod.fst (numLog L) j.enc).filterMap
          (fun x => (ToyRC11.B RC11.rs11).plab x.2) := by
      refine List.mem_filterMap.mpr ⟨(j.enc, .mem (.read 0 7 (.plain, s))), ?_, rfl⟩
      rw [proj_numLog]
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hs, by simp⟩, rfl⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨n, by rw [ToyRC11.graph_lab]; exact hn⟩
  have hn' : G'.lab ⟨j.enc, n⟩ = some (.rd .plain 0 7) := by
    rcases hl ⟨j.enc, n⟩ with h1 | ⟨h1, -⟩
    · rw [h1, hn]
    · exact absurd h1 (hnr _)
  have hrf0 : G'.rf ⟨j.enc, n⟩ = none := by
    rw [hrf _ (hnr _)]
    cases hr : ((ToyRC11.B RC11.rs11).graph L).rf ⟨j.enc, n⟩ with
    | none => rfl
    | some w => exact absurd (hW.rf_dom _ _ hr).2.1 (hnw w)
  have := hc.1.2 ⟨j.enc, n⟩ 0 7 hrf0 (by simp [Graph.loc?, hn', Lab.loc?])
    (by simp [hn', Lab.rval?])
  cases this

/-- **The two readers have no UB judged letter-first**, for every oracle and choice of values: a
thread joins itself only after it read `7`, and in a run with silenced threads no thread writes, so
no read races and every consistent read returns `0`. The counterpart of `twoReaders_rejected`
(`FVM.Tests.Memory.Binding.DRF.Binding`): under arbitrary continuation each thread may write `x`
after its UB, and the execution in which both reads race and read `7` is accepted. -/
theorem twoReaders_no_ub_letter (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) (po : POrc) :
    ¬ LetterFirst.Reports Br.wholeModel (TP pick) po (Br.initCfg .m0) := by
  rintro ⟨L, i, f, -, ⟨A, hr, hi⟩, hm⟩
  cases hr with
  | reach h =>
    have hI := trInv_reachS h
    exact no_seven hI.reads hm (hI.faults _ hi)
  | ends h _ he hl =>
    subst hl
    have hI := trInv_fault (trInv_reachS h) he
    exact no_seven hI.reads hm (hI.faults _ hi)

/-- **Letter-first is sound for the two readers** (`Binding.letterFirst_sound_whole`): every run with
silenced threads consistent as a whole silences none, and is a run of the program. -/
example (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) (po : POrc) {L : ToyRC11.Lg}
    {k : TrCfg} {A : List (Tid × Fault Empty)} (h : LetterFirst.Reach (TP pick) po (Br.initCfg .m0) L k A)
    (hm : Br.WCons L) : A = [] ∧ Reach (TP pick) po (Br.initCfg .m0) L k :=
  (Binding.letterFirst_sound_whole (twoReaders_no_ub_letter pick po)).1 L k A h hm

/-- **Every in-order behaviour of the two readers is one judged letter-first**
(`Binding.Behaves.letter`; the toy binding truncates at UB), and every behaviour judged
letter-first is a whole-run behaviour (`Binding.BehavesT.whole`). -/
example (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) (po : POrc) {L : ToyRC11.Lg}
    {β : Behaviour Empty} (h : Br.Behaves twoR pick po .m0 L β) :
    Br.BehavesT twoR pick po .m0 L β ∧ Br.BehavesW twoR pick po .m0 L β :=
  have h' := Binding.Behaves.letter rfl h
  ⟨h', h'.whole⟩

/-- **Every run of the two readers with silenced threads has a race-free graph**, so a DRF
hypothesis over these runs' labels holds of them; over the runs of arbitrary continuation it fails
(`twoReaders_rejected`). -/
theorem twoReaders_letter_raceFree (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) (po : POrc)
    {L : ToyRC11.Lg} {A : List (Tid × Fault Empty)}
    (h : LetterFirst.Run (TP pick) po (Br.initCfg .m0) L A) :
    (Br.graph L).RaceFree RC11.rs11 := by
  cases h with
  | reach h => exact raceFree_of_noWrite (noWrite_of_reads (trInv_reachS h).reads)
  | ends h _ he hl =>
    subst hl
    exact raceFree_of_noWrite (noWrite_of_reads (trInv_fault (trInv_reachS h) he).reads)

/-- So the two readers have no UB behaviour judged letter-first (`Binding.letterFirst_reports_iff`). -/
example (pick : {β : Type} → (q : Req Mode β) → Nat → q.Ch) (po : POrc) (L : ToyRC11.Lg)
    (i : Tid) (f : Fault Empty) : ¬ Br.BehavesT twoR pick po .m0 L (.ub i f) :=
  fun h => twoReaders_no_ub_letter pick po (Binding.letterFirst_reports_iff.mpr ⟨L, i, f, h⟩)

/-! ### Arbitrary continuation reports the two readers' UB

Each thread reads `7` (the oracle's value, from no write), joins itself (UB), then writes `x` as an
arbitrary move: the run of `twoReaders_rejected`'s execution. Its log is consistent as a whole under
the rule, each read racing with the other thread's write after UB: arbitrary continuation reports
UB (`twoReaders_arb`), letter-first does not (`twoReaders_no_ub_letter`). -/

/-- A read takes the oracle's value, from no write. -/
def pickV : {β : Type} → (q : Req Mode β) → Nat → q.Ch
  | _, .read .., n => (n, none)
  | _, .write .., n => n

/-- Every thread's oracle answers `7`. -/
def po7 : POrc := ⟨fun _ => ⟨fun _ => 7, fun _ => 0⟩, fun _ => 0⟩

/-- The configuration a move of `twoR` leaves. -/
def nxt (k : TrCfg) (i : Tid) : TrCfg :=
  match move (TP pickV) po7 k i with
  | some (.ret _ (_, k')) => k'
  | _ => k

/-- After the spawn. -/
def k1 : TrCfg := nxt (Br.initCfg .m0) .root
/-- After the main thread's read. -/
def k2 : TrCfg := nxt k1 .root
/-- After the child's read. -/
def k3 : TrCfg := nxt k2 [0]
/-- After the main thread's bad join. -/
def k4 : TrCfg := nxt k3 .root
/-- After the child's bad join. -/
def k5 : TrCfg := nxt k4 [0]

theorem s1 : MoveOk (TP pickV) po7 (Br.initCfg .m0) .root [(.root, .spawn [0])] k1 := rfl
theorem s2 : MoveOk (TP pickV) po7 k1 .root
    [(.root, .mem (.read 0 7 (.plain, none)))] k2 := rfl
theorem s3 : MoveOk (TP pickV) po7 k2 [0] [([0], .mem (.read 0 7 (.plain, none)))] k3 :=
  rfl
theorem e4 : MoveFault (TP pickV) po7 k3 .root [(.root, .badJoin .root .self)] (.join .root .self)
    k4 := rfl
theorem e5 : MoveFault (TP pickV) po7 k4 [0] [([0], .badJoin [0] .self)] (.join [0] .self) k5 :=
  rfl

/-- **A thread past its UB writes `x`**: an arbitrary move that ends the step with the memory's log
extended by the write. -/
theorem arbWrite {k : TrCfg} {i : Tid} {th : TrEntry} (hth : k.get i = some th)
    (hst : th.status = .run .bad) (v key : Nat) :
    ArbStep (TP pickV) po7 k i [(i, .mem (.write 0 v (.plain, some key)))]
      (k.after (TP pickV) i th []
        (⟨⟨(), k.mem.log ++ [.write 0 v (.plain, some key)]⟩, 0⟩ : Br.TSt) (.cont .fin)) := by
  have h := ArbStep.after (p := TP pickV) (po := po7) (l := [])
    (s' := (⟨⟨(), k.mem.log ++ [.write 0 v (.plain, some key)]⟩, 0⟩ : Br.TSt))
    (nx := .cont .fin) hth (by rw [hst]; intro r h; cases h) rfl
  have hev : (tagEv i [] ++ tagMem (TP pickV) i k.mem ((TP pickV).L.get
      (⟨⟨(), k.mem.log ++ [.write 0 v (.plain, some key)]⟩, 0⟩ : Br.TSt)) ++
      (Next.cont RCtl.fin : Next Br.TSt Br.LMem RCtl Nat).evs i th.next : ToyRC11.Lg) =
      [(i, .mem (.write 0 v (.plain, some key)))] := by
    show [] ++ tagAccs i (Logged.delta k.mem ⟨(), k.mem.log ++ _⟩) ++ [] = _
    rw [Logged.delta_append]; rfl
  rw [hev] at h; exact h

/-- The log of the run: the spawn, the two reads of `7`, the two bad joins, the two writes. -/
def logTR : ToyRC11.Lg :=
  [(.root, .spawn [0]), (.root, .mem (.read 0 7 (.plain, none))),
    ([0], .mem (.read 0 7 (.plain, none))), (.root, .badJoin .root .self),
    ([0], .badJoin [0] .self), (.root, .mem (.write 0 5 (.plain, some 1))),
    ([0], .mem (.write 0 6 (.plain, some 2)))]

/-- **The run is a run of arbitrary continuation with both threads' UB.** -/
theorem logR_run : ∃ k, PostUB.Reach .arb (TP pickV) po7 (Br.initCfg .m0) logTR k
    [([0], .join [0] .self), (.root, .join .root .self)] := by
  have h0 : PostUB.Reach .arb (TP pickV) po7 (Br.initCfg .m0) [] (Br.initCfg .m0) [] := .refl
  have h3 := ((h0.step (fun _ h => by cases h) s1).step (fun _ h => by cases h) s2).step
    (fun _ h => by cases h) s3
  have h5 := (h3.fault rfl rfl (fun _ h => by cases h) e4).fault rfl rfl
    (fun f h => by simp [Tid.root] at h) e5
  obtain ⟨th, hth⟩ : ∃ th, k5.get .root = some th := ⟨_, rfl⟩
  have hst : th.status = .run .bad := by
    have h1 : (k5.get .root).map Thr.status = some (.run .bad) := rfl
    rw [hth] at h1; exact Option.some.inj h1
  have h6 := h5.arb (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (arbWrite hth hst 5 1)
  obtain ⟨th', hth'⟩ : ∃ th', (k5.after (TP pickV) .root th []
      (⟨⟨(), k5.mem.log ++ [.write 0 5 (.plain, some 1)]⟩, 0⟩ : Br.TSt) (.cont .fin)).get [0] =
      some th' ∧ th'.status = .run .bad := by
    rw [Cfg.get_after _ _ hth]
    have h1 : (k5.get [0]).map Thr.status = some (.run .bad) := rfl
    cases h2 : k5.get [0] with
    | none => rw [h2] at h1; cases h1
    | some u => rw [h2] at h1; exact ⟨u, by simp [Tid.root], Option.some.inj h1⟩
  exact ⟨_, h6.arb (List.mem_cons_self ..) (arbWrite hth'.1 hth'.2 6 2)⟩

/-- Revaluations compose. -/
theorem revalAt_trans {S : Eid → Prop} {G G₁ G₂ : Graph Mode Nat Nat Empty}
    (h₁ : G.RevalAt S G₁) (h₂ : G₁.RevalAt S G₂) : G.RevalAt S G₂ := by
  refine ⟨h₂.1.trans h₁.1, fun e he => (h₂.2.1 e he).trans (h₁.2.1 e he), fun e => ?_⟩
  rcases h₂.2.2 e with h | ⟨hs, w, h⟩
  · rw [h]; exact h₁.2.2 e
  · rcases h₁.2.2 e with h' | ⟨-, v, h'⟩
    · exact .inr ⟨hs, w, by rw [h, h']⟩
    · refine .inr ⟨hs, w, ?_⟩
      rw [h, h']
      cases G.lab e with
      | none => rfl
      | some l => cases l <;> rfl

/-- **The run's log is consistent as a whole under the rule**: each read races with the other
thread's write after UB, so it reads `7` with no source, and RC11 accepts the graph with both reads
reading the initial value. -/
theorem logR_wcons : Br.WCons logTR := by
  have hw : wfB (thrOf logTR) (rfOfL logTR) (coOfL logTR) = true := by decide +kernel
  have hok : hbOk (thrOf logTR) (rfOfL logTR) (coOfL logTR) RC11.rs11 = true := by decide +kernel
  have h1 := racyRead_of_check (e := ⟨0, 1⟩) hw hok (by decide +kernel)
  have h2 := racyRead_of_check (e := ⟨1, 0⟩) hw hok (by decide +kernel)
  refine Binding.raceVal_wcons.mpr ⟨?_, show _ ∧ _ from ⟨?_, ?_⟩⟩ <;> rw [graph_lists]
  · exact wfB_iff.mp hw
  · exact racyOk_of_check (fun l => decide_eq_true_iff) hw hok (by decide +kernel)
  · have hc : rc11B (setLab (setLab (thrOf logTR) ⟨0, 1⟩ (.rd .plain 0 0)) ⟨1, 0⟩ (.rd .plain 0 0))
        (rfOfL logTR) (coOfL logTR) = true := by decide +kernel
    exact ⟨_, (rc11_of_rc11B hc).1,
      revalAt_trans (revalAt_setLab (lr := (.rd .plain 0 7 : Lab Mode Nat Nat Empty))
          (by decide +kernel) h1 0)
        (revalAt_setLab (lr := (.rd .plain 0 7 : Lab Mode Nat Nat Empty)) (by decide +kernel) h2 0),
      (rc11_of_rc11B hc).2⟩

/-- **Arbitrary continuation reports UB for the two readers**, which letter-first does not
(`twoReaders_no_ub_letter`): the report needs the writes after UB (`arb_extra_needs_move`). -/
theorem twoReaders_arb : PostUB.Reports .arb Br.wholeModel (TP pickV) po7 (Br.initCfg .m0) := by
  obtain ⟨k, h⟩ := logR_run
  exact ⟨logTR, .root, .join .root .self, rfl,
    ⟨_, .reach h, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
    logR_wcons⟩

/-- **The whole-run UB of the two readers needs a move after a fault**
(`arb_extra_needs_move`): every run of arbitrary continuation that witnesses it moves a thread
after its UB. -/
example {L : ToyRC11.Lg} {A : List (Tid × Fault Empty)} {n : Nat}
    (hr : ArbRunN (TP pickV) po7 (Br.initCfg .m0) L A n) (hi : (.root, .join .root .self) ∈ A)
    (hm : Br.WCons L) : 0 < n :=
  arb_extra_needs_move (twoReaders_no_ub_letter pickV po7) rfl hr hi hm

/-- **So on the two readers letter-first reports strictly less than arbitrary continuation.** -/
example : PostUB.Reports .arb Br.wholeModel (TP pickV) po7 (Br.initCfg .m0) ∧
    ¬ LetterFirst.Reports Br.wholeModel (TP pickV) po7 (Br.initCfg .m0) :=
  ⟨twoReaders_arb, twoReaders_no_ub_letter pickV po7⟩

end FVM.Tests.Memory.Binding.RaceVal
