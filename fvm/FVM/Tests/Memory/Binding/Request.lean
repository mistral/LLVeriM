import FVM.Libraries.Memory.Binding.Request
import FVM.Libraries.Memory.WeakModels.Extension.Fit
import FVM.Tests.Memory.Binding.RC11
import FVM.Libraries.Memory.Binding.Check

/-!
# Tests of the request binding

The tests of `FVM.Libraries.Memory.Binding.Request`.

* **The toy language through the request binding** (`toy`): the toy's five access modes
  (`ToyRC11.Mode`), every request admissible, bound to coherence-only over registers that start at
  `0`, a model that is not truncation-exact. It is fit on whole runs with updates
  (`coh_fitWOn`: `Coh.fitW` and `Coh.seesLatestR_of_graph`), so the binding is lawful under the
  whole-run judgement (`toy_lawfulW`). On the main thread a write then a read answers the written
  value and no other; a fetch-and-add answers the old value and leaves its sum; a compare-and-swap
  that fails writes nothing and is labelled as a read; a fence's bookkeeping write is read back.
* **In order, under SC** (`toySC`): the toy's requests bound to SC, which is fit for every request
  (`sc_fitWOn`, through `seesLatestR_of_noPoCom`) and truncation-exact, so the binding is lawful in
  order (`toySC_lawful`, `binding_lawful`): on the main thread a write then a read answers the
  written value and no other, judged in order.
* **Under the race rule** (`toyRule`): the toy's requests bound to coherence-only under the race
  rule, racing reads reading `0`, lawful on whole runs (`toyRule_lawfulW`, `bindingRule_lawfulW`); a
  racing read of a log consistent as a whole names no source and reads `0`; on one thread nothing
  races, so a write then a read answers the written value and no other.
* **A model whose one-thread runs are nondeterministic** (`pxModel`): a toy "proxy" mode whose reads
  take part in no communication edge of their own, so on one thread a proxy read may see an older
  write (`px_stale`: the graph of a generic write of `1` then a proxy read of `0` is consistent).
  The model is not fit on whole runs (`px_not_fitW`), but it is for the generic accesses
  (`px_fitWOn`), so the binding that makes proxy accesses inadmissible is lawful (`px_lawfulW`), and
  both of its memories fail a proxy request.
* **An update whose mode depends on the value it reads** (`waitFlag`): a wait for a flag that writes
  nothing, acquire when it reads the flag set and relaxed otherwise, and a compare-and-swap acquire
  on success (`casAcq`). The label carries the mode of the value read; on one thread the wait after
  setting the flag is an acquire read; an admissibility test that rejects acquire makes both
  memories fail the wait whatever it would read. On graphs of message passing built from the wait's
  labels and checked against RC11 (`mpG`, not runs of a binding), the wait that sees the flag cannot
  read the old data (`mp_wait_seen`), while a relaxed wait that sees the flag may read it
  (`mp_relaxed_seen`), as may the wait that does not see it (`mp_wait_unseen`).
-/

open FVM.Memory.Binding FVM.Memory.Binding.Request FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Request

open FVM FVM.Memory FVM.Concurrency Graph RE
open FVM.Tests.Memory.Binding.ToyRC11 (Mode)

variable {O : Type}

/-! ## The toy language through the request binding -/

/-- Every request of the toy is admissible. -/
def okAll : Mode → Option Nat → Bool := fun _ _ => true

/-- The model: coherence-only over the release sequence `rs`, on registers that start at `0`. -/
abbrev cohModel (rs : RE Mode Nat Nat O) : SplitModel Mode Nat Nat O :=
  Coh.splitInit (fun _ => 0) rs

/-- **Coherence-only is fit for every request** on whole runs, updates included. -/
theorem coh_fitWOn {rs : RE Mode Nat Nat O} (hrs : RC11.RsLoops rs) :
    (cohModel rs).FitWOn okAll (fun _ => 0) :=
  (Coh.fitW (init := fun _ => (0 : Nat)) hrs).fitWOn okAll
    fun hlab hW hc => Coh.seesLatestR_of_graph hlab hW hc

/-- **The toy's requests bound to coherence-only**, a thread's own events observable. -/
abbrev toy (rs : RE Mode Nat Nat O) : Binding (Req Nat Nat Mode) Unit O Mode Nat Nat O :=
  binding (cohModel rs) okAll (fun _ => 0) () { obs := some, rule := RaceRule.none }

/-- **The toy bound to coherence-only is lawful under the whole-run judgement.** -/
theorem toy_lawfulW {rs : RE Mode Nat Nat O} (hrs : RC11.RsLoops rs) : (toy rs).LawfulW :=
  binding_lawfulW (coh_fitWOn hrs)

/-- with the C++11 release sequence -/
instance toy11_lawfulW : (toy (O := O) RC11.rs11).LawfulW := toy_lawfulW RC11.rs11_loops

/-- `x := 1; r := x`, the read answered `a`. -/
def trWR (a : Nat) : List (ReqAns (Req Nat Nat Mode)) :=
  [⟨Unit, .write .rlx 0 1, ()⟩, ⟨Nat, .read .rlx 0, a⟩]

/-- **A consistent guessing run answers `1`**, judged as a whole. -/
example : ∃ m H, (toy (O := Empty) RC11.rs11).GRun .root () [] (trWR 1) m H ∧
    (toy RC11.rs11).WCons H :=
  (toy11_lawfulW.one_thread (trWR 1)).mp ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-- **No consistent guessing run answers `2`.** -/
example : ¬ ∃ m H, (toy (O := Empty) RC11.rs11).GRun .root () [] (trWR 2) m H ∧
    (toy RC11.rs11).WCons H := fun h => by
  have h1 := (toy11_lawfulW.one_thread (trWR 2)).mpr h
  have h2 := ((seqRun_iff (O := Empty) (trWR 2) (fun _ => 0)).mp h1).2 1 (by decide) 0 2 rfl rfl
  simp [trLabs, trWR, qlab, regs, stepR, Lab.loc?, Lab.wval?] at h2

/-- A fetch-and-add answers the old value and leaves the sum. -/
example : ∃ s, (toy (O := Empty) RC11.rs11).SeqRun (fun _ => 0)
    [⟨Nat, .updateConst .rlx 0 (fun a => some (a + 1)), 0⟩, ⟨Nat, .read .rlx 0, 1⟩] s :=
  ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-- A compare-and-swap that fails writes nothing: the read after it answers the old value. -/
example : ∃ s, (toy (O := Empty) RC11.rs11).SeqRun (fun _ => 0)
    [⟨Nat, .updateConst .rlx 0 (fun a => if a = 5 then some 7 else none), 0⟩,
      ⟨Nat, .read .rlx 0, 0⟩] s :=
  ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-- A compare-and-swap that fails is labelled as a read. -/
example : qlab (O := Empty) (Req.updateConst Mode.rlx 0 fun a => if a = 5 then some 7 else none) 3 =
    [.rd .rlx 0 3] := rfl

/-- A fence with a bookkeeping write at `9` is labelled by the fence then the write, and a read of
`9` after it answers the bookkeeping value. -/
example : qlab (O := Empty) (Req.fence Mode.sc (some (.rlx, 9, 1))) () =
    [.fence .sc, .wr .rlx 9 1] := rfl

example : ∃ s, (toy (O := Empty) RC11.rs11).SeqRun (fun _ => 0)
    [⟨Unit, .fence .sc (some (.rlx, 9, 1)), ()⟩, ⟨Nat, .read .rlx 9, 1⟩] s :=
  ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-! ## In order, under SC -/

/-- The model: SC on registers that start at `0`, a truncation-exact model. -/
abbrev scModel : SplitModel Mode Nat Nat O := SC.splitInit (fun _ => 0)

/-- **SC is fit for every request** on whole runs, updates included: its order, acyclic, holds
program order and communication, so no `po ; com` two-cycle and no event reading from itself. -/
theorem sc_fitWOn : (scModel (O := O)).FitWOn okAll (fun _ => 0) :=
  SC.fit.toFitW.fitWOn okAll fun hlab hW hc =>
    let ⟨hv, hac, _, _, hi⟩ := SC.cons_split_iff.mp hc
    seesLatestR_of_noPoCom hlab hW hv hi (SC.noPoCom hac)
      fun e he => hac e (.single (.inr (.inl he)))

/-- **The toy's requests bound to SC**, a thread's own events observable. -/
abbrev toySC : Binding (Req Nat Nat Mode) Unit O Mode Nat Nat O :=
  binding scModel okAll (fun _ => 0) () { obs := some, rule := RaceRule.none }

/-- **The toy bound to SC is lawful in order** (`binding_lawful`). -/
instance toySC_lawful : (toySC (O := O)).Lawful :=
  binding_lawful sc_fitWOn (SC.truncExact_init _)

/-- **A consistent guessing run answers `1`**, judged in order. -/
example : ∃ m H, (toySC (O := Empty)).GRun .root () [] (trWR 1) m H ∧ (toySC).Cons H :=
  (toySC_lawful.one_thread (trWR 1)).mp ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-- **No consistent guessing run answers `2`**, judged in order. -/
example : ¬ ∃ m H, (toySC (O := Empty)).GRun .root () [] (trWR 2) m H ∧ (toySC).Cons H :=
  fun h => by
  have h1 := (toySC_lawful.one_thread (trWR 2)).mpr h
  have h2 := ((seqRun_iff (O := Empty) (trWR 2) (fun _ => 0)).mp h1).2 1 (by decide) 0 2 rfl rfl
  simp [trLabs, trWR, qlab, regs, stepR, Lab.loc?, Lab.wval?] at h2

/-! ## Under the race rule -/

/-- **The toy's requests bound to coherence-only under the race rule**: racing reads, measured with
RC11's happens-before over the C++11 release sequence, name no source and read `0`. -/
abbrev toyRule : Binding (Req Nat Nat Mode) Unit O Mode Nat Nat O :=
  bindingRule (cohModel RC11.rs11) okAll (fun _ => 0) () { obs := some, rule := RaceRule.none }
    RC11.rs11 (Lab.ReadsVal 0)

/-- **The toy under the race rule is lawful under the whole-run judgement** (`bindingRule_lawfulW`):
coherence-only is fit for every request and reads only events. -/
instance toyRule_lawfulW : (toyRule (O := O)).LawfulW :=
  bindingRule_lawfulW (coh_fitWOn RC11.rs11_loops) (Coh.readsEvents _ _)

/-- **Its racing reads read `0`**: a racing read of a log consistent as a whole names no source and
returns `0`. -/
example {L : RLog Nat Nat Mode Empty} (h : (toyRule (O := Empty)).WCons L) {r : Eid}
    (hr : ((toyRule (O := Empty)).graph L).RacyRead
      ((RC11.hb RC11.rs11).den ((toyRule (O := Empty)).graph L)) r) :
    ((toyRule (O := Empty)).graph L).rf r = none ∧
      ∃ l, ((toyRule (O := Empty)).graph L).lab r = some l ∧ l.rval? = some 0 :=
  bindingRule_racy h hr

/-- **On one thread nothing races**: a consistent guessing run of `x := 1; r := x` answers `1`, as
under the model. -/
example : ∃ m H, (toyRule (O := Empty)).GRun .root () [] (trWR 1) m H ∧ (toyRule).WCons H :=
  (toyRule_lawfulW.one_thread (trWR 1)).mp ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-- **And no consistent guessing run answers `2`.** -/
example : ¬ ∃ m H, (toyRule (O := Empty)).GRun .root () [] (trWR 2) m H ∧ (toyRule).WCons H :=
  fun h => by
  have h1 := (toyRule_lawfulW.one_thread (trWR 2)).mpr h
  have h2 := ((seqRun_iff (O := Empty) (trWR 2) (fun _ => 0)).mp h1).2 1 (by decide) 0 2 rfl rfl
  simp [trLabs, trWR, qlab, regs, stepR, Lab.loc?, Lab.wval?] at h2

/-! ## A model whose one-thread runs are nondeterministic -/

/-- **Access modes with a second path to memory**: a generic access, and a proxy access whose reads
may see an older write of their own thread. -/
inductive PMode where
  /-- a generic access -/
  | gen
  /-- an access through a second path to memory -/
  | proxy
  deriving DecidableEq

/-- A label that is no proxy access. -/
def isGen (l : Lab PMode Nat Nat O) : Bool := decide (l.mode? ≠ some .proxy)

/-- The acyclic order of the model: program order, and communication from events that are no
proxy accesses. A proxy read starts no from-read edge, so it may read a write that a later one of
its own thread hides. -/
def pxOrd : RE PMode Nat Nat O := .union .po (.seq (filt isGen) RE.com)

/-- **The proxy model**: `pxOrd` acyclic. -/
def pxCat : Cat PMode Nat Nat O where
  axs := [.acyclic pxOrd]
  hb := .plus (.union .po .rf)

/-- The proxy model on registers that start at `0`. -/
abbrev pxModel : SplitModel PMode Nat Nat O :=
  (SplitModel.ofCat .anyValue pxCat trueFin).withInit (fun _ => 0)

/-- The admissible accesses: the generic ones. -/
def okGen : PMode → Option Nat → Bool := fun m _ => m == .gen

theorem px_leaves {G' : Graph PMode Nat Nat O} {e : Eid} (h : PoSink G' e) :
    ∀ ax ∈ (pxCat : Cat PMode Nat Nat O).axs, ax.Leaves G' e := by
  intro ax hm
  simp only [pxCat, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  exact .union h.po (.seqLS (leaves_filt _) leaves_com)

/-- **The proxy model is extensible by a sink**, every label. -/
theorem px_snoc_pre {G : Graph PMode Nat Nat O} {t : Nat} {l : Lab PMode Nat Nat O} {x : Nat}
    {src : Option Eid} (hw : G.Wf) (hc : (pxModel (O := O)).pre G)
    (hlive : ∀ a, G.lab a ≠ some (.join t)) (h : ExtOk (fun _ => 0) G l x src) :
    (G.snoc t l src).Wf ∧ (pxModel (O := O)).pre (G.snoc t l src) :=
  ⟨wf_snoc hw h, Cat.cons_of_sink (newSink_snoc hw h) (px_leaves (poSink_snoc hlive h))
    (valOk_snoc hw hc.1.1 h) trivial hc.1, initVal_snoc hc.2 h⟩

theorem px_acyclic {G : Graph PMode Nat Nat O} (hc : (pxModel (O := O)).pre G) :
    Acyclic ((pxOrd : RE PMode Nat Nat O).den G) :=
  hc.1.2.2 (.acyclic pxOrd) (by simp [pxCat])

theorem isGen_of_admBy {l : Lab PMode Nat Nat O} (h : l.AdmBy okGen) : isGen l = true := by
  unfold isGen
  refine decide_eq_true fun hm => ?_
  have := h _ hm
  simp [okGen] at this

/-- An admissible graph's generic events start the model's communication edges. -/
theorem px_ord_com {G : Graph PMode Nat Nat O} (hadm : G.AdmBy okGen) {a b : Eid} (hb : G.mem b)
    (h : (RE.com : RE PMode Nat Nat O).den G b a) : (pxOrd : RE PMode Nat Nat O).den G b a := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hb
  exact .inr ⟨b, den_filt.mpr ⟨rfl, l, hl, isGen_of_admBy (hadm b l hl)⟩, h⟩

/-- **No `po ; com` two-cycle** on an admissible consistent graph. -/
theorem px_noPoCom {G : Graph PMode Nat Nat O} (hc : (pxModel (O := O)).pre G)
    (hadm : G.AdmBy okGen) : G.NoPoCom := by
  intro a b hab hba
  have h1 : (pxOrd : RE PMode Nat Nat O).den G a b := .inl (by rw [den_po]; exact hab)
  exact px_acyclic hc a (.tail (.single h1) (px_ord_com hadm (mem_of_po hab).2 hba))

/-- **No event reads from itself** on an admissible consistent graph. -/
theorem px_noSelf {G : Graph PMode Nat Nat O} (hW : G.Wf) (hc : (pxModel (O := O)).pre G)
    (hadm : G.AdmBy okGen) : ∀ e, G.rf e ≠ some e := by
  intro e he
  obtain ⟨⟨l, hl, -⟩, -⟩ := hW.rf_dom e e he
  have hm : G.mem e := by simp [Graph.mem, hl]
  exact px_acyclic hc e (.single (px_ord_com hadm hm (.inl he)))

theorem admBy_of_lab {G : Graph PMode Nat Nat O} {ls : List (Lab PMode Nat Nat O)}
    (hls : ∀ l ∈ ls, l.AdmBy okGen)
    (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) : G.AdmBy okGen := by
  intro e l hl
  rw [hlab] at hl
  split at hl
  · exact hls l (List.mem_of_getElem? hl)
  · cases hl

/-- **The proxy model is fit on whole runs for the generic accesses.** -/
theorem px_fitWOn : (pxModel (O := O)).FitWOn okGen (fun _ => 0) where
  fin_of_pre _ _ _ := trivial
  pre_empty := SplitModel.pre_empty_init (fun _ => 0) .anyValue pxCat
  snoc_pre hw hc _ _ hlive h := px_snoc_pre hw hc hlive h
  seesLatest hls hlab hW hc :=
    seesLatestR_of_noPoCom hlab hW hc.1.1 hc.2 (px_noPoCom hc (admBy_of_lab hls hlab))
      (px_noSelf hW hc (admBy_of_lab hls hlab))

/-- **The requests bound to the proxy model**, proxy accesses inadmissible. -/
abbrev px : Binding (Req Nat Nat PMode) Unit O PMode Nat Nat O :=
  binding pxModel okGen (fun _ => 0) () { obs := some, rule := RaceRule.none }

/-- **The binding with proxy accesses inadmissible is lawful under the whole-run judgement.** -/
instance px_lawfulW : (px (O := O)).LawfulW := binding_lawfulW px_fitWOn

/-- Both memories fail a proxy read. -/
example : (px (O := Empty)).runSeq (Req.read PMode.proxy 0) (fun _ => 0) = .error () := rfl

example (c : (Req.read PMode.proxy 0 : Req Nat Nat PMode Nat).Ch) :
    (px (O := Empty)).run ((px (O := Empty)).D.dec (Req.read PMode.proxy 0) c) () = .error () :=
  rfl

/-- A generic write then a generic read answers the written value. -/
example : ∃ m H, (px (O := Empty)).GRun .root () []
    [⟨Unit, .write .gen 0 1, ()⟩, ⟨Nat, .read .gen 0, 1⟩] m H ∧ (px (O := Empty)).WCons H :=
  (px_lawfulW.one_thread _).mp ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-! ## The proxy model's one-thread nondeterminism -/

/-- A generic write of `1`, then a proxy read of the initial `0`. -/
def staleLabs : List (Lab PMode Nat Nat Empty) := [.wr .gen 0 1, .rd .proxy 0 0]

/-- Its graph: one thread, the read sourceless. -/
def staleG : Graph PMode Nat Nat Empty := Check.mkG [staleLabs] [] []

theorem stale_wf : staleG.Wf := Check.wfB_iff.mp (by decide)

/-- **On one thread, a proxy read may see an older write**: the graph of a generic write of `1`
then a proxy read of the initial `0` is consistent under the proxy model. -/
theorem px_stale : (pxModel (O := Empty)).pre staleG :=
  ⟨Check.cons_of_check (by decide) (by decide), initVal_of_initB (by decide)⟩

theorem lab_staleG (e : Eid) : staleG.lab e = if e.tid = 0 then staleLabs[e.idx]? else none := by
  rw [Graph.lab_getD]; obtain ⟨t, i⟩ := e; cases t <;> simp [staleG, Check.mkG]

/-- **The proxy model is not fit on whole runs**: a one-thread run reads an older write
(`px_stale`), so no deterministic sequential memory agrees with it; only the binding that makes
proxy accesses inadmissible is lawful (`px_lawfulW`). -/
theorem px_not_fitW : ¬ (pxModel (O := Empty)).FitW (fun _ => 0) := fun h => by
  have := h.seesLatest lab_staleG stale_wf px_stale 1 (by decide) .proxy 0 0 rfl
  simp [regs, stepR, staleLabs, Lab.loc?, Lab.wval?] at this

/-! ## An update whose mode depends on the value it reads -/

/-- **Waiting for a flag**: an update of the flag at `1` that writes nothing, acquire when it reads
`1` (the flag set) and relaxed otherwise. -/
def waitFlag : Req Nat Nat Mode Nat := .update (· == 1) .acq .rlx 1 fun _ => none

/-- **A compare-and-swap acquire on success**: `0` to `1` at `2`, relaxed when it fails. -/
def casAcq : Req Nat Nat Mode Nat :=
  .update (· == 0) .acq .rlx 2 fun a => if a = 0 then some 1 else none

/-- Seeing the flag set, the wait is an acquire read; seeing it clear, a relaxed one. -/
example : qlab (O := Empty) waitFlag 1 = [.rd .acq 1 1] := rfl

example : qlab (O := Empty) waitFlag 0 = [.rd .rlx 1 0] := rfl

/-- The compare-and-swap is an acquire update when it succeeds, a relaxed read when it fails. -/
example : qlab (O := Empty) casAcq 0 = [.upd .acq 2 0 1] := rfl

example : qlab (O := Empty) casAcq 5 = [.rd .rlx 2 5] := rfl

/-- The guessing memory logs the mode of the value it chooses. -/
example : gacc (Req.dec waitFlag ((1, some 3, 0) : Nat × Option Nat × Nat)) () 1 () =
    [.read 1 1 ⟨Mode.acq, some 3, none⟩] := rfl

/-- `y := 1` released, then the wait: on one thread it answers `1`, and its label is an acquire
read. -/
def trWait : List (ReqAns (Req Nat Nat Mode)) := [⟨Unit, .write .rel 1 1, ()⟩, ⟨Nat, waitFlag, 1⟩]

example : ∃ s, (toy (O := Empty) RC11.rs11).SeqRun (fun _ => 0) trWait s :=
  ⟨_, .cons rfl (.cons rfl (.nil _))⟩

example : trLabs (O := Empty) trWait = [.wr .rel 1 1, .rd .acq 1 1] := rfl

/-- **A consistent guessing run answers `1`**, judged as a whole. -/
example : ∃ m H, (toy (O := Empty) RC11.rs11).GRun .root () [] trWait m H ∧
    (toy RC11.rs11).WCons H :=
  (toy11_lawfulW.one_thread trWait).mp ⟨_, .cons rfl (.cons rfl (.nil _))⟩

/-- **Admissibility does not depend on the value read**: under a test that admits relaxed accesses
only, both memories fail the wait, also from registers where it would read the flag clear and be
relaxed. -/
def okRlx : Mode → Option Nat → Bool := fun m _ => m == .rlx

example : srun okRlx () waitFlag (fun _ => 0) = .error () := rfl

example (c : waitFlag.Ch) : grun okRlx () (Req.dec waitFlag c) () = .error () := rfl

/-- **Message passing through `w`**: thread `0` writes the data (`0`) relaxed, then the flag (`1`)
released; thread `1` runs `w` on the flag, reading `a`, then reads the data relaxed, reading the
initial `0`. `rfL` gives the flag read's source. -/
def mpG (w : Req Nat Nat Mode Nat) (a : Nat) (rfL : List (Eid × Eid)) :
    Graph Mode Nat Nat Empty :=
  Check.mkG [[.wr .rlx 0 1, .wr .rel 1 1], qlab w a ++ qlab (.read .rlx 0) 0] rfL []

/-- The flag write, as the wait's source. -/
abbrev flagRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨0, 1⟩)]

theorem mpG_wait_wf : (mpG waitFlag 1 flagRf).Wf := Check.wfB_iff.mp (by decide +kernel)

/-- **The wait that sees the flag cannot read the old data**: RC11 rejects the graph where it does,
the wait having read the flag set, an acquire read from a release write. -/
theorem mp_wait_seen : ¬ (RC11.cat RC11.rs11).cons .anyValue (mpG waitFlag 1 flagRf) := fun h =>
  absurd ((Check.consB_iff rfl mpG_wait_wf (Check.coOf_iff (rfL := flagRf))
    (fun e he => (Graph.mem_events e).mpr he) (by decide +kernel)).mpr h) (by decide +kernel)

/-- **A relaxed wait that sees the flag may read the old data.** -/
theorem mp_relaxed_seen :
    (RC11.cat RC11.rs11).cons .anyValue (mpG (.updateConst .rlx 1 fun _ => none) 1 flagRf) :=
  Check.cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The wait that does not see the flag is relaxed and may read the old data.** -/
theorem mp_wait_unseen : (RC11.cat RC11.rs11).cons .anyValue (mpG waitFlag 0 []) :=
  Check.cons_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Memory.Binding.Request
