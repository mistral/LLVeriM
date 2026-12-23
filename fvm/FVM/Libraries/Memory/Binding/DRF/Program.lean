import FVM.Libraries.Memory.Binding.DRF.Receptive
import FVM.Libraries.Memory.WeakModels.Infinite

/-!
# DRF-SC for programs

**If no SC-consistent graph of a program has a race of either kind (a data race or an apart race),
every RC11-consistent graph of it whose synchronising events are SC has none and is
SC-consistent** (`drf_scA`), for either release sequence (`drf_sc11A`, `drf_sc20A`); races are
measured with RC11's happens-before. Atomic accesses to one location may have apart modes
(accesses of different extents): the theorem asks happens-before to order them, on the SC graphs
only. The two models then accept the same graphs of the program (`rc11_iff_sc_of_drfA`), finite or
infinite (`drf_sc_infA`). **The narrow theorem** (`drf_sc`, `drf_sc11`, `drf_sc20`,
`rc11_iff_sc_of_drf`, `drf_sc_inf`), with data races only and no two atomic accesses to one
location apart in the graph, is its case for the program's graphs with no apart atomics
(`GraphProg.noApart`), on which the two race notions agree. It is the DRF-SC theorem of Boehm and
Adve (PLDI 2008) and of Batty, Owens, Sarkar, Sewell and Weber (POPL 2011) for C++, and of Lahav,
Vafeiadis, Kang, Hur and Dreyer (PLDI 2017) for RC11, over an abstract program.

**The program** (`GraphProg`) is the set of label functions of its graphs: which events each
thread produces, in program order, with which labels; reads-from and coherence are the model's.
Two properties make it a program and not any set of graphs:
* **P1, closed prefixes** (`GraphProg.closed`): the labels of a closed prefix of one of its graphs
  are those of one of its graphs. A pool run stopped earlier gives them, since a closed prefix keeps
  every program-order predecessor, the `spawn` of every thread it keeps an event of, and every
  event of a thread whose `join` it keeps.
* **P2, receptiveness** (`GraphProg.recv`): the last event of a thread, if it is a read the
  program makes receptive (`GraphProg.rcv`, the plain reads at least) and no event joins its
  thread, may return any value: for every value some label of the same kind, mode and location
  reads it (`Lab.Recv`; an update's written value may depend on it). A thread that issues a read
  takes whatever the memory answers; it is the value read, not the read, that the rest of the run
  depends on, and here nothing comes after it (`Receptive`, docs: bindings, "Receptive reads").
  The proof gives another value to plain reads only.

The proof (`FVM.Libraries.Memory.Binding.DRF.Prefix`): a racy graph has a minimal racy closed
prefix, whose race an SC-consistent graph of the program shows too, by P1 and, when the race's last
event is a plain read that has to read another value, P2. That witness contradicts the hypothesis,
so the graph has no race of either kind, and the graph-level theorem (`sc_of_rc11_raceFreeA`) makes
it SC-consistent.

**Possibly infinite graphs** (`drf_sc_inf`). Consistency of a possibly infinite graph is
consistency of its well-formed closed finite prefixes (`ConsistentInf`), and race-freedom is read
the same way (`RaceFreeInf`): a race between two events lies in every closed prefix that contains
them, and a closed prefix computes happens-before exactly (`race_restrict_iff`). The finite
theorem applied to each prefix gives the infinite one.

**What the hypothesis ranges over.** The SC graphs of the hypothesis read the model's values
(`ValOk`): a racing read returns the value of a write. When the instance gives a racing read
another value (an undefined one, say), DRF-SC holds only if the hypothesis ranges over SC graphs
with the same rule, and a racing read whose value is not determined by the past of the run can
justify itself (`FVM.Tests.Memory.Binding.DRF.Program`, `selfJust`); the bindings settle it.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE Lean.Order

variable {Md X V O : Type} [ModeClass Md]

/-- **An abstract program**: the label functions of its graphs, closed under closed prefixes (P1)
and receptive at a last read it selects, plain reads included (P2). -/
structure GraphProg (Md X V O : Type) [ModeClass Md] where
  /-- the label functions of the program's graphs -/
  runs : (Eid → Option (Lab Md X V O)) → Prop
  /-- P1: the labels of a closed prefix of a well-formed graph of the program are the program's -/
  closed : ∀ G : Graph Md X V O, G.Wf → runs G.lab → ∀ n, G.PorfClosed n →
    runs (G.restrict n).lab
  /-- the reads the program makes receptive, by their labels: by default the plain reads; every
  read for a language whose reads all take what the memory answers -/
  rcv : Lab Md X V O → Prop := fun l => l.md ModeClass.atomic = false
  /-- the plain reads are receptive: the theorems give a plain read another value -/
  plain_rcv : ∀ l : Lab Md X V O, l.isR = true → l.md ModeClass.atomic = false → rcv l := by
    intros; simp_all
  /-- P2: the last read of a thread that no event joins, if `rcv` selects it, may return any
  value -/
  recv : Receptive runs rcv

section DRF
variable [ScLaws Md] [DecidableEq X] {rs : RE Md X V O} {src : Sourceless}

/-- **A program's SC graphs are race-free** (under RC11's happens-before with `rs`). -/
def GraphProg.ScRaceFree (P : GraphProg Md X V O) (rs : RE Md X V O) (src : Sourceless) : Prop :=
  ∀ H : Graph Md X V O, P.runs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H →
    H.RaceFree rs

/-- **A program's SC graphs have no race of either kind** (under RC11's happens-before with `rs`):
no data race and no apart race. -/
def GraphProg.ScRaceFreeA (P : GraphProg Md X V O) (rs : RE Md X V O) (src : Sourceless) : Prop :=
  ∀ H : Graph Md X V O, P.runs H.lab → H.Wf → (SC.cat : Cat Md X V O).cons src H →
    H.RaceFreeA rs

/-- **DRF-SC, races of either kind counted**: if the SC graphs of a program have no data race and
no apart race, an RC11-consistent graph of it whose synchronising events are SC has neither and is
SC-consistent. Atomic accesses to one location may have apart modes (accesses of different
extents, say): happens-before must then order them, as it orders a data race. -/
theorem drf_scA (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFreeA rs src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) : G.RaceFreeA rs ∧ (SC.cat : Cat Md X V O).cons src G := by
  have hfree : G.RaceFreeA rs := by
    refine Classical.byContradiction fun hr => ?_
    obtain ⟨n, hn, hw⟩ := exists_witnessA hrs hG hc hsync hr
    have hPn := P.closed G hG hP n hn
    rcases hw with ⟨H, hl, hW, hsc, hr'⟩ | ⟨m, l, v, hlm, hnone, hlive, hR, hna, hall⟩
    · exact hr' (hdrf H (hl ▸ hPn) hW hsc)
    · obtain ⟨l', hrecv, hP'⟩ := P.recv _ m l hPn hlm hnone hlive hR (P.plain_rcv l hR hna) v
      obtain ⟨H, hl, hW, hsc, hr'⟩ := hall l' hrecv
      exact hr' (hdrf H (hl ▸ hP') hW hsc)
  exact ⟨hfree, sc_of_rc11_raceFreeA hrs hG hc hsync hfree⟩

/-- DRF-SC with races of either kind, with the C++11 release sequence. -/
theorem drf_sc11A (P : GraphProg Md X V O) (hdrf : P.ScRaceFreeA RC11.rs11 src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf)
    (hc : (RC11.cat11 : Cat Md X V O).cons src G) (hsync : G.ScModes) :
    G.RaceFreeA RC11.rs11 ∧ (SC.cat : Cat Md X V O).cons src G :=
  drf_scA P rs11_ok hdrf hP hG hc hsync

/-- DRF-SC with races of either kind, with the C++20 release sequence. -/
theorem drf_sc20A (P : GraphProg Md X V O) (hdrf : P.ScRaceFreeA RC11.rs20 src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf)
    (hc : (RC11.cat20 : Cat Md X V O).cons src G) (hsync : G.ScModes) :
    G.RaceFreeA RC11.rs20 ∧ (SC.cat : Cat Md X V O).cons src G :=
  drf_scA P rs20_ok hdrf hP hG hc hsync

/-- **RC11 and SC accept the same graphs of a program whose SC graphs have no race of either
kind**, among the graphs whose synchronising events are SC. -/
theorem rc11_iff_sc_of_drfA (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFreeA rs src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf) (hsync : G.ScModes) :
    (RC11.cat rs).cons src G ↔ (SC.cat : Cat Md X V O).cons src G :=
  ⟨fun hc => (drf_scA P hrs hdrf hP hG hc hsync).2, rc11_of_sc hrs.back⟩

/-- **The graphs of a program with no two atomic accesses to one location apart**: a program, since
a closed prefix keeps a subset of the labels and a receptive read keeps its mode and location. -/
def GraphProg.noApart (P : GraphProg Md X V O) : GraphProg Md X V O where
  runs L := P.runs L ∧ LabNoApartAtomics L
  closed G hG hr n hn := ⟨P.closed G hG hr.1 n hn, fun a b la lb x ha hb =>
    hr.2 a b la lb x (lab_of_restrict ha).2 (lab_of_restrict hb).2⟩
  rcv := P.rcv
  plain_rcv := P.plain_rcv
  recv L m l hr hlm hnone hlive hR hrcv v := by
    obtain ⟨l', hrecv, hr'⟩ := P.recv L m l hr.1 hlm hnone hlive hR hrcv v
    exact ⟨l', hrecv, hr', hr.2.replace hlm hrecv.loc hrecv.mode⟩

omit [ScLaws Md] [DecidableEq X] in
theorem GraphProg.noApart_runs {P : GraphProg Md X V O} {L : Eid → Option (Lab Md X V O)} :
    P.noApart.runs L ↔ P.runs L ∧ LabNoApartAtomics L :=
  Iff.rfl

/-- **DRF-SC**: if the SC graphs of a program are race-free, an RC11-consistent graph of it whose
synchronising events are SC, with no two atomic accesses to one location apart, is race-free and
SC-consistent. The case of `drf_scA` for the program's graphs with no apart atomics
(`GraphProg.noApart`), on which the two race notions agree (`RaceFree.raceFreeA`). -/
theorem drf_sc (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFree rs src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScSync) : G.RaceFree rs ∧ (SC.cat : Cat Md X V O).cons src G :=
  have h := drf_scA P.noApart hrs (fun H hr hW hsc =>
      (hdrf H (GraphProg.noApart_runs.mp hr).1 hW hsc).raceFreeA (GraphProg.noApart_runs.mp hr).2)
    (GraphProg.noApart_runs.mpr ⟨hP, hsync.nap⟩) hG hc hsync.scModes
  ⟨h.1.raceFree, h.2⟩

/-- DRF-SC with the C++11 release sequence. -/
theorem drf_sc11 (P : GraphProg Md X V O) (hdrf : P.ScRaceFree RC11.rs11 src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf)
    (hc : (RC11.cat11 : Cat Md X V O).cons src G) (hsync : G.ScSync) :
    G.RaceFree RC11.rs11 ∧ (SC.cat : Cat Md X V O).cons src G :=
  drf_sc P rs11_ok hdrf hP hG hc hsync

/-- DRF-SC with the C++20 release sequence. -/
theorem drf_sc20 (P : GraphProg Md X V O) (hdrf : P.ScRaceFree RC11.rs20 src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf)
    (hc : (RC11.cat20 : Cat Md X V O).cons src G) (hsync : G.ScSync) :
    G.RaceFree RC11.rs20 ∧ (SC.cat : Cat Md X V O).cons src G :=
  drf_sc P rs20_ok hdrf hP hG hc hsync

/-- **RC11 and SC accept the same graphs of a program whose SC graphs are race-free**, among the
graphs whose synchronising events are SC. -/
theorem rc11_iff_sc_of_drf (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFree rs src)
    {G : Graph Md X V O} (hP : P.runs G.lab) (hG : G.Wf) (hsync : G.ScSync) :
    (RC11.cat rs).cons src G ↔ (SC.cat : Cat Md X V O).cons src G :=
  ⟨fun hc => (drf_sc P hrs hdrf hP hG hc hsync).2, rc11_of_sc hrs.back⟩

/-! ## Possibly infinite graphs -/

/-- **A possibly infinite graph is race-free** when its well-formed closed finite prefixes are. -/
def RaceFreeInf (rs : RE Md X V O) (G : IG Md X V O) : Prop :=
  ∀ H : Graph Md X V O, H.Wf → PrefixOf H G → H.RaceFree rs

/-- **DRF-SC for possibly infinite graphs**: if the SC graphs of a program are race-free, an
RC11-consistent possibly infinite graph whose closed finite prefixes are the program's and have
SC synchronisation is race-free and SC-consistent. -/
theorem drf_sc_inf (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFree rs src)
    {G : IG Md X V O}
    (hP : ∀ H : Graph Md X V O, H.Wf → PrefixOf H G → P.runs H.lab ∧ H.ScSync)
    (hc : ConsistentInf ((RC11.cat rs).cons src) G) :
    RaceFreeInf rs G ∧ ConsistentInf ((SC.cat : Cat Md X V O).cons src) G :=
  ⟨fun H hW hpre => (drf_sc P hrs hdrf (hP H hW hpre).1 hW (hc.2 H hW hpre) (hP H hW hpre).2).1,
    hc.1, fun H hW hpre =>
      (drf_sc P hrs hdrf (hP H hW hpre).1 hW (hc.2 H hW hpre) (hP H hW hpre).2).2⟩

/-- **A possibly infinite graph has no race of either kind** when its well-formed closed finite
prefixes have none. -/
def RaceFreeInfA (rs : RE Md X V O) (G : IG Md X V O) : Prop :=
  ∀ H : Graph Md X V O, H.Wf → PrefixOf H G → H.RaceFreeA rs

/-- **DRF-SC for possibly infinite graphs, races of either kind counted** (`drf_scA` on each closed
finite prefix). -/
theorem drf_sc_infA (P : GraphProg Md X V O) (hrs : RsOk rs) (hdrf : P.ScRaceFreeA rs src)
    {G : IG Md X V O}
    (hP : ∀ H : Graph Md X V O, H.Wf → PrefixOf H G → P.runs H.lab ∧ H.ScModes)
    (hc : ConsistentInf ((RC11.cat rs).cons src) G) :
    RaceFreeInfA rs G ∧ ConsistentInf ((SC.cat : Cat Md X V O).cons src) G :=
  ⟨fun H hW hpre => (drf_scA P hrs hdrf (hP H hW hpre).1 hW (hc.2 H hW hpre) (hP H hW hpre).2).1,
    hc.1, fun H hW hpre =>
      (drf_scA P hrs hdrf (hP H hW hpre).1 hW (hc.2 H hW hpre) (hP H hW hpre).2).2⟩

end DRF

end FVM.Memory.Binding
