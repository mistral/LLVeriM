import FVM.Libraries.Memory.Binding.LogicRace
import FVM.Libraries.Concurrency.Graph.Lin
import FVM.Libraries.Memory.Binding.DRF.Binding

/-!
# From the program logic to DRF-SC: runs in SC order

`PSpec.race_free_graph` (`FVM.Libraries.Memory.Binding.LogicRace`) makes every graph of a run of a
guarded program race-free when its updates read the last write before them (`RfLast`). An
SC-consistent graph gives that for free in any order of its events that extends SC's order: **in a
linearization of `po ∪ rf ∪ co ∪ fr` every read reads the last write to its location before it**
(`lin_rf_last`), and a read with an earlier write to its location has a source (`lin_src`, from the
from-reads of sourceless reads). So a log whose accesses come in the order of such a linearization
(`AccOrd`) and whose labelled events are the graph's has `RfLast` (`rfLast_of_lin`).

**What an instance must provide** is then only that its runs **realize** the SC graphs of the
program (`Realizes`): for every SC-consistent graph in range, some linearization of its SC order
(one exists, `exists_sc_lin`) and a run of the program, at some oracle, whose labelled events are
the graph's and whose accesses come in that order. The oracle is chosen per graph: a run's oracle
fixes its internal choices, so the SC graphs of label functions that range over all oracles need
runs at different oracles; the proof's start invariant and `NoReuse` are therefore asked at every
oracle. With it, a guarded proof whose guards are written in modes that act together
(`PSpec.GuardModes`, `FVM.Libraries.Memory.Binding.LogicRace`) makes every SC graph of the program
race-free (`PSpec.scRaceFree_modes`), and one whose atomic accesses to each cell have modes of one
class (`PSpec.AtomIn`) makes them free of races of either kind, apart races included
(`PSpec.scRaceFreeA_modes`).

**DRF-SC.** The general form counts races of either kind (`drf_scA`,
`FVM.Libraries.Memory.Binding.DRF.Program`): for a program given by its label functions whose
guards' writes act together and whose SC graphs have no apart race, an RC11-consistent graph of it
whose synchronising events are SC (`Graph.ScModes`: atomic accesses to one location may have apart
modes) has no race of either kind and is SC-consistent (`PSpec.drf_scA_of_apartFree`). Its forms:
* `PSpec.drf_scA_modes`: the atomic accesses to each cell of one class (`PSpec.AtomIn`), which
  gives the SC graphs no apart race;
* `PSpec.drf_sc_modes`: only the guards' writes bounded (`PSpec.GuardModes`), for a graph with no
  two atomic accesses to one location apart (`Graph.ScSync`), which concludes no data race; it
  ranges over the program's graphs with no apart atomics (`GraphProg.noApart`), whose SC graphs
  have no apart race once they have no data race (`RaceFree.apartFree`);
* `PSpec.scRaceFree` and `PSpec.drf_sc`: an instance with no apart modes, where every guard's
  writes act together.

**Realizability is a simulation.** For a binding (docs: bindings, "What a binding is"), the label
functions are those of the runs over the guessing memory (`Binding.RunLabs`), which close under
prefixes and are receptive at a last read (the `GraphProg` properties P1 and P2), and the program
the logic proves runs over the sequential memory with a hook that logs its accesses. A realizing run
comes in two steps:
* re-order a guessing run into the linearization's order: a run of a program blind to the pool's
  memory has a run for every re-ordering that keeps each thread's events and the events naming it
  (`FVM.Libraries.Concurrency.Pool.Blind`, `reinterleaveClosed_sameCommon`), and a linearization of
  `po ∪ rf ∪ co ∪ fr` keeps them; the re-ordered run keeps the guessing run's oracle, which is why
  `Realizes` lets each graph pick its own;
* in that order every read reads the last write (`lin_rf_last`), so the sequential memory answers
  each request as the guessing memory did: the guessing run, read in that order, is a run over the
  sequential memory with the same accesses. This simulation is not proved here (docs: bindings,
  "From the pool logic to DRF-SC"): an instance relates its program over the guessing memory to the
  same program over a logging sequential memory, on top of `Binding.Lawful.one_thread` read with
  every pool thread as one. The hook must log every access a step's control depends on: a hook that
  logs only the cells a step changes (`FVM.Tests.Memory.Binding.LogicRace`) leaves reads out, and an
  SC graph may then order two writes against what the unlogged reads saw, with no run in that order.

**Under the race rule this route stops.** DRF-SC under the race rule (`Binding.drf_sc_ruleAOf`,
`FVM.Libraries.Memory.Binding.DRF.Rule`) takes `ScRuleGateFreeA (b.LogLabs Logs) gate i rs ok`.
`ScRuleFree` gives it with no gate read (`gate := fun _ _ => False`, at `cons = (i.sc).cons`) over
the logs whose graphs have no apart atomics (`ScRuleFree.logLabsNoApart`, then
`ScRuleFreeA.gateFree`). `ScRuleFree` follows from a guarded proof for the SC executions that are
graphs of the proved program's runs (`PSpec.scRuleFree`, `PSpec.scRuleFree_modes`, with the
simulation as the hypothesis `hsim`). It asks that of every SC execution under the rule, whose
racing reads take the rule's value. A sequential logic proves a branch that only such a value
reaches dead (its precondition is `False`), so a program whose racing reads justify themselves, as
`FVM.Tests.Memory.Binding.DRF.Binding`'s `selfJust`, is proved race-free and has a racy SC execution
under the rule whose labels no run over the sequential memory has: `hsim` fails for it. DRF-SC for
programs proved with the logic is the plain one (`drf_sc`, here `PSpec.drf_sc`).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory Graph RE

/-! ## Linearizations of SC's order -/

section Lin

variable {Md X V O : Type} {G : Graph Md X V O}

theorem ord_rf {r w : Eid} (h : G.rf r = some w) : (SC.ord : RE Md X V O).den G w r :=
  .inr (.inl h)

theorem ord_co {a b : Eid} (h : G.co a b) : (SC.ord : RE Md X V O).den G a b :=
  .inr (.inr (.inl h))

theorem ord_fr {a b : Eid} (h : G.fr a b) : (SC.ord : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inl h)))

theorem ord_frNone {a b : Eid} (h : G.frNone a b) : (SC.ord : RE Md X V O).den G a b :=
  .inr (.inr (.inr (.inr h)))

theorem sameLoc_trans' {a b c : Eid} (h1 : G.sameLoc a b) (h2 : G.sameLoc a c) :
    G.sameLoc b c := by
  obtain ⟨x, ha, hb⟩ := h1
  obtain ⟨y, ha', hc⟩ := h2
  rw [ha] at ha'
  cases ha'
  exact ⟨x, hb, hc⟩

/-- SC's order relates events of the graph. -/
theorem ord_mem (hW : G.Wf) {a b : Eid} (h : (SC.ord : RE Md X V O).den G a b) :
    G.mem a ∧ G.mem b := by
  rcases h with h | h | h | h | h
  · exact mem_of_po (den_po ▸ h)
  · exact (mem_of_rf hW h).symm
  · obtain ⟨h1, h2, -⟩ := hW.co_dom _ _ h
    exact ⟨mem_of_has h1, mem_of_has h2⟩
  · obtain ⟨-, w0, hr, hc⟩ := h
    exact ⟨(mem_of_rf hW hr).1, mem_of_has (hW.co_dom _ _ hc).2.1⟩
  · obtain ⟨-, -, h1, h2, -⟩ := h
    exact ⟨mem_of_has h1, mem_of_has h2⟩

/-- **An SC-consistent graph has a linearization of SC's order.** -/
theorem exists_sc_lin {src : Sourceless} (hW : G.Wf) (hc : (SC.cat : Cat Md X V O).cons src G) :
    ∃ l, G.IsLin ((SC.ord : RE Md X V O).den G) l :=
  exists_lin G _ (SC.acyclic_of_cons hc) fun _ _ h => ord_mem hW h

/-- **In a linearization of SC's order a read reads the last write to its location before it**:
its source comes before it, and no other write to its location comes in between. -/
theorem lin_rf_last (hW : G.Wf) {l : List Eid} (hl : G.IsLin ((SC.ord : RE Md X V O).den G) l)
    {r w : Eid} (h : G.rf r = some w) :
    Before l w r ∧
      ∀ w', G.isW w' → G.sameLoc r w' → w' ≠ w → ¬ (Before l w w' ∧ Before l w' r) := by
  refine ⟨hl.ext _ _ (ord_rf h), fun w' hw' hloc hne ⟨h1, h2⟩ => ?_⟩
  obtain ⟨-, hw, hrw⟩ := hW.rf_dom r w h
  rcases hW.co_total w w' hw hw' (sameLoc_trans' hrw hloc) (Ne.symm hne) with hc | hc
  · by_cases hr : r = w'
    · subst hr
      exact before_irrefl hl.nodup h2
    · exact before_asymm hl.nodup h2 (hl.ext _ _ (ord_fr ⟨hr, w, h, hc⟩))
  · exact before_asymm hl.nodup h1 (hl.ext _ _ (ord_co hc))

/-- **A read after a write to its location has a source** in a linearization of SC's order: a
sourceless read comes before every other write to its location (`frNone`). -/
theorem lin_src {l : List Eid} (hl : G.IsLin ((SC.ord : RE Md X V O).den G) l) {r w : Eid}
    (hr : G.isR r) (hw : G.isW w) (hloc : G.sameLoc r w) (hne : r ≠ w) (hb : Before l w r) :
    ∃ w0, G.rf r = some w0 := by
  cases h : G.rf r with
  | some w0 => exact ⟨w0, rfl⟩
  | none => exact (before_asymm hl.nodup hb (hl.ext _ _ (ord_frNone ⟨hne, h, hr, hw, hloc⟩))).elim

end Lin

/-! ## Logs in the order of a linearization -/

section Log

variable {E Loc V Md O : Type} [ModeClass Md]

/-- **The log's accesses come in the order of `l`**: of two accesses of the log, the earlier
one's event comes first in `l`. -/
def AccOrd (obs : E → Option O) (Lf : List (Ev E (Access Loc V Md))) (l : List Eid) : Prop :=
  ∀ a b (x y : Tid) (wa wb : Access Loc V Md), a < b → Lf[a]? = some (x, .mem wa) →
    Lf[b]? = some (y, .mem wb) → Before l (eidAt obs Lf a) (eidAt obs Lf b)

omit [ModeClass Md] in
/-- **A log in the order of a linearization of SC's order has `RfLast`**: an update's source is
the last write to its location before it in the log. -/
theorem rfLast_of_lin {obs : E → Option O} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hW : G.Wf) {l : List Eid}
    (hl : G.IsLin ((SC.ord : RE Md Loc V O).den G) l) (hord : AccOrd obs Lf l) :
    RfLast obs Lf G := by
  intro q x u vr vw m w hq hwq hWw hlast
  obtain ⟨y, a, hw, hau, hwr⟩ := hWw
  -- the update and the write, as events of the graph
  have hlq := lab_eidAt hthr hn hq rfl
  have hlw := lab_eidAt hthr hn hw rfl
  have hbwq : Before l (eidAt obs Lf w) (eidAt obs Lf q) := hord w q y x a _ hwq hw hq
  have hRq : G.isR (eidAt obs Lf q) := ⟨_, hlq, rfl⟩
  have hWw' : G.isW (eidAt obs Lf w) := ⟨_, hlw, by rw [Access.lab_isW]; exact hwr⟩
  have hlocq : G.loc? (eidAt obs Lf q) = some u := by
    simp only [Graph.loc?, hlq, Option.bind_some]; rfl
  have hlocw : G.loc? (eidAt obs Lf w) = some u := by
    simp only [Graph.loc?, hlw, Option.bind_some]; rw [Access.lab_loc]; exact hau
  have hsl : G.sameLoc (eidAt obs Lf q) (eidAt obs Lf w) := ⟨u, hlocq, hlocw⟩
  have hne : eidAt obs Lf q ≠ eidAt obs Lf w := fun e => by
    rw [e] at hbwq; exact before_irrefl hl.nodup hbwq
  -- its source, the last write before it in the linearization
  obtain ⟨w0, hw0⟩ := lin_src hl hRq hWw' hsl hne hbwq
  obtain ⟨hb0, hbetween⟩ := lin_rf_last hW hl hw0
  obtain ⟨-, hW0, hsl0⟩ := hW.rf_dom _ _ hw0
  obtain ⟨la, hla, hWla⟩ := hW0
  obtain ⟨p0, x0, ev0, hp0, hlab0, he0⟩ := exists_pos_of_lab hthr hla
  have hloc0 : la.loc? = some u := by
    obtain ⟨z, h1, h2⟩ := hsl0
    rw [hlocq] at h1
    cases h1
    simp only [Graph.loc?, hla, Option.bind_some] at h2
    exact h2
  obtain ⟨acc0, rfl, rfl⟩ := PoolEv.lab_loc hlab0 hloc0
  -- the source's position is `w`: before `q`, and no write to `u` between them
  have hp0q : p0 < q := by
    rcases Nat.lt_trichotomy p0 q with h | h | h
    · exact h
    · subst h
      rw [he0] at hb0
      exact (before_irrefl hl.nodup hb0).elim
    · have := hord q p0 x x0 _ acc0 h hq hp0
      rw [he0] at this
      exact (before_asymm hl.nodup hb0 this).elim
  have hc0 : acc0.cell? = some u := by rw [← Access.lab_loc (O := O)]; exact hloc0
  have hw0' : acc0.isWrite = true := by rw [← Access.lab_isW (O := O)]; exact hWla
  rcases Nat.lt_trichotomy p0 w with h | h | h
  · -- an earlier write: `w` would come between it and the update
    exfalso
    have hb1 : Before l w0 (eidAt obs Lf w) := by
      rw [← he0]; exact hord p0 w x0 y acc0 a h hp0 hw
    have hne' : eidAt obs Lf w ≠ w0 := fun e => by
      rw [e] at hb1; exact before_irrefl hl.nodup hb1
    exact hbetween _ hWw' (⟨u, hlocq, hlocw⟩) hne' ⟨hb1, hbwq⟩
  · subst h
    rw [hw0, he0]
  · exact (hlast p0 h hp0q ⟨x0, acc0, hp0, hc0, hw0'⟩).elim

end Log

/-! ## SC race freedom and DRF-SC from a guarded proof -/

section Drf

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]

/-- **The program's runs realize graph `H` in an SC order**: some linearization of `H`'s SC
order is the order of the accesses of a run from `k₀` (`AccOrd`) whose labelled events are `H`'s
(`labsOf`, `n` bounding its thread codes). The obligation an instance discharges for the SC
graphs of its programs: a simulation of the runs it reasons about by the runs the logic covers.

The run's oracle `po` is part of the witness, not a parameter: a run fixes each thread's internal
choices (a value it picks and then stores), so two SC graphs that differ only in such a choice are
realized by runs at different oracles, and label functions that range over all oracles (as
`Binding.RunLabs` does) have SC graphs no single oracle realizes. -/
def Realizes (p : Prog σ μ ε E C R (Access Loc V Md)) (k₀ : Cfg σ μ E C R)
    (obs : E → Option O) (H : Graph Md Loc V O) : Prop :=
  ∃ (po : POrc) (l : List Eid), H.IsLin ((SC.ord : RE Md Loc V O).den H) l ∧
    ∃ (Lf : List (Ev E (Access Loc V Md))) (kf : Cfg σ μ E C R) (n : Nat),
      Reach p po k₀ Lf kf ∧ (∀ e ∈ Lf, e.1.enc < n) ∧
      H.thr = (List.range n).map (labsOf obs Lf) ∧ AccOrd obs Lf l

variable {p : Prog σ μ ε E C R (Access Loc V Md)}

end Drf

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory Graph RE

section Drf

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]

variable {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **The SC graphs of a guarded program are race-free**, for the label functions `P` whose SC
graphs the program's runs realize (`hreal`, `Realizes`), when the guards are written in modes that
act together (`hM`, `PSpec.GuardModes`). The start invariant and `NoReuse` hold at every oracle
(`h₀`, `hNR`; the ghost may depend on the oracle, as the invariant reads each thread's choices),
since each graph is realized at its own. The realizing run's updates read the last write
(`rfLast_of_lin`), and `PSpec.race_free_graph_modes` applies to the graph at that run's oracle. -/
theorem PSpec.scRaceFree_modes (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop} (hM : sp.GuardModes Sh gd ms)
    {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hrs : RsChain rs)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.RaceFree rs := by
  intro H hP hW hc
  obtain ⟨po, l, hl, Lf, kf, n, hr, hn, hthr, hord⟩ := hreal H hP hW hc
  obtain ⟨g₀, hg⟩ := h₀ po
  exact (sp.race_free_graph_modes hG hM hg (hNR po) hr obs hn hthr
    (rfLast_of_lin hthr hn hW hl hord) hrs).1

/-- `PSpec.scRaceFree_modes` for an instance with no apart modes (by default, `rfl` on the
instance's `ModeClass.apart`). -/
theorem PSpec.scRaceFree (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hrs : RsChain rs)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H)
    (hnap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.RaceFree rs :=
  sp.scRaceFree_modes hG (.of_noApart sp hnap) h₀ hNR obs hrs hreal

/-- **The SC graphs of a guarded program whose atomic accesses to each cell act together have no
race of either kind**, for the label functions `P` whose SC graphs the program's runs realize
(`hreal`, `Realizes`): with the atomic accesses to each cell of one class of modes no two of which
are apart (`hms`, `PSpec.AtomIn`), the realizing run's graph has no data race and no apart race
(`PSpec.race_free_graph_atom`). The hypothesis of DRF-SC with races of either kind for a program
given by its label functions (`GraphProg.ScRaceFreeA`). -/
theorem PSpec.scRaceFreeA_modes (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (hA : sp.AtomIn ms)
    {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hrs : RsChain rs)
    {P : (Eid → Option (Lab Md Loc V O)) → Prop} {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      Realizes p k₀ obs H) :
    ∀ H : Graph Md Loc V O, P H.lab → H.Wf → (SC.cat : Cat Md Loc V O).cons src H →
      H.RaceFreeA rs := by
  intro H hP hW hc
  obtain ⟨po, l, hl, Lf, kf, n, hr, hn, hthr, hord⟩ := hreal H hP hW hc
  obtain ⟨g₀, hg⟩ := h₀ po
  have h := sp.race_free_graph_atom hG hms hA hg (hNR po) hr obs hn hthr
    (rfLast_of_lin hthr hn hW hl hord) hrs
  exact raceFreeA_iff.mpr ⟨h.2.1.1, h.2.1.2⟩

/-- **DRF-SC for a guarded program, races of either kind counted**: for a program given by its
label functions (`GraphProg`, closed under prefixes and receptive at a last read) whose SC graphs
the runs realize, whose guards are written in modes that act together (`hM`), and whose SC graphs
have no apart race (`hap`), an RC11-consistent graph of it whose synchronising events are SC
(`Graph.ScModes`: atomic accesses to one location may have apart modes) has no race of either kind
and is SC-consistent (`drf_scA`). The logic gives the SC graphs no data race
(`PSpec.scRaceFree_modes`); `hap` is the rest of `GraphProg.ScRaceFreeA`. -/
theorem PSpec.drf_scA_of_apartFree [ScLaws Md] [DecidableEq Loc] (sp : PSpec p X)
    {Sh : Loc → Prop} {gd : Loc → Loc} (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop}
    (hM : sp.GuardModes Sh gd ms) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hok : RsOk rs) (hrs : RsChain rs)
    (Pg : GraphProg Md Loc V O) {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat Md Loc V O).cons src H → Realizes p k₀ obs H)
    (hap : ∀ H : Graph Md Loc V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat Md Loc V O).cons src H → H.ApartFree ((RC11.hb rs).den H))
    {G : Graph Md Loc V O} (hP : Pg.runs G.lab) (hW : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) : G.RaceFreeA rs ∧ (SC.cat : Cat Md Loc V O).cons src G :=
  drf_scA Pg hok (fun H hr hWH hsc => raceFreeA_iff.mpr
    ⟨sp.scRaceFree_modes hG hM h₀ hNR obs hrs hreal H hr hWH hsc, hap H hr hWH hsc⟩) hP hW hc hsync

/-- **DRF-SC for a guarded program whose atomic accesses to each cell act together, races of
either kind counted**: with the atomic accesses to each cell of one class of modes no two of which
are apart (`hms`, `PSpec.AtomIn`: one extent for every atomic access to a cell, say), an
RC11-consistent graph of the program whose synchronising events are SC (`Graph.ScModes`) has no
race of either kind and is SC-consistent (`PSpec.drf_scA_of_apartFree`, the SC graphs' apart
freedom from `PSpec.scRaceFreeA_modes`). No condition on the atomic accesses of the graph itself:
it need not be a run's graph. -/
theorem PSpec.drf_scA_modes [ScLaws Md] [DecidableEq Loc] (sp : PSpec p X) {Sh : Loc → Prop}
    {gd : Loc → Loc} (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (hA : sp.AtomIn ms)
    {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hok : RsOk rs) (hrs : RsChain rs)
    (Pg : GraphProg Md Loc V O) {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat Md Loc V O).cons src H → Realizes p k₀ obs H)
    {G : Graph Md Loc V O} (hP : Pg.runs G.lab) (hW : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScModes) : G.RaceFreeA rs ∧ (SC.cat : Cat Md Loc V O).cons src G :=
  sp.drf_scA_of_apartFree hG (hA.guardModes hG hms) h₀ hNR obs hok hrs Pg hreal
    (fun H hr hWH hsc =>
      (sp.scRaceFreeA_modes hG hms hA h₀ hNR obs hrs hreal H hr hWH hsc).apartFree) hP hW hc hsync

/-- **DRF-SC for a guarded program**: for a program given by its label functions whose SC graphs
the runs realize, and whose guards are written in modes that act together (`hM`), an
RC11-consistent graph of it whose synchronising events are SC and with no two atomic accesses to
one location apart (`Graph.ScSync`) is race-free and SC-consistent. The case of
`PSpec.drf_scA_of_apartFree` for the program's graphs with no apart atomics (`GraphProg.noApart`),
whose SC graphs, race-free, have no apart race (`RaceFree.apartFree`). The proof's guard condition
bounds only the writes to the guards; with the atomic accesses to each cell bounded,
`PSpec.drf_scA_modes` drops the graph's no-apart condition. -/
theorem PSpec.drf_sc_modes [ScLaws Md] [DecidableEq Loc] (sp : PSpec p X) {Sh : Loc → Prop}
    {gd : Loc → Loc} (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop}
    (hM : sp.GuardModes Sh gd ms) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hok : RsOk rs) (hrs : RsChain rs)
    (Pg : GraphProg Md Loc V O) {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat Md Loc V O).cons src H → Realizes p k₀ obs H)
    {G : Graph Md Loc V O} (hP : Pg.runs G.lab) (hW : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScSync) : G.RaceFree rs ∧ (SC.cat : Cat Md Loc V O).cons src G :=
  have h := sp.drf_scA_of_apartFree hG hM h₀ hNR obs hok hrs Pg.noApart
    (fun H hr hWH hsc => hreal H (GraphProg.noApart_runs.mp hr).1 hWH hsc)
    (fun H hr hWH hsc => (sp.scRaceFree_modes hG hM h₀ hNR obs hrs hreal H
      (GraphProg.noApart_runs.mp hr).1 hWH hsc).apartFree (GraphProg.noApart_runs.mp hr).2)
    (GraphProg.noApart_runs.mpr ⟨hP, hsync.nap⟩) hW hc hsync.scModes
  ⟨h.1.raceFree, h.2⟩

/-- `PSpec.drf_sc_modes` for an instance with no apart modes (by default, `rfl` on the
instance's `ModeClass.apart`). -/
theorem PSpec.drf_sc [ScLaws Md] [DecidableEq Loc] (sp : PSpec p X) {Sh : Loc → Prop}
    {gd : Loc → Loc} (hG : sp.Guarded Sh gd) {k₀ : Cfg σ μ E C R}
    (h₀ : ∀ po, ∃ g₀ : Ghost X, PInv sp po g₀ k₀) (hNR : ∀ po, NoReuse p po k₀)
    (obs : E → Option O) {rs : RE Md Loc V O} (hok : RsOk rs) (hrs : RsChain rs)
    (Pg : GraphProg Md Loc V O) {src : Sourceless}
    (hreal : ∀ H : Graph Md Loc V O, Pg.runs H.lab → H.Wf →
      (SC.cat : Cat Md Loc V O).cons src H → Realizes p k₀ obs H)
    {G : Graph Md Loc V O} (hP : Pg.runs G.lab) (hW : G.Wf) (hc : (RC11.cat rs).cons src G)
    (hsync : G.ScSync) (hnap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    G.RaceFree rs ∧ (SC.cat : Cat Md Loc V O).cons src G :=
  sp.drf_sc_modes hG (.of_noApart sp hnap) h₀ hNR obs hok hrs Pg hreal hP hW hc hsync

end Drf

/-! ## The hypothesis of DRF-SC under the race rule, from a guarded proof -/

section DRFRule

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **The hypothesis of DRF-SC under the race rule, from a guarded proof** (`ScRuleFree`,
`FVM.Libraries.Memory.Binding.DRF.Binding`): if every SC execution the hypothesis ranges over is a
graph of a run of the proved program (`hsim`, the simulation of the instance's binding by the pool's
runs over a sequentially consistent memory), it is race-free (`PSpec.race_free_graph_modes`), when
the guards are written in modes that act together (`PSpec.GuardModes`). For a binding's label
functions under the race rule `hsim` fails on self-justifying programs; `PSpec.scRaceFree` is the
plain-SC form. -/
theorem PSpec.scRuleFree_modes (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop} (hM : sp.GuardModes Sh gd ms) {po : POrc}
    {g₀ : Ghost X} {k₀ : Cfg σ μ E C R}
    (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀) (obs : E → Option O)
    {rs : RE Md Loc V O} (hrs : RsChain rs) {P : (Eid → Option (Lab Md Loc V O)) → Prop}
    {cons : Graph Md Loc V O → Prop} {ok : Lab Md Loc V O → Prop}
    (hsim : ∀ H : Graph Md Loc V O, P H.lab → H.Wf →
      H.RaceValOk cons ((RC11.hb rs).den H) ok →
      ∃ (Lf : List (Ev E (Access Loc V Md))) (kf : Cfg σ μ E C R) (n : Nat),
        Reach p po k₀ Lf kf ∧ (∀ e ∈ Lf, e.1.enc < n) ∧
        H.thr = (List.range n).map (labsOf obs Lf) ∧ RfLast obs Lf H) :
    ScRuleFree P cons rs ok := by
  intro H hP hW hok _
  obtain ⟨Lf, kf, n, hr, hn, hthr, hrf⟩ := hsim H hP hW hok
  exact (sp.race_free_graph_modes hG hM h₀ hNR hr obs hn hthr hrf hrs).1

/-- `PSpec.scRuleFree_modes` for an instance with no apart modes. -/
theorem PSpec.scRuleFree (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {po : POrc} {g₀ : Ghost X} {k₀ : Cfg σ μ E C R}
    (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀) (obs : E → Option O)
    {rs : RE Md Loc V O} (hrs : RsChain rs) {P : (Eid → Option (Lab Md Loc V O)) → Prop}
    {cons : Graph Md Loc V O → Prop} {ok : Lab Md Loc V O → Prop}
    (hsim : ∀ H : Graph Md Loc V O, P H.lab → H.Wf →
      H.RaceValOk cons ((RC11.hb rs).den H) ok →
      ∃ (Lf : List (Ev E (Access Loc V Md))) (kf : Cfg σ μ E C R) (n : Nat),
        Reach p po k₀ Lf kf ∧ (∀ e ∈ Lf, e.1.enc < n) ∧
        H.thr = (List.range n).map (labsOf obs Lf) ∧ RfLast obs Lf H)
    (hnap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    ScRuleFree P cons rs ok :=
  sp.scRuleFree_modes hG (.of_noApart sp hnap) h₀ hNR obs hrs hsim

end DRFRule

end FVM.Concurrency
