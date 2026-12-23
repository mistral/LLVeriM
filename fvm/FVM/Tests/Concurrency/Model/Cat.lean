import FVM.Tests.Concurrency.Model.Support

/-!
# Tests of `Model.Cat`

Program order as an expression, the rule for sourceless reads (`frNone`), porf-acyclicity of a
cat model, the evaluation of expressions on a finite graph (`FVM.Libraries.Concurrency.Model.Check`)
against their denotation, synchronising reads-from reading apartness with the write's mode
first, at the one-sided modes `OM` of the support module, and the causal axiom: SC accepts the
agent's and the detach's graphs, which SC with the axiom (`scC`) rejects; both accept the agent
that reads no write of its spawner (no visibility); on `G0`, with no causal edge, the axiom changes
no verdict.
-/

open FVM.Concurrency.Check (holds_of_check not_holds_of_check)

namespace FVM.Tests.Concurrency.Model

open FVM.Concurrency Graph
open FVM.Concurrency.Check

/-- `RE.po` is the graph's program order: the join edge and the order within a thread. -/
example : (RE.po : RE Mo Nat Nat Empty).den G0 ⟨1, 1⟩ ⟨0, 6⟩ := RE.den_po ▸ G0_po_join

/-- `G0` has no `po ∪ rf` cycle: SC is porf-acyclic. -/
example : Acyclic G0.porf :=
  GraphModel.PorfAcyclic.porf (m := (sc).toModel .forbidden) G0 G0_wf G0_sc

/-- Every read of `G0` has a source. -/
example : Sourceless.forbidden.ok G0 := G0_sc.2.1

/-- A sourceless read and a concurrent write to its location: thread `1` reads `x = 5`, which no
write writes, while thread `2` writes `x := 1`. -/
def nsThr : Thr := [[.spawn 1, .spawn 2], [.rd .rlx 0 5], [.wr .rlx 0 1]]
abbrev GNS : Gr := mkG nsThr [] []

theorem GNS_wf : GNS.Wf := wfB_iff.mp (by decide +kernel)

/-- The read is coherence-before the write (`frNone`). -/
theorem GNS_frNone : GNS.frNone ⟨1, 0⟩ ⟨2, 0⟩ :=
  ⟨by decide, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩

/-- Under `anyValue` the graph is SC-consistent; under `forbidden` it is not. -/
example : sc.cons .anyValue GNS := cons_of_check (by decide +kernel) (by decide +kernel)
example : ¬ sc.cons .forbidden GNS := fun h => by
  have := h.2.1 ⟨1, 0⟩ ⟨_, rfl, rfl⟩
  simp [mkG, rfOf] at this

/-- The relations of a prefix are the graph's. -/
example : Rel.Sub ((RE.po : RE Mo Nat Nat Empty).den (G0.restrict fun _ => 1))
    ((RE.po : RE Mo Nat Nat Empty).den G0) :=
  RE.den_restrict G0 _ RE.po

/-! ## Flags

SC with one flag, raised by a sourceless read: the graph `GNS` is consistent under `anyValue` and
raises it; `G0` (every read sourced) does not; filtering the flag rejects `GNS`. -/

/-- the flag: a sourceless read and a write to its location -/
def srcFlag : Flag Mo Nat Nat Empty := ⟨"sourceless", .empty .frNone⟩

/-- SC with the flag -/
def scFlag : Cat Mo Nat Nat Empty := { SC.cat with flags := [srcFlag] }

/-- The flag does not filter: `GNS` is consistent. -/
example : scFlag.cons .anyValue GNS := cons_of_check (by decide +kernel) (by decide +kernel)

theorem GNS_raises : scFlag.Raises GNS srcFlag :=
  ⟨List.mem_singleton.mpr rfl, fun h => h _ _ GNS_frNone⟩

/-- A prefix that raises the flag: so does the graph. -/
example : scFlag.Raises GNS srcFlag :=
  Cat.Raises.of_restrict (n := fun _ => 1) ⟨List.mem_singleton.mpr rfl, fun h => h ⟨1, 0⟩ ⟨2, 0⟩
    ⟨by decide, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩

theorem G0_not_raises : ¬ scFlag.Raises G0 srcFlag := fun h =>
  h.2 (holds_of_check (by decide +kernel) (by decide +kernel))

/-- Filtering the flag rejects `GNS`. -/
example : ¬ scFlag.filterFlags.cons .anyValue GNS := fun h =>
  ((Cat.cons_filterFlags _ _ _).mp h).2 _ GNS_raises

/-! ## Dependencies and split read-modify-writes in the mode

A mode that carries the event's dependencies and the pairing of a split read-modify-write, read by
`RE.dep` and `RE.rmw` with no relation of the graph's (docs: graphs and models, "Access
modes"). -/

namespace Order

/-- a mode with dependencies and a pairing, and no annotation -/
structure DM where
  deps : List (DepKind × Nat) := []
  pair? : Option Nat := none
  deriving DecidableEq, Repr

instance : ModeClass DM where
  atomic _ := true
  rel _ := false
  acq _ := false
  sc _ := false
  deps m := m.deps
  pair? m := m.pair?

abbrev DL := Lab DM Nat Nat Empty

/-- **LB with data dependencies**, locations `x` (`0`) and `y` (`1`). Thread `0`: `r0 = x; y = r0`;
thread `1`: `r1 = y; x = r1`; each read reads the other thread's write. `withDeps` decides whether
each write cites its thread's read as a data dependency. -/
def lbThr (withDeps : Bool) : List (List DL) :=
  [[.rd {} 0 1, .wr { deps := if withDeps then [(.data, 0)] else [] } 1 1],
   [.rd {} 1 1, .wr { deps := if withDeps then [(.data, 0)] else [] } 0 1]]

def lbRf : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩)]

abbrev lbG (withDeps : Bool) : Graph DM Nat Nat Empty := mkG (lbThr withDeps) lbRf []

/-- the model: data dependencies and reads-from have no cycle -/
def lbAx : Ax DM Nat Nat Empty := .acyclic (.union (RE.dep .data) .rf)

/-- the one-axiom model -/
def lbCat : Cat DM Nat Nat Empty := ⟨[lbAx], .rf, []⟩

/-- Every model built with `dep` is prefix-closed: `Cat.prefixClosed`, unchanged. -/
example (src : Sourceless) (c : Cat DM Nat Nat Empty) : (c.toModel src).PrefixClosed :=
  Cat.prefixClosed src c

theorem lbData_not_ax : ¬ lbAx.holds (lbG true) :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

/-- **LB with data dependencies is rejected** by every model with the axiom. -/
theorem lbData_not_cons (src : Sourceless) (c : Cat DM Nat Nat Empty) (hc : lbAx ∈ c.axs) :
    ¬ c.cons src (lbG true) :=
  fun h => lbData_not_ax (h.2.2 _ hc)

/-- Non-vacuity: without the dependencies the graph is consistent under the whole model. -/
theorem lb_cons : lbCat.cons .forbidden (lbG false) :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- The dependent graph passes values: only the axiom rejects it. -/
theorem lbData_valOk : (lbG true).ValOk := (cons_of_check (src := .forbidden)
  (c := ⟨[], .rf, []⟩) (by decide +kernel) (by decide +kernel)).1

/-- The data dependency lies in the order within the thread. -/
example : (lbG true).sb ⟨0, 0⟩ ⟨0, 1⟩ :=
  RE.sb_of_dep (k := .data) (RE.den_dep.mpr ⟨rfl, rfl, by decide, _, _, rfl, rfl, by decide⟩)

/-- **A split read-modify-write.** Thread `0`: a read of `x` (`5`, from thread `1`) and a write
`x := 6` paired with it; thread `1`: `x := 5`; thread `2`: `x := 7`. `bad` puts thread `2`'s
write between the read's source and the paired write in coherence. -/
def rmwThr : List (List DL) :=
  [[.rd {} 0 5, .wr { pair? := some 0 } 0 6], [.wr {} 0 5], [.wr {} 0 7]]

def rmwCo (bad : Bool) : List (Eid × Eid) :=
  if bad then [(⟨1, 0⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩)]
  else [(⟨1, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩)]

abbrev rmwG (bad : Bool) : Graph DM Nat Nat Empty := mkG rmwThr [(⟨0, 0⟩, ⟨1, 0⟩)] (rmwCo bad)

/-- the atomicity of a split read-modify-write: no external write between its read's source and
its write -/
def rmwAx : Ax DM Nat Nat Empty := .empty (.inter .rmw (.seq .fre .coe))

theorem bad_rejected : ¬ rmwAx.holds (rmwG true) :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

theorem good_accepted : rmwAx.holds (rmwG false) :=
  holds_of_check (by decide +kernel) (by decide +kernel)

/-- The pairing lies in the order within the thread. -/
example : (rmwG true).sb ⟨0, 0⟩ ⟨0, 1⟩ :=
  RE.sb_of_rmw ⟨_, _, rfl, rfl, by decide⟩

end Order

/-! ## The causal axiom

The causal edges carry no visibility: SC's order `po ∪ com` reads no causal edge, so SC's other
axioms (`scO`) accept the agent's and the detach's graphs of the support module, whose reads take
writes every run makes after them. SC's last axiom, the causal axiom, rejects both; SC accepts the
graph whose agent reads no write of its spawner (no visibility). On a graph with no causal edge the
axiom changes no verdict (`Cat.cons_append_causalAx_iff`). -/

/-- SC without its causal axiom -/
abbrev scO : Cat Mo Nat Nat Empty := { sc with axs := sc.axs.dropLast }

-- the causal edges: from the unordered spawn to the agent's write, from the spawn to the detach
example : GAg.cau ⟨0, 1⟩ ⟨1, 0⟩ ∧ GDt.cau ⟨0, 1⟩ ⟨1, 0⟩ := by decide

/-- SC's other axioms accept the agent's graph and the detach's: no edge of `po ∪ com` orders the
read after the write. -/
example : scO.cons .forbidden GAg := cons_of_check (by decide +kernel) (by decide +kernel)
example : scO.cons .forbidden GDt := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **SC rejects both**, by its causal axiom. -/
example : ¬ sc.cons .forbidden GAg := fun h => GAg_not_causal (h.2.2 _ (by simp [SC.cat]))
example : ¬ sc.cons .forbidden GDt := fun h => GDt_not_causal (h.2.2 _ (by simp [SC.cat]))

/-- **It accepts the agent that reads no write of its spawner**: the causal edge from the spawn to
the agent's read carries no visibility. -/
example : sc.cons .anyValue GNV := cons_of_check (by decide +kernel) (by decide +kernel)

/-- A cycle through a causal edge is a cycle of `po ∪ rf ∪ cau`: the agent's graph has `po ∪ rf`
acyclic and `po ∪ rf ∪ cau` cyclic. -/
example : ¬ Acyclic GAg.porfc := fun h => GAg_not_causal (acyclic_porfc_iff_causal.mp h).2

/-- With `po ∪ rf` acyclic, the axiom makes `po ∪ rf ∪ cau` acyclic (`acyclic_porfc_of`). -/
example : Acyclic GNV.porfc :=
  acyclic_porfc_of (GraphModel.PorfAcyclic.porf (m := (sc).toModel .anyValue) GNV GNV_wf
    (cons_of_check (by decide +kernel) (by decide +kernel))) GNV_causal

/-- **SC is porf-acyclic in the causal sense**: a graph it accepts has no `po ∪ rf ∪ cau` cycle
(`PorfAcyclic.porfc`), and so has one its truncation-exact split form accepts
(`TruncExact.porfc_acyclic`). -/
example : Acyclic GNV.porfc :=
  GraphModel.PorfAcyclic.porfc (m := (sc).toModel .anyValue) GNV GNV_wf
    (cons_of_check (by decide +kernel) (by decide +kernel))
example : Acyclic GNV.porfc :=
  (SC.truncExact .anyValue).porfc_acyclic GNV_wf
    (cons_of_check (by decide +kernel) (by decide +kernel))

/-- **On `G0`, which has no causal edge, the axiom changes no verdict**: SC's other axioms accept
it too. -/
example : scO.cons .forbidden G0 :=
  (Cat.cons_append_causalAx_iff (c := scO) fun a b h => by
    have hall : G0.events.all (fun a => G0.events.all fun b => !decide (G0.cau a b)) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp hall a ((mem_events a).mpr
      (mem_of_cau h).1)) b ((mem_events b).mpr (mem_of_cau h).2)
    simp [h] at this).mp G0_sc

/-- The causal axiom reads no mode. -/
example (f : Mo → Unit) : (Cat.causalAx : Ax Unit Nat Nat Empty).comap f = Cat.causalAx :=
  Cat.causalAx_comap f

/-! ## Synchronising reads-from reads apartness from the write

At the one-sided modes (`OM`): reads-from from a low write to a high read is not synchronising
reads-from, the low mode being apart from the high one; from a high write to a low read it is. -/

/-- thread `0` writes `x := 1` in mode `w`; thread `1` reads it in mode `r` -/
abbrev rfG (w r : OM) : Graph OM Nat Nat Empty :=
  mkG [[.wr w 0 1], [.rd r 0 1]] [(⟨1, 0⟩, ⟨0, 0⟩)] []

theorem rfS_low_high : (Ax.empty .rfS : Ax OM Nat Nat Empty).holds (rfG (.low .rel) (.high .acq)) :=
  holds_of_check (by decide +kernel) (by decide +kernel)

theorem rfS_high_low :
    ¬ (Ax.empty .rfS : Ax OM Nat Nat Empty).holds (rfG (.high .rel) (.low .acq)) :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Concurrency.Model
