import FVM.Libraries.Concurrency.Model.Extension.OneThread
import FVM.Libraries.Memory.WeakModels.Extension.RC11.Extend

/-!
# One thread under RC11: every read sees the latest write

A one-thread graph with no two-event cycle of program order and communication (`NoPoCom`) makes
every read see the latest earlier write (`seesLatest_of_noPoCom`, `Model.Extension.OneThread`). RC11
forbids such cycles by its coherence axiom, `irrefl (hb ; eco?)` with program order inside
happens-before (`RC11.noPoCom`). Hence `RC11.seesLatest_of_graph`, RC11's counterpart of
`seesLatest_of_graph`: no-thin-air is not needed.

With RC11's extensibility (`RC11.snoc_pre`) this is the one-thread obligation of a binding to
RC11 of a sequential memory of registers: a run of the registers is built read by read, each read
from the coherence-maximal write, and a consistent one-thread graph's reads return what the
registers hold.
-/

namespace FVM.Memory.WeakModels

open FVM.Concurrency

open Graph RE

variable {Md X V O : Type} [DecidableEq X]

namespace RC11

variable [ModeClass Md] {G : Graph Md X V O}

omit [DecidableEq X] in
/-- **RC11's coherence forbids `po ; com` two-cycles**: program order is inside happens-before and
communication inside extended coherence, and `hb ; eco` is irreflexive. -/
theorem noPoCom {rs : RE Md X V O} (hirr : Irrefl ((seq (hb rs) (opt eco)).den G)) : G.NoPoCom :=
  fun a b hab hba => hirr a ⟨b, po_sub_hb rs a b hab, .inr (.single hba)⟩

/-- **A one-thread RC11-consistent graph makes every read see the latest earlier write.** -/
theorem seesLatest_of_graph {init : X → V} {rs : RE Md X V O} {ls : List (Lab Md X V O)}
    (hlab : ∀ e, G.lab e = if e.tid = 0 then ls[e.idx]? else none) (hW : G.Wf)
    (hc : (splitInit init rs).pre G) : SeesLatest init ls :=
  seesLatest_of_noPoCom hlab hW hc.1.1 hc.2 (noPoCom (irrefl_hb_eco hc.1))

end RC11

end FVM.Memory.WeakModels
