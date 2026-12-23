import FVM.Tests.Memory.Binding.Safe
import FVM.Libraries.Memory.Binding.Judged

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Judged` and `FVM.Libraries.Memory.Binding.Judged`

* `thin_ex`: a log of a spawn, an access and a failed join, with the access and the failed join
  left out, keeps the spawn (`Thin.mem_iff`) and the pool's shape (`Thin.logShape`).
* `toy_shape`, `toy_acyclic`: the trapping program of `FVM.Tests.Memory.Binding.Safe` over the toy
  binding's modes (`toyQ`), from the start of a launch (`trapK`): every judged run under the
  judgement with every reading (`Judge.ubAlways`, `Judge.ubAlways_sublist`) has the pool's shape
  (`RunJ.logShape`), and its graph under the toy binding, whose threads are the codes, has acyclic
  program order and causal edges together (`RunJ.graph_po_cau_acyclic`).
-/

namespace FVM.Tests.Memory.Binding.Judged

open FVM FVM.Memory FVM.Concurrency FVM.Memory.Binding
open FVM.Tests.Memory.Binding.Safe
open FVM.Tests.Memory.Binding.Toy (TB)

/-- events with no thread event and natural-number accesses -/
abbrev Ev' := Ev Empty Nat

/-- the root spawns thread `t`, makes access `5`, then fails to join `t` -/
def full (t : Tid) : List Ev' := [(.root, .spawn t), (.root, .mem 5), (.root, .badJoin t .pending)]

/-- **The access and the failed join left out**: the spawn stays. -/
theorem thin_ex (t : Tid) : Thin [((.root : Tid), (PoolEv.spawn t : PoolEv Empty Nat))] (full t) :=
  .keep _ (.skip _ trivial (.skip _ trivial .nil))

/-- the spawn is in both logs -/
example (t : Tid) : ((.root : Tid), (PoolEv.spawn t : PoolEv Empty Nat)) ∈ full t :=
  ((thin_ex t).mem_iff (e := (.root, .spawn t)) id).mp (List.mem_singleton_self _)

/-- **The shape carries to the shorter log.** -/
example {σ μ C R : Type} (k₀ : Cfg σ μ Empty C R) (t : Tid) (h : LogShape k₀ (full t)) :
    LogShape k₀ [((.root : Tid), (PoolEv.spawn t : PoolEv Empty Nat))] :=
  (thin_ex t).logShape h

/-- **Every judged run of the toy has the pool's shape.** -/
theorem toy_shape {keep drop : Ev Empty (Access Nat Nat TB.AMd) → Bool} {po : POrc}
    {L : List (Ev Empty (Access Nat Nat TB.AMd))} {A : List (Tid × Fault Unit)}
    (h : RunJ (Judge.ubAlways keep drop toyQ po) toyQ po trapK L A) : LogShape trapK L :=
  h.logShape (Cfg.init_shapeInv () () ()) Judge.ubAlways_sublist

/-- **Its graph has acyclic program order and causal edges together.** -/
theorem toy_acyclic {keep drop : Ev Empty (Access Nat Nat TB.AMd) → Bool} {po : POrc}
    {L : List (Ev Empty (Access Nat Nat TB.AMd))} {A : List (Tid × Fault Unit)}
    (h : RunJ (Judge.ubAlways keep drop toyQ po) toyQ po trapK L A) :
    Acyclic (Rel.union (TB.graph L).po (TB.graph L).cau) :=
  RunJ.graph_po_cau_acyclic TB rfl h Judge.ubAlways_sublist

end FVM.Tests.Memory.Binding.Judged
