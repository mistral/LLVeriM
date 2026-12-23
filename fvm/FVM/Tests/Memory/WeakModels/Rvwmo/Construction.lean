import FVM.Libraries.Concurrency.Graph.Lin
import FVM.Libraries.Memory.WeakModels.Rvwmo
import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: no construction along `ppo ∪ rfe`

Modes, threads and litmus shapes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`.
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_holds_of_check verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check

/-! ## No construction along `ppo ∪ rfe`

`LB+pos-rfi-addr+data` (allowed: the graph below is consistent). Thread `1`: `r x (1); x := 2;
r x (2); z := 1`, the last write address-dependent on the second read, which reads the thread's own
`x := 2` (`rfi`); thread `2`: `r z (1); x := 1`, data-dependent. Its consistent graph keeps
`co ∪ rfe ∪ fr ∪ ppo`
acyclic, yet `ppo ∪ rf` has a cycle through the `rfi` edge: no order of its events extends
`ppo ∪ rfe` with every read after its source, so a construction that adds events along
`ppo ∪ rfe`, each read reading an event already placed, cannot build it. -/

def lbRfi : KThr := [rinitN 3 2,
  [.rd .plain 0 1, .wr .plain 0 2, .rd .plain 0 2, .wr .plain 2 1],
  [.rd .plain 2 1, .wr .plain 0 1]]
def lbRfiA : List (Eid × Eid) := [(⟨1, 2⟩, ⟨1, 3⟩)]
def lbRfiD : List (Eid × Eid) := [(⟨2, 0⟩, ⟨2, 1⟩)]

example : verdict (annot lbRfi lbRfiA lbRfiD) .forbidden rv [(⟨2, 1⟩, ⟨1, 1⟩)] = some true := by
  decide +kernel
/-- With `r x (1) → x := 2` a data dependency too, rule 12 (`data ; rfi`) orders thread `1`'s first
read before its third access: forbidden. -/
example : verdict (annot lbRfi lbRfiA (lbRfiD ++ [(⟨1, 0⟩, ⟨1, 1⟩)])) .forbidden rv
    [(⟨2, 1⟩, ⟨1, 1⟩)] = some false := by
  decide +kernel

def lbRfiRf : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 1⟩), (⟨1, 2⟩, ⟨1, 1⟩), (⟨2, 0⟩, ⟨1, 3⟩)]
def lbRfiCo : List (Eid × Eid) :=
  [(⟨0, 0⟩, ⟨2, 1⟩), (⟨2, 1⟩, ⟨1, 1⟩), (⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 2⟩, ⟨1, 3⟩)]
abbrev lbRfiG : Graph RvMd Nat Nat Empty := mkG (annot lbRfi lbRfiA lbRfiD) lbRfiRf lbRfiCo

theorem lbRfiG_wf : lbRfiG.Wf := wfB_iff.mp (by decide +kernel)

/-- The graph is consistent. -/
theorem lbRfiG_cons : rv.cons .forbidden lbRfiG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- `ppo ∪ rf` has a cycle on it. -/
theorem lbRfiG_cycle :
    ¬ (Ax.acyclic (.union Rvwmo.ppo .rf) : Ax RvMd Nat Nat Empty).holds lbRfiG :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

/-- **No order of its events extends `ppo ∪ rfe` with every read after its source.** -/
theorem lbRfi_no_lin :
    ¬ ∃ l, lbRfiG.IsLin (Rel.union (Rel.union ((Rvwmo.ppo : RE RvMd Nat Nat Empty).den lbRfiG)
      ((RE.rfe : RE RvMd Nat Nat Empty).den lbRfiG)) lbRfiG.rfE) l := by
  rintro ⟨l, hl⟩
  refine lbRfiG_cycle (Acyclic.mono (fun a b h => ?_) hl.acyclic)
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr h

/-- Along `ppo ∪ rfe` alone the graph has an order (the main axiom): it is the reads-from inside a
thread that has to run backwards. -/
example : ∃ l, lbRfiG.IsLin (Rel.union ((Rvwmo.ppo : RE RvMd Nat Nat Empty).den lbRfiG)
    ((RE.rfe : RE RvMd Nat Nat Empty).den lbRfiG)) l :=
  exists_lin lbRfiG _ (Acyclic.mono (fun _ _ h => h.elim (fun h => .inr (.inr (.inr h)))
    (fun h => .inr (.inl h))) (lbRfiG_cons.2.2 _ (.tail _ (List.Mem.head _))))
    fun _ _ h => RE.mem_of_den lbRfiG_wf (.union Rvwmo.ppo .rfe) h

end FVM.Tests.Memory.WeakModels.Rvwmo
