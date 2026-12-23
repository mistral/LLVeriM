import FVM.Libraries.Memory.Binding.DRF.Prefix

/-!
# Receptive reads: which reads of a program may return any value

The step from one graph to a program in DRF-SC asks the program to take, at the last read of a
thread, whatever value the memory answers (P2 of `GraphProg`, docs: bindings, "Receptive reads").
Which reads may do so is the language's: a plain read always may, while an atomic read may stand
for a compare-and-swap, whose kind of event (an update or a read) depends on the value read.
So P2 is stated for the reads a predicate on labels selects (`Receptive`), and each program says
which reads it makes receptive: C11's plain reads by default (`GraphProg.rcv`), every read for a
language whose reads all take what the memory answers, such as an instruction set whose access
modes all count as atomic.

* `Receptive runs rcv`: in the label functions `runs`, the last event of a thread that no event
  joins, if it is a read that `rcv` selects, may return any value, the rest of the labels unchanged.
* `Receptive.mono`: receptive at more reads is receptive at fewer.
-/

namespace FVM.Memory.Binding

open FVM.Concurrency

variable {Md X V O : Type}

/-- **P2 at the reads `rcv` selects** (docs: bindings, "Receptive reads"): in the label functions
`runs`, the last event `m` of a thread that no event joins, if it is a read whose label `rcv`
selects, may return any value `v`: some label of the same kind, mode and location reads `v`
(`Lab.Recv`), and the labels with it in `m`'s place are again in `runs`. A thread that issues a
read takes whatever the memory answers; it is the value read, not the read, that the rest of the
run depends on, and here nothing comes after it. -/
def Receptive (runs : (Eid → Option (Lab Md X V O)) → Prop) (rcv : Lab Md X V O → Prop) : Prop :=
  ∀ (L : Eid → Option (Lab Md X V O)) (m : Eid) (l : Lab Md X V O), runs L →
    L m = some l → L ⟨m.tid, m.idx + 1⟩ = none → (∀ e, L e ≠ some (.join m.tid)) →
    l.isR = true → rcv l →
    ∀ v, ∃ l', l.Recv l' v ∧ runs (fun e => if e = m then some l' else L e)

/-- **Receptive at more reads is receptive at fewer.** -/
theorem Receptive.mono {runs : (Eid → Option (Lab Md X V O)) → Prop}
    {rcv rcv' : Lab Md X V O → Prop} (hsub : ∀ l, l.isR = true → rcv' l → rcv l)
    (h : Receptive runs rcv) : Receptive runs rcv' :=
  fun L m l hr hlm hnone hlive hR hrcv => h L m l hr hlm hnone hlive hR (hsub l hR hrcv)

end FVM.Memory.Binding
