import FVM.Tests.Concurrency.Model.Sink
import FVM.Libraries.Memory.WeakModels.Sink
import FVM.Tests.Memory.WeakModels.Support

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Sink`

On the `Concurrency.Model` tests' extension of `G0` by an acquire read (`G1`,
`FVM.Tests.Concurrency.Model.Sink`), the new event is a sink of RC11's happens-before and SC
order (`RC11.hb_leaves`, `RC11.psc_leaves`), and RC11 under either release sequence and
coherence-only stay consistent (`Cat.cons_of_sink`, `RC11.axs_leaves`, `Coh.axs_leaves`).
-/

open FVM.Memory.WeakModels

namespace FVM.Tests.Memory.WeakModels.Sink

open FVM.Concurrency Graph FVM.Tests.Concurrency.Model
open FVM.Tests.Concurrency.Model.Sink
open RE

/-- The new event is a sink of RC11's happens-before and SC order. -/
example : (RC11.hb RC11.rs11 : RE Mo Nat Nat Empty).Leaves G1 (G0.next 0) .sink ∧
    (RC11.psc RC11.rs20 : RE Mo Nat Nat Empty).Leaves G1 (G0.next 0) .sink :=
  ⟨RC11.hb_leaves poSink1 (RC11.rs11_leaves poSink1),
    RC11.psc_leaves poSink1 RC11.rs20_leaves⟩

/-- So, off the new event, RC11's happens-before on `G1` is the one on `G0`. -/
example : Rel.SubOff ((RC11.hb RC11.rs11 : RE Mo Nat Nat Empty).den G1)
    ((RC11.hb RC11.rs11 : RE Mo Nat Nat Empty).den G0) (G0.next 0) :=
  ((RC11.hb_leaves poSink1 (RC11.rs11_leaves poSink1)).sound sink1).1

/-- **RC11 under either release sequence and coherence-only stay consistent.** -/
example : rc11.cons .forbidden G1 ∧ rc20.cons .forbidden G1 ∧ coh.cons .forbidden G1 :=
  ⟨Cat.cons_of_sink sink1 (RC11.axs_leaves poSink1 (RC11.rs11_leaves poSink1)) val1 src1ok
      G0_rc11,
    Cat.cons_of_sink sink1 (RC11.axs_leaves poSink1 RC11.rs20_leaves) val1 src1ok G0_rc20,
    Cat.cons_of_sink sink1 (Coh.axs_leaves poSink1 (RC11.rs11_leaves poSink1)) val1 src1ok
      ((Coh.rc11_iff.mp G0_rc11).1)⟩

end FVM.Tests.Memory.WeakModels.Sink
