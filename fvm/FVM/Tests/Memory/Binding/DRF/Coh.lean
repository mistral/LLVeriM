import FVM.Tests.Memory.Binding.DRF.Graph

/-!
# Tests of DRF-SC over coherence-only (`DRF.Graph`, `DRF.Basic`)

* **Inside the fragment, coherence-only consistency gives SC and RC11 consistency**: message
  passing with plain data and an SC flag, judged by coherence-only (`mp_coh`), is SC-consistent
  (`sc_of_coh`) and RC11-consistent (`rc11_of_cohA`); its reads-from edges are in happens-before
  (`rf_sub_hb_coh`).
* **Store buffering with SC accesses**: coherence-only and SC agree on it (`coh_iff_sc`).
* **Relaxed load buffering is outside the fragment**: its relaxed accesses are atomic and not SC.
  Its tests are in `FVM.Tests.Memory.WeakModels.Coh`: coherence-only accepts it (`GLB_coh`)
  and it has a `po ∪ rf` cycle (`GLB_cycle`); that SC forbids it follows from the cycle
  (`SC.porfAcyclic`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check

theorem mp_coh : coh.cons .forbidden mp := cons_of_check (by decide +kernel) (by decide +kernel)

example : sc.cons .forbidden mp := sc_of_coh rs11_ok mp_wf mp_coh mp_sync mp_free

example : rc11.cons .forbidden mp :=
  rc11_of_cohA rs11_ok mp_wf mp_coh mp_sync.scModes mp_free (mp_free.rfApartFree mp_sync.nap)

example : (RC11.hb RC11.rs11).den mp ⟨1, 0⟩ ⟨2, 1⟩ :=
  rf_sub_hb_coh rs11_ok mp_wf mp_coh mp_sync mp_free (w := ⟨1, 0⟩) (r := ⟨2, 1⟩) (by decide)

example : coh.cons .forbidden sb11 ↔ sc.cons .forbidden sb11 :=
  coh_iff_sc rs11_ok sb11_wf sb11_sync sb11_free

end FVM.Tests.Memory.Binding.DRF
