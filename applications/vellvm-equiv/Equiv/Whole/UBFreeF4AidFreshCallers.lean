import Equiv.Whole.UBFreeF4AidFreshTop
import Equiv.Whole.RelF4

/-!
# Caller frames

`AidFresh`'s locals conjunct ranges over `frames x`, the top frame and every caller's call-time
state `c.st`. The walk invariant (`LocalsLiveF4`, L1) maps every aid of a **top-frame** local in
`μ.ι`. A caller's locals are frozen at its call. At that point they were the top frame's locals,
mapped in the `μ` of that time, and `μ` only grows (`MemMap.Le`). So the invariant carried along
the walk is `CallersMapped μ x`: every aid of a caller's local is mapped in `μ`. With `ProvBound`
it gives "≠ `next_provenance`".

* `callers_le_prov` / `callers_fresh`: the bound and freshness from `ProvBound` + `CallersMapped`.
* `CallersMapped.keep`: kept by a step that keeps the callers (instr, jump, lib) at a larger `μ'`.
* `CallersMapped.pop`: kept by a `ret` (one caller dropped).
* `CallersMapped.push`: re-established at a `call`, from the caller's `LocalsLiveF4` and the
  call-time locals being the caller's (`hloc`).
* `frames_fresh`: `AidFresh`'s locals conjunct over all of `frames x`.
-/

namespace Equiv.Whole.UBFreeF4AidFresh

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (VPos VCaller VFrm LogE)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Every aid of a caller's local is mapped in `μ`** (the caller-frames walk invariant). -/
def CallersMapped (μ : Equiv.Bridge.MemMap) (x : VPos) : Prop :=
  ∀ c ∈ x.callers, ∀ z v, Maps.lookup z (locals c.st) = some v → ∀ aid ∈ RelF3.dvAids v,
    ∃ e, μ.ι.blockOf aid = some e

/-- **Caller locals are below the counter.** -/
theorem callers_le_prov {μ : Equiv.Bridge.MemMap} {x : VPos}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hC : CallersMapped μ x) :
    ∀ c ∈ x.callers, ∀ z v, Maps.lookup z (locals c.st) = some v → ∀ aid ∈ RelF3.dvAids v,
      aid.toNat ≤ x.st.1.state_provenance.toNat := by
  intro c hc z v hz aid ha
  obtain ⟨e, he⟩ := hC c hc z v hz aid ha
  exact hPB.1 _ _ he

/-- **`next_provenance` is in no caller's local.** -/
theorem callers_fresh {μ : Equiv.Bridge.MemMap} {x : VPos}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hC : CallersMapped μ x) :
    ∀ c ∈ x.callers, ∀ z v, Maps.lookup z (locals c.st) = some v →
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance ∉
        RelF3.dvAids v := by
  intro c hc z v hz ha
  have h1 := callers_le_prov hPB hC c hc z v hz _ ha
  have h2 := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
  omega

/-- A step that keeps the callers (instr, jump, library call), at a larger map. -/
theorem CallersMapped.keep {μ μ' : Equiv.Bridge.MemMap} {x x' : VPos} (hle : μ.Le μ')
    (hcs : x'.callers = x.callers) (hC : CallersMapped μ x) : CallersMapped μ' x' := by
  intro c hc z v hz aid ha
  rw [hcs] at hc
  obtain ⟨e, he⟩ := hC c hc z v hz aid ha
  exact ⟨e, hle.ι _ _ he⟩

/-- A `ret`: one caller dropped, at a larger map. -/
theorem CallersMapped.pop {μ μ' : Equiv.Bridge.MemMap} {x x' : VPos} {c0 : VCaller}
    (hle : μ.Le μ') (hcs : x.callers = c0 :: x'.callers) (hC : CallersMapped μ x) :
    CallersMapped μ' x' := by
  intro c hc z v hz aid ha
  have hc' : c ∈ x.callers := by rw [hcs]; exact List.mem_cons_of_mem _ hc
  obtain ⟨e, he⟩ := hC c hc' z v hz aid ha
  exact ⟨e, hle.ι _ _ he⟩

/-- A `call`: the new caller's call-time locals are the caller's locals at `x` (`hloc`), which
`LocalsLiveF4` maps; the older callers are kept. -/
theorem CallersMapped.push {μ μ' : Equiv.Bridge.MemMap} {x x' : VPos} {ρ : Env} {mem : Mem}
    {c0 : VCaller} (hle : μ.Le μ') (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem)
    (hloc : locals c0.st = locals x.st) (hcs : x'.callers = c0 :: x.callers)
    (hC : CallersMapped μ x) : CallersMapped μ' x' := by
  intro c hc z v hz aid ha
  rw [hcs] at hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rw [hloc] at hz
    obtain ⟨e, he⟩ := topLocals_mapped hL z v hz aid ha
    exact ⟨e, hle.ι _ _ he⟩
  · obtain ⟨e, he⟩ := hC c hc z v hz aid ha
    exact ⟨e, hle.ι _ _ he⟩

/-- **`AidFresh`'s locals conjunct at `next_provenance`, over every frame** (top and callers). -/
theorem frames_fresh {μ : Equiv.Bridge.MemMap} {x : VPos} {ρ : Env} {mem : Mem}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem)
    (hC : CallersMapped μ x) :
    ∀ fs ∈ Equiv.Whole.UBFreeF4VecPadOnly.frames x, ∀ z v, Maps.lookup z (locals fs.2) = some v →
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance ∉
        RelF3.dvAids v := by
  intro fs hfs z v hz ha
  simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.mem_cons, List.mem_map] at hfs
  have h2 := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
  rcases hfs with rfl | ⟨c, hc, rfl⟩
  · obtain ⟨e, he⟩ := topLocals_mapped hL z v hz _ ha
    have := hPB.1 _ _ he
    omega
  · exact callers_fresh hPB hC c hc z v hz ha

end Equiv.Whole.UBFreeF4AidFresh
