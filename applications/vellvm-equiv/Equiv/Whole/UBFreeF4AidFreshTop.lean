import Equiv.Whole.UBFreeF4AidFresh
import Equiv.Whole.RelF4

/-!
# Aid freshness, top-frame half

Every aid in a local of the top frame is at most Vellvm's provenance counter, so it is not
`next_provenance` of it. Sources: the walk invariant's `ProvBound` (`Equiv/Ops/Mem.lean`) and
`LocalsLiveF4` (L1): each such aid is `GlobalConstAid`, `HeapAid` or a logged stack block, all mapped
in `μ.ι`. Caller frames and globals are the other halves.
-/

namespace Equiv.Whole.UBFreeF4AidFresh

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (VPos)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- (L1) of `LocalsLiveF4`: every aid of a top-frame local is mapped in `μ`. -/
theorem topLocals_mapped {μ : Equiv.Bridge.MemMap} {x : VPos} {ρ : Env} {mem : Mem}
    (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem) :
    ∀ z v, Maps.lookup z (locals x.st) = some v → ∀ aid ∈ RelF3.dvAids v,
      ∃ e, μ.ι.blockOf aid = some e := by
  intro z v hz aid ha
  rcases hL.2.2.1 z v hz aid ha with ⟨b, r, k, hb, _⟩ | ⟨b, r, k, fam, hb, _⟩ | ⟨le, b, k, _, hb, _⟩
  · exact ⟨_, hb⟩
  · exact ⟨_, hb⟩
  · exact ⟨_, hb⟩

/-- **Top-frame locals are below the counter**: under `ProvBound` and `LocalsLiveF4`, every aid of
a top-frame local is at most `x.st.1.state_provenance`. -/
theorem topLocals_le_prov {μ : Equiv.Bridge.MemMap} {x : VPos} {ρ : Env}
    {mem : Mem} (hPB : Equiv.Ops.ProvBound μ x.st.1)
    (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem) :
    ∀ z v, Maps.lookup z (locals x.st) = some v → ∀ aid ∈ RelF3.dvAids v,
      aid.toNat ≤ x.st.1.state_provenance.toNat := by
  intro z v hz aid ha
  obtain ⟨_, hb⟩ := topLocals_mapped hL z v hz aid ha
  exact hPB.1 _ _ hb

/-- **`next_provenance` is in no top-frame local** (the top-frame half of `AidFresh`'s locals
conjunct). -/
theorem topLocals_fresh {μ : Equiv.Bridge.MemMap} {x : VPos} {ρ : Env}
    {mem : Mem} (hPB : Equiv.Ops.ProvBound μ x.st.1)
    (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem) :
    ∀ z v, Maps.lookup z (locals x.st) = some v →
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance ∉ RelF3.dvAids v := by
  intro z v hz ha
  have h1 := topLocals_le_prov hPB hL z v hz _ ha
  have h2 := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
  omega

end Equiv.Whole.UBFreeF4AidFresh
