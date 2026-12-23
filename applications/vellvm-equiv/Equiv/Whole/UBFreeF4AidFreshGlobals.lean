import Equiv.Whole.UBFreeF4AidFreshCallers

/-!
# Globals and ¬V halves

* **Globals.** Every aid in a value of Vellvm's global environment is mapped in `μ.ι` (a global's
  block, `GlobalsInv`) or Vellvm-only (`μ.vo`: the function and declaration slots,
  `MemInvInitF4`'s `alloca_vonly_global`). That is `GlobalsBound μ g`. It is monotone in `μ`
  (`MemMap.Le`), and a `VStep4` keeps the global environment (`y.st.2.2 = x.st.2.2`). With
  `ProvBound` (both conjuncts) it gives `globals_fresh`.
* **¬V.** `V` is inside the log (`hV`, as in `aidFresh_reach4`), and `LogMatch` maps every logged
  aid. So under `ProvBound`, `next_provenance` is neither logged (`log_fresh`) nor in `V`
  (`notV_fresh`).
* **`aidFresh_next`** combines these with `frames_fresh` into
  `AidFresh V x (next_provenance x.st.1.state_provenance)`.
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

/-- **Every aid of a global value is mapped or Vellvm-only.** -/
def GlobalsBound (μ : Equiv.Bridge.MemMap) (g : Vellvm.Semantics.Handlers.Global.global_env) : Prop :=
  ∀ z v, Maps.lookup z g = some v → ∀ aid ∈ RelF3.dvAids v,
    (∃ e, μ.ι.blockOf aid = some e) ∨ μ.vo aid = true

/-- `GlobalsBound` is monotone in `μ`. -/
theorem GlobalsBound.mono {μ μ' : Equiv.Bridge.MemMap} {g : Vellvm.Semantics.Handlers.Global.global_env}
    (hle : μ.Le μ') (h : GlobalsBound μ g) : GlobalsBound μ' g := by
  intro z v hz aid ha
  rcases h z v hz aid ha with ⟨e, he⟩ | hvo
  · exact .inl ⟨e, hle.ι _ _ he⟩
  · cases hb : μ.ι.blockOf aid with
    | some e => exact .inl ⟨e, hle.ι _ _ hb⟩
    | none => exact .inr (hle.vo aid ⟨hvo, hb⟩).1

/-- **`next_provenance` is in no global value.** -/
theorem globals_fresh {μ : Equiv.Bridge.MemMap} {x : VPos}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hG : GlobalsBound μ (globals x.st)) :
    ∀ g v, Maps.lookup g (globals x.st) = some v →
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance ∉
        RelF3.dvAids v := by
  intro g v hg ha
  have h2 := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
  rcases hG g v hg _ ha with ⟨e, he⟩ | hvo
  · have := hPB.1 _ _ he; omega
  · have := hPB.2 _ hvo; omega

/-- **`next_provenance` is not logged** (`LogMatch` maps every logged aid). -/
theorem log_fresh {μ : Equiv.Bridge.MemMap} {x : VPos} {mem : Mem}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hLM : RelF3.LogMatch μ x mem) :
    x.log (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) = none := by
  cases hl : x.log _ with
  | none => rfl
  | some le =>
    obtain ⟨b, k, hb, -⟩ := hLM _ le hl
    have := hPB.1 _ _ hb
    have := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
    omega

/-- **`next_provenance` is not in `V`**, for `V` inside the log. -/
theorem notV_fresh {μ : Equiv.Bridge.MemMap} {x : VPos} {mem : Mem} {V : N → Prop}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hLM : RelF3.LogMatch μ x mem)
    (hV : ∀ a, V a → (x.log a).isSome = true) :
    ¬ V (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  intro hv
  have := hV _ hv
  rw [log_fresh hPB hLM] at this
  cases this

/-- **`AidFresh` at `next_provenance`** from the walk invariant: `ProvBound`, `LocalsLiveF4` (whose
4th conjunct is `LogMatch`), `CallersMapped` and `GlobalsBound`. -/
theorem aidFresh_next {μ : Equiv.Bridge.MemMap} {x : VPos} {ρ : Env} {mem : Mem} {V : N → Prop}
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem)
    (hC : CallersMapped μ x) (hG : GlobalsBound μ (globals x.st))
    (hV : ∀ a, V a → (x.log a).isSome = true) :
    Equiv.Whole.UBFreeF4VecPadOnly.AidFresh V x
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) :=
  ⟨notV_fresh hPB hL.2.2.2 hV, frames_fresh hPB hL hC, globals_fresh hPB hG⟩

end Equiv.Whole.UBFreeF4AidFresh
