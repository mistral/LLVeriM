import Equiv.Whole.UBFreeF4AidFreshGlobals
import Equiv.Whole.UBFreeF4AidFreshLog
import Equiv.Whole.UBFreeF4AllocEndVecE

/-!
# `AidFresh` from the walk invariant (assembly)

`aidFresh_of_inv`: at a position `x` where the walk invariant holds at some `μ` (`ProvBound`,
`LocalsLiveF4`, `CallersMapped`, `GlobalsBound`) and `VPOCtx` holds, every aid a
`VStep4` from `x` logs anew, and `next_provenance` of `x`'s counter, is fresh for any `V` inside
`x`'s log. It is `vstep4_log_change` (such an aid is `next_provenance`) followed by
`aidFresh_next`. This is the μ-form of `aidFresh_reach4`:
the pieces read `μ`, which `Reach4` does not carry.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4AidFresh

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (FTab VPos)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`FreshInv`**: the part of the freshness invariant that the lock layer carries in its `_gen`
`Ctx`: the callers' aids are mapped and the
globals are bounded. -/
def FreshInv (μ : Equiv.Bridge.MemMap) (x : VPos) : Prop :=
  CallersMapped μ x ∧ GlobalsBound μ (globals x.st)

/-- `FreshInv` is monotone in `μ` (the `μ.Le` preservation field of the carried `Ctx`). -/
theorem FreshInv.mono {μ μ' : Equiv.Bridge.MemMap} {x : VPos} (hle : μ.Le μ') :
    FreshInv μ x → FreshInv μ' x :=
  fun h => ⟨CallersMapped.keep hle rfl h.1, GlobalsBound.mono hle h.2⟩

/-- **`AidFresh` from the walk invariant**: the aid a `VStep4` from `x` logs anew, or `next_provenance`
of `x`'s counter, is fresh for every `V` inside `x`'s log. -/
theorem aidFresh_of_inv {q : mcfg dtyp} {F : FTab} {x y : VPos} {μ : Equiv.Bridge.MemMap}
    {ρ : Env} {mem : Mem} {V : N → Prop}
    (hctx : Equiv.Whole.UBFreeF4VecPadOnly.VPOCtx q x)
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem)
    (hC : CallersMapped μ x) (hG : GlobalsBound μ (globals x.st))
    (hV : ∀ a, V a → (x.log a).isSome = true) (hS : GlueF4.VStep4 q F x y) :
    ∀ aid, (y.log aid ≠ x.log aid ∨
      aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) →
      Equiv.Whole.UBFreeF4VecPadOnly.AidFresh V x aid := by
  intro aid h
  have he : aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance := by
    rcases h with h | h
    · exact vstep4_log_change hctx hS aid h
    · exact h
  subst he
  exact aidFresh_next hPB hL hC hG hV

/-- **`FreshCtx` from the walk invariant**: the body of
`UBFreeF4ConverseWalkXE.FreshCtx q F x`, unfolded.
`V ⊆ log` comes from `VecPadOnly`'s first field. -/
theorem freshCtx_of_inv {q : mcfg dtyp} {F : FTab} {x : VPos} {μ : Equiv.Bridge.MemMap}
    {ρ : Env} {mem : Mem}
    (hctx : Equiv.Whole.UBFreeF4VecPadOnly.VPOCtx q x)
    (hPB : Equiv.Ops.ProvBound μ x.st.1) (hL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ mem)
    (hC : CallersMapped μ x) (hG : GlobalsBound μ (globals x.st)) :
    ∀ V : N → Prop, Equiv.Whole.UBFreeF4AllocEndVecE.VecPadOnly q V x → ∀ y, GlueF4.VStep4 q F x y →
      ∀ aid, (y.log aid ≠ x.log aid ∨
        aid = Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) →
      Equiv.Whole.UBFreeF4VecPadOnly.AidFresh V x aid := by
  intro V hVP y hS
  refine aidFresh_of_inv hctx hPB hL hC hG (fun a ha => ?_) hS
  obtain ⟨le, hle, -⟩ := hVP a ha
  simp [hle]

end Equiv.Whole.UBFreeF4AidFresh
