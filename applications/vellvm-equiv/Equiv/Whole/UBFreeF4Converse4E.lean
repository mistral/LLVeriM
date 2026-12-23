import Equiv.Whole.UBFreeF4ConverseStmt
import Equiv.Whole.UBFreeF4BadAllocEndV
import Equiv.Whole.UBFreeF4AllocEndVIntr

/-!
# `converse4E_stmt` from the `V` leaves

`converse4E_stmt` (`UBFreeF4AllocEndVecE`) is reduced to the two `V`-side leaves:

* `badAllocEndV_stmt`: a head `load`/`store` through a
  pointer to an aid of `V` stays inside Vellvm's logged allocation;
* `badAllocEndV_intr_stmt`: a head memory
  intrinsic never accesses an aid of `V`.

It mirrors `UBFreeF4Converse4.converse4` (from `converse4_putsG` / `converse4_nonPutsG`). The access
cores are invariant-generic: they read only `LogExactAcc`, which is `LogExact` with the size clause
relaxed to `= ∨ InAllocAt` (`UBFreeF4Converse4`). `logExactAcc_of_E` derives it from `LogExactE V`.
The `=` side is unchanged. At a `V` aid, `InAllocAt`'s load/store clause is `badAllocEndV`, and its
intrinsic clause is vacuous by `badAllocEndV_intr`. `MidBlockF4.mono_inv` then moves the walk's
`InvXE` invariant to the cores' invariant.

`converse4E_of` takes the leaves as hypotheses. `converse4E` instantiates it with the proved leaves.
-/

namespace Equiv.Whole.UBFreeF4AllocEndVecE

open Equiv.Bridge (MemMap PtrMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt ptrOf)
open Equiv.Whole.GlueF4 (logG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open Equiv.Whole.UBFreeF4Converse4 (LogExactAcc InAllocAt ConstExact HeapAlivePos IntrUnbound)
open LLVM2Lean.IR (Module Mem St)
open FVM (Orc)

set_option autoImplicit false

/-- **`LogExactE V` gives `LogExactAcc`** at a walk position, given the two `V` leaves. The `=` side
passes through. At a `V` aid, the load/store clause of `InAllocAt` is `hBV`, and the intrinsic
clause is refuted by `hIV`, which gives `¬ V aid`. -/
theorem logExactAcc_of_E (hBV : badAllocEndV_stmt) (hIV : badAllocEndV_intr_stmt)
    {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hD : InF4D (Equiv.Corr.lower p)) (hL : InF4L m)
    (hf4 : Equiv.FragX.f4? p = true) (hE : Equiv.Whole.UBFreeF4.AllocEndVecElem p)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      cv cl (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x))
    {V : N → Prop} (hVP : VecPadOnly (Equiv.Corr.lower p) V x) {mem : Mem}
    (hLE : LogExactE V (Equiv.Corr.lower p) μ x mem) :
    LogExactAcc (Equiv.Corr.lower p) F μ x mem := by
  intro aid le hl
  obtain ⟨b, k, h1, h2, h3, h4⟩ := hLE aid le hl
  refine ⟨b, k, h1, h2, ?_, h4⟩
  rcases h3 with h3 | ⟨hV, _⟩
  · exact .inl h3
  · refine .inr ⟨?_, ?_⟩
    · intro t kk du e v addr hh hv hp
      exact hBV p ws m F genv o hC hD hL hf4 hE hH hS hM V hVP t kk du e v addr aid le hh hv hp hl hV
    · intro i args a wr _ _ _ _ v addr hi ha _ _ _ _ hv hp
      exact absurd hV (hIV p ws m F genv o hC hD hL hf4 hE hH hS hM V hVP i args a wr v addr aid
        hi ha hv hp)

/-- **The reduction** (b3): `converse4E_stmt` from the two `V` leaves. `InvXE`'s `Exact3E` is
unpacked at the walk's own environment and memory. `LogExactE V` becomes `LogExactAcc`
(`logExactAcc_of_E`) and the walk moves to the cores' invariant by `MidBlockF4.mono_inv`. Then the
proof splits on `BadPutsByte` as in `converse4`. -/
theorem converse4E_of (hBV : badAllocEndV_stmt) (hIV : badAllocEndV_intr_stmt) :
    converse4E_stmt := by
  intro p ws m F genv o hC hD hL hf4 hE μ x w d cv cl hH hS hG hGLog hLib hM hbad hnR _hnI
  have hM' := hM.mono_inv (J := fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧
      LogExactAcc (Equiv.Corr.lower p) F μ x mem ∧ ConstExact (Equiv.Corr.lower p) μ x mem ∧
      HeapAlivePos mem ∧ IntrUnbound (Equiv.Corr.lower p) genv) fun ρ mem h => by
    obtain ⟨hI, ⟨V, hLE, hVP, hCE, hHA⟩, hIU⟩ := h
    exact ⟨hI, logExactAcc_of_E hBV hIV hC hD hL hf4 hE hH hS hM hVP hLE, hCE, hHA, hIU⟩
  by_cases hP : Equiv.Whole.GlueF4.BadPutsByte F x
  · exact Equiv.Whole.UBFreeF4Converse4.converse4_putsG _ ws m F genv o hC hD hL hH hS hG hGLog hLib
      hM' hP
  · exact Equiv.Whole.UBFreeF4Converse4.converse4_nonPutsG _ ws m F genv o hC hD hL hH hS hG hGLog
      hLib hM' hbad hP hnR

/-- **`converse4E_stmt`**, with the proved leaves `badAllocEndV` and `badAllocEndV_intr`.
-/
theorem converse4E : converse4E_stmt := converse4E_of badAllocEndV badAllocEndV_intr

end Equiv.Whole.UBFreeF4AllocEndVecE
