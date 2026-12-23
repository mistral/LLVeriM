import Equiv.Whole.AAWitnessRetNoObs
import Equiv.Whole.RunHypTplF6AA
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `AddrAdmissibleAA`'s initialisation arm on `witness_ret`

`notBadPlaceInit_wr` is the `hInit` premise of `RunHypTplF6AA.runHypF6X_AA_of_tpl` at
`p := witness_retP`.

`witness_ret.ll` has no global, one definition (`@main`), and two declarations (`@malloc`,
`@free`) that Vellvm treats as intrinsics. At Vellvm's entry state (`interpreter_main_entry_F4_pre`;
`VPre` is deterministic), `@main` is a table name below `lowBound` (`keysBelow_of_vpre`), and the
intrinsic declarations are unbound (`PrefixLockLegEntry.intrUnbound_of_vpre`), so no arm of
`BadPlaceInit` holds. The proof is one application of `NotBadPlaceInitGen.notBadPlaceInit_gen`.
All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AAWitnessRetHeadOkInit
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

theorem lowBound_wr : Equiv.Ops.MemInvInitF4.lowBound (lower witness_retP) < 100 := by
  rw [lower_witness_ret]; decide +kernel

set_option maxRecDepth 100000 in
/-- **`AddrAdmissible`'s initialisation arm on `witness_ret.ll`** at a pinned entry state. -/
theorem notBadPlaceInit_wr_pin (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower witness_retP) F s0 a) : ¬ BadPlaceInit (lower witness_retP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_witness_ret (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) _ witness_retDf rfl
    (by rw [lower_witness_ret, witness_ret_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl)
    (by have := lowBound_wr; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_witness_ret]; decide +kernel)) F s0 a hP

set_option maxRecDepth 100000 in
/-- **`hInit` of `RunHypTplF6AA.runHypF6X_AA_of_tpl` at `witness_retP`.** -/
theorem notBadPlaceInit_wr : ∀ (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS)
    (x0 : VPos),
    TauTo (Equiv.Whole.runV witness_retP)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
    VMainEntry (lower witness_retP) F fv a s0 x0 → GlueF4.PinF4 (lower witness_retP) F s0 a →
    ¬ BadPlaceInit (lower witness_retP) s0 :=
  fun F _ a s0 _ _ _ hP => notBadPlaceInit_wr_pin F s0 a hP

/-- It fits `runHypF6X_AA_of_tpl`'s `hInit` verbatim. -/
example (L : RunHypTplF6.Layout witness_retP) (I : block dtyp → Nat → VPos → Prop)
    (hR : ∀ F x, Reach6 witness_retP F x → RunHypTplF6.TInv L I x)
    (hH : ∀ F x (b : block dtyp) (k : Nat), Reach6 witness_retP F x → b ∈ L.bs → x.callers = [] →
      x.top.code = b.blk_code.drop k → I b k x → RunHypTplF6AA.HeadOkAA (lower witness_retP) F x) :
    AAWitnessRetRunHyp.RunHypF6XWitnessRetStmt :=
  RunHypTplF6AA.runHypF6X_AA_of_tpl L I hR hH notBadPlaceInit_wr

end Equiv.Whole.AAWitnessRetHeadOkInit
