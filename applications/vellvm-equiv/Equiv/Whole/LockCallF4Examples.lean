import Equiv.Whole.LockCallF4
import Equiv.Whole.RelF4MainEntry0AtExamples
import Equiv.Whole.LibEndsF4Putchar

/-!
# Rule 6 for `LockCallF4`

An instance of `call_step4_def_pin` (and of `atBlock_mid4_at`) at a real pair: `recurse.ll`'s
`@main` entry, whose block starts with `%r = call i32 @f(i32 1000)`, a call of a defined function.

* `recurse_call_step4_def_pin`: at every oracle `o`, at `@main`'s real entry pair
  (`RelF4MainEntry0AtExamples.recurse_pinF4_entry0`: `R_F4 ∧ PinF4 … 1 (pure [])`, from
  `entry_main0_F4`, `va_ok` and `reachL_start_main0`), `PinF4`'s `AtBlockF4At ∧ CurL` disjunct goes
  to `MidBlockF4At ∧ CurL` at `isp = []`, `isr = b.insts` (`atBlock_mid4_at`), and every premise of
  `call_step4_def_pin` holds there (the call's shape from `ExamplesRunF1Recurse.mfacts`, `@f` defined
  and not an intrinsic by `decide +kernel`). So `StepF3G'` into `R_F4 ∧ PinF4` holds at that pair.

Nothing is assumed beyond the corpus facts. Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LockCallF4Examples

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RelF4 (R_F4)
open Equiv.Whole.LibOkExactF4Stmt (PinF4)
open Equiv.Whole.PrefixLockLkExamples (mainDef mainFn)
open Equiv.Corr.Examples (recurseV recurseM)
open Equiv.Whole.RelEntryExamples (recurseW corrWith_recurse)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **Instance** (module docstring): `call_step4_def_pin` at `recurse.ll`'s `@main` entry, whose
first instruction calls the defined `@f`, at every oracle. -/
theorem recurse_call_step4_def_pin (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat),
      R_F4 recurseV recurseW recurseM F s0.2.2 o μ0
        (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n) ∧
      Equiv.Whole.GlueF3.StepF3G' (GlueF4.VSteps4 recurseV F) (GlueF4.VStep4 recurseV F) F recurseM o
        (fun μ x cv cl => R_F4 recurseV recurseW recurseM F s0.2.2 o μ x cv cl ∧
          PinF4 recurseV recurseW recurseM F s0.2.2 o 1 (pure []) μ x cv cl)
        μ0 (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n)
        (GlueF4.declFix recurseM) GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 recurseV F) := by
  obtain ⟨F, s0, σ2, va, s1, μ0, n, -, -, hR, hPin⟩ :=
    Equiv.Whole.RelF4MainEntry0AtExamples.recurse_pinF4_entry0 o
  refine ⟨F, s0, σ2, va, s1, μ0, n, hR, ?_⟩
  obtain ⟨hS, -, -, -, hG, hGLog, hLib, -⟩ := hR
  obtain ⟨d, w, hH, hP⟩ := hPin
  have hD := Equiv.Whole.PrefixLockLkPostCall.inF4D_recurse
  have hL := Equiv.Corr.inF4aL_of_inF4L Equiv.Whole.PrefixLockLkPostCall.inF4L_recurse
  obtain ⟨-, -, -, md1, md2, md', -, hc0, -⟩ := Equiv.Whole.ExamplesRunF1Recurse.mfacts
  have hcode : (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va).top.code =
      ((IId (Name (string% "r")), INSTR_Call ((DTYPE_Base (DTYPE_I 32)), EXP_Ident (ID_Global (Name (string% "f"))))
        [(((DTYPE_Base (DTYPE_I 32)), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])] [] []), md1) ::
      [((IId (Name (string% "t")), INSTR_Op (OP_IBinop  ibinop.And (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))), md2)] := hc0
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel
  have hf : Name (string% "f") ∈ Equiv.Corr.defNamesD recurseV := by decide +kernel
  rcases hP with ⟨lb, b, ρ, s, hAt, hCur, hos⟩ | ⟨lb, b, isp, isr, ρ, s, hM, hCur, hos⟩
  · exact LockCallF4.call_step4_def_pin recurseV recurseW recurseM F s0.2.2 o
      (fun h => GlueF4.VSteps4.single h) (fun h => h) (fun h => GlueF4.VSteps4.genv_eq h)
      corrWith_recurse hD hL hH hS hG hGLog hLib
      (LockCallF4.atBlock_mid4_at recurseV recurseW recurseM F s0.2.2 o hH hAt) hCur hos _ _ _ _ _ _ md1 _
      hcode hni hf
  · exact LockCallF4.call_step4_def_pin recurseV recurseW recurseM F s0.2.2 o
      (fun h => GlueF4.VSteps4.single h) (fun h => h) (fun h => GlueF4.VSteps4.genv_eq h)
      corrWith_recurse hD hL hH hS hG hGLog hLib hM hCur hos _ _ _ _ _ _ md1 _ hcode hni hf

/-! ## Mutation: the premise `f ∈ defNamesD q` is needed

At `putchar.ll`'s `@main` entry block, whose first instruction is `call i32 @putchar(i32 79)`,
`call_step4_def_pin`'s call-shape premises `hcode` (with `f := @putchar`) and `hni` hold, and
`hf` fails: `@putchar` is declared, not defined. A library call is not a defined call, and its step
(an output event on both sides, not a callee run) is the other leaf's (`PinLibCall4`). -/

/-- **Mutation** (module docstring): at `putchar.ll`'s first call, the code shape and `hni` hold for
`f := @putchar`, and `@putchar ∈ declNamesD`, but `@putchar ∉ defNamesD`, so `call_step4_def_pin`
does not apply. -/
theorem putchar_not_def :
    (∃ (id : instr_id) (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      Equiv.Whole.LibEndsF4Putchar.b0.blk_code =
        ((id, .INSTR_Call (DTYPE_Base (DTYPE_I 32), .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar")))
          args anns obs), md) :: rest') ∧
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar")) : exp dtyp) = none ∧
    Equiv.FragX.nm "putchar" ∈ Equiv.Corr.declNamesD Equiv.Whole.ExamplesRunF4.F4_putcharV ∧
    Equiv.FragX.nm "putchar" ∉ Equiv.Corr.defNamesD Equiv.Whole.ExamplesRunF4.F4_putcharV := by
  refine ⟨?_, by decide +kernel, Equiv.Whole.LibEndsF4Putchar.putchar_decl, by decide +kernel⟩
  obtain ⟨i1, i2, i3, md1, md2, md3, h⟩ := Equiv.Whole.LibEndsF4Putchar.b0_code
  exact ⟨i1, _, [], [], md1, _, h⟩

end Equiv.Whole.LockCallF4Examples
