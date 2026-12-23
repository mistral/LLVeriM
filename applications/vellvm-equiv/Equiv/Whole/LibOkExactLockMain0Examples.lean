import Equiv.Whole.LibOkExactLockMain0
import Equiv.Whole.RelF4MainEntry0AtExamples
import Equiv.Whole.PrefixLockLibIoExamples
import Equiv.Whole.LibOkExactLockGlueExamples

/-!
# Rule 6 for `lockMain0F4'`

`lockMain0F4' hLv` is proved conditional on the open leaves `hLv : PinLeavesF4Stmt` (rule 7: the
hypothesis). Its other premises, `LockMain0F4'Stmt`'s, are met at a real entry:

* `lockMain0F4'_real` (generic over F4 programs with `i32 @main()`): at every oracle `o` with
  `LibOk' m file o`, the real entry of Vellvm's run (`entry_main0_F4`, then `va_ok`) and LLVM2Lean's
  `initModule` state, reached by `reachL_start_main0` at `startL`'s `(f, pure [])`, meet every premise
  of `LockMain0F4'Stmt`. So, given `hLv`, the lock's relation holds at the entry pair and is closed
  under `StepF4'`. The premise derivation is `pinF4_entry0_real`'s.
* **Instance** `putchar_lockMain0F4'`: at the corpus file `data/p3d-programs/F4/putchar.ll` and the
  oracle `o2` (`LibOk'`, not `LibOk`: the environment answers `2`). Its premise lemmas are
  `start_putchar` (`startL` at `@main`) and `libOk'_putchar_o2`.
* **Mutation** `not_libOk'_putchar_oC`: at `oC` (environment answer `3`, `abort`, from the fifth
  answer on) the entry premise `LibOk'` fails at the same program and start, so the lock is not
  claimed there.

Once `pinLeavesF4_of`'s four leaf families are proved, the instance is restated with
`hLv := pinLeavesF4_of …`, unconditionally.
Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.LibOkExactLockMain0Examples

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Equiv.Ops (MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV SegV SegL)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.LibOkExactLockGlue (PinLeavesF4Stmt)
open Equiv.Whole.ExamplesRunF4 (F4_putcharP F4_putcharV F4_putcharM inF4_F4_putchar lower_F4_putchar
  corrP_F4_putchar scalarParams_F4_putchar)
open Equiv.Whole.PrefixLockLibIoExamples (putcharW corrWith_putchar mainDef b0 mainFn mainDef_get hb0)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **`lockMain0F4'` at `@main()`'s real entry**, generic over F4 programs (module docstring):
given the leaves `hLv`, at every `LibOk'` oracle there is a relation holding at the real entry pair
and closed under `StepF4'`. -/
theorem lockMain0F4'_real (hLv : PinLeavesF4Stmt) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF4 p) (hsc : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m) (ws : List FnWit) (hcw : CorrWith ws (Equiv.Corr.lower p) m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hnd : (((Equiv.Corr.lower p).m_declarations ++ (Equiv.Corr.lower p).m_definitions.map df_prototype).map dc_name ++
        (Equiv.Corr.lower p).m_globals.map (·.g_ident)).Nodup)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hmi : mainIdx m = some f) (hfn : m.funcs[f]? = some fn) (hk : m.kernels = [])
    (b0 : block dtyp) (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (file : String) (o : Orc) (ho : LibOk' m file o) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap),
      (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty } =
        .ret [] (.ok (), s1)) ∧
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → GlueF4.StepF4' F m o (Equiv.Corr.lower p) R μ x cv cl := by
  letI : Who := Who.main
  have hd := Equiv.Corr.lower_F4 p hp
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hsc hc
  have hni := HniFX.hni_of_F4 p hp
  have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, s1, hi, hh1, ha1,
      hac1, hAF, hNS, hmem⟩ :=
    GlueF4.entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn hmi hfn hty hk o
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmem σ1 σ2 va hal hst
  have hMLG := EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
    (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hd) o s1 hi mainVaT 1 none
    (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  have hNF : GlueF4.NoFragG s1 :=
    fun b o' q' j as hfr _ _ _ _ => Equiv.Whole.NoFrag4Call.noFrag_of_initModule hM4 hi b o' q' j as hfr
  have hBK := BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0
  -- `initModule` keeps `StG.os` (llvm2lean `IR/Spec/KeepsOs/Fn.lean`, `keepsOs_initModule`), from
  -- `St`'s default unstarted OS state (as `GlueF4.os_initModule_run`)
  have hos1 : s1.os.started = false := by
    rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi]; rfl
  obtain ⟨R, hR0, hRS⟩ := LibOkExactLockMain0.lockMain0F4' hLv _ ws m hcw hd hL df b0 f fn hdf hfn hb0
    hargs hty o F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hos1 hf' hM hAF hNS
    (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG hNF hBK hpadF
    file (pure []) ho (Glue.startL_main0 hmi hfn hty) (GlueF4.reachL_start_main0 hi)
  exact ⟨F, s0, σ2, va, s1, μ0, hi, R, hR0, hRS⟩

/-! ## The instance and the mutation at `putchar.ll` -/

theorem start_putchar : startL F4_putcharM "putchar.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := F4_putcharM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `LibOk'` at `o2` on the corpus file (each `putchar` reads environment answer `2`). -/
theorem libOk'_putchar_o2 : LibOk' F4_putcharM "putchar.ll" LibOkExactF4StmtExamples.o2 :=
  LibOkExact.libOk'_of_checkStart start_putchar 64 (by decide +kernel)

/-- **Mutation**: at `oC` (`abort` from the fifth environment answer on, i.e. at the third
`putchar`), the entry premise `LibOk'` fails at the same program and start. -/
theorem not_libOk'_putchar_oC : ¬ LibOk' F4_putcharM "putchar.ll" LibOkExactLockGlueExamples.oC :=
  LibOkExact.not_libOk'_of_failStart start_putchar 64 (by decide +kernel)

/-- **Instance** at `putchar.ll`'s `@main` (function `0`) and `o2`, given the leaves. -/
theorem putchar_lockMain0F4' (hLv : PinLeavesF4Stmt) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap),
      (haveI : Who := Who.main; (initModule F4_putcharM : M Unit).run LibOkExactF4StmtExamples.o2
        { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 mainDef b0 s0 σ2 va) (entryMainV mainDef b0 s0 σ2 va)
          (GlueF4.entryL4 F4_putcharM LibOkExactF4StmtExamples.o2 0 mainFn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl →
          GlueF4.StepF4' F F4_putcharM LibOkExactF4StmtExamples.o2 F4_putcharV R μ x cv cl := by
  have h := lockMain0F4'_real hLv F4_putcharP F4_putcharM inF4_F4_putchar scalarParams_F4_putchar
    corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0 mainFn
    (by rw [lower_F4_putchar]; exact mainDef_get)
    (by rw [lower_F4_putchar]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rw [lower_F4_putchar]; decide +kernel)
    (by decide +kernel) (by rfl) (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    "putchar.ll" LibOkExactF4StmtExamples.o2 libOk'_putchar_o2
  rw [lower_F4_putchar] at h
  exact h

end Equiv.Whole.LibOkExactLockMain0Examples
