import Equiv.Whole.RelF4MainEntry0At
import Equiv.Whole.LibOkExactF4Asm
import Equiv.Whole.PrefixLockLkPostCall

/-!
# Rule 6 for `RelF4MainEntry0At`

The premises of `R_F4_main_entry0_at` and
`pinF4_entry0` are met at a real entry pair.

* `pinF4_entry0_real` (generic over F4 programs with `i32 @main()`): at every oracle `o`, the real
  entry of Vellvm's run (`entry_main0_F4`, then `va_ok`'s `alloca`/`store`) and LLVM2Lean's
  `initModule` state `s1`, reached by `reachL_start_main0` (start `(f, pure [])`), meet every premise
  of `R_F4_main_entry0_at` and of `pinF4_entry0`. So `R_F4_main_entry0_at`'s conclusion (the pinned
  `AtBlockF4At` at block 0, `#[]`, `enterSt …`) and `R_F4 ∧ PinF4 … f (pure [])` hold at
  `(mainPos0, entryMainV, entryL4 … [] s1 n)`. The derivation of
  the premises is `GlueF4.e1ok'_main0_F4_key`'s (LibOkExactF4Asm).
* `recurse_pinF4_entry0`: the instance at `recurse.ll` (`@main` is function `1`), for every oracle.

Nothing is assumed beyond the corpus facts, which are checked by `decide +kernel`.
Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.RelF4MainEntry0AtExamples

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
open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF4 (R_F4)
open Equiv.Whole.LibOkExactF4Stmt (PinF4 AtBlockF4At)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.PrefixLockLkExamples (mainDef mainFn mainDef_get mainFn_get)
open Equiv.Corr.Examples (recurseV recurseM)
open Equiv.Corr.FragmentExamples (recurseP lower_recurse corrP_recurse)
open Equiv.Whole.RelEntryExamples (recurseW corrWith_recurse)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- **`pinF4_entry0` at `@main()`'s real entry**, generic over F4 programs (module docstring). -/
theorem pinF4_entry0_real (p : Equiv.Fragment.Prog) (m : Module)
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
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat),
      (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty } =
        .ret [] (.ok (), s1)) ∧
      (∃ (n' : Nat) (d : VDef) (w : FnWit) (b : Block),
        HeadF1 (Equiv.Corr.lower p) ws m F s0.2.2 w d (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n') ∧
        fn.blocks[0]? = some b ∧
        AtBlockF4At (Equiv.Corr.lower p) μ0 m o s0.2.2 w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (entryMainV df b0 s0 σ2 va)
          (GlueF4.entryL4 m o f fn [] s1 n')
          (RelF4.InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n'))
          (some (mainPos0 df b0 s0 σ2 va)) 0 b ([] : List Val).toArray
          (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        R_F4 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (GlueF4.entryL4 m o f fn [] s1 n')) ∧
      R_F4 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
        (GlueF4.entryL4 m o f fn [] s1 n) ∧
      PinF4 (Equiv.Corr.lower p) ws m F s0.2.2 o f (pure []) μ0 (mainPos0 df b0 s0 σ2 va)
        (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n) := by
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
  -- `initModule` keeps `StG.os` (llvm2lean `IR/Spec/KeepsOs/Fn.lean:932`) from `os := .init {}`
  have hos : s1.os.started = false := by
    rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi]; rfl
  have hAt := RelF4.R_F4_main_entry0_at _ ws m hcw hd (Equiv.Corr.inF4aL_of_inF4L hL) df b0 f fn hdf hfn hb0
    hargs hty o F s0 σ2 va f' s1 μ0 hFT ha1 hf' hM (RelF4.inF4L_attrs_a (Equiv.Corr.inF4aL_of_inF4L hL) hfn)
    hAF hNS (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG hNF hBK hpadF hac1 hos
  obtain ⟨n, hR, hPin⟩ :=
    LibOkExactF4Entry.pinF4_entry0 _ ws m hcw hd (Equiv.Corr.inF4aL_of_inF4L hL) df b0 f fn hdf hfn hb0
      hargs hty o F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hos hf' hM hAF hNS
      (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG
      hNF hBK hpadF f (pure [])
      (GlueF4.reachL_start_main0 hi)
  exact ⟨F, s0, σ2, va, s1, μ0, n, hi, hAt, hR, hPin⟩

/-! ## The instance at `recurse.ll` -/

/-- **Instance** at `recurse.ll`'s `@main` (function `1`), at every oracle. -/
theorem recurse_pinF4_entry0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS) (σ2 : state) (va : ptr)
      (s1 : St) (μ0 : MemMap) (n : Nat),
      (haveI : Who := Who.main; (initModule recurseM : M Unit).run o { mem := Mem.empty } =
        .ret [] (.ok (), s1)) ∧
      (∃ (n' : Nat) (d : VDef) (w : FnWit) (b : Block),
        HeadF1 recurseV recurseW recurseM F s0.2.2 w d (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va) (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n') ∧
        mainFn.blocks[0]? = some b ∧
        AtBlockF4At recurseV μ0 recurseM o s0.2.2 w d (Equiv.Corr.deadF4 recurseV d) (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
          (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n')
          (RelF4.InvF4 μ0 (Equiv.Corr.argvOf d) (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va) (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n'))
          (some (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)) 0 b ([] : List Val).toArray
          (haveI : Who := Who.main; enterSt {} 1 (mainFn.attrs.meet {}) s1) ∧
        R_F4 recurseV recurseW recurseM F s0.2.2 o μ0 (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va) (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
          (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n')) ∧
      R_F4 recurseV recurseW recurseM F s0.2.2 o μ0
        (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n) ∧
      PinF4 recurseV recurseW recurseM F s0.2.2 o 1 (pure []) μ0
        (mainPos0 mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (entryMainV mainDef Equiv.Whole.ExamplesRunF1Recurse.mb0 s0 σ2 va)
        (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n) := by
  have hb0 : RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) =
      some Equiv.Whole.ExamplesRunF1Recurse.mb0 := by
    rw [Equiv.Whole.PrefixLockLkPostCall.mainDef_eq, Equiv.Whole.ExamplesRunF1Recurse.mfacts.1]
    exact Equiv.Whole.ExamplesRunF1Recurse.mfacts.2.1
  have h := pinF4_entry0_real recurseP recurseM FnF4Examples.inF4_recurse
    FnF4Examples.scalarParams_recurse corrP_recurse recurseW
    (lower_recurse ▸ corrWith_recurse) mainDef 1 mainFn (by rw [lower_recurse]; exact mainDef_get)
    (by rw [lower_recurse]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_recurse]; decide +kernel) (by decide +kernel) (by rw [lower_recurse]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) _ hb0 (by decide +kernel) (by decide +kernel) o
  rw [lower_recurse] at h
  exact h

/-! ## Mutations

The pinned witnesses are not free: `PinF4` and the pinned `AtBlockF4At` fail at a wrong function or
a wrong block of the same reached configuration. -/

open Equiv.Whole.RelEntryExamples (fFn fDef fFn_get fDef_get)

/-- **Mutation (wrong function).** `@main`'s Vellvm entry segment against LLVM2Lean's `@f` entry
(`entryL4 … 0 fFn …`, function `0`): `PinF4` fails for every start `fL argsL`, every oracle and
every state, because `HeadF1` ties `cv.bmap` to definition `0` (`@f`) and `@f`'s block map is not
`@main`'s (`PrefixLockLkExamples.bmap_ne`). -/
theorem recurse_not_pinF4_f (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (o : Orc) (fL : FnId) (argsL : M (List Val)) (μ : MemMap) (b0 : block dtyp) (s0 : FusedS)
    (σ2 : state) (va : ptr) (s1 : St) (n : Nat) :
    ¬ PinF4 recurseV recurseW recurseM F genv o fL argsL μ (mainPos0 mainDef b0 s0 σ2 va)
      (entryMainV mainDef b0 s0 σ2 va) (GlueF4.entryL4 recurseM o 0 fFn [] s1 n) := by
  rintro ⟨d, w, ⟨-, hd, -, -, hb, -⟩, -⟩
  have hd' : recurseV.m_definitions[0]? = some d := hd
  rw [fDef_get] at hd'; cases hd'
  exact Equiv.Whole.PrefixLockLkExamples.bmap_ne hb

/-- `@main` of `recurse.ll` has one block. -/
theorem mainFn_blocks_one : mainFn.blocks[1]? = none := by decide +kernel

/-- **Mutation (wrong block).** The pinned `AtBlockF4At` of `R_F4_main_entry0_at` at `@main`'s
entry fails at label `1` in place of `0`, at every other witness: `@main` has no block `1`. -/
theorem recurse_not_atBlockF4At_one (μ : MemMap) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef)
    (dead : List local_id) (b0 : block dtyp) (s0 : FusedS) (σ2 : state) (va : ptr) (s1 : St) (n : Nat)
    (inv : Env → Mem → Prop) (x? : Option VPos) (b : Block) (ρ : Env) (s : St) :
    ¬ AtBlockF4At recurseV μ recurseM o genv w d dead (entryMainV mainDef b0 s0 σ2 va)
      (GlueF4.entryL4 recurseM o 1 mainFn [] s1 n) inv x? 1 b ρ s := by
  rintro ⟨-, -, -, hb, -⟩
  have hb' : mainFn.blocks[1]? = some b := hb
  rw [mainFn_blocks_one] at hb'; cases hb'

end Equiv.Whole.RelF4MainEntry0AtExamples
