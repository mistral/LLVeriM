import Equiv.Whole.UBFreePrefixLockEntryF4
import Equiv.Whole.F4
import Equiv.Whole.FnF4Examples
import Equiv.Whole.RelEntryExamples
import Equiv.Ops.EntryFragHeapF4
import Equiv.Whole.GlueF4fr

/-!
# Rule 6 for layer 4 of the prefix lock: `LockAt` is inhabited

`UBFreePrefixLockProofF4.LockAt` at a Vellvm position `z` is not vacuous at the real start of a
real program.

* `lockAt_main0_real`: for every F4 program `p` with an `i32 @main()` (the left case of
  `entry_of_F4`), Vellvm's real entry (`GlueF4.entry_main0_F4`, then `va_ok`'s varargs alloca) and
  LLVM2Lean's real `initModule` give `LockAt` at `mainPos0`. Nothing is assumed beyond what
  `equiv_F4` (F4.lean:86) assumes: `hEx` comes from `UBFreeF4ConverseEntry.memF3_init_F4_main0_log4_exact`
  and `hIU` from `interpreter_main_entry_F4_pre`'s conjunct (MemInvInitF4V.lean:455), at the same
  `s0` (`GlueF4.vpre_det`). The pair goes through `PrefixLockEntryX.R_F4X_main_entry0`
  and `UBFreePrefixLockEntryF4.lockAt_main0`.
* `recurse_lockAt_main0`: the instance at `recurse.ll`, for every oracle `o`.
* `recurse_not_R_F4X_f`: the same Vellvm entry segment of `@main`, paired with
  LLVM2Lean's entry segment of `@f` (function `0`) instead of `@main`'s, is not in `R_F4X`:
  `HeadF1` reads Vellvm's definition at LLVM2Lean's index, and `@f`'s block map is not `@main`'s.

The position after a call (callers nonempty): `Lk` and `call_step4X`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockLkExamples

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
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt R_F4X)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`LockAt` at `@main()`'s real entry**, generic over F4 programs (module docstring), also exporting
the entry's `VPre` (for `genvInj_of_vpre` at the instance's call). -/
theorem lockAt_main0_realV (p : Equiv.Fragment.Prog) (m : Module)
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
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ1 σ2 : state) (va : ptr),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
          Ret (σ2, ()) ∧
      Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower p) s0 ∧
      LockAt (Equiv.Corr.lower p) ws m F s0.2.2 o f (pure []) (mainPos0 df b0 s0 σ2 va) := by
  letI : Who := Who.main
  have hd := Equiv.Corr.lower_F4 p hp
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hsc hc
  have hni := HniFX.hni_of_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, s1, hi, hh1, ha1,
      hac1, hAF, hNS, hmem⟩ :=
    GlueF4.entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn hmi hfn hty hk o
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hVP hd
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  obtain ⟨μ0, hM3, -, -, hPG, hGR, hGL, hpadF, hLogI, hCG, hEx⟩ :=
    UBFreeF4ConverseEntry.memF3_init_F4_main0_log4_exact hM hba hVP hlow hnp
      (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (GlueF4.globalsNoTail_of_inF4D hd) o s1 hi
      mainVaT 1 none (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
  have hMLG := EntryConjF4.memInLogG_entry_main0L hM hba hVP hlow o s1 hi mainVaT 1 none
    (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  -- `IntrUnbound` at Vellvm's real entry: `interpreter_main_entry_F4_pre`'s conjunct, at the same `s0`
  have hIU : UBFreeF4Converse4.IntrUnbound (Equiv.Corr.lower p) s0.2.2 := by
    have hal' : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
      obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
      exact hr.2.2.2.1
    have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
      fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
    obtain ⟨-, -, s0', -, -, -, -, -, hV', -, -, -, hIU, -⟩ :=
      Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl
        hba hnd hni hal' hv (fun g => Equiv.Ops.GInitF4.iniOf g)
        (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
    rw [GlueF4.vpre_det hVP hV']
    exact hIU
  have hR := PrefixLockEntryX.R_F4X_main_entry0 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty o F s0
    σ2 va f' s1 μ0 hFT ha1 hf' hM3 (RelF4.inF4L_attrs hL hfn) hAF hNS
    (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGR hGL hLogI hMLG hCG
    (fun b o' q' j as hfr _ _ _ _ => Equiv.Whole.NoFrag4Call.noFrag_of_initModule hM hi b o' q' j as hfr)
    (BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0) hpadF hac1
    (fun x mem hlog hg hmeta => hEx x mem hlog hg hmeta) hIU (GlueF4.os_initModule_run m hi)
  exact ⟨F, fv, pa, s0, σ1, σ2, va, h1, hfv, hal, hst, hVP,
    UBFreePrefixLockEntryF4.lockAt_main0 _ ws m F s0.2.2 o df b0 f fn s0 σ2 va s1 μ0 [] hfn hok ha1 hi hR⟩

/-- **`LockAt` at `@main()`'s real entry**, generic over F4 programs (module docstring). -/
theorem lockAt_main0_real (p : Equiv.Fragment.Prog) (m : Module)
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
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ1 σ2 : state) (va : ptr),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
          Ret (σ2, ()) ∧
      LockAt (Equiv.Corr.lower p) ws m F s0.2.2 o f (pure []) (mainPos0 df b0 s0 σ2 va) := by
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, h1, h2, h3, h4, -, h5⟩ := lockAt_main0_realV p m hp hsc hc ws hcw df f fn
    hdf hmain hnd hn hba hmi hfn hk b0 hb0 hargs hty hok o
  exact ⟨F, fv, pa, s0, σ1, σ2, va, h1, h2, h3, h4, h5⟩

/-! ## The instance at `recurse.ll` -/

open Equiv.Corr.Examples (recurseV recurseM)
open Equiv.Corr.FragmentExamples (recurseP lower_recurse corrP_recurse)
open Equiv.Whole.RelEntryExamples (recurseW corrWith_recurse)

theorem defs_length : recurseV.m_definitions.length = 2 := by decide +kernel
theorem funcs_size : recurseM.funcs.size = 2 := by decide +kernel

/-- Vellvm's `@main` (definition `1`). -/
def mainDef : VDef := recurseV.m_definitions[1]'(by rw [defs_length]; decide)
/-- LLVM2Lean's `@main` (function `1`). -/
def mainFn : Func := recurseM.funcs[1]'(by rw [funcs_size]; decide)

theorem mainDef_get : recurseV.m_definitions[1]? = some mainDef := List.getElem?_eq_getElem _
theorem mainFn_get : recurseM.funcs[1]? = some mainFn := Array.getElem?_eq_getElem _

/-- **Instance.** `LockAt` at `recurse.ll`'s `@main` entry, at every oracle. -/
theorem recurse_lockAt_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ1 σ2 : state) (va : ptr) (b0 : block dtyp),
      RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 ∧
      TauTo (Equiv.Whole.runV recurseP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function mainDef) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
          Ret (σ2, ()) ∧
      LockAt recurseV recurseW recurseM F s0.2.2 o 1 (pure []) (mainPos0 mainDef b0 s0 σ2 va) := by
  have hp := FnF4Examples.inF4_recurse
  obtain ⟨b0, hb0⟩ : ∃ b0, RM.find (init (df_instrs mainDef)) (ocfg_map (blks (df_instrs mainDef))) = some b0 :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have h := lockAt_main0_real recurseP recurseM hp FnF4Examples.scalarParams_recurse corrP_recurse recurseW
    (lower_recurse ▸ corrWith_recurse) mainDef 1 mainFn (by rw [lower_recurse]; exact mainDef_get)
    (by rw [lower_recurse]; exact List.mem_of_getElem? mainDef_get)
    (by rw [lower_recurse]; decide +kernel) (by decide +kernel) (by rw [lower_recurse]; decide +kernel)
    (by decide +kernel) mainFn_get (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) o
  rw [lower_recurse] at h
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, h1, h2, h3, h4, h5⟩ := h
  exact ⟨F, fv, pa, s0, σ1, σ2, va, b0, hb0, h1, h2, h3, h4, h5⟩

/-! ## Mutation -/

open Equiv.Whole.RelEntryExamples (fFn fDef fFn_get fDef_get)

/-- `@main` and `@f` have different block maps (`@f` has a block `z`). -/
theorem bmap_ne : ocfg_map (blks (df_instrs mainDef)) ≠ ocfg_map (blks (df_instrs fDef)) := by
  intro h
  have := congrArg (fun r => (RM.find (Name (string.ofString "z")) r).isSome) h
  revert this; decide +kernel

/-- **Mutation.** `@main`'s Vellvm entry segment against LLVM2Lean's `@f` entry: not in `R_F4X`. -/
theorem recurse_not_R_F4X_f (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (o : Orc) (μ : MemMap) (b0 : block dtyp) (s0 : FusedS) (σ2 : state) (va : ptr) (s1 : St) (n : Nat) :
    ¬ R_F4X recurseV recurseW recurseM F genv o μ (mainPos0 mainDef b0 s0 σ2 va)
      (entryMainV mainDef b0 s0 σ2 va) (GlueF4.entryL4 recurseM o 0 fFn [] s1 n) := by
  rintro ⟨-, d, w, ⟨-, hd, -, -, hb, -⟩, -⟩
  have hd' : recurseV.m_definitions[0]? = some d := hd
  rw [fDef_get] at hd'; cases hd'
  exact bmap_ne hb

end Equiv.Whole.PrefixLockLkExamples
