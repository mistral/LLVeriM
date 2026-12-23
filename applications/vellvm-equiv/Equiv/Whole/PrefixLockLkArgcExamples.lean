import Equiv.Whole.PrefixLockLegEntry
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.RelF1ArgcExamples

/-!
# Rule 6 for the argc entry lock: `LockAt` at `i32 @main(i32, ptr)`'s real entry

The argc analogue of `PrefixLockLkExamples.lockAt_main0_real`.

* `lockAt_main_argc_real`: for every F4 program `p` whose `@main` is `i32 @main(i32, ptr)`, Vellvm's
  real entry (`GlueF4.entry_main_argc_F4`, with `argv`'s pointer `(8, [1])`) and LLVM2Lean's real
  `mainSetupL` (file `"todo"`, `initModule` then `argvSetupL`) give `LockAt` at `mainPosArgc`.
  Nothing is assumed beyond `equiv_F4`'s premises: `R_F4X` comes from
  `PrefixLockEntryArgcX.R_F4X_main_argc`, with `hEx` from
  `UBFreeF4ConverseEntry.memF3_init_F4_argc_log4_exact` and `hIU` from `PrefixLockLegEntry.intrUnbound_of_vpre`
  at the same `s0`. Then `UBFreePrefixLockEntryF4.lockAt_main_argc`.
* `mainargs_lockAt_argc`: the instance at corpus `stage0/fidelity/mainargs.ll`
  (`define i32 @main(i32 %argc, ptr %argv)`), at every oracle.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockLkArgcExamples

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit InF4D InF4L VDef)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt)
open LLVM2Lean.IR (Module St Who M FnId Func CallTarget)
open FVM (Orc)

set_option autoImplicit false

/-- **`LockAt` at `i32 @main(i32, ptr)`'s real entry**, generic over F4 programs (module docstring). -/
theorem lockAt_main_argc_real (p : Equiv.Fragment.Prog) (m : Module)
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
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS)
      (pl : LLVM2Lean.IR.Ptr) (s1 : St),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      LockAt (Equiv.Corr.lower p) ws m F s0.2.2 o f
        (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "todo"])
        (mainPosArgc df b0 s0 (Z.ofInt 8, some [N.ofNat 1])) := by
  have hd := Equiv.Corr.lower_F4 p hp
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hsc hc
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  have hna := Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp
  have hnt := Equiv.Whole.GlueF4.globalsNoTail_of_inF4D hd
  obtain ⟨F, fv, pa, s0, h1, hfv, -, hV, -, -, hFT, hLT, hpa, -, -, -, pl, s1, hs1, -, hact, hacts,
      -⟩ :=
    Equiv.Whole.GlueF4.entry_main_argc_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn "todo"
      (by unfold FileOk; decide +kernel) rfl hmi hfn hty hk o
  subst hpa
  have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hV hd
  obtain ⟨μ0, hM3, hpr, hAF, hNS, hPG, hGR, hGL, hsome, hkind, hlive, -, hpad, hpadF, hLogI, hCG, hE⟩ :=
    Equiv.Whole.UBFreeF4ConverseEntry.memF3_init_F4_argc_log4_exact hM hba hV hlow hnp hna hnt f "todo"
      rfl o pl s1 hs1
  have hMLG := Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM hba hV hlow f "todo" rfl o pl s1 hs1
    df b0 (Z.ofInt 8, some [N.ofNat 1])
  have hNFG : Equiv.Whole.GlueF4.NoFragG s1 := by
    obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL hM hs1
    intro b o' q' j as hf g pg hpg hb
    have h2 := hgl g pg hpg
    rw [hb, hfr b o' q' j as hf] at h2
    exact Nat.lt_irrefl _ h2
  have hIU := Equiv.Whole.PrefixLockLegEntry.intrUnbound_of_vpre p m hp hc df hba hnd hmain hn hV
  have hR := Equiv.Whole.PrefixLockEntryArgcX.R_F4X_main_argc (Equiv.Corr.lower p) ws m hcw hL df b0 f fn
    hdf hfn hb0 hlen hty hn o F s0 (Z.ofInt 8, some [N.ofNat 1]) pl s1 μ0 hFT hact hacts hsome hkind hlive
    ⟨_, _, rfl⟩ hM3 hAF hNS (Equiv.Ops.noHeap_mainSetupL_run m hs1) hPG hpad hpr hLT hGR hGL hLogI hMLG
    hCG hNFG (Equiv.Whole.BlockSane4Entry.blockSane4_entry_argc hp hc rfl hs1 μ0) hpadF
    (Equiv.Whole.PrefixLockEntryArgcX.hEx_of_argc_exact hE) hIU
    (Equiv.Whole.GlueF4.os_mainSetupL_run m hs1)
  exact ⟨F, fv, s0, pl, s1, h1, hfv, hs1,
    Equiv.Whole.UBFreePrefixLockEntryF4.lockAt_main_argc (Equiv.Corr.lower p) ws m F s0.2.2 o "todo" df b0
      f fn s0 (Z.ofInt 8, some [N.ofNat 1]) pl s1 μ0 hfn hty hlpa hnr hsp hmem hs1 hact hsome hR⟩

/-! ## The instance at `mainargs.ll` -/

open Equiv.Whole.ExamplesRunF1 (mainargsP lower_mainargs corrP_mainargs)
open Equiv.Whole.RelF1ArgcExamples (mainargsV mainargsM mainargsW corrWith_mainargs argcDef argcDef_get
  argcFn argcFn_get)

theorem inF4_mainargs : Equiv.Fragment.InF4 mainargsP := by decide +kernel
theorem scalarParams_mainargs : Equiv.Corr.scalarParamsD mainargsP = true := by decide +kernel

/-- **Instance.** `LockAt` at `mainargs.ll`'s `i32 @main(i32 %argc, ptr %argv)` entry, at every
oracle. -/
theorem mainargs_lockAt_argc (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (s0 : FusedS)
      (pl : LLVM2Lean.IR.Ptr) (s1 : St) (b0 : block dtyp),
      RM.find (init (df_instrs argcDef)) (ocfg_map (blks (df_instrs argcDef))) = some b0 ∧
      TauTo (Equiv.Whole.runV mainargsP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      lookup_defn fv F = some (denote_function argcDef) ∧
      (Equiv.Sim.L.mainSetupL mainargsM 0 "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      LockAt mainargsV mainargsW mainargsM F s0.2.2 o 0
        (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "todo"])
        (mainPosArgc argcDef b0 s0 (Z.ofInt 8, some [N.ofNat 1])) := by
  obtain ⟨b0, hb0⟩ : ∃ b0, RM.find (init (df_instrs argcDef)) (ocfg_map (blks (df_instrs argcDef))) = some b0 :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have h := lockAt_main_argc_real mainargsP mainargsM inF4_mainargs scalarParams_mainargs corrP_mainargs
    mainargsW (lower_mainargs ▸ corrWith_mainargs) argcDef 0 argcFn (by rw [lower_mainargs]; exact argcDef_get)
    (by rw [lower_mainargs]; exact List.mem_of_getElem? argcDef_get)
    (by rw [lower_mainargs]; decide +kernel) (by decide +kernel) (by rw [lower_mainargs]; decide +kernel)
    (by decide +kernel) argcFn_get (by decide +kernel) b0 hb0 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) o
  rw [lower_mainargs] at h
  obtain ⟨F, fv, s0, pl, s1, h1, h2, h3, h4⟩ := h
  exact ⟨F, fv, s0, pl, s1, b0, hb0, h1, h2, h3, h4⟩

end Equiv.Whole.PrefixLockLkArgcExamples
