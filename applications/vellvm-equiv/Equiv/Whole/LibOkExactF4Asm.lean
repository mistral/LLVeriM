import Equiv.Whole.LibOkExactF4Stmt
import Equiv.Whole.F4

/-!
# `equiv_F4` at `LibOk'`: the assembly

`GlueF4E1ok`'s `e1ok_main0_F4_key` / `e1ok_main_argc_F4_key`, copied at `LibOk'`: the lock premise
takes `LibOk' m file o` and the start configuration reached (`ReachL`, from `initModule`'s /
`mainSetupL`'s run) instead of `∀ n, o.int n ≠ 1`, and steps by `StepF4'`; the divergence case uses
`NoEndF4'Stmt` instead of `noEndF4_div … (libOk_not_excusedL4 ho)`. Everything else is verbatim.
`LibOkExactF4Stmt.assemblyF4'` (below) proves `AssemblyF4'Stmt` from them, as `equiv_F4` from the
`e1ok_*` theorems.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.GlueF3 (RunHypF3 memAfter mainPos0 mainPosArgc ArgcFileOk StepF3G PadG)

namespace Equiv.Whole.GlueF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller LogE VPos VStep VSteps RunsTo EvalTo SegAt
  VMainEntry ptrOf)
open Equiv.Whole.LibOkExactF4Stmt (LockMain0F4'Stmt LockMainArgcF4'Stmt AssemblyF4'Stmt)

/-- The start configuration of `i32 main()`'s run is reached: `mainSetupG`'s run is `initModule`'s,
then the call. -/
theorem reachL_start_main0 {m : Module} {f : FnId} {o : Orc} {s1 : St}
    (hi : (haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1))) :
    ReachL m f (pure []) o (.call ⟨.fn f, [], [], {}⟩ rootStack, s1) := by
  refine .start (l := []) ?_
  letI : Who := Who.main
  unfold Equiv.Whole.mainSetupG
  rw [SemM.run_bind, show St.init = ({ mem := Mem.empty } : St) from rfl, hi]
  rfl

open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part of `e1ok_main0_F4`**: at every `LibOk` oracle,
Vellvm's run of `p` shows an observation agreeing with LLVM2Lean's run. Closure uses the F4 entry
(`interpreter_main_entry_F4` and `initModule` with globals feeding `hlock`), `EndsF4`/`NoEndF4`
(F3's `EndsF3`/`NoEndF3` with `LibStep`'s output, `ExcusedV4` refuted by
`runHypF4_not_excused`, `ExcusedL4` by `libOk_not_excusedL4`) and `Equiv.Sim.OutDiv`
(divergence with output). -/
theorem e1ok'_main0_F4_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4D q)
    (hC : Equiv.Corr.Corr q m) (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hk : m.kernels = [])
    (hrun : RunHypF4 p)
    (hNE : NoEndF4'Stmt)
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlobalsLogInv μ0 q s0.2.2 s1.mem →
      MemInLogG q (mainPos0 df b0 s0 σ2 va) → ConstGlobals μ0 q s0.2.2 s1.mem → NoFragG s1 →
      Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      LibOk' m file o → ReachL m f (pure []) o (.call ⟨.fn f, [], [], {}⟩ rootStack, s1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4' F m o q R μ x cv cl) :
    ∀ o, LibOk' m file o → ∃ oV, ObsV (runV p) oV ∧
      Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
  intro o ho
  letI : Who := Who.main
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, s1, hi, hh1, ha1, hac1, hAF, hNS, hmem⟩ :=
    entry_main0_F4 p m q df hq hD hC hp hc hmain hn hba hni hnd f fn hmi hf hty hk o
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmem σ1 σ2 va hal hst
  have hMLG : MemInLogG q (mainPos0 df b0 s0 σ2 va) := by
    subst hq
    have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
    exact Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
      (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hD) o s1 hi mainVaT 1 none
      (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  -- Four lock premises at `i32 @main()`'s entry, at
  -- `entry_main0_F4`'s `μ0`: `GlobalsLogInv`/`ConstGlobals` (`entry_main0_F4`, by
  -- `EntryLogF4.memF3_init_F4_main0_log4`), `MemInLogG` (`EntryConjF4`), `BlockSane4` for
  -- every map (`BlockSane4Entry`).
  have hEnt : GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ MemInLogG q (mainPos0 df b0 s0 σ2 va) ∧
      ConstGlobals μ0 q s0.2.2 s1.mem ∧ Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem :=
    ⟨hLogI, hMLG, hCG, Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0⟩
  have hRL : ReachL m f (pure []) o (.call ⟨.fn f, [], [], {}⟩ rootStack, s1) := reachL_start_main0 hi
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ :=
    hlock o F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1
      (by rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi]; rfl) hf' hM hAF hNS
      (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hEnt.1 hEnt.2.1 hEnt.2.2.1
      (fun b o' q' j as hfr g pg hpg hb => Equiv.Whole.NoFrag4Call.noFrag_of_initModule
        (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hi b o' q' j as hfr)
      hEnt.2.2.2 hpadF ho hRL
  let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
  have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa)
    σ1 σ2 va hcc hpa hcomb hal hst Ret
  let cvM := entryMainV df b0 s0 σ2 va
  let x0 := mainPos0 df b0 s0 σ2 va
  let clM := entryL4 m o f fn [] s1 n0
  have hReach : Reach4 p F x0 := by
    refine ⟨fv, mainArgs pa, s0, x0, h1, ?_, .refl _, by rw [hq]; exact .inr ⟨hpin4, hVP⟩, by rw [hq]; exact hgenv,
      ⟨pa, rfl⟩, by rw [hq]; exact ⟨hVP, hFT, hLT, by rw [hpa8]⟩⟩
    rw [hq]
    exact ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal, hst, rfl⟩
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  have h1' := h1
  rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1'
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1'
  have h0 : TauTo (Equiv.Whole.runV p) (ITree.bind (tv F cvM K) mainK) := by
    refine (h1'.trans hK).trans (.of_eq ?_)
    simp only [r0, bindRunner, VRunner, tv, cvM, entryMainV, Equiv.Whole.GlueF1.cfg_eq,
      Equiv.Whole.GlueF1.ocfg_some_eq _ _ _ _ _ hb0, bind_bind]
    rfl
  have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [ha1])
  have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 = restL m o clM :=
    (Equiv.Whole.GlueF1.callL_eq m o n0 hf (Equiv.Sim.L.entryOKa_of_entryOK hok) hnr).trans
      (restL_entryL4 m o f fn [] s1 n0).symm
  rw [Glue.runL_nil]
  by_cases hE : ∃ res, EndsF4 q F m o μ0 x0 cvM clM res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF4.sem hE
      refine ⟨.fin wo (.ret v), ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK) (.fin {} (.ret v)) := by
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
            interp_ret, interp_state_ret, ObsV_Ret, and_self]
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
        rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
        simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hL, hEv⟩ := EndsF4.sem hE
      refine ⟨.fin wo .ub, ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · rw [Glue.runAt_of_call_err hi (hcall.trans hL)]
        simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree, and_self]
  · let P := Reach4 p F
    have hPs : ∀ {a b}, P a → VSteps4 q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
    have hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv :=
      fun cv ha hx => runHypF4_not_excused hrun ha (hq ▸ hx)
    have hN0 : NoEndF4 q F m o R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
    obtain ⟨d, hd, hdok, hdV⟩ := hNE hRs hPs hPx hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', ?_⟩
    rw [runAt_of_call_divS hi (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩


open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part of `e1ok_main_argc_F4`**: at every `LibOk` oracle,
Vellvm's run of `p` shows an observation agreeing with LLVM2Lean's run. Closure uses the F4 entry
(`interpreter_main_entry_F4` and `initModule` with globals feeding `hlock`), `EndsF4`/`NoEndF4`
(F3's `EndsF3`/`NoEndF3` with `LibStep`'s output, `ExcusedV4` refuted by
`runHypF4_not_excused`, `ExcusedL4` by `libOk_not_excusedL4`) and `Equiv.Sim.OutDiv`
(divergence with output). -/
theorem e1ok'_main_argc_F4_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4D q)
    (hC : Equiv.Corr.Corr q m) (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hfile : FileOk file) (hargv : file = "todo")
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hk : m.kernels = [])
    (hrun : RunHypF4 p)
    (hNE : NoEndF4'Stmt)
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlobalsLogInv μ0 q s0.2.2 s1.mem →
      MemInLogG q (mainPosArgc df b0 s0 pv) → ConstGlobals μ0 q s0.2.2 s1.mem → NoFragG s1 →
      Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      LibOk' m file o → ReachL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o
        (.call ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ rootStack, s1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4' F m o q R μ x cv cl) :
    ∀ o, LibOk' m file o → ∃ oV, ObsV (runV p) oV ∧
      Agree (RetRel ι) oV (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := by
  intro o ho
  letI : Who := Who.main
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, hpp, pl, s1, hs1, hh1, ha1, hac1, hm1,
    hkind, hlive, htg, hAF, hNS, μ0, hM, hPG, hpad, hpr, hGI, hGL, hpadF, hLogI, hCG⟩ :=
    entry_main_argc_F4 p m q df hq hD hC hp hc hmain hn hba hni hnd f fn file hfile hargv hmi hf hty hk o
  have hMLG : MemInLogG q (mainPosArgc df b0 s0 pa) := by
    subst hq
    have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
    exact Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM4 hba hVP
      (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hD) f file hargv o pl s1 hs1 df b0 pa
  -- Four lock premises at `i32 @main(i32, ptr)`'s entry, as in
  -- `e1ok_main0_F4_key` (`_argc` forms; `BlockSane4Entry.blockSane4_entry_argc`).
  have hEnt : GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ MemInLogG q (mainPosArgc df b0 s0 pa) ∧
      ConstGlobals μ0 q s0.2.2 s1.mem ∧ Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem :=
    ⟨hLogI, hMLG, hCG, Equiv.Whole.BlockSane4Entry.blockSane4_entry_argc hp hc hargv hs1 μ0⟩
  have hRL : ReachL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o (.call ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ rootStack, s1) :=
    .start hs1
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock o F s0 pa pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1
    (RelF4.os_of_run (by
      unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL
      keepsOs
      exact keepsOs_initModule m : FVM.Fixes StG.os (Equiv.Sim.L.mainSetupL m f file : M CallTarget))
      hs1 rfl) hm1 hkind hlive hpp htg
    hM hAF hNS (Equiv.Ops.noHeap_mainSetupL_run m hs1) hPG hpad hpr hLT hGI hGL hEnt.1 hEnt.2.1 hEnt.2.2.1
    (by
      subst hargv
      obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL
        (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hs1
      intro b o' q' j as hf g pg hpg hb
      have h2 := hgl g pg hpg
      rw [hb, hfr b o' q' j as hf] at h2
      exact Nat.lt_irrefl _ h2)
    hEnt.2.2.2 hpadF ho hRL
  let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
  let x0 := mainPosArgc df b0 s0 pa
  let clM := entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have hReach : Reach4 p F x0 := by
    refine ⟨fv, mainArgs pa, s0, x0, h1, ?_, .refl _, by rw [hq]; exact .inr ⟨hpin4, hVP⟩, by rw [hq]; exact hgenv,
      ⟨pa, rfl⟩, by rw [hq]; exact ⟨hVP, hFT, hLT, by rw [hpa8]⟩⟩
    rw [hq]; exact Equiv.Whole.GlueF3.vMainEntry_argc q F fv s0 pa df b0 hmain hn hfv hb0 hlen
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  have h1' := h1
  rw [he] at h1'
  have h0 : TauTo (Equiv.Whole.runV p) (ITree.bind (tv F cvM K) mainK) :=
    h1'.trans (TauTo.bind_left (callee_enter F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) s0
      df b0 hfv hchk hcc hpa (by simp [mainArgs, hlen]) hb0 Ret) mainK)
  have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
      restL m o clM :=
    ((Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
      (runBM_run_eq m o f fn _ _)).trans (restL_entryL4 m o f fn _ s1 n0).symm
  rw [Glue.runL_argv]
  by_cases hE : ∃ res, EndsF4 q F m o μ0 x0 cvM clM res
  · obtain ⟨res, hE⟩ := hE
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF4.sem hE
      refine ⟨.fin wo (.ret v), ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK) (.fin {} (.ret v)) := by
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
            interp_ret, interp_state_ret, ObsV_Ret, and_self]
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
        rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hL, hEv⟩ := EndsF4.sem hE
      refine ⟨.fin wo .ub, ?_, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · rw [Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
  · let P := Reach4 p F
    have hPs : ∀ {a b}, P a → VSteps4 q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
    have hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv :=
      fun cv ha hx => runHypF4_not_excused hrun ha (hq ▸ hx)
    have hN0 : NoEndF4 q F m o R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
    obtain ⟨d, hd, hdok, hdV⟩ := hNE hRs hPs hPx hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', ?_⟩
    rw [runMainL_of_call_divS hs1 (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩


end Equiv.Whole.GlueF4

namespace Equiv.Whole.LibOkExactF4Stmt
open Equiv.Whole
open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP InF4L)
open LLVM2Lean.IR FVM Equiv.Whole.Glue

/-- **(f) The assembly**, proved: `equiv_F4`'s proof (`Whole/F4.lean`) with `e1ok'_main0_F4_key`
/ `e1ok'_main_argc_F4_key` and the `LibOk'` locks. The observation is the one at `Orc.zero`
(`LibOk`, so `LibOk'`), unique (`ObsV.unique`). -/
theorem assemblyF4' : AssemblyF4'Stmt := by
  intro hNE hL0 hLA ι p m file hp hi hc hf hav hrun
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := Equiv.Whole.entry_of_F4 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F4 p hp
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · have key := GlueF4.e1ok'_main0_F4_key ι p m file _ df b0 rfl hd hc.1 hp hc hmain hn hba hni hnd
      hcc hra hpa hfa hargs hb0 f fn hmi hfn hty hok hk hrun hNE
      (fun o F s0 σ2 va f' s1 μ0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
          h20 h21 h22 ho hRL =>
        hL0 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty o F s0 σ2 va f' s1 μ0 h1 h2 h3 h4 h5
          h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 file (pure []) ho
          (Glue.startL_main0 hmi hfn hty) hRL)
    obtain ⟨oV, hV, -⟩ := key Orc.zero (libOk_libOk' (libOk_zero m file))
    refine ⟨f, _, Glue.startL_main0 hmi hfn hty, oV, hV, fun o ho => ?_⟩
    obtain ⟨oV', hV', hA⟩ := key o ho
    rwa [ObsV.unique hV hV']
  · have key := GlueF4.e1ok'_main_argc_F4_key ι p m file _ df b0 rfl hd hc.1 hp hc hmain hn hba
      hni hnd hcc hra hpa hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem
      hk hrun hNE
      (fun o F s0 pv pl s1 μ0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
          h20 h21 h22 h23 h24 h25 h26 h27 h28 ho hRL =>
        hLA _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn o F s0 pv pl s1 μ0 h1 h2 h3 h4 h5
          h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 file
          _ ho (Glue.startL_argv hmi hfn hty) hRL)
    obtain ⟨oV, hV, -⟩ := key Orc.zero (libOk_libOk' (libOk_zero m file))
    refine ⟨f, _, Glue.startL_argv hmi hfn hty, oV, hV, fun o ho => ?_⟩
    obtain ⟨oV', hV', hA⟩ := key o ho
    rwa [ObsV.unique hV hV']

end Equiv.Whole.LibOkExactF4Stmt
