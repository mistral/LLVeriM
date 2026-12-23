import Equiv.Whole.EndsF5
import Equiv.Whole.ReadsOkF5
import Equiv.Whole.EntryF5
import Equiv.Whole.LockF5
import Equiv.Whole.F5
import Equiv.Whole.ExamplesRunF5F6
import Equiv.Ops.MemInvInitF4Examples2
import LLVM2Lean.IR.Concurrency.Bind.TicksSem

/-!
# `equiv_F5`, F5's headline (E3)

F5's glue: `GlueF4E1ok`'s `e1ok_main0_F4_key` / `e1ok_main_argc_F4_key` and `F4.equiv_F4`'s assembly,
restated at E3 over F5's relation and step (`GlueF5Step.R_F5 … RqF5`, `StepF5 … RqF5`) with the
witness oracle `GlueF5Step.oracleF5`.

**The witness oracle.** `equiv_F5_stmt` is E3: the oracle `o` is chosen after Vellvm's
observation `oV`. The proof runs the entry (`EntryF5.entry_main0_F5` / `entry_main_argc_F5`) at
`Orc.zero` and takes `F`, `x0` (`@main`'s entry position, `mainPos0` / `mainPosArgc`) and LLVM2Lean's
state `s1` after `initModule` / `mainSetupL`. It then sets `k0 := tick s1 .int` (the internal reads
of the setup: one per global, function, declaration and block address, plus `argv`'s two blocks)
and `o := oracleF5 q F RqF5 x0 k0`:

* below `k0`, `o` answers as `Orc.zero` (`oracleF5_spec`'s first conjunct), and its environment
  answers are `Orc.zero`'s, so the setup runs at `o` exactly as at `Orc.zero`, to the same `s1`
  (`initModule_splice`, `mainSetupL_splice`: the setup reads its oracle only at its counters,
  FVM's `TickRead`, `initModule_tickRead`);
* from `k0` on, `o` answers the requests of F5's pinned run from `x0` (`oracleF5_spec`'s second
  conjunct), which is the lock's counter premise `hOF` (`LockF5.lock_main0_F5`);
* `o` is `LibOk` because F5's requests along the run from `x0` are well formed
  (`ReadsOkF5.readsOk_F5` at `Reach4 p F x0`, `oracleF5_spec`'s third conjunct). `LibOk` gives the
  lock's `(∀ n, o.int n ≠ 1)` and refutes LLVM2Lean's excused segments
  (`GlueF4.libOk_not_excusedL4`).

The rest is F4's: an ending pair gives the return or UB on both sides (`EndsF5.sem`), and a pair that
never ends diverges on both sides with the same output (`EndsF5.G3.noEndF5_div`, with `hPs` along
`S5s` by `S5s.vsteps4` and `Reach4.steps`, and `hPx` from `RunHypF4` by
`GlueF4.runHypF4_not_excused`, since an `ExcusedV5` segment is an `ExcusedV4` one).

* `initModule_splice`, `mainSetupL_splice`: the setup at the splice of `o0` at its end counter.
* `e3_main0_F5_key`, `e3_main_argc_F5_key`: the observation part, from a lock in `LockF5`'s shape.
* `e3_main0_F5`, `e3_main_argc_F5`: E3 for each shape of `@main`.
* `equiv_F5 : equiv_F5_stmt`: the headline, assembled as `equiv_F4` (`EntryF5.entry_of_F5`,
  `Corr.lower_F5`, `Corr.inF5L_of_corrP`, `HniFX.hni_of_F5`, `LockF5.lock_main0_F5` /
  `lock_main_argc_F5`). It is stated as `theorem equiv_F5 : equiv_F5_stmt`.

`equiv_F5` is E3, which says less than `equiv_F4`'s `E1ok` on the F4 programs inside F5;
`equiv_F4` stays the F4 headline.

Rule 6: the splice on a real module (`MemInvInitF4Examples2.mA`, five setup reads) is the
instance at its end counter `5` and a mutation at `3`; the headline's corpus instances are
`ExamplesRunF5F6.agree_*` at `h := equiv_F5`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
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
open Equiv.Ops (MemF3)
open Equiv.Whole.GlueF1 (SegV SegL entryV FunTable entryMainV)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc ArgcFileOk PadG)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable RunHypF4 Reach4)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.RelF5 (S5 OracleFrom)
open Equiv.Whole.GlueF5Step (StepF5 oracleSplice oracleF5)
open Equiv.Whole.RqF5 (RqF5)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.GlueF5E3

/-! ## The setup at the witness oracle -/

/-- **`initModule` at a splice**: a run of `initModule` at `o0` from the empty state, ending in
`s1`, is the same run at `oracleSplice o0 (tick s1 .int) o'` for any `o'`: the splice agrees with
`o0` on the internal reads `[0, tick s1 .int)` and on every environment read, and `initModule`
reads its oracle only at its counters (`LLVM2Lean.IR.initModule_tickRead`). -/
theorem initModule_splice (m : Module) {o0 o' : Orc} {l : List Event} {s1 : St}
    (hi : (haveI : Who := Who.main; (initModule m : M Unit)).run o0 { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    (haveI : Who := Who.main; (initModule m : M Unit)).run
      (oracleSplice o0 (FVM.HasTicks.tick s1 .int) o') { mem := Mem.empty } = .ret l (.ok (), s1) := by
  haveI : Who := Who.main
  refine ((initModule_tickRead (H := Mem) m) _ o0 l _ s1 hi).2 _ ?_
  intro kd n _ hn
  cases kd with
  | int => simp [oracleSplice, Orc.get, show n < FVM.HasTicks.tick s1 .int from hn]
  | env => rfl

/-- **`mainSetupL` at a splice** (`initModule_splice` for `i32 @main(i32, ptr)`'s setup, which also
allocates `argv`; `mainSetupL` reads its oracle only at its counters). -/
theorem mainSetupL_splice (m : Module) (f : FnId) (file : String) {o0 o' : Orc} {l : List Event}
    {c : CallTarget} {s1 : St}
    (hs : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o0 St.init = .ret l (.ok c, s1)) :
    (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run
      (oracleSplice o0 (FVM.HasTicks.tick s1 .int) o') St.init = .ret l (.ok c, s1) := by
  have ht : TickRead (Equiv.Sim.L.mainSetupL m f file : M CallTarget) := by
    intro s; unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL; tick_read
    all_goals first | exact liftMem_tickRead _ _ | exact memWrite_tickRead _ _
  refine (ht _ o0 l _ s1 hs).2 _ ?_
  intro kd n _ hn
  cases kd with
  | int => simp [oracleSplice, Orc.get, show n < FVM.HasTicks.tick s1 .int from hn]
  | env => rfl

/-- **`mainSetupL` keeps the OS state** (`RelF6EntryProof.keepsOs_mainSetupL`'s proof: `initModule`,
llvm2lean `IR/Spec/KeepsOs/Fn.lean:932`, then `argvSetupL`'s allocations and writes). With
`RelF4.os_of_run` it gives the lock's `s1.os.started = false` from `St.init`. -/
theorem keepsOsMainSetupL (m : Module) (f : FnId) (file : String) :
    FVM.Fixes StG.os (Equiv.Sim.L.mainSetupL m f file : M CallTarget) := by
  unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL
  keepsOs
  exact keepsOs_initModule m

/-! ## The observation part -/

open Equiv.Whole.GlueF4 Equiv.Whole.GlueF5Step Equiv.Whole.EndsF5 Equiv.Whole.EndsF5.G3 in
open Equiv.Whole.GlueF1 (tv restL) in
/-- **The observation part, `i32 main()`** (`GlueF4E1ok.e1ok_main0_F4_key` at E3): Vellvm's run of
`p` shows an observation agreeing with LLVM2Lean's run at some oracle. The lock `hlock` is
`LockF5.lock_main0_F5`'s conclusion (F4's `hlock` with the counter premise `OracleFrom … (tick s1 .int)`
and `StepF5 … RqF5`). The oracle is `oracleF5 (lower p) F RqF5 x0 (tick s1 .int)`, at the `F`,
`x0` and `s1` of the entry at `Orc.zero` (module docstring). -/
theorem e3_main0_F5_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF5D q)
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m)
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
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      OracleFrom (S5 q F) RqF5 o (mainPos0 df b0 s0 σ2 va) (FVM.HasTicks.tick s1 .int) →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q RqF5 R μ x cv cl) :
    ∃ oV, ObsV (runV p) oV ∧ ∃ o, Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
  letI : Who := Who.main
  subst hq
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, s1, hi0, hh1, ha1, hac1,
    hAF, hNS, hmem⟩ :=
    EntryF5.entry_main0_F5 p m _ df rfl hD hp hc hmain hn hba hni hnd f fn hmi hf hty hk FVM.Orc.zero
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmem σ1 σ2 va hal hst
  have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF5 hp hc
  have hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPos0 df b0 s0 σ2 va) :=
    Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
      (EntryF5.globalsLow_of_inF5D hM4 hba hVP hD) FVM.Orc.zero s1 hi0 mainVaT 1 none
      (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
  let cvM := entryMainV df b0 s0 σ2 va
  let x0 := mainPos0 df b0 s0 σ2 va
  have hReach : Reach4 p F x0 :=
    ⟨fv, mainArgs pa, s0, x0, h1,
      ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal, hst, rfl⟩,
      .refl _, .inr ⟨hpin4, hVP⟩, hgenv, ⟨pa, rfl⟩, ⟨hVP, hFT, hLT, by rw [hpa8]⟩⟩
  -- the witness oracle: `Orc.zero` below the setup's end counter, then F5's requests from `x0`
  obtain ⟨-, hOF, hLib⟩ := Equiv.Whole.GlueF5Step.oracleF5_spec m file hD F RqF5 x0 (FVM.HasTicks.tick s1 .int)
  have hi : (haveI : Who := Who.main; (initModule m : M Unit)).run
      (oracleF5 (Equiv.Corr.lower p) F RqF5 x0 (FVM.HasTicks.tick s1 .int)) { mem := Mem.empty } =
      .ret [] (.ok (), s1) := initModule_splice m hi0
  have ho := hLib (Equiv.Whole.ReadsOkF5.readsOk_F5 hD hReach)
  generalize oracleF5 (Equiv.Corr.lower p) F RqF5 x0 (FVM.HasTicks.tick s1 .int) = o at hOF hLib hi ho
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ :=
    hlock o F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1
      (Equiv.Whole.RelF4.os_of_run (keepsOs_initModule m) hi0 rfl) hf' hM hAF hNS
      (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG
      (fun b o' q' j as hfr g pg hpg hb => Equiv.Whole.NoFrag4Call.noFrag_of_initModule
        hM4 hi b o' q' j as hfr)
      (EntryF5.blockSane4_entry_main0_F5 hp hc hi μ0) hpadF hOF ho.1
  let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
  have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa)
    σ1 σ2 va hcc hpa hcomb hal hst Ret
  let clM := entryL4 m o f fn [] s1 n0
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
  by_cases hE : ∃ res, EndsF5 (Equiv.Corr.lower p) F m o RqF5 μ0 x0 cvM clM res
  · obtain ⟨res, hE5⟩ := hE
    have hE := hE5.toF4
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF4.sem hE
      refine ⟨.fin wo (.ret v), ?_, o, ?_⟩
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
        rw [Glue.runL_nil, Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
        simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hL, hEv⟩ := EndsF4.sem hE
      refine ⟨.fin wo .ub, ?_, o, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · rw [Glue.runL_nil, Glue.runAt_of_call_err hi (hcall.trans hL)]
        simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree, and_self]
  · let P := Reach4 p F
    have hPs : ∀ {a b}, P a → S5s (Equiv.Corr.lower p) F a b → P b :=
      fun ha hab => ha.steps hab.vsteps4
    have hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV5 (Equiv.Corr.lower p) F a cv :=
      fun cv ha ⟨y, hs, hseg, hb⟩ => runHypF4_not_excused hrun ha ⟨y, hs.vsteps4, hseg, hb⟩
    have hN0 : NoEndF5 (Equiv.Corr.lower p) F m o RqF5 R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
    obtain ⟨d, hd, hdok, hdV⟩ := noEndF5_div hRs hPs hPx (libOk_not_excusedL4 ho) hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', o, ?_⟩
    rw [Glue.runL_nil, runAt_of_call_divS hi (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩

open Equiv.Whole.GlueF4 Equiv.Whole.GlueF5Step Equiv.Whole.EndsF5 Equiv.Whole.EndsF5.G3 in
open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part, `i32 main(i32, ptr)`** (`GlueF4E1ok.e1ok_main_argc_F4_key` at E3, the lock
as `LockF5.lock_main_argc_F5`'s conclusion; the oracle as in `e3_main0_F5_key`, with `s1` the state
after `mainSetupL`). -/
theorem e3_main_argc_F5_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF5D q)
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m)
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
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      OracleFrom (S5 q F) RqF5 o (mainPosArgc df b0 s0 pv) (FVM.HasTicks.tick s1 .int) →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q RqF5 R μ x cv cl) :
    ∃ oV, ObsV (runV p) oV ∧ ∃ o, Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := by
  letI : Who := Who.main
  subst hq
  obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hpa8, hfs0, hls0, hpp, pl, s1, hs0, hh1, ha1,
    hac1, hm1, hkind, hlive, htg, hAF, hNS, μ0, hM, hPG, hpad, hpr, hGI, hGL, hpadF, hLogI, hCG⟩ :=
    EntryF5.entry_main_argc_F5 p m _ df rfl hD hp hc hmain hn hba hni hnd f fn file hfile hargv hmi hf hty hk
      FVM.Orc.zero
  have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF5 hp hc
  have hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pa) :=
    Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM4 hba hVP
      (EntryF5.globalsLow_of_inF5D hM4 hba hVP hD) f file hargv FVM.Orc.zero pl s1 hs0 df b0 pa
  let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
  let x0 := mainPosArgc df b0 s0 pa
  have hReach : Reach4 p F x0 :=
    ⟨fv, mainArgs pa, s0, x0, h1,
      Equiv.Whole.GlueF3.vMainEntry_argc _ F fv s0 pa df b0 hmain hn hfv hb0 hlen,
      .refl _, .inr ⟨hpin4, hVP⟩, hgenv, ⟨pa, rfl⟩, ⟨hVP, hFT, hLT, by rw [hpa8]⟩⟩
  -- the witness oracle, as in `e3_main0_F5_key`, at the end counter of `mainSetupL`
  obtain ⟨-, hOF, hLib⟩ :=
    Equiv.Whole.GlueF5Step.oracleF5_spec m file hD F RqF5 x0 (FVM.HasTicks.tick s1 .int)
  have hs1 : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run
      (oracleF5 (Equiv.Corr.lower p) F RqF5 x0 (FVM.HasTicks.tick s1 .int)) St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) := mainSetupL_splice m f file hs0
  have ho := hLib (Equiv.Whole.ReadsOkF5.readsOk_F5 hD hReach)
  generalize oracleF5 (Equiv.Corr.lower p) F RqF5 x0 (FVM.HasTicks.tick s1 .int) = o at hOF hLib hs1 ho
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock o F s0 pa pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1
    (Equiv.Whole.RelF4.os_of_run (keepsOsMainSetupL m f file) hs0 rfl) hm1 hkind hlive hpp htg
    hM hAF hNS (Equiv.Ops.noHeap_mainSetupL_run m hs1) hPG hpad hpr hLT hGI hGL hLogI hMLG hCG
    (by
      subst hargv
      obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL hM4 hs1
      intro b o' q' j as hf g pg hpg hb
      have h2 := hgl g pg hpg
      rw [hb, hfr b o' q' j as hf] at h2
      exact Nat.lt_irrefl _ h2)
    (EntryF5.blockSane4_entry_argc_F5 hp hc hargv hs1 μ0) hpadF hOF ho.1
  let clM := entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0
  let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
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
  by_cases hE : ∃ res, EndsF5 (Equiv.Corr.lower p) F m o RqF5 μ0 x0 cvM clM res
  · obtain ⟨res, hE5⟩ := hE
    have hE := hE5.toF4
    cases res with
    | ret v w st' s' μ' y wo =>
      obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF4.sem hE
      refine ⟨.fin wo (.ret v), ?_, o, ?_⟩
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
        rw [Glue.runL_argv, Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
        exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV, l, hL, hEv⟩ := EndsF4.sem hE
      refine ⟨.fin wo .ub, ?_, o, ?_⟩
      · rw [ObsV_TauTo h0]
        have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        have h := ObsV_OutTo (OutTo.bind_left (hV K) mainK) hu
        rwa [Out.append_empty'] at h
      · rw [Glue.runL_argv, Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
        simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
  · let P := Reach4 p F
    have hPs : ∀ {a b}, P a → S5s (Equiv.Corr.lower p) F a b → P b :=
      fun ha hab => ha.steps hab.vsteps4
    have hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV5 (Equiv.Corr.lower p) F a cv :=
      fun cv ha ⟨y, hs, hseg, hb⟩ => runHypF4_not_excused hrun ha ⟨y, hs.vsteps4, hseg, hb⟩
    have hN0 : NoEndF5 (Equiv.Corr.lower p) F m o RqF5 R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
    obtain ⟨d, hd, hdok, hdV⟩ := noEndF5_div hRs hPs hPx (libOk_not_excusedL4 ho) hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', o, ?_⟩
    rw [Glue.runL_argv, runMainL_of_call_divS hs1 (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩

/-! ## E3 for each shape of `@main` -/

/-- **E3 by lockstep, `i32 main()`** (`GlueF4E1ok.e1ok_main0_F4` at E3): `e3_main0_F5_key` with
`startL`'s arguments (`Glue.startL_main0`). -/
theorem e3_main0_F5 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF5D q)
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m)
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
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      OracleFrom (S5 q F) RqF5 o (mainPos0 df b0 s0 σ2 va) (FVM.HasTicks.tick s1 .int) →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q RqF5 R μ x cv cl) :
    E3 ι p m file := by
  obtain ⟨oV, hV, o, hA⟩ := e3_main0_F5_key ι p m file q df b0 hq hD hp hc hmain hn hba hni hnd hcc hra
    hpa hfa hargs hb0 f fn hmi hf hty hok hk hrun hlock
  exact ⟨f, _, Glue.startL_main0 hmi hf hty, oV, hV, o, hA⟩

/-- **E3 by lockstep, `i32 main(i32, ptr)`** (`GlueF4E1ok.e1ok_main_argc_F4` at E3). -/
theorem e3_main_argc_F5 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF5D q)
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m)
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
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → s1.os.started = false →
      (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      (∀ o, μ0.pad pl.blk o = false) →
      PtrRel μ0.ι pv (.val pl) →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPosArgc df b0 s0 pv) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      OracleFrom (S5 q F) RqF5 o (mainPosArgc df b0 s0 pv) (FVM.HasTicks.tick s1 .int) →
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q RqF5 R μ x cv cl) :
    E3 ι p m file := by
  obtain ⟨oV, hV, o, hA⟩ := e3_main_argc_F5_key ι p m file q df b0 hq hD hp hc hmain hn hba hni hnd hcc
    hra hpa hfa hlen hb0 f fn hfile hargv hmi hf hty hlpa hnr hsp hmem hk hrun hlock
  exact ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, o, hA⟩

end Equiv.Whole.GlueF5E3

namespace Equiv.Whole

open Equiv.Fragment (InF5)
open Equiv.Corr (CorrP InF5L lower)

/-- **F5: floats and doubles** (E3 under `RunHypF4`; `CLAIMS.md`, "The main
theorems", D-0011). The assembly is `equiv_F4`'s with F5's lowering
(`Corr.lower_F5`), entry (`EntryF5.entry_of_F5`), LLVM2Lean fragment (`Corr.inF5L_of_corrP`), glue
(`GlueF5E3.e3_main0_F5` / `e3_main_argc_F5`) and locks (`LockF5.lock_main0_F5` /
`lock_main_argc_F5`). Stated as `equiv_F5_stmt`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F5 : equiv_F5_stmt := by
  intro ι p m file hp hi hc hf hav hrun
  have hd := Equiv.Corr.lower_F5 p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := EntryF5.entry_of_F5 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF5L m := Equiv.Corr.inF5L_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F5 p hp
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF5E3.e3_main0_F5 ι p m file _ df b0 rfl hd hp hc hmain hn hba hni hnd hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hk hrun
      (LockF5.lock_main0_F5 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF5E3.e3_main_argc_F5 ι p m file _ df b0 rfl hd hp hc hmain hn hba hni hnd hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hk hrun
      (LockF5.lock_main_argc_F5 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

end Equiv.Whole

/-! ## Rule 6: instances and mutations -/

namespace Equiv.Whole.GlueF5E3.Examples

open Equiv.Ops.MemInvInitF4Examples2 (mA)

/-- The end of `mainSetupL`'s run on `MemInvInitF4Examples2.mA` (two globals, two functions, one
declaration) at oracle `o`: the internal counter and the addresses of blocks `0..5`. -/
def endSig (o : Orc) : Option (Nat × List (Option Nat)) :=
  match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o St.init with
  | .ret _ (.ok _, s) => some (FVM.HasTicks.tick s .int, (List.range 6).map fun b => (s.mem.meta? b).map (·.addr.toNat))
  | _ => none

/-- At `Orc.zero`, `mA`'s setup ends at internal counter `5` (`mainSetupL_splice`'s `k0`). -/
example : (endSig FVM.Orc.zero).map Prod.fst = some 5 := by decide +kernel

/-- **Instance of the splice (`mainSetupL_splice`)**: spliced at the end counter `5` with an oracle
whose answers would move every block, `mA`'s setup ends exactly as at `Orc.zero`. -/
example : endSig (oracleSplice FVM.Orc.zero 5 ⟨fun _ => 4096, fun _ => 0⟩) = endSig FVM.Orc.zero := by
  decide +kernel

/-- **Mutation (the splice point is the end counter)**: spliced at `3 < 5`, the setup's last reads are
answered by the other oracle and `argv`'s blocks move, so the setup does not end as at `Orc.zero`. -/
example : endSig (oracleSplice FVM.Orc.zero 3 ⟨fun _ => 4096, fun _ => 0⟩) ≠ endSig FVM.Orc.zero := by
  decide +kernel

/-- **Instance of the headline on a corpus pair** (`ExamplesRunF5F6.agree_F5_fadd_double`, every
premise of `equiv_F5_stmt` proved there): `fadd_double.ll` agrees with LLVM2Lean at some oracle. -/
example (ι : PtrMap) :
    ∃ o, Agree (RetRel ι) ExamplesRunF5F6.F5_fadd_doubleObs
      (ObsL (runL ExamplesRunF5F6.F5_fadd_doubleM 0 (pure []) o)) :=
  ExamplesRunF5F6.agree_F5_fadd_double equiv_F5 ι

/-- **Instance on a NaN-producing pair** (`s0_fidelity_fnan.ll`, D-0011's territory): the headline
gives agreement at some oracle; the witness answers its NaN picks (module docstring). -/
example (ι : PtrMap) := ExamplesRunF5F6.agree_s0_fidelity_fnan equiv_F5 ι

end Equiv.Whole.GlueF5E3.Examples
