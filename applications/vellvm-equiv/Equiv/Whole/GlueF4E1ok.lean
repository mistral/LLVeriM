import Equiv.Whole.GlueF4
import Equiv.Whole.EntryLogF4
import Equiv.Whole.BlockSane4Entry
import Equiv.Ops.MemInvInitF4Log

/-!
# The F4 glue's entry and `e1ok` theorems

`GlueF4`'s last part (the entries `entry_main0_F4`/`entry_main_argc_F4`, the stream lemmas and
`e1ok_main0_F4`/`e1ok_main_argc_F4` with their `_key`s) is in a module of its own, in the same
namespace. The entry discharges of the lock premises (`EntryConjF4` and `BlockSane4Entry`, not
`MemInLogGEntry`) import `GlueF4`, so the glue that uses them must come after.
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

/-! ## The entry and LLVM2Lean's divergence with a stream -/

/-- `runAt` of a call that diverges with the stream `d`, after a quiet initialisation, diverges with
`d` (`LCfg.runAt_of_call_div` for any stream). -/
theorem runAt_of_call_divS {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {o : Orc}
    {s₁ : St} {d : Str Event}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m ⟨.fn f, args, [], {}⟩).run o s₁ = .div d) :
    runAt cfg m f args o = .div d := by
  haveI : Who := Who.main
  unfold runAt LLVM2Lean.IR.run
  rw [SemM.run_bind, hi]
  simp only [T.ret_bind]
  rw [runM_call_rootStack, bind_assoc, SemM.run_bind_div hc]
  rfl

/-- `runMainL` whose call diverges with the stream `d` diverges with `d`
(`LCfg.runMainL_of_call_div` for any stream). -/
theorem runMainL_of_call_divS {cfg : SemCfg} {m : Module} {f : FnId} {file : String} {o : Orc}
    {c : CallTarget} {s₁ : St} {d : Str Event}
    (hs : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret [] (.ok c, s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m c).run o s₁ = .div d) :
    Equiv.Sim.L.runMainL cfg m f file o = .div d := by
  letI : Who := Who.main
  unfold Equiv.Sim.L.runMainL runSetup
  rw [SemM.run_bind, hs]
  simp only [T.ret_bind, T.prepend_nil]
  rw [runM_call_rootStack, SemM.run_bind_div hc]
  rfl

/-- **Both entries of an F4 `i32 main()` program, with the lock's premises.** Vellvm's side:
`MainEntryF4Main.interpreter_main_entry_F4` (the run reaches `@main`'s call; `FunTable`, `LibTable`,
one frame, empty stack) at an entry state `s0` with `VPre q s0` (`interpreter_main_entry_F4_pre`),
pinned by `EntryPin4` and `GenvPin` (`entryPin4_F4`/`genvPin_F4` from `VPre` under `ModF4`).
Not F3's `EntryPin`, which is false on F4 programs with globals
(`EntryPinF4Examples.not_entryPin_G`).
LLVM2Lean's side: `initModule` returns quietly (no exit handler, no active function, `accessFree`:
`MemInvInitF4Free.initModule_accessFree`). The memory: for Vellvm's push and varargs
`alloca`/store from `s0.1`, `MemEntryMain.memInv_init_F4_main0_pushed` (needs `ModF4` and
`GlobalsLow`, i.e. `globalsSmall` from `InF4D`) gives `MemF3`'s fields at `s1.mem.pushFrame` and
`GlobalsRel` (`GlobalsInv`); `GlobalsLive4` from `initModule`'s `allocGlobal`s. -/
theorem entry_main0_F4 (p : Equiv.Fragment.Prog) (m : Module) (q : mcfg dtyp)
    (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4D q)
    (hC : Equiv.Corr.Corr q m) (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hk : m.kernels = []) (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      Equiv.Ops.MemInvInitF4.VPre q s0 ∧ EntryPin4 q s0 ∧ GenvPin q s0 ∧ FunTable q F s0.2.2 ∧ LibTable q F s0.2.2 ∧
      pa = (Z.ofInt 8, some [N.ofNat 1]) ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      ∃ s1 : St, (haveI : Who := Who.main
          (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
        s1.atexit.handlers = [] ∧ s1.active = [] ∧ s1.acts = [] ∧ s1.accessFree = true ∧
        Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧
        ∀ (σ1 σ2 : state) (va : ptr),
          Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
            (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
              Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
          Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
            (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
              Ret (σ2, ()) →
          ∃ μ0, MemF3 μ0 σ2 s1.mem.pushFrame ∧ PadG μ0 s1.mem ∧ GlobalsInv μ0 q s0.2.2 s1 ∧
            Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
            GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ ConstGlobals μ0 q s0.2.2 s1.mem := by
  subst hq
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, hchk, hfs, hls, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba hnd hni
      hal hv (fun g => Equiv.Ops.GInitF4.iniOf g) (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  -- LLVM2Lean's `initModule` with globals returns without out-of-memory under F4's globals
  -- clause.
  have hinit : ∃ s1 : St, (haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) :=
    Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 hp hc hD o
  -- `NoInitPad m` is `NoPadF4 m` (`Iff.rfl`), from `InF4 p`.
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  obtain ⟨s1, hrun⟩ := hinit
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hV hD
  refine ⟨F, fv, (Z.ofInt 8, some [N.ofNat 1]), s0, hrv ▸ h1, hfv, hchk, hV, entryPin4_F4 hM hba hV,
    genvPin_F4 hM hba hV, ⟨hnull, htab⟩, hlib, rfl, hfs, hls, s1, hrun, hQ.2.1, hQ.1, hQ.2.2,
    Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of hM) hrun, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, hNS, -⟩ :=
      Equiv.Ops.MemInvInitF4.memInv_init_F4_main0_pad hM hba hV hlow o s1 hrun
    exact hNS
  · intro σ1 σ2 va h1 h2
    obtain ⟨μ0, hM3, -, -, hPG, hGR, hGL, hpadF, hLogI, hCG⟩ :=
      Equiv.Whole.EntryLogF4.memF3_init_F4_main0_log4 hM hba hV hlow hnp
        (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Whole.GlueF4.globalsNoTail_of_inF4D hD) o s1 hrun mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h1) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h2)
    exact ⟨μ0, hM3, hPG, hGR, hGL, hpadF, hLogI, hCG⟩

/-- **Both entries of an F4 `i32 main(i32, ptr)` program, with the lock's premises**
(file `"todo"`). Vellvm's side as in `entry_main0_F4`, with `argv`'s pointer
`pa = (a, some [aid])`. LLVM2Lean's side:
`mainSetupL` returns quietly the call with `[1, argv]` (`initModule`, then `argvSetupL`'s
`allocGlobal`: a live, visible `global` block, untagged; `LCfg.mainSetupL_argc1`/`_af` extended to
globals). The memory: `MemEntryMain.memInv_init_F4_argc_pushed` at the pre-call pair, with `argv`'s
`PtrRel` and its block unpadded (the map's padding is only the globals' initialiser padding). -/
theorem entry_main_argc_F4 (p : Equiv.Fragment.Prog) (m : Module) (q : mcfg dtyp)
    (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4D q)
    (hC : Equiv.Corr.Corr q m) (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (f : FnId) (fn : Func) (file : String) (hfile : FileOk file) (hargv : file = "todo")
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hk : m.kernels = []) (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      Equiv.Ops.MemInvInitF4.VPre q s0 ∧ EntryPin4 q s0 ∧ GenvPin q s0 ∧ FunTable q F s0.2.2 ∧ LibTable q F s0.2.2 ∧
      pa = (Z.ofInt 8, some [N.ofNat 1]) ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      (∃ a aid, pa = (a, some [aid])) ∧
      ∃ (pl : Ptr) (s1 : St),
        (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
          .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
        s1.atexit.handlers = [] ∧ s1.active = [] ∧ s1.acts = [] ∧ (s1.mem.meta? pl.blk).isSome = true ∧
        (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) ∧
        (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
        pl.tags = [] ∧ s1.accessFree = true ∧ Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧
        ∃ μ0, MemF3 μ0 s0.1 s1.mem ∧ PadG μ0 s1.mem ∧ (∀ o, μ0.pad pl.blk o = false) ∧
          PtrRel μ0.ι pa (.val pl) ∧ GlobalsInv μ0 q s0.2.2 s1 ∧
          Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
          GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ ConstGlobals μ0 q s0.2.2 s1.mem := by
  subst hq
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, hchk, hfs, hls, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba hnd hni
      hal hv (fun g => Equiv.Ops.GInitF4.iniOf g) (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  -- LLVM2Lean's `mainSetupL` with globals returns the call with `[1, argv]` without out-of-memory
  -- under F4's globals clause.
  have hsetup : ∃ (pl : Ptr) (s1 : St), (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) :=
    Equiv.Ops.InitModuleNoOomF4.mainSetupL_ret_inF4 hp hc hD f file (by subst hargv; decide +kernel) o
  -- `NoInitPad m` is `NoPadF4 m` (`Iff.rfl`), from `InF4 p`.
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  obtain ⟨pl, s1, hrun⟩ := hsetup
  have hQ := Equiv.Ops.MemInvInitF4.mainSetupL_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hV hD
  obtain ⟨μ0, hM3, hpr, hAF, hNS, hPG, hGR, hGL, hsome, hkind, hlive, htg, hpad, hpadF, hLogI, hCG⟩ :=
    Equiv.Whole.EntryLogF4.memF3_init_F4_argc_log4 hM hba hV hlow hnp
      (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp) (Equiv.Whole.GlueF4.globalsNoTail_of_inF4D hD) f file hargv o pl s1 hrun
  exact ⟨F, fv, (Z.ofInt 8, some [N.ofNat 1]), s0, hrv ▸ h1, hfv, hchk, hV, entryPin4_F4 hM hba hV,
    genvPin_F4 hM hba hV, ⟨hnull, htab⟩, hlib, rfl, hfs, hls, ⟨_, _, rfl⟩, pl, s1, hrun, hQ.2.1, hQ.1, hQ.2.2,
    hsome, hkind, hlive, htg, hAF, hNS, μ0, hM3, hPG, hpad, hpr, hGR, hGL, hpadF, hLogI, hCG⟩

/-! ## The glue -/

open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part of `e1ok_main0_F4`**: at every `LibOk` oracle, Vellvm's run of `p` shows
an observation agreeing with LLVM2Lean's run. The proof combines the F4 entry
(`interpreter_main_entry_F4` and `initModule` with globals feeding `hlock`), `EndsF4`/`NoEndF4`
(F3's `EndsF3`/`NoEndF3` with `LibStep`'s output, `ExcusedV4` refuted by
`runHypF4_not_excused`, and `ExcusedL4` by `libOk_not_excusedL4`), and `Equiv.Sim.OutDiv`
(divergence with output). -/
theorem e1ok_main0_F4_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl) :
    ∀ o, LibOk m file o → ∃ oV, ObsV (runV p) oV ∧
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
  -- The four lock premises at `i32 @main()`'s entry, at `entry_main0_F4`'s `μ0`:
  -- `GlobalsLogInv`/`ConstGlobals` (`entry_main0_F4`, by
  -- `EntryLogF4.memF3_init_F4_main0_log4`), `MemInLogG` (`EntryConjF4`), and `BlockSane4` for
  -- every map (`BlockSane4Entry`).
  have hEnt : GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ MemInLogG q (mainPos0 df b0 s0 σ2 va) ∧
      ConstGlobals μ0 q s0.2.2 s1.mem ∧ Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem :=
    ⟨hLogI, hMLG, hCG, Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0⟩
  obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ :=
    hlock o F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1
      (by rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi]; rfl) hf' hM hAF hNS
      (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hEnt.1 hEnt.2.1 hEnt.2.2.1
      (fun b o' q' j as hfr g pg hpg hb => Equiv.Whole.NoFrag4Call.noFrag_of_initModule
        (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hi b o' q' j as hfr)
      hEnt.2.2.2 hpadF ho.1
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
    obtain ⟨d, hd, hdok, hdV⟩ := noEndF4_div hRs hPs hPx (libOk_not_excusedL4 ho) hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', ?_⟩
    rw [runAt_of_call_divS hi (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩

/-- **E1ok by lockstep with globals and the heap, `i32 main()`.** `GlueF3.e1_main0_F3` with
`StepF4`, for modules with globals and declarations. The lock receives the entry map `μ0` with the
whole F3 memory invariant after both pushes of `@main`'s frame (`MemF3 μ0 σ2 s1.mem.pushFrame`
with `NoStack`/`PadG`, as in `GlueF3.e1_main0_F3`), at `@main`'s entry position (`mainPos0`), and
the globals' pointers related (`GlobalsInv`), with the library functions bound (`LibTable`). The
glue gets them from Vellvm's F4 entry and LLVM2Lean's `initModule`, with the memory invariant
extended to globals. The glue picks `μ0` from `MemInv.main_varargs` (MemInvVOnly.lean), which adds
Vellvm's varargs block as Vellvm-only (an unmapped aid); `SizeBound` quantifies over mapped aids
only, so it holds at that `μ0` from `memInv_init`'s `SizeBound` conjunct, which discharges it at
entry (not an `equiv_F4` hypothesis).

Ruling out LLVM2Lean's size-driven allocation failures from `RunHypF4` (Vellvm's
`MemBound`/`MallocBound`) needs the transport `liveBytes s.mem ≤ VLive + E` along the lock (argv's
16-byte block against Vellvm's 8, and the argv string), so that
`PlaceOk.alloc_ne_oom`/`malloc_ne_oom` apply at each allocation. `LiveBound.malloc_ne_oom_of_V`
takes `SizeBound μ m` at the `malloc`: `memInv_init` gives it only at entry, so after earlier
`malloc`/`free`s it depends on `LiveBound.SizeBound.malloc`/`SizeBound.free`,
`NoCopy.malloc`/`NoCopy.free` and `MemInv.malloc_sb` (proved) along the lock. -/
theorem e1ok_main0_F4 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (entryL4 m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl) :
    E1ok ι p m file := by
  have key := e1ok_main0_F4_key ι p m file q df b0 hq hD hC hp hc hmain hn hba hni hnd hcc hra hpa hfa hargs hb0 f fn hmi hf hty hok hk hrun hlock
  obtain ⟨oV, hV, -⟩ := key Orc.zero (libOk_zero m file)
  refine ⟨f, _, Glue.startL_main0 hmi hf hty, oV, hV, fun o ho => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o ho
  rwa [ObsV.unique hV hV']

open Equiv.Whole.GlueF1 (tv restL callee_enter runBM_run_eq) in
/-- **The observation part of `e1ok_main_argc_F4`**: at every `LibOk` oracle, Vellvm's run of `p`
shows an observation agreeing with LLVM2Lean's run. The proof combines the F4 entry
(`interpreter_main_entry_F4` and `initModule` with globals feeding `hlock`), `EndsF4`/`NoEndF4`
(F3's `EndsF3`/`NoEndF3` with `LibStep`'s output, `ExcusedV4` refuted by
`runHypF4_not_excused`, and `ExcusedL4` by `libOk_not_excusedL4`), and `Equiv.Sim.OutDiv`
(divergence with output). -/
theorem e1ok_main_argc_F4_key (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl) :
    ∀ o, LibOk m file o → ∃ oV, ObsV (runV p) oV ∧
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
  -- The four lock premises at `i32 @main(i32, ptr)`'s entry, as in `e1ok_main0_F4_key` (`_argc`
  -- forms; `BlockSane4Entry.blockSane4_entry_argc`).
  have hEnt : GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ MemInLogG q (mainPosArgc df b0 s0 pa) ∧
      ConstGlobals μ0 q s0.2.2 s1.mem ∧ Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem :=
    ⟨hLogI, hMLG, hCG, Equiv.Whole.BlockSane4Entry.blockSane4_entry_argc hp hc hargv hs1 μ0⟩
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
    hEnt.2.2.2 hpadF ho.1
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
    obtain ⟨d, hd, hdok, hdV⟩ := noEndF4_div hRs hPs hPx (libOk_not_excusedL4 ho) hN0
    obtain ⟨c, hc, hlim⟩ := hdV K mainK
    obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
    refine ⟨.div c', hc', ?_⟩
    rw [runMainL_of_call_divS hs1 (hcall.trans hd)]
    exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩

/-- **E1ok by lockstep with globals and the heap, `i32 main(i32, ptr)`** (`GlueF3.e1_main_argc_F3`
with `StepF4`, globals and declarations; the lock as in `e1ok_main0_F4`). -/
theorem e1ok_main_argc_F4 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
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
      (∀ n, o.int n ≠ 1) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl) :
    E1ok ι p m file := by
  have key := e1ok_main_argc_F4_key ι p m file q df b0 hq hD hC hp hc hmain hn hba hni hnd hcc hra hpa hfa hlen hb0 f fn hfile hargv hmi hf hty hlpa hnr hsp hmem hk hrun hlock
  obtain ⟨oV, hV, -⟩ := key Orc.zero (libOk_zero m file)
  refine ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, fun o ho => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o ho
  rwa [ObsV.unique hV hV']

end Equiv.Whole.GlueF4
