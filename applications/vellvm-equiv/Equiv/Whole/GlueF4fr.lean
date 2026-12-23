import Equiv.Whole.GlueF4
import Equiv.Whole.GlueF3fr
import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.EntryConjF4
import Equiv.Whole.NoFrag4Call
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Ops.NoPadOfInF4
import Equiv.Ops.MemF3InitF4LiveLow
import LLVM2Lean.IR.Spec.KeepsOs

/-!
# The cross-side lockstep with globals, the heap, output and `freeze`

`StepF4Fr` and `LibStepFr` are complete; the two glue theorems
`e2_main0_F4fr`/`e2_main_argc_F4fr` are proved. This is `GlueF4` with `F1fr`'s two changes,
exactly as `GlueF3fr` is `GlueF3`:

* **Vellvm steps over `Good` runners** (`F1fr.Good`: the call handler `mcfg_ctx F` and `freeze`'s
  draw law). `StepF4Fr` is `GlueF4.StepF4`'s body with `Good` runners, over **F4fr's run machine**
  (`VSteps4Fr`/`VStep4Fr`: F4's `GlueF4.VSteps4` with `RunHypF3fr.VStepFr` and `LibCallStepFr`, every
  step over `Good` runners; positions `x`, `ExcusedV4Fr q F x cv`), and `LibStepFr` is `LibStep` with
  `Good` runners, resuming along `VSteps4Fr`. F4's machine cannot cross a `freeze` of poison
  (`RunHypF3frExamples.not_runsTo_frz`; see the section below). The locks take `@main`'s
  entry at `GlueF3.mainPos0` (LLVM2Lean's memory at `s1.mem.pushFrame`) or `mainPosArgc`, with
  `hargv` (H13), as `GlueF4`'s.
* **One oracle.** The closure is required at `Orc.zero` only, and the conclusion is `E2`, as for
  F0fr to F3fr: `freeze` draws, and only `Orc.zero` answers as Vellvm's `handle_draw`.

**No `LibOk` premise, no library-failure alternative.** `Orc.zero` is `LibOk` (`libOk_zero`):
`allocSucceeds` answers `0 != 1`, `outEnd?` decodes `ofAnswer 0 = .ret` and `writeOrFail` gets an
even answer, so it writes all of `out`. `GlueF4.libOk_not_excusedL4` rules out
`ExcusedL4 Orc.zero` (`not_excusedL4_zero`, no run hypothesis), and `StepF4Fr` drops that
alternative. (`LibOk`'s pointwise
conservativeness does not matter here: no oracle other than
`Orc.zero` is quantified.) The failures that do **not** depend on the oracle (a `malloc` of
`≥ 2^63` bytes is null, an allocation past the layout top `2^47` is `oom`; H2) happen at
`Orc.zero` too. They are not LLVM2Lean alternatives: they are
Vellvm-side excuses, ruled out along the run by run hypotheses on Vellvm's run. A Vellvm `alloca`
over the budget is `RunHypF3.MemBoundFails` (inside `StepF3Fr`'s code steps), excluded by
`RunHypF3.MemBound`; a Vellvm `malloc` over it is `GlueF4.MallocBoundFails`, inside
`ExcusedV4Fr q F x cv`, excluded by `MallocBoundFr` (`runHypF4fr_not_excused`). Both are stated on
Vellvm's state and the requested size, so there is no exhaustion alternative. The mutation
`AllocF4Examples.inF4fr_big`/`big_why` (`malloc(2^63)` then a store) is in F4fr and is UB in
LLVM2Lean at `Orc.zero`. The excused Vellvm store to a constant (`ExcusedV4Fr`, D-0008) stays, and
the run hypotheses are `RunHypF4fr`: `GlueF4.RunHypF4`'s six clauses over F4fr's positions
`Reach4Fr` (`runHypF4_of_fr`: they imply `RunHypF4`).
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
open Equiv.Whole.GlueF4 (GlobalsInv LibTable VSteps4 VStep4)
open Equiv.Whole.GlueF3 (memAfter mainPos0 mainPosArgc PadG)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt RunsTo)

/-! ## The entries, F4fr

`GlueF4E1ok.entry_main0_F4`/`entry_main_argc_F4` for `InF4fr p`/`InF4frD q`, without `Corr q m`
(unused there). The entries never look at a definition's body, so `freeze` changes nothing: only
the top-level clauses they read (`globalOk`, `globalsSmallX`, the names, `allocEqD`) are taken at
`fr = true`. -/

namespace Equiv.Whole.GlueF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
  Equiv.Ops.MemInvInitF4.ModF4Of in
/-- `MemInvInitF4.modF4_of_inF4` for `InF4fr p` (the same proof: it reads only top-level clauses). -/
theorem modF4_of_inF4fr {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m) :
    Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower p) m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hp' := hp
  unfold Equiv.Fragment.InF4fr Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, hnd⟩, -⟩, -⟩, -⟩ := hp'
  refine ⟨hw.globals, ?_, ?_, hw.kernels⟩
  · intro g hg
    obtain ⟨gl, -, hrel⟩ := forall2_mem_left hw.globals hg
    obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hcr⟩, -⟩ := hrel
    have hg' := hg
    rw [Whole.BaFX.lower_globals'] at hg'
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
    have hok := htle _ (Whole.BaFX.mem_globals hg0)
    simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq, Nat.le_refl, true_and] at hok
    simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, hx⟩, -⟩ := hok
    have hbt := byteTy_ft ((resolve_module_refs p).flatMap type_defs_of) g0.g_typ hmt hpf
    refine .inl ⟨?_, hbt⟩
    intro e' he'
    rw [he] at he'; cases he'
    revert he hcr hx
    rcases g0 with ⟨_, _, _, ge, _, _, _⟩
    cases ge with
    | none => intro he; cases he
    | some e0 =>
      intro he hcr hx
      simp only [tfmap, Option.some.injEq] at he hcr ⊢
      subst he
      exact atomD2_of_constRel _ e0 hx hcr hbt
  · have h1 : (Equiv.Corr.lower p).m_declarations.map dc_name = (Equiv.FragX.decls p).map (·.dc_name) :=
      lower_declNames p
    have h2 : ((Equiv.Corr.lower p).m_definitions.map df_prototype).map dc_name = Equiv.Fragment.defNames p := by
      rw [List.map_map]; exact Equiv.Corr.Lower.defNamesD_lower p
    rw [List.map_append, h1, h2, lower_globalNames]
    simp only [decide_eq_true_eq] at hnd
    refine (List.Perm.nodup_iff ?_).1 hnd
    exact List.Perm.append_right _ (List.perm_append_comm)

/-- `InitModuleNoOomF4.noAlign_of_inF4` for `InF4fr p`. -/
theorem noAlign_of_inF4fr {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF4fr p) :
    ∀ g ∈ (Equiv.Corr.lower p).m_globals,
      Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none := by
  have hp' := hp
  unfold Equiv.Fragment.InF4fr Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro g hg
  rw [Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := htle _ (Whole.BaFX.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Nat.le_refl, true_and] at hok
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨-, hann⟩ := hok
  exact Equiv.Ops.InitModuleNoOomF4.find_align_none _ hann _

/-- `MemF3InitF4Live.globalsLow_of_inF4D` for `InF4frD q`. -/
theorem globalsLow_of_inF4frD {q : mcfg dtyp} {m : Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0)
    (hD : Equiv.Corr.InF4frD q) : Equiv.Ops.MemInvInitF4.GlobalsLow q s0.2.2 := by
  by_cases hne : q.m_globals = []
  · intro g hg; rw [hne] at hg; cases hg
  · exact Equiv.Ops.MemInvInitF4.globalsLow_of_small hM hba hV
      (Equiv.Corr.globalsSmall_of_globalsSmallD (Equiv.Corr.globalsSmallD_of_inF4frD hD) hne)

/-- `globalsNoTail_of_inF4D` for `InF4frD q`. -/
theorem globalsNoTail_of_inF4frD {q : mcfg dtyp} (hD : Equiv.Corr.InF4frD q) :
    Equiv.Ops.MemInvInitF4.GlobalsNoTail q := by
  intro g hg
  have h := List.all_eq_true.1 (Equiv.Corr.f4frD?_globalOk hD) g hg
  simp only [Equiv.Corr.globalOkD, Bool.and_eq_true] at h
  simpa [Equiv.Corr.allocEqD] using h.2

/-- `BlockSane4Entry.blockSane4_entry_main0` for `InF4fr p`. -/
theorem blockSane4_entry_main0_fr {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m) {o : Orc} {s1 : St}
    (hrun : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1))
    (μ0 : MemMap) : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem :=
  (Equiv.Whole.BlockSane4Entry.allSane_initModule
    (Equiv.Ops.MemInvInitF4.heval_of (modF4_of_inF4fr hp hc))
    (Equiv.Whole.BlockSane4Entry.blockAlign_pos_corr hc.1) hrun).blockSane4 μ0

/-- `BlockSane4Entry.blockSane4_entry_argc` for `InF4fr p`. -/
theorem blockSane4_entry_argc_fr {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m) {f : FnId} {file : String}
    (hargv : file = "todo") {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    (μ0 : MemMap) : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem := by
  subst hargv
  exact (Equiv.Whole.BlockSane4Entry.allSane_mainSetupL
    (Equiv.Ops.MemInvInitF4.heval_of (modF4_of_inF4fr hp hc))
    (Equiv.Whole.BlockSane4Entry.blockAlign_pos_corr hc.1) hrun).blockSane4 μ0

/-- **The OS state is unstarted after module initialisation**: `initModule` keeps `StG.os`
(llvm2lean `IR/Spec/KeepsOs/Fn.lean:932`, `keepsOs_initModule`), and the run starts at
`St`'s default `os := .init {}` (`IR/Sem/State.lean:481`), whose `started` is `false`. -/
theorem os_initModule_run (m : Module) {o : Orc} {l : List Event} {s : St}
    (h : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s)) :
    s.os.started = false := by
  rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) h]; rfl

/-- **The OS state is unstarted after `@main(i32, ptr)`'s set-up**: `mainSetupL` is
`initModule` then `argvSetupL`, which only draws, allocates and writes memory; each keeps `StG.os`
(llvm2lean `IR/Spec/KeepsOs/Fn.lean`), from `St.init`. -/
theorem os_mainSetupL_run (m : Module) {f : FnId} {file : String} {o : Orc} {l : List Event}
    {s : St} {ct : CallTarget}
    (h : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init = .ret l (.ok ct, s)) :
    s.os.started = false := by
  have hk : FVM.Fixes StG.os (Equiv.Sim.L.mainSetupL m f file : M CallTarget) := by
    unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL
    keepsOs
    all_goals first | exact keepsOs_initModule _ | skip
  rw [FVM.Fixes.run hk h]; rfl

/-- `GlueF4E1ok.entry_main0_F4` for F4fr: `InF4fr p`/`InF4frD q`, no `Corr q m`. -/
theorem entry_main0_F4fr (p : Equiv.Fragment.Prog) (m : Module) (q : mcfg dtyp)
    (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4frD q)
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m) (hmain : df ∈ q.m_definitions)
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
  have hM := modF4_of_inF4fr hp hc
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
  -- LLVM2Lean's `initModule` with globals returns: no out-of-memory under F4's globals clause
  have hinit : ∃ s1 : St, (haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) :=
    Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 hM (noAlign_of_inF4fr hp)
      (Equiv.Corr.globalsSmallD_of_inF4frD hD) o
  -- `NoInitPad m` is `NoPadF4 m` (`Iff.rfl`), from `InF4 p`
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4fr hp hc
  obtain ⟨s1, hrun⟩ := hinit
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hlow := globalsLow_of_inF4frD hM hba hV hD
  refine ⟨F, fv, (Z.ofInt 8, some [N.ofNat 1]), s0, hrv ▸ h1, hfv, hchk, hV, entryPin4_F4 hM hba hV,
    genvPin_F4 hM hba hV, ⟨hnull, htab⟩, hlib, hfs, hls, s1, hrun, hQ.2.1, hQ.1, hQ.2.2,
    Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of hM) hrun, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, hNS, -⟩ :=
      Equiv.Ops.MemInvInitF4.memInv_init_F4_main0_pad hM hba hV hlow o s1 hrun
    exact hNS
  · intro σ1 σ2 va h1 h2
    obtain ⟨μ0, hM3, -, -, hPG, hGR, hGL, hpadF, hLogI, hCG⟩ :=
      Equiv.Whole.EntryLogF4.memF3_init_F4_main0_log4 hM hba hV hlow hnp
        (noAlign_of_inF4fr hp) (globalsNoTail_of_inF4frD hD) o s1 hrun mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h1) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h2)
    exact ⟨μ0, hM3, hPG, hGR, hGL, hpadF, hLogI, hCG⟩

/-- `GlueF4E1ok.entry_main_argc_F4` for F4fr: `InF4fr p`/`InF4frD q`, no `Corr q m`. -/
theorem entry_main_argc_F4fr (p : Equiv.Fragment.Prog) (m : Module) (q : mcfg dtyp)
    (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4frD q)
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m) (hmain : df ∈ q.m_definitions)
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
  have hM := modF4_of_inF4fr hp hc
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
  -- LLVM2Lean's `mainSetupL` with globals returns the call with `[1, argv]`: no out-of-memory
  -- under F4's globals clause
  have hsetup : ∃ (pl : Ptr) (s1 : St), (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) :=
    Equiv.Ops.InitModuleNoOomF4.mainSetupL_ret_F4 hM (noAlign_of_inF4fr hp)
      (Equiv.Corr.globalsSmallD_of_inF4frD hD) f file (by subst hargv; decide +kernel) o
  -- `NoInitPad m` is `NoPadF4 m` (`Iff.rfl`), from `InF4 p`
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4fr hp hc
  obtain ⟨pl, s1, hrun⟩ := hsetup
  have hQ := Equiv.Ops.MemInvInitF4.mainSetupL_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hlow := globalsLow_of_inF4frD hM hba hV hD
  obtain ⟨μ0, hM3, hpr, hAF, hNS, hPG, hGR, hGL, hsome, hkind, hlive, htg, hpad, hpadF, hLogI, hCG⟩ :=
    Equiv.Whole.EntryLogF4.memF3_init_F4_argc_log4 hM hba hV hlow hnp
      (noAlign_of_inF4fr hp) (globalsNoTail_of_inF4frD hD) f file hargv o pl s1 hrun
  exact ⟨F, fv, (Z.ofInt 8, some [N.ofNat 1]), s0, hrv ▸ h1, hfv, hchk, hV, entryPin4_F4 hM hba hV,
    genvPin_F4 hM hba hV, ⟨hnull, htab⟩, hlib, hfs, hls, ⟨_, _, rfl⟩, pl, s1, hrun, hQ.2.1, hQ.1, hQ.2.2,
    hsome, hkind, hlive, htg, hAF, hNS, μ0, hM3, hPG, hpad, hpr, hGR, hGL, hpadF, hLogI, hCG⟩

end Equiv.Whole.GlueF4

namespace Equiv.Whole.GlueF4fr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## F4fr's run machine

`GlueF4.VStep4` steps instructions by `RunHypF3.VStep`, whose `RunsTo` ranges over **every** runner
with call handler `mcfg_ctx F`. Such a runner may answer a `freeze`'s `Draw` with any value, so no
state is reached by all of them across a `freeze` of poison (`RunHypF3frExamples.not_runsTo_frz`):
F4's machine stops before every `freeze`, and a lock that walks a block across one cannot conclude
`StepF4Fr`'s jump or return alternatives there (`RelF4fr.blockLockF4fr_of_sim`, on
`freezepoison.ll`, `F4frExamples.inF4fr_frz`). F4fr's machine is
F4's with F3fr's change (`RunHypF3fr`): every step over `F1fr.Good` runners. `VStep4Fr` is
`VStep4` with `RunHypF3fr.VStepFr` for `VStep` and `LibCallStepFr` for `LibCallStep`; `Reach4Fr`,
`ExcusedV4Fr` and `RunHypF4fr` are `Reach4`, `ExcusedV4` and `RunHypF4` over it.

**`equiv_F4fr` assumes at least F4's hrun**: every `VStep4` is a `VStep4Fr` (`vstep4_fr`), so
`RunHypF4fr p → RunHypF4 p` (`runHypF4_of_fr`): no bad position is dropped and no `Bad…` predicate
is weakened. It is stronger exactly by the extra positions a real run reaches past a `freeze` (real
run positions, which F3fr's `RunHypF3fr` also covers); where `Reach4Fr ⊆ Reach4`,
`runHypF4fr_of_reach` gives the converse. **Rule 6**: `MachineF4frExamples` exhibits, on
`uninit_load.ll`, a `VStep4Fr` across the `freeze` where no `VStep4` exists. -/

/-- **A library call step, F4fr**: `GlueF4.LibCallStep` with `RunsToFr` (`F1fr.Good` runners) in
place of `RunsTo`. The `io` case asks the runner's call handler and the library call law, as
`LibCallStep.io`, and the draw law besides. -/
inductive LibCallStepFr (F : FTab) : VPos → VPos → Prop where
  /-- `malloc`, `free`, `llvm.mem*`: Vellvm's intrinsic, run by its memory handler. -/
  | intr (fr : Equiv.Whole.RunHypF3.VFrm) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
      (cs : List Equiv.Whole.RunHypF3.VCaller) (s s' : FusedS)
      (log log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string) :
      fr.code = i :: c → GlueF4.libIntr? i = some n →
      Equiv.Whole.RunHypF3fr.RunsToFr F (denote_instr i fr.va) s () s' →
      GlueF4.logAfterLib F i s s' log log' →
      LibCallStepFr F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log'⟩
  /-- `puts`, `putchar`: the library function bound at `fv` emits `IO_stdout bs`, then the rest of
  the `call` instruction runs to `s'`. -/
  | io (fr : Equiv.Whole.RunHypF3.VFrm) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
      (cs : List Equiv.Whole.RunHypF3.VCaller) (s s1 s' : FusedS)
      (log : N → Option Equiv.Whole.RunHypF3.LogE) (dt : dtyp) (cc : cconv) (fv : dvalue)
      (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop Unit) (ld : function_denotation)
      (bs : List Vellvm.Semantics.VellvmIntegers.int8) :
      fr.code = i :: c →
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → LibCallLaw r →
        ∀ k : Unit → CFGtop T,
        TauTo (r.run (ITree.bind (denote_instr i fr.va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (k ()) s')) →
      GlueF4.libIntr? i = none →
      lookup_defn fv F = some ld →
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
        ld = Vellvm.Semantics.Libraries.putchar_denotation) →
      LibCallStepFr F ⟨fr, cs, s, log⟩ ⟨{ fr with code := c }, cs, s', log⟩

/-- Every `LibCallStep` is a `LibCallStepFr` (a `Good` runner has call handler `mcfg_ctx F`). -/
theorem libCallStep_fr {F : FTab} {x y : VPos} (h : GlueF4.LibCallStep F x y) :
    LibCallStepFr F x y := by
  cases h with
  | intr fr i c cs s s' log log' n hc hn hr hl =>
      exact .intr fr i c cs s s' log log' n hc hn (Equiv.Whole.RunHypF3fr.runsTo_fr hr) hl
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hr hn hl hld =>
      exact .io fr i c cs s s1 s' log dt cc fv args kV ld bs hc (fun r hg hL k => hr r hg.1 hL k) hn hl hld

/-- **One step of F4fr's run machine**: `GlueF4.VStep4` over `F1fr.Good` runners. A `VStepFr` from
a position with no library head, or a `LibCallStepFr`; the global environment is kept (as
`VStep4`'s conjunct). -/
def VStep4Fr (q : mcfg dtyp) (F : FTab) (x y : VPos) : Prop :=
  ((Equiv.Whole.RunHypF3fr.VStepFr q F x y ∧ GlueF4.NoLibHead q x) ∨ LibCallStepFr F x y) ∧
    y.st.2.2 = x.st.2.2

/-- The reflexive-transitive closure of `VStep4Fr`. -/
inductive VSteps4Fr (q : mcfg dtyp) (F : FTab) : VPos → VPos → Prop where
  | refl (x : VPos) : VSteps4Fr q F x x
  | step {x y z : VPos} : VStep4Fr q F x y → VSteps4Fr q F y z → VSteps4Fr q F x z

theorem VSteps4Fr.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VSteps4Fr q F x y)
    (h2 : VSteps4Fr q F y z) : VSteps4Fr q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem VSteps4Fr.single {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4Fr q F x y) :
    VSteps4Fr q F x y := .step h (.refl _)

/-- The global environment is constant along F4fr's machine. -/
theorem VSteps4Fr.genv_eq {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4Fr q F x y) :
    y.st.2.2 = x.st.2.2 := by
  induction h with
  | refl => rfl
  | step h _ ih => exact ih.trans h.2

/-- At an intrinsic call head, a `VStep4Fr` is a `LibCallStepFr` (`VStep4.lib_of_intr`). -/
theorem VStep4Fr.lib_of_intr {q : mcfg dtyp} {F : FTab} {x y : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {n : string} (hc : x.top.code = i :: c)
    (hn : GlueF4.libIntr? i = some n) (h : VStep4Fr q F x y) : LibCallStepFr F x y :=
  h.1.elim (fun ⟨_, hI⟩ => by rw [(hI i c hc).1] at hn; cases hn) id

/-- At a `puts`/`putchar` head, a `VStep4Fr` is a `LibCallStepFr` (`VStep4.lib_of_io`). -/
theorem VStep4Fr.lib_of_io {q : mcfg dtyp} {F : FTab} {x y : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    (hn : GlueF4.libIO? q i = true) (h : VStep4Fr q F x y) : LibCallStepFr F x y :=
  h.1.elim (fun ⟨_, hI⟩ => by rw [(hI i c hc).2] at hn; cases hn) id

/-- **F4's machine is contained in F4fr's.** -/
theorem vstep4_fr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep4 q F x y) :
    VStep4Fr q F x y :=
  ⟨h.1.imp (fun ⟨hs, hI⟩ => ⟨Equiv.Whole.RunHypF3fr.vstep_fr hs, hI⟩) (fun h => libCallStep_fr h.1), h.2⟩

theorem vsteps4_fr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VSteps4 q F x y) :
    VSteps4Fr q F x y := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (vstep4_fr h) ih

/-- A position of **`p`'s** run under F4fr's machine (`GlueF4.Reach4` with `VSteps4Fr`). -/
def Reach4Fr (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop :=
  ∃ fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    Equiv.Whole.RunHypF3.VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧
    VSteps4Fr (Equiv.Corr.lower p) F x0 x ∧
    GlueF4.EntryPinF4 (Equiv.Corr.lower p) s0 ∧
    GlueF4.GenvPin (Equiv.Corr.lower p) s0 ∧ Equiv.Whole.RunHypF3.ArgsPin a

theorem reach4_fr {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : GlueF4.Reach4 p F x) :
    Reach4Fr p F x :=
  let ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha⟩ := h; ⟨fv, a, s0, x0, ht, he, vsteps4_fr hs, hp, hg, ha.1⟩

/-- `p`'s F4fr positions are closed under F4fr's machine. -/
theorem Reach4Fr.steps {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (h : Reach4Fr p F x)
    (hxy : VSteps4Fr (Equiv.Corr.lower p) F x y) : Reach4Fr p F y :=
  let ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha⟩ := h; ⟨fv, a, s0, x0, ht, he, hs.trans hxy, hp, hg, ha⟩

/-! ### The run hypotheses of `equiv_F4fr` -/

/-- `GlueF4.RunF3On4` over `Reach4Fr`. -/
def RunF3On4Fr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4Fr p F x → ¬ Equiv.Whole.RunHypF3.Bad F (GlueF4.withLogG (Equiv.Corr.lower p) x)
/-- `GlueF4.NoConstWrite` over `Reach4Fr`. -/
def NoConstWriteFr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4Fr p F x → ¬ GlueF4.BadConstWrite (Equiv.Corr.lower p) F x
/-- `GlueF4.MallocBound` over `Reach4Fr`. -/
def MallocBoundFr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4Fr p F x → ¬ GlueF4.BadBoundMalloc F x
/-- `GlueF4.PutsDefined` over `Reach4Fr`. -/
def PutsDefinedFr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4Fr p F x → ¬ GlueF4.BadPutsByte F x
/-- `GlueF4.IntrAccessOk` over `Reach4Fr`. -/
def IntrAccessOkFr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4Fr p F x → ¬ GlueF4.BadIntrAccess (Equiv.Corr.lower p) F x
/-- `GlueF4.FreeOk` over `Reach4Fr`. -/
def FreeOkFr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach4Fr p F x → ¬ GlueF4.BadFree F x

/-- **The run hypotheses of `equiv_F4fr`**: `GlueF4.RunHypF4`'s six clauses, with the same `Bad…`
predicates, over F4fr's positions `Reach4Fr` (as `RunHypF3fr.RunHypF3fr` is `RunHypF3` over
`ReachFr`). -/
def RunHypF4fr (p : Equiv.Fragment.Prog) : Prop :=
  RunF3On4Fr p ∧ NoConstWriteFr p ∧ MallocBoundFr p ∧ PutsDefinedFr p ∧ IntrAccessOkFr p ∧
    FreeOkFr p

/-- **`RunHypF4fr` is at least `RunHypF4`**: F4fr's machine reaches every position F4's does. -/
theorem runHypF4_of_fr {p : Equiv.Fragment.Prog} (h : RunHypF4fr p) : GlueF4.RunHypF4 p :=
  ⟨fun F x hx => h.1 F x (reach4_fr hx), fun F x hx => h.2.1 F x (reach4_fr hx),
    fun F x hx => h.2.2.1 F x (reach4_fr hx), fun F x hx => h.2.2.2.1 F x (reach4_fr hx),
    fun F x hx => h.2.2.2.2.1 F x (reach4_fr hx), fun F x hx => h.2.2.2.2.2 F x (reach4_fr hx)⟩

/-- **On a program whose F4fr positions are F4 positions, the two coincide.** -/
theorem runHypF4fr_of_reach {p : Equiv.Fragment.Prog}
    (hR : ∀ F x, Reach4Fr p F x → GlueF4.Reach4 p F x) (h : GlueF4.RunHypF4 p) : RunHypF4fr p :=
  ⟨fun F x hx => h.1 F x (hR F x hx), fun F x hx => h.2.1 F x (hR F x hx),
    fun F x hx => h.2.2.1 F x (hR F x hx), fun F x hx => h.2.2.2.1 F x (hR F x hx),
    fun F x hx => h.2.2.2.2.1 F x (hR F x hx), fun F x hx => h.2.2.2.2.2 F x (hR F x hx)⟩

/-- **No position of `p`'s F4fr run is `Bad4` under `RunHypF4fr p`.** -/
theorem runHypF4fr_not_bad {p : Equiv.Fragment.Prog} (h : RunHypF4fr p) {F : FTab} {x : VPos}
    (hx : Reach4Fr p F x) : ¬ GlueF4.Bad4 (Equiv.Corr.lower p) F x := by
  rintro (hb | hb | hb | hb | hb | hb)
  · exact h.1 F x hx hb
  · exact h.2.1 F x hx hb
  · exact h.2.2.1 F x hx hb
  · exact h.2.2.2.1 F x hx hb
  · exact h.2.2.2.2.1 F x hx hb
  · exact h.2.2.2.2.2 F x hx hb

/-- **An excused Vellvm segment, F4fr**: `GlueF4.ExcusedV4` over F4fr's machine, with
`RunHypF3fr.SegAtFr` (the segment runs to the position under `Good` runners). -/
def ExcusedV4Fr (q : mcfg dtyp) (F : FTab) (x : VPos) (cv : SegV) : Prop :=
  ∃ y, VSteps4Fr q F x y ∧ Equiv.Whole.RunHypF3fr.SegAtFr F cv y ∧ GlueF4.Bad4 q F y

/-- Every `ExcusedV4` is an `ExcusedV4Fr`. -/
theorem excusedV4_fr {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : GlueF4.ExcusedV4 q F x cv) : ExcusedV4Fr q F x cv :=
  let ⟨y, hxy, hs, hb⟩ := h; ⟨y, vsteps4_fr hxy, Equiv.Whole.RunHypF3fr.segAt_fr hs, hb⟩

/-- **The excused alternative is refuted along `p`'s F4fr run** (`runHypF4_not_excused`). -/
theorem runHypF4fr_not_excused {p : Equiv.Fragment.Prog} (h : RunHypF4fr p) {F : FTab} {x : VPos}
    {cv : SegV} (hx : Reach4Fr p F x) : ¬ ExcusedV4Fr (Equiv.Corr.lower p) F x cv :=
  fun ⟨_, hxy, _, hb⟩ => runHypF4fr_not_bad h (hx.steps hxy) hb

/-! ## One step -/

/-- **A library call with output, F4fr**: `GlueF4.LibStep` at `Orc.zero` with Vellvm steps over
`F1fr.Good` runners. Vellvm's segment, from `x`, reaches the call of `puts` or `putchar` (bound at
`fv` in `F`), which emits `IO_stdout bs` and returns `v`; LLVM2Lean's calls the built-in `d`,
emitting `Event.out 1 (Equiv.V.bytes bs)` and returning `w`. Both resume related at some `μ' ≥ μ`,
at a position `x'` of the same frame that F4fr's run machine (`VSteps4Fr`) reaches from `x`, with the log extended:
`GlueF4.LibStep`'s resume, since the call-free stretch before the call may
`alloca`/`malloc`. As in `LibStep`, the Vellvm clause is required only of runners with the library
call law (`LibCallLaw r`, `Equiv.Sim.VLibCall`; the glue's runners have it, `GlueF4.libCallLaw_rK`,
`GlueF4.libCallLaw_main`), and LLVM2Lean's segment runs the real `Module.call` at the built-in, as
`LibStep`'s under `κ := GlueF4.declFix m`. -/
def LibStepFr (q : mcfg dtyp) (F : FTab) (m : Module)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 st2 : FusedS)
      (ld : function_denotation) (bs : List Vellvm.Semantics.VellvmIntegers.int8) (v : dvalue)
      (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty) (site : FnAttrs) (w : Val)
      (s1 s2 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    -- Vellvm: the segment reaches the call, and the call emits `bs` and returns `v`
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
          (Vis (.inl1 (IO_stdout bs)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) ∧
    lookup_defn fv F = some ld ∧
    (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
      ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
    -- LLVM2Lean: the call of the built-in `d` emits the same bytes and returns `w`
    m.decls[d]? = some dc ∧
    (dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) ∧
    (∀ X, cl.run X = thenL ((haveI : Who := Who.main;
      Module.call {} m ⟨.decl d, vs, tys, site⟩).run Orc.zero s1) (kL X)) ∧
    (haveI : Who := Who.main;
      (Module.call {} m ⟨.decl d, vs, tys, site⟩).run Orc.zero s1 =
        .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) ∧
    -- the resumed pair is related, with fewer calls left, at a position after the call, in the
    -- same frame (`x'.callers = x.callers`, log extended), at some `μ' ≥ μ` (`GlueF4.LibStep`'s
    -- resume: the call-free stretch before the call may `alloca`/`malloc`)
    ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ VSteps4Fr q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      ∃ n < cl.fuel, R μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n }

/-- **UB inside a library call, F4fr**:
`GlueF4.CallUb4` with `F1fr.Good` runners in place of `r.ctx = mcfg_ctx F`, as `GlueF3fr.StepF3FrG`'s
alternative 2 is `GlueF3.StepF3G`'s. Vellvm's UB raised by a library body behind a call event (`puts`
reading past its string's object, `putchar` of `poison`) is required only of runners that also have
the call-UB law (`VInstr.CallUbLaw`); the glue's runners are `Good` and have it (`good_callUb_rK`,
`good_callUb_main`), so it adds no premise to `equiv_F4fr`. Every `CallUb4` is a `CallUb4Fr`
(`callUb4Fr_of_callUb4`: a `Good` runner answers calls with `mcfg_ctx F`).

Rule 6: `CallUb4Fr` has no examples of its own; `CallUb4`'s carry over by
`callUb4Fr_of_callUb4`. The instance is `CallUbLawExamples`' putsunterm.ll (`puts` of an
unterminated `@s`: Vellvm's UB inside `puts_denotation`, `putsunterm.vellvm-i.json`; LLVM2Lean's
UB at `Orc.zero`, `unterm_ub`), and the mutation is `not_callUbLaw_swap` (a runner with
`ctx = mcfg_ctx F` but without `CallUbLaw` does not reach that UB, so the `CallUbLaw` guard is
needed). -/
def CallUb4Fr (F : FTab) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → MemUbLaw r → IntrUbLaw r → CallUbLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))

/-- `GlueF4.CallUb4` gives `CallUb4Fr`: `Good` runners are among `CallUb4`'s (`F1fr.Good`'s first
conjunct is `r.ctx = mcfg_ctx F`). -/
theorem callUb4Fr_of_callUb4 {F : FTab} {cv : SegV} {cl : SegL} (h : GlueF4.CallUb4 F cv cl) :
    CallUb4Fr F cv cl := by
  obtain ⟨msg, msg', s', hV, hL⟩ := h
  exact ⟨msg, msg', s', fun r hG hM hI hC k => hV r hG.1 hM hI hC k, hL⟩

/-- The glue's runner of a callee body (`GlueF1.rK`) is `Good` and has the call-UB law
(`F1fr.good_rK`, `GlueF4.callUbLaw_rK`), so `CallUb4Fr`'s premise adds none to `equiv_F4fr`. -/
theorem good_callUb_rK (F : FTab) {T : Type} (K : exc ⊕ dvalue → CFGtop T) :
    F1fr.Good F (Equiv.Whole.GlueF1.rK F K) ∧ CallUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  ⟨F1fr.good_rK F K, GlueF4.callUbLaw_rK F K⟩

/-- The runner of `@main`'s body is `Good` (`F0fr.drawLaw_main`) and has the call-UB law
(`GlueF4.callUbLaw_main`). -/
theorem good_callUb_main (F : FTab) {A : Type} (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    F1fr.Good F (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) ∧
      CallUbLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  ⟨⟨rfl, Equiv.Whole.F0fr.drawLaw_main F K⟩, GlueF4.callUbLaw_main F K⟩

/-- **One step of a related pair of segments, F4fr**: `GlueF4.StepF4` at `Orc.zero` with Vellvm
steps over `F1fr.Good` runners, on F4fr's run machine (`VSteps4Fr`/`VStep4Fr`, positions `x`): return,
UB, jump, call of a defined function, Vellvm's excused segment `ExcusedV4Fr q F x cv` (F3's `Bad`, a
store to a constant, a `malloc` over the budget, a non-`i8` byte read by `puts`), or a library call
with output (`LibStepFr`), or UB inside a library call on both sides (`CallUb4Fr`, `StepF4`'s
alternative 8). It is `StepF4` with `GlueF3fr.StepF3FrG` (F3's generic step over
`F1fr.Good` runners) in place of `GlueF3.StepF3G`, at F4fr's machine. `StepF4`'s `ExcusedL4`
alternative (oracle-chosen library failures) is absent:
`not_excusedL4_zero` refutes it at `Orc.zero`. Memory exhaustion is not an
LLVM2Lean alternative: a `malloc` breaking `MallocBound` is `ExcusedV4Fr`'s `BadBoundMalloc`, an
`alloca` breaking `MemBound` is F3's `MemBoundFails`, both Vellvm-side. -/
def StepF4Fr (F : FTab) (m : Module) (q : mcfg dtyp)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  -- 1-5. F3fr's step over F4fr's machine; `logK := HeapRetLog4 q F` as in `StepF4` (`HeapLogged` and
  -- `RetMemInLogG` at the returning position, required by the resume) and
  -- `keepG := CalleeKeep4Os` as in `StepF4` (what a callee keeps, read by the resume;
  -- with the OS state)
  GlueF3fr.StepF3FrG (VSteps4Fr q F) (VStep4Fr q F) F m Orc.zero R μ x cv cl (GlueF4.declFix m)
    GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) ∨
  -- 5'. excused: from `x`, Vellvm's run reaches an instruction that violates F4's run hypotheses
  ExcusedV4Fr q F x cv ∨
  -- 6. a library call with output
  LibStepFr q F m R μ x cv cl ∨
  -- 8. UB inside a library call, on both sides (`Good` runners with the call-UB law; `StepF4`'s
  -- alternative 7, `ExcusedL4`, is absent at `Orc.zero`)
  CallUb4Fr F cv cl

/-- **Why `StepF4Fr` omits `ExcusedL4`**: at `Orc.zero` no LLVM2Lean segment is excused by a
library failure. `ExcusedL4` holds only the oracle-chosen failures (an internal answer `1` or a
non-zero environment answer) and `Orc.zero` answers `0` everywhere, so no run hypothesis is needed
(`GlueF4.libOk_not_excusedL4`). The failures no oracle answer decides (`malloc` of
`≥ 2^63` bytes, `oom`) are the Vellvm-side excuses `MallocBoundFails` and
`RunHypF3.MemBoundFails`, ruled out by `RunHypF4`. -/
theorem not_excusedL4_zero (cl : SegL) : ¬ GlueF4.ExcusedL4 Orc.zero cl := by
  rintro (⟨n, hn⟩ | ⟨n, hn⟩) <;> simp [Orc.zero] at hn

/-! ## Ends and divergence, F4fr

`GlueF4`'s `EndsF4`/`SemF4`/`NoEndF4`/`noEndF4_step`/`noEndF4_div` over `StepF4Fr`: `F1fr.Good F r`
for the runner premise in place of `r.ctx = mcfg_ctx F` (the glue's runner `rK F K` is `Good`,
`F1fr.good_rK`), F4fr's machine (`VSteps4Fr`) for F4's, and no `CalleeKeep4` (`StepF4Fr`'s return has
none). The proofs are `GlueF4`'s; LLVM2Lean's side reuses `GlueF4.G3`'s orbit lemmas unchanged. -/

section EndsF4Fr
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_ret rK_jump rK_call rK_resume restL restL_blockL callee_enter)
open Equiv.Whole.GlueF3 (LogMatch StackLogged AlignInv StackKept FixedKept callL_eqR ArgsOKrP)
open Equiv.Whole.GlueF4 (ResF4 jumpL4 entryL4 restL_jumpL4 restL_entryL4 HeapRetLog4 libCallLaw_rK
  callUbLaw_rK restL_thenL events_prepend events_out1 OutTo declFix)
/-- **A related pair that ends**, F4fr: `GlueF4.EndsF4` over `F1fr.Good` runners and F4fr's machine
(`VSteps4Fr`), as `GlueF3fr.EndsF3Fr` is `GlueF3.EndsF3`. -/
inductive EndsF4Fr (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc) :
    MemMap → VPos → SegV → SegL → ResF4 → Prop
  | ret {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS}
      {s' : St} {μ' : MemMap} {y : VPos} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → μ.Le μ' → ValRel μ'.ι cv.dt v w →
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) →
      StackKept cl.s0.mem s'.mem → FixedKept cl.s0.mem s'.mem → GlueF4.CalleeKeep4Os cl.s0 s' →
      s'.accessFree = true →
      VSteps4Fr q F x y → y.callers = x.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      Equiv.Whole.RunHypF3.LogExt x.log y.log → LogMatch μ' y s'.mem → StackLogged μ' y s'.mem →
      (AlignInv μ' y s'.mem ∧ HeapRetLog4 q F μ' y s'.mem) → EndsF4Fr q F m o μ x cv cl (.ret v w st' s' μ' y {})
  | ub {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → MemUbLaw r → IntrUbLaw r →
        CallUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) →
      EndsF4Fr q F m o μ x cv cl (.ub msg msg' s' {})
  | jump {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp}
      {st' : FusedS} {j' : Label × Env} {s' : St} {n : Nat} {res : ResF4} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) → μ.Le μ' →
      VSteps4Fr q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF4Fr q F m o μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res →
      EndsF4Fr q F m o μ x cv cl res
  | callRet {μ μ1 μ' : MemMap} {x x1 y x2 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n n' : Nat} {v : dvalue} {w : Val} {st2 : FusedS} {s2 : St}
      {fm : Vellvm.Semantics.Implementations.Memory.Frame} {wc : Out} {res : ResF4} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).1 = [] →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → VSteps4Fr q F x x1 → x1.callers.length = x.callers.length + 1 →
      Equiv.Whole.RunHypF3.LogExt x.log x1.log →
      EndsF4Fr q F m o μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ret v w st2 s2 μ' y wc) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      VStep4Fr q F y x2 → x2.callers = x.callers → Equiv.Whole.RunHypF3.LogExt y.log x2.log →
      EndsF4Fr q F m o μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res →
      EndsF4Fr q F m o μ x cv cl (res.pre wc)
  | callUB {μ μ1 : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {msg : string} {msg' : String} {s2 : St} {wc : Out} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → VSteps4Fr q F x x1 →
      EndsF4Fr q F m o μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ub msg msg' s2 wc) →
      EndsF4Fr q F m o μ x cv cl (.ub msg msg' s2 wc)
  | lib {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv} {fv : dvalue}
      {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 st2 : FusedS}
      {bs : List Vellvm.Semantics.VellvmIntegers.int8} {v : dvalue}
      {d : DeclId} {vs : List Val} {tys : List Ty} {site : FnAttrs} {w : Val} {s1 s2 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {res : ResF4} :
      (∀ {T O : Type} (r : Runner T O), F1fr.Good F r → LibCallLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) →
      (∀ X, cl.run X = thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) →
      (haveI : Who := Who.main;
        (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
          .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) →
      μ.Le μ' → VSteps4Fr q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF4Fr q F m o μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res →
      EndsF4Fr q F m o μ x cv cl (res.pre { out := Equiv.V.bytes bs })

/-- What an ending pair means on both sides, F4fr: `GlueF4.SemF4` with F4fr's machine. -/
def SemF4Fr (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : ResF4 → Prop
  | .ret v w st' s' μ' y wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∃ l, restL m o cl = .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none)) ∧ FrameBack cl.s0 s' ∧
    μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧ StackKept cl.s0.mem s'.mem ∧
    FixedKept cl.s0.mem s'.mem ∧ GlueF4.CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
    VSteps4Fr q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
    (AlignInv μ' y s'.mem ∧ HeapRetLog4 q F μ' y s'.mem)
  | .ub msg msg' s' wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (raiseUB msg)) ∧
    ∃ l, restL m o cl = .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none)


/-- **Soundness of `EndsF4Fr`** (`GlueF4.EndsF4.sem` over `Good` runners). -/
theorem EndsF4Fr.sem {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF4}
    (h : EndsF4Fr q F m o μ x cv cl res) : SemF4Fr F m o q μ x cv cl res := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI =>
    refine ⟨fun K => ?_, hRF, hgl, ⟨[], ?_, rfl⟩, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI⟩
    · rw [tv_eq]; refine OutTo.of_TauTo ((hV (rK F K) (F1fr.good_rK F K) _).trans (.of_eq ?_)); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, [], ?_, rfl⟩
    · rw [tv_eq]
      exact OutTo.of_TauTo (hV (rK F K) (F1fr.good_rK F K) (Equiv.Whole.GlueF3.memUbLaw_rK F K)
        (Equiv.Whole.GlueF3.intrUbLaw_rK F K) (callUbLaw_rK F K) _)
    · unfold restL; rw [hL]; rfl
  | @jump μ μ' x x' cv cl tgt b st' j' s' n res hb hV hL hle hxx hxc hxl _ ih =>
    have hrest : restL m o cl = restL m o (jumpL4 m o cl j' s' n) := by
      rw [restL_jumpL4, restL_blockL]; unfold restL; rw [hL]; simp only [T.ret_bind, T.prepend_nil]; rfl
    have hVj : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)) (w : Out),
        OutTo (tv F (jumpV cv tgt b st') K) w t → OutTo (tv F cv K) w t := by
      intro T K t w ht
      rw [tv_eq]
      refine OutTo.pre (hV (rK F K) (F1fr.good_rK F K) _) ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau ht
    cases res with
    | ret v w st2 s2 μ2 y wo =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hRF, hgl, hrest ▸ hL', hFB, hle.trans hle', hval, hMI, hSK,
        hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s2 wo =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hrest ▸ hL'⟩
  | @callRet μ μ1 μ' x x1 y x2 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2
      fm wc res hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    obtain ⟨hVc, ⟨⟨fm', hfm'⟩, hls⟩, -, ⟨lc, hLc, hEc⟩, -, hlec, -, -, -, -, -, -, hx1y, -, -, -, hl1y, -, -, -⟩ := ihc
    have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.ok (.ret w), s2) := by
      rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
    have hrest := restL_thenL m o (cl := cl) hL hcall n'
    have hVc' : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
        OutTo (tv F cv K) wc (ITree.Tau (tv F { cv with seg := kV (.inr v), st := retSt st1 st2 fm } K)) := by
      intro T K
      rw [tv_eq]
      refine OutTo.pre (hV (rK F K) (F1fr.good_rK F K) _) ?_
      rw [rK_call]
      refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
        (OutTo.post (hVc _) ?_))
      refine (Run_retK (VRunner (mcfg_ctx F) T) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans (.of_eq ?_)
      exact rK_resume F K cv kV (.inr v) _
    have hxx2 : VSteps4Fr q F x x2 := hxx1.trans (hx1y.trans (VSteps4Fr.single hyx2))
    cases res with
    | ret v' w' st' s' μ2 y' wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hRF, hgl,
        hrest ▸ events_prepend hEc hL' hE', hFB,
        hle1.trans (hlec.trans hle'), hval, hMI, hSK, hFK, hKG, hAF, hxx2.trans hxy, hyc.trans hx2c, hyt, hrt,
        (hxl1.trans (hl1y.trans hyl2)).trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hrest ▸ events_prepend hEc hL' hE'⟩
  | @callUB μ μ1 x x1 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2 wc
      hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL _ _ _ ihc =>
    obtain ⟨hVc, lc, hLc, hEc⟩ := ihc
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine OutTo.pre (hV (rK F K) (F1fr.good_rK F K) _) ?_
      rw [rK_call]
      exact .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _) (hVc _))
    · have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.error (.ub msg'), s2) := by
        rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
      refine ⟨lc, ?_, hEc⟩
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_ret, List.append_nil]
      show T.prepend lc (T.ret [] _) = _
      rw [T.prepend_ret, List.append_nil]
  | @lib μ μ' x x' cv cl dt' cc fv args kV st1 st2 bs v d vs tys site w s1 s2 kL n res hV hL hcall hle hxx
      hxc hxl _ ih =>
    have hrest := restL_thenL m o (cl := cl) hL hcall n
    have hVl : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)) (wo : Out),
        OutTo (tv F { cv with seg := kV (.inr v), st := st2 } K) wo t →
        OutTo (tv F cv K) ({ out := Equiv.V.bytes bs } ++ wo) t := by
      intro T K t wo ht
      obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) (F1fr.good_rK F K) (libCallLaw_rK F K) _
      rw [tv_eq]
      refine OutTo.pre (h1.trans h2) (.out (OutTo.pre h3 ?_))
      rw [tv_eq] at ht; exact ht
    cases res with
    | ret v' w' st' s' μ2 y wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hRF, hgl, hrest ▸ events_prepend (events_out1 _) hL' hE', hFB,
        hle.trans hle', hval, hMI, hSK, hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE,
        hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hrest ▸ events_prepend (events_out1 _) hL' hE'⟩

/-- **A related pair that does not end**, F4fr (`GlueF4.NoEndF4` over `EndsF4Fr`), at a position
satisfying `P` (`Reach4Fr p F` in the glue). LLVM2Lean runs at `Orc.zero`. -/
def NoEndF4Fr (q : mcfg dtyp) (F : FTab) (m : Module)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  R μ x cv cl ∧ P x ∧ ¬ ∃ res, EndsF4Fr q F m Orc.zero μ x cv cl res

end EndsF4Fr

namespace G3
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_jump rK_call rK_resume restL callee_enter)
open Equiv.Whole.GlueF3 (callL_eqR)
open Equiv.Whole.GlueF4 (entryL4 jumpL4 restL_entryL4 libCallLaw_rK events_out1 OutTo declFix)
open Equiv.Whole.GlueF4.G3 (OutToP OutL OutLk)
open Lean.Order

/-- **A pair that never ends steps** to another that never ends, F4fr (`GlueF4.G3.noEndF4_step` over
`StepF4Fr`): the excused alternatives are refuted by `hPx` (F4fr's `ExcusedV4Fr`, and F3fr's
`ExcusedVGFr` along F4fr's machine), and `ExcusedL4` is absent at `Orc.zero`. -/
theorem noEndF4Fr_step {q : mcfg dtyp} {F : FTab} {m : Module}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4Fr q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4Fr q F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4Fr q F m R P μ x cv cl) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF4Fr q F m R P μ' x' cv' cl' ∧ OutL m Orc.zero cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') := by
  obtain ⟨hRc, hPx0, hne⟩ := h
  rcases hR μ x cv cl hRc with
    ((⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI, hLK⟩ |
    ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
      hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
    ⟨y, hxy, hs, hb⟩) | hex4 | hlib | ⟨msg, msg', s', hVu, hLu⟩)
  · exact absurd ⟨_, EndsF4Fr.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL
      ⟨hAI, hLK⟩⟩ hne
  · exact absurd ⟨_, EndsF4Fr.ub (fun r hr h1 h2 _ => hV r hr h1 h2) hL⟩ hne
  · have hne' : ¬ ∃ res, EndsF4Fr q F m Orc.zero μ' x' (jumpV cv tgt b st') (jumpL4 m Orc.zero cl j' s' n) res :=
      fun ⟨res, he⟩ => hne ⟨res, EndsF4Fr.jump hb hV hL hle hxx hxc hxl he⟩
    refine ⟨_, _, _, _, [], {}, ⟨hRt, hPs hPx0 hxx, hne'⟩, .inl ⟨j', s', n, hL, rfl, rfl⟩, rfl,
      fun K => ⟨K, ?_⟩⟩
    rw [tv_eq]
    refine OutToP.pre (hV (rK F K) (F1fr.good_rK F K) _) ?_
    rw [rK_jump F K cv tgt b st' hb]
    exact .tau (.refl _)
  · have hPx1 : P x1 := hPs hPx0 hxx1
    by_cases hE : ∃ res, EndsF4Fr q F m Orc.zero μ1 x1 (entryV dfg b0 dt' args st1)
        (entryL4 m Orc.zero g fng vs s1 n0) res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ub msg msg' s2 wc =>
        exact absurd ⟨_, EndsF4Fr.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
      | ret v w st2 s2 μ' y wc =>
        obtain ⟨hVc, ⟨⟨fm, hfm⟩, hls⟩, hgl, ⟨lc, hLc, hEc⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hx1y,
          hyc, hyt, hrt, hLE, hLM, hSL, hAI⟩ := hE.sem
        obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
          hres μ' v w st2 fm s2 y hle' hval hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
            hLE hLM hSL hAI.1 hAI.2
        have hne' : ¬ ∃ res, EndsF4Fr q F m Orc.zero μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
          fun ⟨res, he⟩ => hne ⟨_, EndsF4Fr.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
            hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
        have hcall : (haveI : Who := Who.main; Module.call {} m ⟨.fn g, vs, tys, {}⟩).run Orc.zero s1 =
            .ret lc (.ok (.ret w), s2) := by
          show Equiv.Whole.GlueF1.callL m Orc.zero g vs tys s1 = _
          rw [callL_eqR m Orc.zero n0 hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
        refine ⟨_, _, _, _, lc, wc, ⟨hR', hPs hPx1 (hx1y.trans (VSteps4Fr.single hyx2)), hne'⟩,
          .inr (.inr ⟨fun X => (X ⟨.fn g, vs, tys, {}⟩).run Orc.zero s1, kL, w, s2, n', hL,
            fun X hX => SemM.run_le (hX _) Orc.zero s1, hcall, hn', rfl⟩), hEc, fun K => ⟨K, ?_⟩⟩
        refine OutToP.of_tau ?_
        rw [tv_eq]
        refine OutTo.pre (hV (rK F K) (F1fr.good_rK F K) _) ?_
        rw [rK_call]
        refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
          (OutTo.post (hVc _) ?_))
        refine (Run_retK (VRunner (mcfg_ctx F) _) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans
          (.of_eq ?_)
        exact rK_resume F K cv kV (.inr v) _
    · refine ⟨_, _, _, _, [], {}, ⟨hent, hPx1, hE⟩,
        .inr (.inl ⟨g, fng, vs, tys, s1, n0, kL, hg, hok, hrn, hA, hnr, hL, rfl, rfl⟩), rfl,
        fun K => ?_⟩
      have h1 := hV (rK F K) (F1fr.good_rK F K) (fun x => ITree.bind
        (Equiv.Whole.GlueF1.ocfgK cv.bmap cv.va cv.cur x) Equiv.Whole.GlueF1.cfgK)
      rw [rK_call, ← tv_eq] at h1
      exact ⟨_, OutToP.pre h1 (.tau (OutTo.of_TauTo
        (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)))⟩
  · exact absurd ⟨y, hxy, hs, .inl (GlueF4.bad_withLogG hb)⟩ (hPx cv hPx0)
  · exact absurd hex4 (hPx cv hPx0)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, hfv,
      hld, hdc, hbi, hL, hcall, μ', x', hle, hxx, hxc, hxl, n, hn, hR'⟩ := hlib
    have hne' : ¬ ∃ res, EndsF4Fr q F m Orc.zero μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res :=
      fun ⟨res, he⟩ => hne ⟨_, EndsF4Fr.lib hV hL hcall hle hxx hxc hxl he⟩
    refine ⟨_, _, _, _, _, _, ⟨hR', hPs hPx0 hxx, hne'⟩,
      .inr (.inr ⟨fun _ => _, kL, w, s2, n, hL, fun _ _ => PartialOrder.rel_refl, hcall, hn, rfl⟩),
      events_out1 _, fun K => ⟨K, ?_⟩⟩
    obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) (F1fr.good_rK F K) (libCallLaw_rK F K) _
    rw [tv_eq]
    have := OutToP.pre (h1.trans h2) (.out (w := {}) (OutTo.pre h3 (.refl _)))
    rw [GlueF4.Out.append_empty'] at this
    rw [tv_eq]; exact this
  · exact absurd ⟨_, EndsF4Fr.ub hVu hLu⟩ hne

open Equiv.Whole.GlueF4.G3 (restL_eq_div streamOut_Lim_ok orb orb_succ' ObsV_div_of_chain sameLimit_Lim)
open Equiv.Whole.GlueF4 (callInduct_declFix declFix_call)

/-- **A pair that never ends diverges on both sides with the same output**, F4fr
(`GlueF4.G3.noEndF4_div'` over `StepF4Fr` at `Orc.zero`). -/
theorem noEndF4Fr_div {q : mcfg dtyp} {F : FTab} {m : Module}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4Fr q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4Fr q F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4Fr q F m R P μ x cv cl) :
    ∃ s : Str Event, restL m Orc.zero cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  let β : Type _ := {t : MemMap × VPos × SegV × SegL // NoEndF4Fr q F m R P t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hst : ∀ a : β, ∃ (a' : β) (l : List Event) (w : Out),
      OutL m Orc.zero a.1.2.2.2 l a'.1.2.2.2 ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F a.1.2.2.1 K) w (tv F a'.1.2.2.1 K') := fun a => by
    obtain ⟨μ', x', cv', cl', l, w, hN, hO, he, hV⟩ := noEndF4Fr_step hR hPs hPx a.2
    exact ⟨⟨(μ', x', cv', cl'), hN⟩, l, w, hO, he, hV⟩
  let nx : β → β := fun a => Classical.choose (hst a)
  let l : β → List Event := fun a => Classical.choose (Classical.choose_spec (hst a))
  let W : β → Out := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hst a)))
  have hsp := fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hst a)))
  have hO : ∀ a, OutL m Orc.zero a.1.2.2.2 (l a) (nx a).1.2.2.2 := fun a => (hsp a).1
  have hev : ∀ a, L.events (l a) = (W a, none) := fun a => (hsp a).2.1
  have hV : ∀ a {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
      OutToP (tv F a.1.2.2.1 K) (W a) (tv F (nx a).1.2.2.1 K') := fun a => (hsp a).2.2
  let a0 : β := ⟨(μ, x, cv, cl), ⟨h.1, h.2.1, h.2.2⟩⟩
  obtain ⟨s, hs, rfl⟩ := restL_eq_div (fun a : β => a.1.2.2.2) nx l (callInduct_declFix m) (declFix_call m) hO a0
  refine ⟨_, hs, streamOut_Lim_ok nx l W hev a0, fun {T} K k => ?_⟩
  let Ks : Nat → (exc ⊕ dvalue → CFGtop T) := fun i =>
    Nat.rec K (fun j Kj => Classical.choose (hV (orb nx a0 j) Kj)) i
  have hT : ∀ i, OutToP (ITree.bind (tv F (orb nx a0 i).1.2.2.1 (Ks i)) k) (W (orb nx a0 i))
      (ITree.bind (tv F (orb nx a0 (i + 1)).1.2.2.1 (Ks (i + 1))) k) := fun i => by
    rw [orb_succ']
    exact (Classical.choose_spec (hV (orb nx a0 i) (Ks i))).bind_left k
  obtain ⟨ws, hObs, h1, h2⟩ := ObsV_div_of_chain _ _ hT
  exact ⟨_, hObs, sameLimit_Lim nx l W hev a0 ws h1 h2⟩

end G3

/-! ## The glue -/

open Equiv.Whole.GlueF1 (tv restL) in
/-- **E2 by lockstep with globals, the heap and `freeze`, `i32 main()`**: `GlueF4.e1ok_main0_F4`
with `StepF4Fr` at `Orc.zero`; the conclusion is `E2` (as `GlueF3fr.e2_main0_F3fr` is
`GlueF3.e1_main0_F3`). The lock and its premises are `e1ok_main0_F4`'s at `o = Orc.zero` (entry at `GlueF4.entryL4`,
with `NoHeap`, `GlobalsLive4`, `GlobalsLogInv` and `MemInLogG`). -/
theorem e2_main0_F4fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4frD q)
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m)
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
    (hrun : RunHypF4fr p)
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (GlueF4.entryL4 m Orc.zero f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl) :
    E2 ι p m file := by
  letI : Who := Who.main
  have key : ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) Orc.zero)) := by
    obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hfs0, hls0, s1, hi, hh1, ha1, hac1,
        hAF, hNS, hmem⟩ :=
      GlueF4.entry_main0_F4fr p m q df hq hD hp hc hmain hn hba hni hnd f fn hmi hf hty hk Orc.zero
    obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmem σ1 σ2 va hal hst
    have hM4 := GlueF4.modF4_of_inF4fr hp hc
    have hMLG : GlueF4.MemInLogG q (mainPos0 df b0 s0 σ2 va) := by
      subst hq
      exact Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
        (GlueF4.globalsLow_of_inF4frD hM4 hba hVP hD) Orc.zero s1 hi mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
    obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ :=
      hlock F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hf' hM hAF hNS
        (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG
        (fun b o' q' j as hfr g pg hpg hb => Equiv.Whole.NoFrag4Call.noFrag_of_initModule
          hM4 hi b o' q' j as hfr)
        (GlueF4.blockSane4_entry_main0_fr hp hc hi μ0) hpadF (GlueF4.os_initModule_run m hi)
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
    have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa)
      σ1 σ2 va hcc hpa hcomb hal hst Ret
    let cvM := entryMainV df b0 s0 σ2 va
    let x0 := mainPos0 df b0 s0 σ2 va
    let clM := GlueF4.entryL4 m Orc.zero f fn [] s1 n0
    have hReach : Reach4Fr p F x0 := by
      refine ⟨fv, mainArgs pa, s0, x0, h1, ?_, .refl _, by rw [hq]; exact .inr ⟨hpin4, hVP⟩,
        by rw [hq]; exact hgenv, ⟨pa, rfl⟩⟩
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
    have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run Orc.zero s1 = restL m Orc.zero clM :=
      (Equiv.Whole.GlueF1.callL_eq m Orc.zero n0 hf (Equiv.Sim.L.entryOKa_of_entryOK hok) hnr).trans
        (GlueF4.restL_entryL4 m Orc.zero f fn [] s1 n0).symm
    rw [Glue.runL_nil]
    by_cases hE : ∃ res, EndsF4Fr q F m Orc.zero μ0 x0 cvM clM res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ret v w st' s' μ' y wo =>
        obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF4Fr.sem hE
        refine ⟨.fin wo (.ret v), ?_, ?_⟩
        · rw [ObsV_TauTo h0]
          have hu : ObsV (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK) (.fin {} (.ret v)) := by
            refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
              (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
            show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
            rw [VRun_ret, bind_ret_l]
            simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
              interp_ret, interp_state_ret, ObsV_Ret, and_self]
          have h := GlueF4.ObsV_OutTo (GlueF4.OutTo.bind_left (hV K) mainK) hu
          rwa [GlueF4.Out.append_empty'] at h
        · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
          rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
          simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree]
          exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
      | ub msg msg' s' wo =>
        obtain ⟨hV, l, hL, hEv⟩ := EndsF4Fr.sem hE
        refine ⟨.fin wo .ub, ?_, ?_⟩
        · rw [ObsV_TauTo h0]
          have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
            have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
              bind_void _ _
            rw [this]; exact ObsV_raiseUB msg
          have h := GlueF4.ObsV_OutTo (GlueF4.OutTo.bind_left (hV K) mainK) hu
          rwa [GlueF4.Out.append_empty'] at h
        · rw [Glue.runAt_of_call_err hi (hcall.trans hL)]
          simp only [Equiv.ObsL, List.nil_append, hEv, L.finish, Agree, End.Agree, and_self]
    · let P := Reach4Fr p F
      have hPs : ∀ {a b}, P a → VSteps4Fr q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
      have hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4Fr q F a cv :=
        fun cv ha hx => runHypF4fr_not_excused hrun ha (hq ▸ hx)
      have hN0 : NoEndF4Fr q F m R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
      obtain ⟨d, hd, hdok, hdV⟩ := G3.noEndF4Fr_div hRs hPs hPx hN0
      obtain ⟨c, hc, hlim⟩ := hdV K mainK
      obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
      refine ⟨.div c', hc', ?_⟩
      rw [GlueF4.runAt_of_call_divS hi (hcall.trans hd)]
      exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩
  obtain ⟨oV, hV, hA⟩ := key
  exact ⟨f, pure [], Glue.startL_main0 hmi hf hty, oV, hV, hA⟩

open Equiv.Whole.GlueF1 (tv restL) in
/-- **E2 by lockstep with globals, the heap and `freeze`, `i32 main(i32, ptr)`**:
`GlueF4.e1ok_main_argc_F4` with `StepF4Fr` at `Orc.zero`, conclusion `E2`. -/
theorem e2_main_argc_F4fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF4frD q)
    (hp : Equiv.Fragment.InF4fr p) (hc : Equiv.Corr.CorrP p m)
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
    (hrun : RunHypF4fr p)
    (hlock : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → s1.acts = [] → (s1.mem.meta? pl.blk).isSome = true →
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
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (GlueF4.entryL4 m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4Fr F m q R μ x cv cl) :
    E2 ι p m file := by
  letI : Who := Who.main
  have key : ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) Orc.zero)) := by
    obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hVP, hpin4, hgenv, hFT, hLT, hfs0, hls0, hpp, pl, s1, hs1, hh1, ha1,
      hac1, hm1, hkind, hlive, htg, hAF, hNS, μ0, hM, hPG, hpad, hpr, hGI, hGL, hpadF, hLogI, hCG⟩ :=
      GlueF4.entry_main_argc_F4fr p m q df hq hD hp hc hmain hn hba hni hnd f fn file hfile hargv hmi hf hty hk
        Orc.zero
    have hM4 := GlueF4.modF4_of_inF4fr hp hc
    have hMLG : GlueF4.MemInLogG q (mainPosArgc df b0 s0 pa) := by
      subst hq
      exact Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM4 hba hVP
        (GlueF4.globalsLow_of_inF4frD hM4 hba hVP hD) f file hargv Orc.zero pl s1 hs1 df b0 pa
    obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock F s0 pa pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1 hm1 hkind hlive hpp htg
      hM hAF hNS (Equiv.Ops.noHeap_mainSetupL_run m hs1) hPG hpad hpr hLT hGI hGL hLogI hMLG hCG
      (by
        subst hargv
        obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL hM4 hs1
        intro b o' q' j as hf g pg hpg hb
        have h2 := hgl g pg hpg
        rw [hb, hfr b o' q' j as hf] at h2
        exact Nat.lt_irrefl _ h2)
      (GlueF4.blockSane4_entry_argc_fr hp hc hargv hs1 μ0) hpadF (GlueF4.os_mainSetupL_run m hs1)
    let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
    let x0 := mainPosArgc df b0 s0 pa
    let clM := GlueF4.entryL4 m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hReach : Reach4Fr p F x0 := by
      refine ⟨fv, mainArgs pa, s0, x0, h1, ?_, .refl _, by rw [hq]; exact .inr ⟨hpin4, hVP⟩,
        by rw [hq]; exact hgenv, ⟨pa, rfl⟩⟩
      rw [hq]; exact Equiv.Whole.GlueF3.vMainEntry_argc q F fv s0 pa df b0 hmain hn hfv hb0 hlen
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    have h1' := h1
    rw [he] at h1'
    have h0 : TauTo (Equiv.Whole.runV p) (ITree.bind (tv F cvM K) mainK) :=
      h1'.trans (TauTo.bind_left (Equiv.Whole.GlueF1.callee_enter F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) s0
        df b0 hfv hchk hcc hpa (by simp [mainArgs, hlen]) hb0 Ret) mainK)
    have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run Orc.zero s1 =
        restL m Orc.zero clM :=
      ((Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
        (Equiv.Whole.GlueF1.runBM_run_eq m Orc.zero f fn _ _)).trans (GlueF4.restL_entryL4 m Orc.zero f fn _ s1 n0).symm
    rw [Glue.runL_argv]
    by_cases hE : ∃ res, EndsF4Fr q F m Orc.zero μ0 x0 cvM clM res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ret v w st' s' μ' y wo =>
        obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, ⟨l, hL, hEv⟩, hFB, -, hval, -⟩ := EndsF4Fr.sem hE
        refine ⟨.fin wo (.ret v), ?_, ?_⟩
        · rw [ObsV_TauTo h0]
          have hu : ObsV (ITree.bind (VRun (mcfg_ctx F) (K (.inr v)) st') mainK) (.fin {} (.ret v)) := by
            refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
              (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
            show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
            rw [VRun_ret, bind_ret_l]
            simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
              interp_ret, interp_state_ret, ObsV_Ret, and_self]
          have h := GlueF4.ObsV_OutTo (GlueF4.OutTo.bind_left (hV K) mainK) hu
          rwa [GlueF4.Out.append_empty'] at h
        · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
          rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
          simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree]
          exact ⟨trivial, RetRel_indep μ'.ι ι v w hval⟩
      | ub msg msg' s' wo =>
        obtain ⟨hV, l, hL, hEv⟩ := EndsF4Fr.sem hE
        refine ⟨.fin wo .ub, ?_, ?_⟩
        · rw [ObsV_TauTo h0]
          have hu : ObsV (ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK) (.fin {} .ub) := by
            have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
              bind_void _ _
            rw [this]; exact ObsV_raiseUB msg
          have h := GlueF4.ObsV_OutTo (GlueF4.OutTo.bind_left (hV K) mainK) hu
          rwa [GlueF4.Out.append_empty'] at h
        · rw [Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
          simp only [Equiv.ObsL, hEv, L.finish, Agree, End.Agree, and_self]
    · let P := Reach4Fr p F
      have hPs : ∀ {a b}, P a → VSteps4Fr q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
      have hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4Fr q F a cv :=
        fun cv ha hx => runHypF4fr_not_excused hrun ha (hq ▸ hx)
      have hN0 : NoEndF4Fr q F m R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
      obtain ⟨d, hd, hdok, hdV⟩ := G3.noEndF4Fr_div hRs hPs hPx hN0
      obtain ⟨c, hc, hlim⟩ := hdV K mainK
      obtain ⟨c', hc', hc'ok, hlim'⟩ := ObsV_TauTo_div h0 hc
      refine ⟨.div c', hc', ?_⟩
      rw [GlueF4.runMainL_of_call_divS hs1 (hcall.trans hd)]
      exact ⟨hc'ok, hdok, fun b => (hlim' b).trans (hlim b)⟩
  obtain ⟨oV, hV, hA⟩ := key
  exact ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, hA⟩

end Equiv.Whole.GlueF4fr
