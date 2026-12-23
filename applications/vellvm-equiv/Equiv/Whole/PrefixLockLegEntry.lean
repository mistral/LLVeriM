import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockEntryArgcX
import Equiv.Whole.UBFreePrefixLockEntryF4
import Equiv.Whole.F4
import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.UBFreeF4AidFreshEntry
import Equiv.Whole.GlueF4fr

/-!
# Layer 4, leg E: the lock at `@main`'s entry

`PrefixLockL4.leg_entry_stmt`, proved: `leg_entry`. LLVM2Lean's entry is `startL`'s (`entry_of_F4`
splits `i32 @main()` from `i32 @main(i32, ptr)`). At any `VMainEntry` witness `x0` with `PinF4`, the
lock `Lk` holds at `x0` itself (always the right disjunct):

* `x0` is the real entry: the definition is `entry_of_F4`'s `df` (the definitions' names are
  distinct), `combine_lists_varargs` fixes the varargs, and the varargs `alloca`/`store` are
  deterministic (`va_ok`, `alloca_ok`/`store_ok`), so `x0` is `mainPos0 df b0 s0 σ2 va` or
  `mainPosArgc df b0 s0 pa`;
* `R_F4X` at `x0`: `PrefixLockEntryX.R_F4X_main_entry0` / `PrefixLockEntryArgcX.R_F4X_main_argc`, fed
  with `memF3_init_F4_*_log4_exact` (memory and `hEx`), `IntrUnbound` (Vellvm's real entry state,
  `vpre_det` against `PinF4`'s `VPre`) and the lock premises as in `GlueF4E1ok`;
* LLVM2Lean's run: `UBFreePrefixLockEntryF4.lockAt_main0` / `lockAt_main_argc`;
* the resume stack is empty (`x0.callers = []`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockLegEntry

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VMainEntry)
open Equiv.Whole.GlueF4 (PinF4)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc)
open Equiv.Whole.UBFreePrefixLockProofF4 (LockAt)
open Equiv.Whole.PrefixLockL4 (Lk leg_entry_stmt LegCtx)
open LLVM2Lean.IR (Module St Who M FnId Func)
open FVM (Orc)

set_option autoImplicit false

/-- The definitions' names are distinct (`entry_of_F4`'s name condition). -/
theorem defs_nodup {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup) :
    (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup := by
  have h1 := (List.nodup_append.mp hnd).1
  rw [List.map_append] at h1
  have h2 := (List.nodup_append.mp h1).2.1
  rwa [List.map_map] at h2

/-- At a lock position with no callers, `LockAt` is `Lk` (the resume stack is empty). -/
theorem lk_of_lockAt {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {f : FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)}
    {z : VPos} (hz : z.callers = []) (h : LockAt q ws m F genv o f args z) :
    Lk q ws m F genv o f args z := by
  obtain ⟨μ, cv, cl, hR, evs, K, hK, hrun⟩ := h
  refine ⟨μ, cv, cl, evs, K, hR, hK, hrun, ?_⟩
  rw [hz]; trivial

/-- `IntrUnbound` at the entry state pinned by `VPre` (Vellvm's real entry,
`interpreter_main_entry_F4_pre`, and `vpre_det`). -/
theorem intrUnbound_of_vpre (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (df : definition dtyp (cfg dtyp))
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hnd : (((Equiv.Corr.lower p).m_declarations ++
      (Equiv.Corr.lower p).m_definitions.map df_prototype).map dc_name ++
      (Equiv.Corr.lower p).m_globals.map (·.g_ident)).Nodup)
    (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower p) s0) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound (Equiv.Corr.lower p) s0.2.2 := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨F', fv', s0', -, -, -, -, -, hV', -, -, -, hIU, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba
      hnd (Equiv.Whole.HniFX.hni_of_F4 p hp) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  rw [← Equiv.Whole.GlueF4.vpre_det hV' hV]
  exact hIU

/-- **Leg E's core**: `leg_entry_stmt`'s text without `Kept` and with `LegCtx` cut down to the
`CorrWith` it uses, with `Lk` unfolded so that its entry map `μ` also bounds the entry globals
(`GlobalsBound`, `UBFreeF4AidFreshEntry`; read by `ExactThread.entry`). `leg_entry` and
`PrefixLockGenLegEntry.leg_entry_gen` are its instances. -/
theorem leg_entry_core : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file →
    ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
      ∀ ws o, CorrWith ws (Equiv.Corr.lower p) m →
      ∀ (F : FTab) fv a s0 (x0 : VPos),
        VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 →
        PinF4 (Equiv.Corr.lower p) F s0 a →
        ∃ (μ : MemMap) (cv : Equiv.Whole.GlueF1.SegV) (cl : Equiv.Whole.GlueF1.SegL) (evs : List LLVM2Lean.IR.Event)
          (K : Equiv.Whole.PrefixLockL4.KL),
          Equiv.Whole.UBFreePrefixLockProofF4.R_F4X (Equiv.Corr.lower p) ws m F x0.st.2.2 o μ x0 cv cl ∧
          (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
          Equiv.Whole.runL m f args o = FVM.T.prepend evs (Equiv.Whole.GlueF1.restL m o cl >>= K) ∧
          Equiv.Whole.PrefixLockL4.ResumeOK (Equiv.Corr.lower p) ws m F x0.st.2.2 o μ x0 x0.callers cv.s0
            cv.dt cl.s0 K ∧
          Equiv.Whole.UBFreeF4AidFresh.GlobalsBound μ (globals x0.st) := by
  intro p m file hS
  obtain ⟨hp, hi, hc, -, hargcF⟩ := hS
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.entry_of_F4 p m hp hc hd
  have hL := Equiv.Corr.inF4L_of_corrP hd hp hi hc
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := Equiv.Ops.NoPadOfInF4.noPadF4_of_inF4 hp hc
  have hna := Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp
  have hnt := Equiv.Whole.GlueF4.globalsNoTail_of_inF4D hd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · -- `i32 @main()`
    refine ⟨f, pure [], Glue.startL_main0 hmi hf hty, ?_⟩
    intro ws o hCW F fv a s0 x0 he hP
    obtain ⟨hV, hFT, hLT, rfl⟩ := hP
    obtain ⟨df', b0', bs, vs, σ1, σ2, va, hdf', hn', -, hb0', hcomb, hal, hst, rfl⟩ := he
    have hdd : df' = df :=
      Equiv.Whole.RunHypF3.nodup_map_inj (defs_nodup hnd) hdf' hmain (hn'.trans hn.symm)
    subst hdd
    rw [hb0] at hb0'; cases hb0'
    have hc2 : combine_lists_varargs (df_args df') (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
      rw [hargs]; rfl
    rw [hc2] at hcomb; cases hcomb
    -- the varargs frame: `va_ok` and determinism
    obtain ⟨σ1', va', hal', σ2', hst', f', hf'⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans hal')
    obtain ⟨rfl, e1'⟩ := Prod.mk.inj e1
    cases e1'
    have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans hst')
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    -- LLVM2Lean's `initModule` and the entry memory
    obtain ⟨s1, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 hp hc hd o
    have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
    have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hV hd
    obtain ⟨μ0, ⟨hM3, hAF, hNS, hPG, hGR, hGL, hpadF, hLogI, hCG, hEx⟩, hGB⟩ :=
      Equiv.Whole.UBFreeF4AidFresh.memF3_init_F4_main0_log4_exact_gb hM hba hV hlow hnp hna hnt o s1 hrun
        mainVaT 1 none (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
    have hMLG := Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM hba hV hlow o s1 hrun mainVaT 1 none
      (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df' b0 va
    have hIU := intrUnbound_of_vpre p m hp hc df' hba hnd hmain hn hV
    have hR := Equiv.Whole.PrefixLockEntryX.R_F4X_main_entry0 (Equiv.Corr.lower p) ws m hCW hd hL df' b0 f fn
      hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hFT hQ.1 hf' hM3 (Equiv.Whole.RelF4.inF4L_attrs hL hf)
      hAF hNS (Equiv.Ops.noHeap_initModule_run m hrun).2 hPG hLT hGR hGL hLogI hMLG hCG
      (fun b o' q' j as hfr g pg hpg hb => Equiv.Whole.NoFrag4Call.noFrag_of_initModule hM hrun b o' q' j as hfr)
      (Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hrun μ0) hpadF hQ.2.2 hEx hIU
      (Equiv.Whole.GlueF4.os_initModule_run m hrun)
    obtain ⟨n, hR⟩ := hR
    obtain ⟨K, hK, hrunK⟩ := Equiv.Whole.UBFreePrefixLockEntryF4.runL_nil_call m f o hrun
    have hnr : LLVM2Lean.IR.NorecOK m f s1 := LLVM2Lean.IR.NorecOK.of_not_mem (by simp [hQ.1])
    have hcall : (haveI : Who := Who.main; (LLVM2Lean.IR.Module.call {} m ⟨.fn f, [], [], {}⟩ :
        M LLVM2Lean.IR.Ret).run o s1) =
        Equiv.Whole.GlueF1.restL m o (Equiv.Whole.GlueF4.entryL4 m o f fn [] s1 n) :=
      (Equiv.Whole.GlueF1.callL_eq m o n hf (Equiv.Sim.L.entryOKa_of_entryOK hok) hnr).trans
        (Equiv.Whole.GlueF4.restL_entryL4 m o f fn [] s1 n).symm
    exact ⟨μ0, _, _, [], K, hR, hK, by rw [hrunK, hcall], trivial, hGB⟩
  · -- `i32 @main(i32, ptr)`
    refine ⟨f, _, Glue.startL_argv hmi hf hty, ?_⟩
    intro ws o hCW F fv a s0 x0 he hP
    have hargv := hargcF f fn hmi hf hty
    obtain ⟨hV, hFT, hLT, rfl⟩ := hP
    obtain ⟨df', b0', bs, vs, σ1, σ2, va, hdf', hn', -, hb0', hcomb, hal, hst, rfl⟩ := he
    have hdd : df' = df :=
      Equiv.Whole.RunHypF3.nodup_map_inj (defs_nodup hnd) hdf' hmain (hn'.trans hn.symm)
    subst hdd
    rw [hb0] at hb0'; cases hb0'
    rw [combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen])] at hcomb
    cases hcomb
    have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans (alloca_ok _))
    obtain ⟨rfl, e1'⟩ := Prod.mk.inj e1
    cases e1'
    have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans (store_ok _ _))
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    obtain ⟨pl, s1, hs1⟩ :=
      Equiv.Ops.InitModuleNoOomF4.mainSetupL_ret_inF4 hp hc hd f file (by subst hargv; decide +kernel) o
    have hQ := Equiv.Ops.MemInvInitF4.mainSetupL_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hs1
    have hlow := Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hV hd
    obtain ⟨μ0, hM3, hpr, hAF, hNS, hPG, hGR, hGL, hsome, hkind, hlive, -, hpad, hpadF, hLogI, hCG, hE⟩ :=
      Equiv.Whole.UBFreeF4ConverseEntry.memF3_init_F4_argc_log4_exact hM hba hV hlow hnp hna hnt f file
        hargv o pl s1 hs1
    have hMLG := Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM hba hV hlow f file hargv o pl s1 hs1
      df' b0 (Z.ofInt 8, some [N.ofNat 1])
    have hNFG : Equiv.Whole.GlueF4.NoFragG s1 := by
      subst hargv
      obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL hM hs1
      intro b o' q' j as hf g pg hpg hb
      have h2 := hgl g pg hpg
      rw [hb, hfr b o' q' j as hf] at h2
      exact Nat.lt_irrefl _ h2
    have hIU := intrUnbound_of_vpre p m hp hc df' hba hnd hmain hn hV
    have hR := Equiv.Whole.PrefixLockEntryArgcX.R_F4X_main_argc (Equiv.Corr.lower p) ws m hCW hL df' b0 f fn
      hdf hf hb0 hlen hty hn o F s0 (Z.ofInt 8, some [N.ofNat 1]) pl s1 μ0 hFT hQ.1 hQ.2.2 hsome hkind hlive
      ⟨_, _, rfl⟩ hM3 hAF hNS (Equiv.Ops.noHeap_mainSetupL_run m hs1) hPG hpad hpr hLT hGR hGL hLogI hMLG
      hCG hNFG (Equiv.Whole.BlockSane4Entry.blockSane4_entry_argc hp hc hargv hs1 μ0) hpadF
      (Equiv.Whole.PrefixLockEntryArgcX.hEx_of_argc_exact hE) hIU
      (Equiv.Whole.GlueF4.os_mainSetupL_run m hs1)
    have hGB := Equiv.Whole.UBFreeF4AidFresh.globalsBound_argc_entry hM hba hV hM3 hGR
    obtain ⟨n, hR⟩ := hR
    letI : Who := Who.main
    obtain ⟨K, hK, hrunK⟩ := Equiv.Whole.UBFreePrefixLockEntryF4.runL_argv_call m f file o hs1
    have hcall : (haveI : Who := Who.main; (LLVM2Lean.IR.Module.call {} m
        ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ : M LLVM2Lean.IR.Ret).run o s1) =
        Equiv.Whole.GlueF1.restL m o
          (Equiv.Whole.GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n) :=
      ((Equiv.Sim.L.run_call_main_argv (cfg := {}) hf hty hlpa hnr hsp hmem hQ.1
        (by simp [LLVM2Lean.IR.FrameRoom]) hsome).trans
        (Equiv.Whole.GlueF1.runBM_run_eq m o f fn _ _)).trans
        (Equiv.Whole.GlueF4.restL_entryL4 m o f fn _ s1 n).symm
    exact ⟨μ0, _, _, [], K, hR, hK, by rw [hrunK, hcall], trivial, hGB⟩

/-- **Leg E** (`PrefixLockL4.leg_entry_stmt`): at `@main`'s entry the lock `Lk` holds.

The proof does not use the statement's premises `Kept`, `EntryPinF4`, `GenvPin` or `ArgsPin`.
Leg E therefore holds without those pins; it needs only `Setting`, `LegCtx`'s `CorrWith` and `PinF4`
(`VPre`, `FunTable`, `LibTable`, `a = mainArgs …`): see `leg_entry_core`. -/
theorem leg_entry : leg_entry_stmt := by
  intro p m file hS _hKept
  obtain ⟨f, args, hst, h⟩ := leg_entry_core p m file hS
  exact ⟨f, args, hst, fun ws o hctx F fv a s0 x0 _hT he _ _ _ hP =>
    .inr (by
      obtain ⟨μ, cv, cl, evs, K, h1, h2, h3, h4, -⟩ := h ws o hctx.2.2.1 F fv a s0 x0 he hP
      exact ⟨μ, cv, cl, evs, K, h1, h2, h3, h4⟩)⟩

end Equiv.Whole.PrefixLockLegEntry
