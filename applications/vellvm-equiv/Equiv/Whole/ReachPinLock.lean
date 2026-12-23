import Equiv.Whole.UBFreeF4

/-!
# Every `Reach4` position starts at the lock's entry pair

`GlueF4.Reach4` carries the interpreter's entry pin (`PinF4`): `VPre` at
`s0`, `FunTable`/`LibTable` at `F`, and `a = mainArgs (8, some [1])`. This file uses the pin to put
every `Reach4` position after the lock's entry pair:

* `reach4_entryLock`: for `p`/`m` in `UBFreeF4.Setting`, with `startL m file = some (f, args)`, every
  `Reach4 p F x` has an entry position `x0` with `VSteps4 (lower p) F x0 x`, a pair
  `R_F4 (lower p) ws m F x.st.2.2 o μ0 x0 cv0 cl0` (the lock's relation, `RelF4Lock`), and LLVM2Lean's
  run of `main` is `restL m o cl0` under a continuation that passes errors through.

The `Reach4` witness is identified with the interpreter's own entry: `vpre_det` fixes `s0`, the
definitions' distinct names fix `@main`'s `df` and `b0`, and the pin fixes `a`. `F` is not fixed
(`realPin_unique`); `R_F4`'s entry needs only `FunTable`/`LibTable` at `F`, which the pin gives.
The varargs block is identified by determinism of Vellvm's `alloca`/`store` (`i32 main()`) or by
`alloca_ok`/`store_ok` (`i32 main(i32, ptr)`, the empty varargs struct).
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
open Equiv.Corr (CorrWith lower)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc)
open Equiv.Whole.GlueF4 (Reach4 VSteps4 PinF4)
open Equiv.Whole.RunHypF3 (FTab VPos)

namespace Equiv.Whole.ReachPinLock
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The definitions' names are distinct (a part of `entry_of_F4`'s name condition). -/
theorem defs_nodup {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup) :
    (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup := by
  have h := hnd.sublist (List.sublist_append_left _ _)
  rw [List.map_append] at h
  have h2 := h.sublist (List.sublist_append_right _ _)
  simpa [List.map_map, Function.comp_def] using h2

/-- **The lock's entry pair under every `Reach4` position**: see the module
docstring. -/
theorem reach4_entryLock {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hS : Equiv.Whole.UBFreeF4.Setting p m file) {ws : List Equiv.Corr.FnWit}
    (hcw : CorrWith ws (lower p) m) {f : FnId} {args : M (List Val)}
    (hst : Equiv.Whole.startL m file = some (f, args)) (o : Orc) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) :
    ∃ x0 μ0 cv0 cl0, VSteps4 (lower p) F x0 x ∧
      Equiv.Whole.RelF4.R_F4 (lower p) ws m F x.st.2.2 o μ0 x0 cv0 cl0 ∧
      ∃ (evs : List Event) (K : Except Outcome Ret × St → FVM.T Event (Except Outcome Ret × St)),
        (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
        Equiv.Whole.runL m f args o = FVM.T.prepend evs (Equiv.Whole.GlueF1.restL m o cl0 >>= K) := by
  letI : Who := Who.main
  obtain ⟨hp, hi, hc, hfile, hav⟩ := hS
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, f', fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := Equiv.Whole.entry_of_F4 p m hp hc hd
  have hL : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hi hc
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  obtain ⟨fv, a, s0, x0, ht, he, hs, hVP, hFT, hLT, ha⟩ := hx.pin
  have hgx : x.st.2.2 = s0.2.2 := hs.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)
  rw [hgx]
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', hfv', hb0', hcomb, hal, hsto, rfl⟩ := he
  have hdd : df = df' :=
    (Equiv.Whole.RunHypF3.nodup_map_inj (defs_nodup hnd) hmain' hmain (hn'.trans hn.symm)).symm
  subst hdd
  rw [hb0] at hb0'; cases hb0'
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · -- `i32 main()`
    rw [Equiv.Whole.Glue.startL_main0 hmi hfn hty] at hst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
    obtain ⟨F', fv', pa, s0', h1, hfv, hchk, hVP', hpin4, hgenv, hFT', hLT', hpa8, hfs0, hls0, s1, hi1, hh1,
      ha1, hac1, hAF, hNS, hmemE⟩ :=
      Equiv.Whole.GlueF4.entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f' fn hmi hfn hty hk o
    have hs0 := Equiv.Whole.GlueF4.vpre_det hVP hVP'
    subst hs0
    have hapa : a = mainArgs pa := by rw [ha, hpa8]
    subst hapa
    have hcomb' : combine_lists_varargs (df_args df) (mainArgs pa) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
    rw [hcomb'] at hcomb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
    obtain ⟨σ1', va', hal', σ2', hst', f'', hf''⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans hal')
    simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hsto.symm.trans hst')
    simp only [Prod.mk.injEq, and_true] at e2
    subst e2
    obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmemE σ1 σ2 va hal' hst'
    have hMLG : Equiv.Whole.GlueF4.MemInLogG (lower p) (mainPos0 df b0 s0 σ2 va) := by
      have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
      exact Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
        (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hd) o s1 hi1 mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal') _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst') df b0 va
    obtain ⟨n0, hR0⟩ := Equiv.Whole.RelF4.R_F4_main_entry0 _ ws m hcw hd hL df b0 f' fn hdf hfn hb0 hargs hty
      o F s0 σ2 va f'' s1 μ0 hFT ha1 hf'' hM (Equiv.Whole.RelF4.inF4L_attrs hL hfn) hAF hNS
      (Equiv.Ops.noHeap_initModule_run m hi1).2 hPG hLT hGI hGL hLogI hMLG hCG
      (fun b o' q' j as hfr g pg hpg hb => Equiv.Whole.NoFrag4Call.noFrag_of_initModule
        (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hi1 b o' q' j as hfr)
      (Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi1 μ0) hpadF hac1
      (by rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi1]; rfl)
    have hnr : NorecOK m f' s1 := NorecOK.of_not_mem (by simp [ha1])
    have hcall : (Module.call {} m ⟨.fn f', [], [], {}⟩).run o s1 =
        Equiv.Whole.GlueF1.restL m o (Equiv.Whole.GlueF4.entryL4 m o f' fn [] s1 n0) :=
      (Equiv.Whole.GlueF1.callL_eq m o n0 hfn (Equiv.Sim.L.entryOKa_of_entryOK hok) hnr).trans
        (Equiv.Whole.GlueF4.restL_entryL4 m o f' fn [] s1 n0).symm
    refine ⟨_, μ0, _, _, hs, hR0, [], ?K, ?hK, ?heq⟩
    case heq =>
      rw [T.prepend_nil]
      conv =>
        lhs
        rw [Equiv.Whole.Glue.runL_nil]
        unfold runAt LLVM2Lean.IR.run
        rw [SemM.run_bind, hi1]
        simp only [T.ret_bind, T.prepend_nil]
        rw [runM_call_rootStack, bind_assoc, SemM.run_bind, hcall]
    case hK => intro e s; rfl
  · -- `i32 main(i32, ptr)`
    have hargv : file = "todo" := hav f' fn hmi hfn hty
    rw [Equiv.Whole.Glue.startL_argv hmi hfn hty] at hst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
    obtain ⟨F', fv', pa, s0', h1, hfv, hchk, hVP', hpin4, hgenv, hFT', hLT', hpa8, hfs0, hls0, hpp, pl, s1, hs1,
      hh1, ha1, hac1, hm1, hkind, hlive, htg, hAF, hNS, μ0, hM, hPG, hpad, hpr, hGI, hGL, hpadF, hLogI, hCG⟩ :=
      Equiv.Whole.GlueF4.entry_main_argc_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f' fn file hfile
        hargv hmi hfn hty hk o
    have hs0 := Equiv.Whole.GlueF4.vpre_det hVP hVP'
    subst hs0
    have hapa : a = mainArgs pa := by rw [ha, hpa8]
    subst hapa
    rw [combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen])] at hcomb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
    have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans (alloca_ok _))
    simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hsto.symm.trans (store_ok _ _))
    simp only [Prod.mk.injEq, and_true] at e2
    subst e2
    have hMLG : Equiv.Whole.GlueF4.MemInLogG (lower p) (mainPosArgc df b0 s0 pa) := by
      have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
      exact Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM4 hba hVP
        (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hd) f' file hargv o pl s1 hs1 df b0 pa
    obtain ⟨n0, hR0⟩ := Equiv.Whole.RelF4.R_F4_entry_argc _ ws m hcw hd hL df b0 f' fn hdf hfn hb0 hlen hty hn
      o F s0 pa pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hac1
      (Equiv.Whole.RelF4.os_of_run (by
        unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL
        keepsOs
        exact keepsOs_initModule m : FVM.Fixes StG.os (Equiv.Sim.L.mainSetupL m f' file : M CallTarget))
        hs1 rfl) hm1 hkind hlive hpp htg hM hAF hNS
      (Equiv.Ops.noHeap_mainSetupL_run m hs1) hPG hpad hpr hLT hGI hGL hLogI hMLG hCG
      (by
        subst hargv
        obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL
          (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hs1
        intro b o' q' j as hf g pg hpg hb
        have h2 := hgl g pg hpg
        rw [hb, hfr b o' q' j as hf] at h2
        exact Nat.lt_irrefl _ h2)
      (Equiv.Whole.BlockSane4Entry.blockSane4_entry_argc hp hc hargv hs1 μ0) hpadF
    have hcall : (Module.call {} m ⟨.fn f', [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
        Equiv.Whole.GlueF1.restL m o
          (Equiv.Whole.GlueF4.entryL4 m o f' fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0) :=
      ((Equiv.Sim.L.run_call_main_argv hfn hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
        (Equiv.Whole.GlueF1.runBM_run_eq m o f' fn _ _)).trans
          (Equiv.Whole.GlueF4.restL_entryL4 m o f' fn _ s1 n0).symm
    refine ⟨_, μ0, _, _, hs, hR0, [], fun x => (match x with
        | (.ok a, s') => SemM.run (runM (sem {} m) (MState.ret a rootStack)) o s'
        | (.error e, s') => pure (.error e, s')) >>= fun a => pure (Exec.finish a), ?hK, ?heq⟩
    case heq =>
      rw [T.prepend_nil]
      conv =>
        lhs
        rw [Equiv.Whole.Glue.runL_argv]
        unfold Equiv.Sim.L.runMainL runSetup
        rw [SemM.run_bind, hs1]
        simp only [T.ret_bind, T.prepend_nil]
        rw [runM_call_rootStack, SemM.run_bind, hcall, ← bind_pure_comp, bind_assoc]
      congr 1; funext y; obtain ⟨r, s'⟩ := y
      cases r with
      | ok a => congr 1
      | error e => rfl
    case hK => intro e s; rfl

end Equiv.Whole.ReachPinLock
