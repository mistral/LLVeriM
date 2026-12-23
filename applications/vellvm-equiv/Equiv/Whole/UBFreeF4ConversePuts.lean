import Equiv.Whole.UBFreeF4Converse4

/-!
# Layer 2: the `puts` kind (`converse4_puts`)

At a lock-related head that is
`GlueF4.BadPutsByte` (Vellvm's `puts` reads a non-`i8` byte before any zero), LLVM2Lean's rest of
the segment ends in UB with no events: its `puts` reads the same string with `readCStr`, which is
UB on the poison byte (Libc `CStr.lean:48-51`), or reads past the block (`PutsUbF4L.puts_call_past`).

The inv's 5th conjunct `IntrUnbound q genv` (every intrinsic declaration is unbound in `genv`)
rules out that the callee is an intrinsic: Vellvm's
`handle_global` fails on an unbound name, so `EvalTo` cannot reach `puts`'s address through it.
-/

namespace Equiv.Whole.UBFreeF4Converse4

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos SegAt ptrOf)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable logG withLogG)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 InvF4)
open LLVM2Lean.IR (Module Mem St)

/-! ## Helpers -/

theorem vis_ty {E : Type → Type} {R X Y : Type} {e : E X} {k : X → itree E R} {e' : E Y} {k' : Y → itree E R}
    (h : Vis e k = Vis e' k') : X = Y := by
  have := congrArg observe h
  simp only [observe_Vis] at this
  injection this

theorem dvalue_ne_unit : dvalue ≠ Unit := by
  intro h
  have h1 : cast h (DVALUE_Base DVALUE_None) = cast h (DVALUE_Base DVALUE_Poison) := rfl
  have := congrArg (cast h.symm) h1
  simp at this

theorem dvalue_ne_empty : dvalue ≠ Empty := by
  intro h
  exact (cast h (DVALUE_Base DVALUE_None)).elim

theorem puts_vis (cc : cconv) (dt t : dtyp) (p : ptr) :
    ∃ (k : dvalue → CFGtop (exc ⊕ dvalue)) (e : CFGEtop dvalue),
      Vellvm.Semantics.Libraries.puts_denotation cc dt [(t, DVALUE_Base (DVALUE_Pointer p))] = Vis e k := by
  rw [Equiv.Whole.LibIOF4.Puts.puts_tree]
  have hz : (Vellvm.Semantics.Interfaces.IPtr.from_Z (0 : Z) : Vellvm.Semantics.EOU.EOU Z) =
      Vellvm.Semantics.EOU.raise_ret (show Z from 0) := rfl
  obtain ⟨a, pr⟩ := p
  have hp : ∃ q, ptr_byte_offset (a, pr) (0 : Z) = Vellvm.Semantics.EOU.raise_ret q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := hp
  simp only [Vellvm.Semantics.Libraries.i8_str_index, hz, EOU_to_itree, ITree.pure_eq, ITree.bind_eq, bind_ret_l, hq]
  simp only [load, ITree.trigger, bind_vis, fmap_eq, map_vis]
  exact ⟨_, _, rfl⟩

theorem putchar_vis (cc : cconv) (dt t : dtyp) (p : ptr) :
    ∃ (k : Empty → CFGtop (exc ⊕ dvalue)) (e : CFGEtop Empty),
      Vellvm.Semantics.Libraries.putchar_denotation cc dt [(t, DVALUE_Base (DVALUE_Pointer p))] = Vis e k := by
  simp only [Vellvm.Semantics.Libraries.putchar_denotation, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, fmap_eq, map_vis]
  exact ⟨_, _, rfl⟩

theorem denote_function_ne_vis_dvalue (df : definition dtyp (cfg dtyp))
    (hA : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue))
    (e : CFGEtop dvalue) (k : dvalue → CFGtop (exc ⊕ dvalue)) :
    denote_function df cc dt args ≠ Vis e k := by
  intro h
  rw [denote_function_eq, apply_args_attrs_nil _ hA] at h
  generalize Vellvm.Semantics.Attributes.check_cconv _ _ _ = c at h
  cases c with
  | raise_ub s =>
    simp only [EOU_to_itree, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h
    exact dvalue_ne_empty (vis_ty h).symm
  | raise_error s =>
    simp only [EOU_to_itree, raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h
    exact dvalue_ne_empty (vis_ty h).symm
  | raise_oom s =>
    simp only [EOU_to_itree, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h
    exact dvalue_ne_empty (vis_ty h).symm
  | raise_ret u =>
    simp only [EOU_to_itree, ITree.pure_eq, ITree.bind_eq, bind_ret_l, push_call_frame] at h
    generalize combine_lists_varargs _ _ = c2 at h
    cases c2 with
    | raise_ret p =>
      simp only [EOU_to_itree, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_bind, mem_push_eq, bind_vis] at h
      exact dvalue_ne_unit (vis_ty h).symm
    | _ =>
      simp only [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis, bind_bind] at h
      exact dvalue_ne_empty (vis_ty h).symm

section
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local Vellvm.Semantics.Handlers.Memory
theorem VRun_gread_none (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R) (s : FusedS)
    (h : Maps.lookup x (globals s) = none) :
    ∃ (e : MCFGEbot Empty) (k' : Empty → MCFGbot (FusedS × R)),
      VRun ctx (Vis (glE (GlobalRead x)) k) s = Vis e k' := by
  obtain ⟨m, ls, g⟩ := s
  simp only [globals] at h
  simp only [VRun, glE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_global, on_genv,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [Vellvm.Semantics.Handlers.handle_global_debug, Vellvm.Semantics.Handlers.handle_global, Vellvm.Semantics.Handlers.update_globals_ref, h, ITree.pure_eq, ITree.bind_eq,
    bind_ret_l, ITree.stateT_bind_app, ITree.stateT_pure_app]
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, ITree.bind_eq, map_vis, fmap_eq]
  exact ⟨_, _, rfl⟩

end


open LLVM2Lean.IR in
theorem readCStr_ub_bad (mem : Mem) (q : Ptr) (kk : BlockMeta) (hk : mem.meta? q.blk = some kk)
    (hck : mem.check q 1 1 .read = .ok kk) (hkl : kk.live ≠ .dead) (hsz : kk.size < 2 ^ 64)
    (n : Nat) (hn : q.off.toNat + n = kk.size)
    (R : Nat → dvalue → Prop) (hdet : ∀ j x y, R j x → R j y → x = y)
    (hB : ∀ j < n, (∃ w : BitVec 8, mem.loadU (.int 8) (.val (q.add j)) 1 = .ok (.int 8 (.val w)) ∧
        R j (DVALUE_Base (DVALUE_I 8 (Equiv.Bridge.Int.ofBV 8 w)))) ∨
      (∃ d v, R j d ∧ Equiv.Whole.GlueF4.isI8 d = false ∧
        mem.loadU (.int 8) (.val (q.add j)) 1 = .ok v ∧ ∀ b : BitVec 8, v ≠ .int 8 (.val b)))
    (k : Nat) (hj : ∀ j < k, ∃ b, R j (DVALUE_Base (DVALUE_I 8 b)) ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false)
    (d : dvalue) (hdk : R k d) (hd : Equiv.Whole.GlueF4.isI8 d = false) :
    ∃ why, mem.readCStr (.val q) none = .error (.ub why) := by
  have hpre : ∀ j, j < k → j < n → ∃ b : BitVec 8,
      mem.loadU (.int 8) (.val (q.add j)) 1 = .ok (.int 8 (.val b)) ∧ b ≠ 0 := by
    intro j hjk hjn
    obtain ⟨b, hR, hb⟩ := hj j hjk
    rcases hB j hjn with ⟨w, hl, hw⟩ | ⟨d', v, hd', hi, -, -⟩
    · refine ⟨w, hl, ?_⟩
      intro h0
      have := hdet j _ _ hR hw
      cases this
      rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_ofBV 8 (w : BitVec (positive.toNat 8)),
        Equiv.Bridge.Int.toBV_zero] at hb
      subst h0
      exact absurd hb (by decide)
    · have := hdet j _ _ hR hd'
      subst this
      exact Bool.noConfusion (hi.symm.trans (rfl : Equiv.Whole.GlueF4.isI8 (DVALUE_Base (DVALUE_I 8 _)) = true))
  rcases Nat.lt_or_ge k n with hkn | hkn
  · rcases hB k hkn with ⟨w, -, hw⟩ | ⟨d', v, hd', -, hv, hnv⟩
    · have := hdet k _ _ hdk hw
      subst this
      exact Bool.noConfusion (hd.symm.trans (rfl : Equiv.Whole.GlueF4.isI8 (DVALUE_Base (DVALUE_I 8 _)) = true))
    · have hh := Mem.hiddenAt_of_check_ok hck
      unfold Mem.readCStr
      simp only [Mem.deref, Bind.bind, Except.bind, hck, hh, hk, Option.map_some, Option.getD_some,
        Option.getD_none, Bool.false_eq_true, ↓reduceIte]
      simp only [show (kk.live = .dead) = False from propext ⟨hkl, False.elim⟩, ↓reduceIte]
      exact Equiv.Whole.UBFreeF4Converse.readCStr_go_ub mem q _ k (by omega)
        (fun i hi => hpre i hi (by omega)) (.inr ⟨v, hv, hnv⟩) _ 0 #[] (Nat.zero_le _)
  · exact ⟨_, Equiv.Whole.LibIOF4.Puts.readCStr_ub_of_loads mem q kk hk hck hkl hsz
      (fun i hi => by
        obtain ⟨b, hb, hb0⟩ := hpre i (by omega) (by omega)
        exact ⟨b, hb0, hb⟩)⟩

section
open Equiv.Whole.PutsStrF4

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
theorem puts_byte_case' (μ : MemMap) (s : VState) (m : Mem) (h : MemRel μ s m)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hacc : AccessOk m (blockPtr b addr base) 1 1 (μ.size aid) false)
    (hnopad : μ.pad b (blockPtr b addr base).off.toNat = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉ m.readBytes b (blockPtr b addr base).off.toNat 1)
    (k : BlockMeta) (hck : m.check (blockPtr b addr base) 1 1 .read = .ok k) :
    (∃ w : BitVec 8, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok (.int 8 (.val w)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s =
        Ret (s, DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w)))) ∨
    (∃ d v, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d) ∧
      Equiv.Whole.GlueF4.isI8 d = false ∧
      m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v ∧ ∀ w : BitVec 8, v ≠ .int 8 (.val w)) := by
  have h1 : (Ty.int 8).storeSize = 1 := rfl
  have H := load_agree_scalar μ s m h (.DTYPE_I 8) (.int 8) (TyRel.int 8)
    (Or.inl ⟨8, rfl, by decide⟩) rfl (storeSizeAgree_int 8) (by rw [h1]; decide) addr aid b base hι hoff 1
    (by rw [h1]; exact hacc)
    (fun i hi => by rw [h1] at hi; have : i = 0 := by omega
                    subst this; simpa using hnopad) (by rw [h1]; exact hnf)
  rw [memM_interp_eq_runMemE]
  have hok : ∃ v, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v := by
    rw [loadU_val _ _ _ _ rfl, h1, hck]
    have hnf' := frag_not_mem_bytesOf m k (blockPtr b addr base) 1 hnf
    have hr := read_core μ s m h addr aid b base hι (by omega) hoff.2 1 1 (by omega) hacc
      (fun i hi => by have : i = 0 := by omega
                      subst this; simpa using hnopad)
    rw [hck] at hr
    revert hr
    generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat 1)) s = r
    intro hr
    cases hr with
    | val a _ hh =>
      obtain ⟨s', vbs⟩ := a
      obtain ⟨-, -, hlv, hll, hrel, -⟩ := hh
      have hall : Bytes.AllBits (m.bytesOf k (blockPtr b addr base) 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨v, pm, he, -⟩ := byte_val (hrel i (by omega) hi) (fun p j as h => hnf' p j as (h ▸ hx))
        exact ⟨v, pm, he⟩
      simp only [Except.bind]
      rw [Fixed.loadRefusal_of_allBits hall]
      exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hok
  rw [hv] at H
  revert H
  generalize runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = r
  intro H
  cases H with
  | val a _ hv' =>
    obtain ⟨σ, d⟩ := a
    obtain ⟨rfl, -, hvr⟩ := hv'
    cases hvr with
    | int _ x =>
      refine .inl ⟨Int.toBV 8 x, hv, ?_⟩
      rw [Int.ofBV_toBV]; rfl
    | poison _ t ht =>
      refine .inr ⟨_, _, rfl, rfl, hv, ?_⟩
      intro w hw
      have : t = .int 8 := by simpa [toTy?] using ht.symm
      subst this
      exact absurd hw (by simp [Val.poisonOf, Val.fill])

end

open Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1 Equiv.Whole.RelF4 in
/-- **The `puts` kind of the converse.** A `BadPutsByte` head makes LLVM2Lean's rest of the
segment end in UB with no events. -/
theorem converse4_putsG (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExactAcc q F μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.GlueF4.BadPutsByte F x) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') := by
  letI : Who := Who.main
  obtain ⟨id, dt, f, t, e, pa, anns, obs, md, rest', fv, sp, k, dK, hcode, hEf, hlk, hEe, hj, hdk, hi8⟩ :=
    hbad
  generalize hargs : [((t, e), pa)] = args at hcode
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrun, hfuel, hpos, hRoots, hActs, hLGx⟩ := hM
  have hInv := hinv.1
  have hIU := hinv.2.2.2.2
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, f) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  subst hfe hobs
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name sN))) args anns []), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  -- Vellvm's callee value `fv` is `@sN`'s binding in `genv`
  have hgx : ∀ v, RM.find (Vellvm.Syntax.LLVMAst.raw_id.Name sN) genv = some v → fv = v := by
    intro v hv
    have hv' : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name sN) (globals x.st) = some v := by
      rw [hpst]; show RM.find _ (globals st) = _; rw [hgst]; exact hv
    exact Equiv.Whole.RunHypF3Reach.EvalTo.det hEf (Equiv.Whole.PutsStrF4.evalTo_global hv')
  -- `puts_denotation` is a `Vis` at a pointer argument
  obtain ⟨kP, eP, hP⟩ := puts_vis (anns_cconv anns) dt t sp
  -- not a definition: `denote_function` is never `puts_denotation`
  have hnotdef : Vellvm.Syntax.LLVMAst.raw_id.Name sN ∉ Equiv.Corr.defNamesD q := by
    intro hin
    obtain ⟨dfg, hdgm, hnmg⟩ := List.mem_map.1 hin
    obtain ⟨fv', hfv', hlk'⟩ := hT.2 dfg hdgm
    rw [hnmg] at hfv'
    rw [hgx _ hfv', hlk'] at hlk
    injection hlk with hlk
    exact denote_function_ne_vis_dvalue dfg (inF4D_hA hD dfg hdgm).2.1 (anns_cconv anns) dt
      [(t, DVALUE_Base (DVALUE_Pointer sp))] eP kP (by rw [hlk]; exact hP)
  -- not an intrinsic declaration: it is unbound (`IntrUnbound`), so `EvalTo` cannot reach `fv`
  have hnotintr : Vellvm.Syntax.LLVMAst.raw_id.Name sN ∈ Equiv.Corr.declNamesD q →
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sN = none := by
    intro hin
    cases hli : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sN with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hin
      have hn := hIU vd hvd (by
        rw [hnm]; simp [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic, hli])
      rw [hnm] at hn
      have hn' : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name sN) (globals x.st) = none := by
        rw [hpst]; show RM.find _ (globals st) = _; rw [hgst]; exact hn
      have h1 := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hEf
      rw [Equiv.Sim.Call.denote_exp'_global] at h1
      obtain ⟨e', k', h2⟩ := VRun_gread_none (mcfg_ctx F) _ Ret x.st hn'
      rw [h2] at h1
      exact Equiv.Whole.GlueExamples.TauTo_ret_vis h1 (.refl _)
  have hcall' := hcall
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hcall'
  have hin : Vellvm.Syntax.LLVMAst.raw_id.Name sN ∈ Equiv.Corr.declNamesD q := by
    rcases hcall'.1.1.1.1.1.1.1.1 with h | h
    · exact absurd h hnotdef
    · exact h
  have hli := hnotintr hin
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (Vellvm.Syntax.LLVMAst.raw_id.Name sN)) : exp dtyp) = none := by
    simp [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hli]
  rcases libName_of_decl hD hin hni with hpn | hpn
  rotate_left
  · -- `putchar`: its library entry is not `puts_denotation`
    exfalso
    have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar"),
        Vellvm.Semantics.Libraries.putchar_denotation) ∈
        Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
      unfold Vellvm.Semantics.Libraries.library_functions
      refine List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl))), ?_⟩
      refine List.any_eq_true.2 ⟨_, hpn ▸ hin, ?_⟩
      simp only [decide_eq_true_eq]; rfl
    obtain ⟨fv', hfv', hlk'⟩ := hLib _ hmemL
    have hfv'' : RM.find (Vellvm.Syntax.LLVMAst.raw_id.Name sN) genv = some fv' := by
      rw [hpn]; exact hfv'
    rw [hgx _ hfv'', hlk'] at hlk
    injection hlk with hlk
    have hlk : Vellvm.Semantics.Libraries.putchar_denotation = Vellvm.Semantics.Libraries.puts_denotation := hlk
    obtain ⟨kC, eC, hC'⟩ := putchar_vis (anns_cconv anns) dt t sp
    rw [hlk, hP] at hC'
    exact dvalue_ne_empty (vis_ty hC')
  have hsN : sN = string.ofString "puts" := by injection hpn
  subst hsN
  have hf : Equiv.FragX.nm "puts" ∈ Equiv.Corr.declNamesD q := hin
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "puts" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
      exact hnotdef (List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm]⟩)
    | external hd hn => exact ⟨_, _, rfl, hd, hn⟩
    | intrinsic hi =>
      exfalso
      simp [Equiv.Corr.memIntr?, hli] at hi
  -- the declaration's facts
  have hname : dc.name = "puts" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .puts := by rw [hname]; rfl
  have hbi : dc.builtin? = some .puts := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.puts.ty := hrel.ty_eq hpin
  have hdok := List.all_eq_true.1 hD.declOk vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  have hpaE : ∀ a ∈ dc.paramAttrs, a = {} := by
    have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  have hraE : dc.retAttrs = {} := by
    have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hcall'' := hcall
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall''
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hlibA⟩, -⟩, hFa⟩, hann⟩, -⟩, -⟩, -⟩, -⟩ := hcall''
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hpo : ∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true := by
    intro p hp
    have h := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.all_eq_true, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo p hp'⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.CallF4.args_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hARm hFt hgo hxa hc
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `ptr` argument
  have hpars : c.args.map (·.ty) = [.ptr 0] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .ptr 0 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hps0, hsrc0⟩ := hp 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  have hstrF : ∃ (addr : Z) (aid : N) (bk : LLVM2Lean.IR.BlockId) (base : Z) (aa : BitVec 64)
      (kk : LLVM2Lean.IR.BlockMeta) (n : Nat),
      dv0 = DVALUE_Base (DVALUE_Pointer (addr, some [aid])) ∧
      w0 = .ptr (.val (Equiv.Ops.blockPtr bk addr base)) ∧ μ.ι.blockOf aid = some (bk, base) ∧
      0 < n ∧ addr.toInt - base.toInt + n = (μ.size aid : Int) ∧
      (Equiv.Ops.blockPtr bk addr base).off.toNat + n = kk.size ∧
      (∀ i < n,
        (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
        Equiv.Ops.AccessOk s.mem ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
        μ.pad bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat = false ∧
        (∀ p j as, LLVM2Lean.IR.Byte.frag p j as ∉
          s.mem.readBytes bk ((Equiv.Ops.blockPtr bk addr base).add i).off.toNat 1) ∧
        s.mem.check ((Equiv.Ops.blockPtr bk addr base).add i) 1 1 .read = .ok kk) ∧
      (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr bk addr base)).addr? s.mem = some aa ∧
      s.mem.meta? bk = some kk ∧ s.mem.hiddenAt bk = false ∧ kk.live ≠ .dead ∧
      s.accessFree = true := by
    have hlibA' : Equiv.Corr.libArgsOkD (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q)
        (Equiv.FragX.nm "puts") [p0.1.2] = true := by simpa [Equiv.FragX.nm] using hlibA
    obtain ⟨g, hge, hgn⟩ := puts_arg_global hf hlibA'
    have hat0' := hat0
    rw [hge] at hat0'
    rw [hge] at hsrc0
    exact puts_global_arg hD hG hGLog hInv.2.2.1 hInv.2.2.2.1 hMF.inv hInv.2.2.2.2.2
      hFL.2.2.2.2.2.1 hgn hat0' hsrc0
  obtain ⟨addr, aid, bk, base, aa, kk, n, rfl, rfl, hι, hn0, hvsz, hksz, hbyte, haa, hkk, hhid,
    hkl, hpass⟩ := hstrF
  have hck0 : s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk := by
    have := (hbyte 0 hn0).2.2.2.2
    rwa [LLVM2Lean.IR.Ptr.add_zero] at this

  -- Vellvm's string pointer `sp` is the argument's value `dv0`
  have hat0' : Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
      some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
    rw [hpst, hgst]; exact hat0
  obtain rfl : p0 = ((t, e), pa) := by
    simp only [List.cons.injEq, and_true] at hargs; exact hargs.symm
  have hsp : sp = (addr, some [aid]) := by
    have h := Equiv.Whole.RunHypF3Reach.EvalTo.det hEe
      (fun r _ kk' => Equiv.Sim.InstrF4Mem.VRun_atom4 r _ _ kk' _ _ hat0')
    injection h with h; injection h
  subst hsp
  rw [hpst] at hj hdk
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ p ∈ [a0].zip [(.ptr (.val (Equiv.Ops.blockPtr bk addr base)) : Val)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [(.ptr (.val (Equiv.Ops.blockPtr bk addr base)) : Val)],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨hcb_of_InF4L hL hfn, htfe ht⟩) rfl hev
  -- LLVM2Lean: `puts`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1
  -- LLVM2Lean: `readCStr` is UB at the poison byte
  let R : Nat → dvalue → Prop := fun j v =>
    Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j)) st v st
  have hdet : ∀ j a b, R j a → R j b → a = b := fun j a b ha hb => (Equiv.Whole.RunHypF3Reach.RunsTo.det ha hb).1
  have hB : ∀ j < n, (∃ w : BitVec 8, s.mem.loadU (.int 8) (.val ((Equiv.Ops.blockPtr bk addr base).add j)) 1 =
        .ok (.int 8 (.val w)) ∧ R j (DVALUE_Base (DVALUE_I 8 (Equiv.Bridge.Int.ofBV 8 w)))) ∨
      (∃ d v, R j d ∧ Equiv.Whole.GlueF4.isI8 d = false ∧
        s.mem.loadU (.int 8) (.val ((Equiv.Ops.blockPtr bk addr base).add j)) 1 = .ok v ∧
        ∀ b : BitVec 8, v ≠ .int 8 (.val b)) := by
    intro j hjn
    obtain ⟨hoff, hacc, hpad, hnf, hck⟩ := hbyte j hjn
    have hoff' : 0 ≤ (Z.ofInt (addr.toInt + j)).toInt - base.toInt ∧
        (Z.ofInt (addr.toInt + j)).toInt - base.toInt < 2 ^ 64 := by
      rw [Z.toInt_ofInt]; exact hoff
    rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add] at hacc hpad hnf hck ⊢
    rcases puts_byte_case' μ st.1 s.mem hMF.inv.rel _ aid bk base hι hoff' hacc hpad hnf kk hck with
      ⟨w, hl, hv⟩ | ⟨d', v, hv, hd', hl, hne⟩
    · exact .inl ⟨w, hl, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ j st _ hv⟩
    · exact .inr ⟨d', v, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ j st _ hv, hd', hl, hne⟩
  have hfit := hMF.inv.wf.fits hkk
  obtain ⟨why, hr⟩ := readCStr_ub_bad s.mem (Equiv.Ops.blockPtr bk addr base) kk hkk hck0 hkl
    (by omega) n hksz R hdet hB k hj dK hdk hi8
  obtain ⟨s', hL⟩ := Equiv.Whole.PutsUbF4L.puts_call_err m dI dc (Equiv.Ops.blockPtr bk addr base) aa
    ([a0].map (·.ty)) {} o s _ hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK haa hr
  refine ⟨why, s', fun X => ?_⟩
  obtain ⟨kL, hkL, -⟩ := hLc X
  rw [hrun X]
  show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
  rw [hkL, hL]
  rfl

open Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1 Equiv.Whole.RelF4 in
/-- **The `puts` kind of the converse.** A `BadPutsByte` head makes LLVM2Lean's rest of the
segment end in UB with no events. -/
theorem converse4_puts (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : Equiv.Whole.GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (fun ρ mem => InvF4 μ (Equiv.Corr.argvOf d) x cl ρ mem ∧ LogExact q μ x mem ∧
        ConstExact q μ x mem ∧ HeapAlivePos mem ∧ IntrUnbound q genv) (some x))
    (hbad : Equiv.Whole.GlueF4.BadPutsByte F x) :
    ∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s') :=
  converse4_putsG q ws m F genv o hC hD hL hH hS hG hGLog hLib
    (hM.mono_inv fun _ _ h => ⟨h.1, logExactAcc_of_logExact h.2.1, h.2.2⟩) hbad

end Equiv.Whole.UBFreeF4Converse4
