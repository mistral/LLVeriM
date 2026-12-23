import Equiv.Whole.LockCallF4
import Equiv.Whole.StartLinkRoomUStack
import Equiv.Whole.ArgvStrChainCall
import Equiv.Whole.StartLinkRoomUCaller

/-!
# case 4 (call): the defined-callee producer at pinned witnesses

The F4 port of `ArgvStrEq.callF6At_of_mid` (ArgvStrChainCall.lean), for the chain `ChainF4` of
`reachL_lockPairAt_stmt` (`StartLinkRoomULock`), at an arbitrary oracle `o`. At a block position
`MidBlockF4At … lb b isp isr ρ s` whose next Vellvm instruction is a direct call of a definition:

* LLVM2Lean's instruction at `isp.length` is a `.call c` meeting `CallF4` (so
  `ArgvStrEq.machineT_call_def`/`_tail` apply), not `musttail`, a `tail` call only at an empty top
  frame of a caller without `alloca`, and the caller has no `byval` parameter;
* Vellvm's call clause (`GlueF3.StepF3G`'s alternative 4 at F4's instantiation `VSteps4`/`VStep4`/
  `CalleeKeep4Os`/`HeapRetLog4`, `CallF4AtG`) holds with the callee entered at block 0, registers
  `vs.toArray` and state `enterSt {} g (fng.attrs.meet {}) s` (`machineT_init_fn`'s target,
  `AtF4P`), and every resume at the caller's `isp ++ [.call c]`, registers `ρ.push w` and
  LLVM2Lean's state `s2` after the return (`MidF4P`).

The proof is `LockCallF4.call_step4_def_pin`'s without the cursor `CurL` (so neither `curL_enter`
nor `curL_call`), and the resume closure has no real-return guard (the form of
`RelF4.call_step4_def_gen_a`). `MidF4P` has no cursor pin.

`AtF4P`/`MidF4P` are the skeleton's `AtF4R`/`MidF4R` (`StartLinkRoomUChain.lean`) without their last
conjunct `Reach4 p F x`, stated at `q` (the cores do not need `Reach4`); `ChainDef` adds it back
(`atF4R_of_P`, `midF4R_of_P`). `ChainDef.chainStep4Def4` proves the skeleton's `ChainStep4Def4` (case 4,
defined callee) from `ChainCall.chainStep4F4_call_core` and `callerAt4_fn_push`
(StartLinkRoomUCaller.lean). `ChainCall.chainStep4F4_enter_core` is the core of
`ChainStep4Enter4` (`StartLinkRoomUEnter`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.StartLinkRoomUCall

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable VSteps4 VStep4 CalleeKeep4Os HeapRetLog4)
open Equiv.Whole.RunHypF3 (VPos SegAt RunsTo LogExt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG memAfter LogMatch StackKept FixedKept StackLogged
  AlignInv)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4
open Equiv.Whole.LockCallF4 (beginCall_callF4 hideIf_run_id retAttrs_fn run_resumeI4_ret)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`R_F4` at an `AtBlockF4At` witness** (block `lb`, registers `ρ`, state `s`), the OS state
unstarted there. -/
def AtF4P (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (lb : Label) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit) (b : Block), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    AtBlockF4At q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl)
      (some x) lb b ρ s ∧
    s.os.started = false

/-- **`R_F4` at a `MidBlockF4At` witness** (block `lb`, prefix `isp`, registers `ρ`, state `s`),
the OS state unstarted there. No cursor pin. -/
def MidF4P (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (lb : Label) (isp : List Inst) (ρ : Env) (s : St) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : Prop :=
  SegAt F cv x ∧ ∃ (d : VDef) (w : FnWit) (b : Block) (isr : List Inst), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl)
      (some x) lb b isp isr ρ s ∧
    s.os.started = false

theorem AtF4P.r_F4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {lb : Label} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : AtF4P q ws m F genv o lb ρ s μ x cv cl) : R_F4 q ws m F genv o μ x cv cl := by
  obtain ⟨hS, d, w, b, hH, hG, hGL, hL, hA, hos⟩ := h
  exact ⟨hS, d, w, hH, hG, hGL, hL, .inl ⟨lb, b, ρ, s, hA, hos⟩⟩

theorem MidF4P.r_F4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : MidF4P q ws m F genv o lb isp ρ s μ x cv cl) : R_F4 q ws m F genv o μ x cv cl := by
  obtain ⟨hS, d, w, b, isr, hH, hG, hGL, hL, hM, hos⟩ := h
  exact ⟨hS, d, w, hH, hG, hGL, hL, .inr ⟨lb, b, isp, isr, ρ, s, hM, hos⟩⟩

/-- **The F4 call clause with the callee and the relations split** (`StepF3G`'s alternative 4 at
`Ss := VSteps4 q F`, `S1 := VStep4 q F`, `κ := declFix m`, `keepG := CalleeKeep4Os`,
`logK := HeapRetLog4 q F`, at given callee `g`/`fng`, arguments `vs`/`tys` and L state `s1`): the
callee's entry is related by `Re`, the resumed caller by `Rr`, which also reads LLVM2Lean's return
value `w` and state `s2`. The resume conjunct is case 5's `CallResumeF4` verbatim (no real-return
guard). F6's `CallF6AtG` at F4. -/
def CallF4AtG (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (Re : MemMap → VPos → SegV → SegL → Prop)
    (Rr : MemMap → VPos → SegV → SegL → Val → St → Prop) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) : Prop :=
  ∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) ∧
    lookup_defn fv F = some (denote_function dfg) ∧
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
    cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
    (dc_param_attrs (df_prototype dfg)).1 = [] ∧
    (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
    (df_args dfg).length = args.length ∧
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧
    rootsNeeded {} fng {} vs = false ∧ Equiv.Whole.GlueF3.ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    ∃ (x1 : VPos), VSteps4 q F x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    LogExt x.log x1.log ∧
    (∃ n, Re μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (GlueF4.declFix m X) }) ∧
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → ValRel μ'.ι dt' v w →
      VSteps4 q F x1 y → y.callers = x1.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF3 μ' (memAfter st1 st2 fm) s2.mem →
      StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → CalleeKeep4Os s1 s2 →
      LogExt x1.log y.log →
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → HeapRetLog4 q F μ' y s2.mem →
      ∃ x2 : VPos, VStep4 q F y x2 ∧ x2.callers = x.callers ∧ LogExt y.log x2.log ∧
        ∃ n < cl.fuel, Rr μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n } w s2)

/-- **Case 4's defined-callee producer** (`LockCallF4.call_step4_def_pin`'s proof without the cursor
and without the real-return guard; module docstring). -/
theorem callF4At_of_mid (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true)
    (hL : Equiv.Corr.bodyL4? fr m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvF4 μ (Equiv.Corr.argvOf d) x cl)
      (some x) lb b isp isr ρ s)
    (hos : s.os.started = false)
    (id : instr_id) (dt : dtyp) (f : function_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (hf : f ∈ Equiv.Corr.defNamesD q) :
    ∃ (c : LLVM2Lean.IR.Call) (g : FnId) (fng : Func) (vs : List Val),
      (∃ b' : Block, cl.fn.blocks[lb]? = some b' ∧ b'.insts[isp.length]? = some (.call c)) ∧
      (haveI : Who := Who.main; Equiv.Sim.CallF4.CallF4 (o := o) m ρ c g fng vs s) ∧ c.tail ≠ .musttail ∧
      (c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem) ∧
      (c.tail = .tail → Equiv.Corr.hasAllocaL cl.fn = false) ∧
      cl.fn.paramAttrs.all (·.byval.isNone) = true ∧
      CallF4AtG q F m o
        (fun μ1 x1 cv1 cl1 => AtF4P q ws m F genv o 0 vs.toArray
          (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ1 x1 cv1 cl1)
        (fun μ' x2 cv2 cl2 w2 s2 => MidF4P q ws m F genv o lb (isp ++ [.call c]) (ρ.push w2) s2
          μ' x2 cv2 cl2)
        μ x cv cl g fng vs (c.args.map (·.ty)) s := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRt0, hAc0, hLGx, hCG⟩ := hM
  have hRoots := And.intro hRt0 (And.intro hAc0 hAd)
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' :=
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
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  -- the call at the masked scope: its arguments mention no dead local (`noDead_of_f4frD`)
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 q d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.noDead_of_f4frD hD hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hIm : Equiv.Corr.InstRel m (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre)) id
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs) md (.call c) :=
    .call (callRel_mask hnmD hCRel)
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
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨p, hp, rfl⟩
  -- `GlobalOpd m` at the arguments: `callOkD4`'s typed F4 atoms
  have hgo : ∀ p ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m p.1.2 := globalOpd_of_callOkD4 hC hcall
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := localsLive4_of_liveF4 hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt⟩ :=
    Equiv.Sim.CallF4.call_sim4 (o := o) hE hLL hGL hMF.inv.wf.nonnull hIm hcall hpo hgo hxa hwc
      (hM_of_InF4L_a hL) (hnd_of_defName hC hD hf) hni
  injection hfe with hfe; injection hfe with hfe
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (inF4D_hA hD)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  -- (tail-hide): a `tail` call is only in a function without `alloca` (`callOkD4`'s `ANN_tail`)
  have hhlT : c.tail = .tail → Equiv.Corr.hasAllocaL cl.fn = false := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
    cases h : Equiv.Corr.hasAllocaL cl.fn
    · rfl
    · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := fun ht =>
    hFL.2.2.2.2.2.2 cl.fn hfn (hhlT ht)
  -- LLVM2Lean: the call step, `tail` or not, under the oracle `declFix m X`
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m X cl.f cl.fn lb ρ
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (.call c))).run o s =
        Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), Equiv.Sim.CallF3.PlainVS (o := o) s₂ w → FrameBack s s₂ →
        kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    by_cases ht : c.tail = .tail
    · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (hcb_of_InF4L_a hL hfn)
      have hte := htfe ht
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hte] at h1
      refine ⟨kL, h1, fun w s₂ hw hfb => ?_⟩
      obtain ⟨tf, tfs, htf, hte'⟩ := hte
      have ht2 : LLVM2Lean.IR.TopFrameEmpty s₂.mem := ⟨tf, tfs, hfb.2.2.2.trans htf, hte'⟩
      have h3 := h2 w s₂
      rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty ht2] at h3
      exact h3 hw
    · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2)
      exact ⟨kL, h1, fun w s₂ hw _ => h2 w s₂ hw⟩
  have hfv' : Maps.lookup (Name sN) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst, ← hnm]; exact hfv
  -- the run machine's call step
  have hstep : Equiv.Whole.RunHypF3.VStep q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    refine Equiv.Whole.RunHypF3.VStep.call x.top _ rest' x.callers x.st st x.log dt (anns_cconv anns) fv
      (Equiv.Sim.Call.callArgs args dvs) post dfg b0 hcode rfl ?_ hlk hdgm ?_ hb0'
    · intro T O r hr k
      rw [hpst]
      exact hVev r x.top.va k st fv rfl hgst hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the callee's entry checks (`StepF3G'`'s conjuncts, and `enterFn_run_rP`'s premises)
  have hok : entryOKr {} fng vsL {} = true := by
    -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (inF4L_attrs_a hL hg)
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  have hrn : rootsNeeded {} fng {} vsL = false :=
    Equiv.Whole.RelF3.rootsNeeded_F3 fng vsL (inF4L_attrs_a hL hg) (hM_of_InF4L_a hL g fng hg).1
  have hAo : Equiv.Whole.GlueF3.ArgsOKrP s.mem (argPairs fng.paramAttrs vsL) := by
    -- `argsOKr`: every argument passes its (attribute-free) entry check in `s.mem`
    refine Equiv.Whole.RelF3.argsOKrP_aggP (hM_of_InF4L_a hL g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨hT, hV, -, -, -, hP, -⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    have hsc : Equiv.Corr.aggTyL c.args[j].ty = true := by
      have h := inF4L_params_a hL hg
      rw [hfty, hpar] at h
      exact List.all_eq_true.1 h _ (List.mem_map.2 ⟨_, List.getElem_mem hjc, rfl⟩)
    rcases Equiv.Whole.RelF3.agg_shape hsc hT hV hP with h | h
    · exact .inl h
    · exact .inr h.1
  have hnr : NorecOK m g s := NorecOK.of_module (inF4L_norec_a hL) hFL.2.2.2.2.1
  refine ⟨c, g, fng, vsL, ⟨b, hb, by rw [hins]; simp⟩, hCF, hnmt, htfe, hhlT, hcb_of_InF4L_a hL hfn,
    dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, μ,
    fun X => Classical.choose (hLc (GlueF4.declFix m X)), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg,
    hok, hrn, hAo, hnr, ?_, Equiv.Bridge.MemMap.Le.refl μ, _,
    GlueF4.VSteps4.single ⟨.inl ⟨hstep, noLibHead_call_def hD hcode hni hf⟩, by rw [hpst]; rfl⟩, by simp,
    Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hgst hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).1
  · -- the callee's entry: `R_F4_callee_entry` at `μ`; each argument's liveness from its source
    -- (`ArgSrc4`: a caller's local, an address, or an F2 constant) and the caller's `LiveF4`
    have hsrc := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
      (fun p dv w =>
        ((∀ p ∈ RelF3.dvPtrs dv, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧ RelF3.valNoprov w = false ∧
        ∀ aid ∈ RelF3.dvAids dv,
          (GlobalConstAid μ s.mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
          (GlobalConstAid μ s.mem aid ∨ HeapAid μ x s.mem aid ∨
          ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ s.mem.meta? b = some k ∧
            k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
            (∃ fr ∈ s.mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false)))
      hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
        obtain ⟨-, hV', -, -, -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
        exact argLive4_of_src hInv.1 (by rw [hpst]) hS' hV' (hxa p (List.mem_of_getElem? h1)))
    have hent := R_F4_callee_entry_atBlock q ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL ?_ st hgst s
      hFL.2.2.2.2.1 hMF (inF4L_attrs_a hL hg) hFL.2.2.2.2.2.1 (globalsInv_of_globalsLive4 hC hGL) ?_ hLib
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩
      rfl rfl hInv.1.1.2.2.2 ?_ hInv.1.2.1 hInv.1.2.2.1 ?_ hInv.1.2.2.2.2.1 hInv.1.2.2.2.2.2 hGL hPd ?_ ?_ hCG ?_ ?_ hInv.2.2.2.2.2
    · -- the entry at the named witnesses (block 0, `vs.toArray`, `enterSt`), the OS state
      -- unstarted (`enterSt` leaves it as is)
      obtain ⟨n, hSA, d', w', b', hH', hG', hGL', hLib', hAt⟩ := hent
      exact ⟨n, hSA, d', w', b', hH', hG', hGL', hLib', hAt,
        by simpa [enterSt, StG.setMem, StG.setActive, StG.setActs] using hos⟩
    · refine ⟨by rw [hca_len, hwl, hcl_len], by rw [hwl, hfty, hpar, List.length_map], ?_⟩
      intro j a t v ha ht hv
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := (hpw j p a' a.2 v hp ha' ha2 hv); replace this := And.intro this.1 this.2.1
      rw [← hpe, ← hae]; exact this
    · -- `GlobalsLogInv` at the call's memory: the blocks' size and alignment are fixed (`FixedKept`)
      exact globalsLogInv_of_fixedKept hInv.2.2.1 hGLog
    · refine ⟨fun a ha => ?_, fun w hw => ?_, fun a ha => ?_⟩
      · obtain ⟨p, -, w, h, -⟩ := hsrc.1 a ha; exact h
      · obtain ⟨p, dv, -, h, -⟩ := hsrc.2 w hw; exact h
      · obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha; exact h
    · -- `ArgvOnly4` at the callee's entry: its locals are the arguments
      intro i v hv _ aid hai hgc
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, -, -, h⟩ := hsrc.1 a ha
      exact (h aid hai).1 hgc
    · -- `LocalsInLogG` at the callee's entry: its locals are the arguments, each of whose aids is
      -- in `logG` (`argLogG_of_src`: a caller's local by the caller's `LocalsInLogG`, `@g` by
      -- `logG`'s globals overlay); `logG` is the caller's (`callSt` keeps globals and the log)
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      have hlg := Equiv.Whole.RelF3.callArgs_index (cas := c.args) (ws := vsL)
        (fun _ dv _ => ∀ aid ∈ RelF3.dvAids dv, (GlueF4.logG q x aid).isSome = true)
        hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
          obtain ⟨-, hV', -, hv', -, -, hS'⟩ := hpw j p a dv w h1 h2 h3 h4
          have hpm := List.mem_of_getElem? h1
          refine argLogG_of_src (ex := Equiv.Corr.argvOf d) (genv := genv) (mem := s.mem) (ρ := ρ) hLG0
            (by rw [hpst]; exact hgst) (fun g hg => ?_) (fun y hy => ?_)
            (by rw [hpst]; exact hv') (by rw [hpst]; exact hS') hV'
          · have h := hcall
            simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.all_eq_true] at h
            have ht := (h.1.1.1.1.1.2 p hpm).1
            obtain ⟨⟨t0, e0⟩, at0⟩ := p
            simp only at hg; subst hg
            simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at ht
            have hgm := Equiv.Sim.TermF4Edge.mem_of_atomD4_glob ht.2
            obtain ⟨pv, hlk, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hgm
            exact ⟨hgm, pv, hlk⟩
          · have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy
              hmem hci
            simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
            simpa using h0.2 p hpm)
      intro i v hv _ aid hai
      rw [hL]
      obtain ⟨a, ha, rfl⟩ := Equiv.Whole.RelF3.lookup_argFrame dfg _ i v hv
      obtain ⟨p, -, w, h⟩ := hlg.1 a ha
      exact h aid hai
    · -- `MemInLogG` at the callee's entry: `callSt` keeps Vellvm's byte map (`pushMS`, `allocaSt`)
      -- and the global environment, and the log is the caller's, so `logG` is the caller's
      obtain ⟨-, hMLG0⟩ := hLGx x rfl
      have hL : GlueF4.logG q ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
          ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
          callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ = GlueF4.logG q x := by
        funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hpst]; rfl
      intro a mb aid0 hr h0 aid ha
      rw [hL] at h0 ⊢
      exact hMLG0 a mb aid0 (by rw [hpst]; exact hr) h0 aid ha
    · -- `NoFrag4` at the callee's entry: the caller's (`InvF4`, read at `s` via `hAd`) and each
      -- argument's block (`NoFrag4Boundary.noFrag4_callEntry4`, from `args_sim4`'s premises)
      have hcall' := hcall
      simp only [Equiv.Corr.callOkD4, Bool.and_eq_true] at hcall'
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hFa⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcall'
      have hFt : args.all (fun p => Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD q) p.1 &&
          Equiv.Corr.opdPtrOkD p.1) = true := by
        rw [List.all_eq_true] at hFa ⊢
        intro p hp'
        have := hFa p hp'
        simp only [Bool.and_eq_true] at this ⊢
        exact ⟨this.1, hpo p hp'⟩
      obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
      have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
        hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
      have hN1 := hInv.2.2.2.1
      rw [hpst] at hN1
      have hN0 : Equiv.Sim.InstrF4Mem.NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
        intro b' o' q' j' as' h'
        obtain ⟨h1, h2⟩ := hN1 b' o' q' j' as' h'
        exact ⟨by rw [hAd]; exact h1, h2⟩
      exact Equiv.Whole.NoFrag4Boundary.noFrag4_callEntry4 hE hLL hGL hN0 (argsRel_mask hnmD hAR) hFt
        hgo hxa hc hdvs st dfg
    · -- `ActsF4` at the call's state: the caller's (`hRoots.2.1`)
      exact hRoots.2.1
  · -- the resume after the callee's `ret`
    intro μ' v wr st2 fm s2 y hle hv hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK hKp hlx hLM2 hSL2 hAI2 hKV2
    obtain ⟨ytop, ycs, yst, ylog⟩ := y
    simp only at hcy hcy0 hterm hlx hLM2 hSL2 hAI2
    subst hcy
    have hret : Equiv.Whole.RunHypF3.VStep q F ⟨ytop, ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers, yst, ylog⟩
        ⟨{ x.top with code := rest' }, x.callers,
          Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ := by
      refine Equiv.Whole.RunHypF3.VStep.ret ytop ⟨{ x.top with code := rest' }, post, st⟩ x.callers yst st2
        _ ylog v fm hcy0 hterm hfs ?_
      intro T O r hr k
      exact hVpost r k _ v
    have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    -- the callee keeps every global/const block alive and visible, and the address table
    -- (`GlueF4.CalleeKeep4`, the resume's `keepG`)
    have hGK : Equiv.Whole.GlueF4.GlobsKept s.mem s2.mem ∧ s2.addrs.globals = s.addrs.globals :=
      ⟨hKp.1.2.2, hKp.1.2.1⟩
    have hgy : yst.2.2 = st.2.2 := GlueF4.VSteps4.genv_eq hSy
    have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s2 wr :=
      Equiv.Sim.CallF3.plainVS_of_plainV
        (Equiv.Whole.RelF3.plainV_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg))
    refine ⟨_, ⟨.inl ⟨hret, fun i c hc => by simp only at hc; rw [hcy0] at hc; cases hc⟩,
      by cases id <;> exact hgl.trans hgy.symm⟩, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF1.nCalls rest', hfuel',
      ?seg, d, w, b, isr2, hH, globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGLog, hLib,
      ?mid, hKp.2 hos⟩
    case seg =>
      -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', Equiv.Sim.Call.callWrite id v (retSt st st2 fm),
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL hfb hAF2, ?_,
      globalsLive4_resume hGL hle hFK hGK.1 hGK.2, ?_, hle.pad.trans hPd, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun X => ?_, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · have hE' := Equiv.Whole.RelF3.envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.mask (Equiv.Corr.deadF4 q d)
          (EnvRel.push hE' (not_mem_maskSc (hx x' rfl)) htyr hv)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy] using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · -- the address table: the callee keeps it (`CalleeKeep4`'s `keepG`, `hKp.2.1`), and the caller's
      -- `s` has the segment entry's address table
      exact hKp.1.2.1.trans hAd
    · -- `LiveF4` after the resume (the caller's locals and the result, at `μ'`)
      obtain ⟨hvp, hva', hwn⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      refine liveF4_resume hInv.1 hle ?_ hvp hva' hwn hlx hSK hFK hGK.1 hfb.2.2.2
        (fun aid le h => hLM2 aid le h) (fun aid b base k h1 h2 h3 => hSL2 aid b base k h1 h2 h3) hAI2
        hMF2.padG
        -- `HeapLogged` at the resume: `StepF3G`'s `logK` resume premise at F4 (`HeapRetLog4`'s
        -- first half)
        (fun aid b base k fam h1 h2 h3 => hKV2.1 aid b base k fam h1 h2 h3)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · obtain ⟨⟨fr0, hfr0⟩, -⟩ := hFL
      refine Equiv.Whole.GlueF3.StackKept.trans hInv.2.1 hSK fun fr hfr bb hbb => ⟨fr, ?_, hbb⟩
      rw [hfr0]; exact List.mem_cons_of_mem _ hfr
    · exact Equiv.Whole.GlueF3.FixedKept.trans hInv.2.2.1 hFK
    · -- `NoFrag4` after the resume: `noFrag4_resume4_of`,
      -- from the caller's `NoFrag4` (`InvF4`), `LocalsLive4` at the call and `keepG` (`hKp`)
      have hN0 := hInv.2.2.2.1
      rw [hpst] at hN0
      have hK' : GlueF4.CalleeKeep4 (cl.s0.setMem s.mem) (cl.s0.setMem s2.mem) :=
        ⟨hKp.1.1, rfl, hKp.1.2.2⟩
      obtain ⟨hvp, -, -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      refine noFrag4_resume4_of hN0 hLL hle hK' hvp ?_
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · -- `CalleeKeep4` from the segment's start: the caller's part, then the callee's (`keepG`)
      obtain ⟨hf1, -, hg1⟩ := hInv.2.2.2.2.1
      exact ⟨fun bk o' q' j as h => hf1 bk o' q' j as (hKp.1.1 bk o' q' j as h), rfl,
        Equiv.Whole.GlueF4.GlobsKept.trans hg1 hKp.1.2.2⟩
    · -- `BlockSane4` after the callee's run: `logK`'s fourth part (`HeapRetLog4`), at `μ'` on the callee's
      -- memory after its pop
      exact hKV2.2.2.2
    · exact (Classical.choose_spec (hLc (GlueF4.declFix m X))).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩
    · -- `RootsF4` after the resume: the caller's roots across the callee's run (`FixedKept` keeps
      -- each root block's kind, `FrameBack` the activations), the result slot a non-pointer
      -- (`plain_of_ret3`) or past every old slot; `ActsF4` likewise (`actsF4_resume`)
      obtain ⟨hvp, -, -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      have e : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := by
        simp [Equiv.Corr.codeSlots]
      rw [e]
      exact rootsF4_resume hRoots.1 (fun a ha => by rw [ha] at hvp; simp [RelF3.dvPtrs] at hvp)
        (.inr (by have := hE.1; simpa using this)) hle hFK hfb.2.1
    · exact actsF4_resume hRoots.2.1 hfb.2.1 hFK
    · -- `LocalsInLogG` after the resume: the caller's locals plus a pointer-free result, read over
      -- the callee's grown log (`hlx`) with the caller's globals (`hgl`), so `logG` only grows
      intro x2 hx2; cases hx2
      obtain ⟨hLG0, -⟩ := hLGx x rfl
      obtain ⟨-, hva', -⟩ := Equiv.Whole.RelF3.plain_of_ret3 htyr hv (hfty ▸ inF4L_ret_a hL hg)
      have hgl' : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals x.st := by
        rw [hpst]; cases id <;> exact hgl
      have hLx : ∀ aid, (GlueF4.logG q x aid).isSome = true →
          (GlueF4.logG q ⟨{ x.top with code := rest' }, x.callers,
            Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ylog⟩ aid).isSome = true := by
        intro aid h
        simp only [GlueF4.logG, GlueF4.globalLogE] at h ⊢
        rw [hgl']
        cases hxl : x.log aid with
        | some le => rw [hlx aid le hxl]; rfl
        | none =>
          rw [hxl] at h
          cases hyl : ylog aid <;> simp_all
      refine ⟨fun i u hu hi aid ha => hLx aid ?_, ?_⟩
      · rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
        cases id with
        | IId y =>
          simp only [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; rw [hva'] at ha; cases ha
          · exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
        | IVoid _ => exact hLG0 i u (by rw [hpst]; exact hu) hi aid ha
      · -- `MemInLogG` after the resume: Vellvm's memory is the callee's
        -- after its `ret` (`st2`, where `logK`'s `RetMemInLogG` half gives `MemInLogG`) with the frame
        -- freed (`read_free_frame_memory`: a read is `none` or `st2`'s); the log is `y`'s and the
        -- globals are `st2`'s (`globals_retSt`, `callWrite` writes a local)
        have hKV := hKV2.2.1 v st2 hterm
        have hgl2 : globals (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)) = globals st2 := by
          cases id <;> rfl
        intro a mb aid0 hr h0 aid ha
        have hr' : read_byte_raw_mem st2.1.state_memory_stack.Memory_stack_memory a =
            some (mb, some aid0) := by
          have hm2 : (Equiv.Sim.Call.callWrite id v (retSt st st2 fm)).1 = (retSt st st2 fm).1 := by
            cases id <;> rfl
          rw [hm2] at hr
          simp only [retSt] at hr
          rw [Equiv.Bridge.read_free_frame_memory] at hr
          split at hr
          · cases hr
          · exact hr
        simp only [GlueF4.logG, GlueF4.globalLogE, hgl2] at h0 ⊢
        exact hKV a mb aid0 hr' h0 aid ha
    · -- `ConstGlobals` after the resume: the callee's `ret` gives it
      -- at `μ'` on `s2.mem` in the globals of the state `st2` its run ends in (`logK`'s
      -- `RetConstGlobals` third part), and those are the caller's (`hgl`, `hgst`)
      have hCG2 := hKV2.2.2.1 v st2 hterm
      have hg2 : globals st2 = genv := by
        have e : globals st2 = globals st := hgl
        rw [e, hgst]
      rw [hg2] at hCG2
      exact hCG2



/-! ## Case 4's defined-callee arm at the expected frame and stack shape

Written, like case 3's `StartLinkRoomUTerm.chainStep3F4_core`, against the shape the skeleton's clauses
take: the top frame `MidBlockF4At … fr.blk b isp isr fr.env s` at `(μ, x)` with `isp.length = fr.pc`
and `cl.f = fr.fn`, the stack `StackF4G … At Bot μ x lk st`. Once the skeleton's `ChainStep4_4` lands,
only the `CallerAt4` fn-arm introduction and the renaming are left. -/

namespace ChainCall
open Equiv.Whole.ArgvStrEq (headInst callSusp CallSuspPin machineT_call_def machineT_call_def_tail
  machineT_init_fn)

/-- **Case 4, the `.defined` suspend arm, core** (F6 `ArgvStrEq.chainStep4_call`'s proof up to the
chain's clauses): at a running frame `fr` whose head is a call `c` of a defined function `g`, the
continuing machine step makes no event, keeps the state and pushes the suspended caller
`callSusp {} fr c vs tl` (pinned by `CallSuspPin`), leaving the pending call of `g`; the F4 call clause
`CallF4AtG` holds at `(μ, x)` with the callee entry `AtF4P` and every resume `MidF4P` at the caller's
`fr.blk`, `isp ++ [.call c]`, `fr.env.push w`. -/
theorem chainStep4F4_call_core (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) {frD : Bool} (hD : Equiv.Corr.f4frD? frD q = true)
    (hL : Equiv.Corr.bodyL4? frD m = true ∧ Equiv.Corr.sigL4a? m = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : FnFrame} {st : List CallFrame} {b : Block} {isp isr : List Inst} {s : St}
    {c : LLVM2Lean.IR.Call} {g : FnId} {l : List Event} {y' : MCfg}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hos : s.os.started = false)
    (hhd : headInst m fr = some (.call c)) (hce : c.callee = .defined g)
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y')) :
    ∃ (fng : Func) (vs : List Val) (tl : Bool),
      y' = (.call ⟨.fn g, vs, c.args.map (·.ty), {}⟩ (.fn (callSusp {} fr c vs tl) :: st), s) ∧
      l = [] ∧
      (haveI : Who := Who.main; CallSuspPin o m (callSusp {} fr c vs tl) c) ∧
      CallF4AtG q F m o
        (fun μ1 x1 cv1 cl1 => AtF4P q ws m F genv o 0 vs.toArray
          (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ1 x1 cv1 cl1)
        (fun μ' x2 cv2 cl2 w2 s2 => MidF4P q ws m F genv o fr.blk (isp ++ [.call c])
          (fr.env.push w2) s2 μ' x2 cv2 cl2)
        μ x cv cl g fng vs (c.args.map (·.ty)) s := by
  letI : Who := Who.main
  have hM0 := hM
  obtain ⟨vb, sc0, pre, rest, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, -, -, -, -, -, -, -, -, -,
    -, -, hpos, -⟩ := hM0
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  have hf' : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c) := by
    simpa [headInst, hf', hb] using hhd
  have hiL' := hi
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md rest' iL' isr'
  have e : iL' = .call c := by simpa using hiL'
  subst e
  cases hI with
  | op h => cases h
  | call hCl =>
  rename_i dt fe args anns obs
  obtain ⟨s0, hf0, hnok, hCe, -⟩ := hCl
  subst hf0
  rw [hce] at hCe hnok
  cases hCe with
  | defined hfg hname =>
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global (.Name s0)) : exp dtyp) = none := by
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
      Equiv.Corr.callNameOk_defined hnok]
  have hfD : Name s0 ∈ Equiv.Corr.defNamesD q := by
    obtain ⟨d', w', hd', -, hR', -⟩ := Equiv.Whole.Scope.of_corrWith hC hfg
    unfold Equiv.Corr.defNamesD
    exact List.mem_map.2 ⟨d', List.mem_of_getElem? hd', by rw [hR'.name, hname]⟩
  obtain ⟨c2, g2, fng, vs, ⟨b', hb', hi2⟩, hCF, hnmt, htfe, hhlT, hcb, hG'⟩ :=
    callF4At_of_mid q ws m F genv o hC hD hL hH hS hG hGLog hLib hM hos id dt (Name s0) args anns
      obs md rest' hcx hni hfD
  rw [hb] at hb'
  cases hb'
  rw [hlen, hi] at hi2
  cases hi2
  have hg2 : g2 = g := by
    have := hCF.callee
    rw [hce] at this
    cases this
    rfl
  subst hg2
  have hy : ∃ tl : Bool, (tl = true → c.tail = .tail) ∧
      y' = (.call ⟨.fn g2, vs, c.args.map (·.ty), {}⟩ (.fn (callSusp {} fr c vs tl) :: st), s) ∧
      l = [] := by
    by_cases htl : c.tail = .tail
    · rw [machineT_call_def_tail hf' hb hi hCF htl hcb,
        Equiv.Whole.CallGlue.hide_of_topFrameEmpty (htfe htl) true] at hstep
      injection hstep with hl hy
      injection hy with hy
      exact ⟨true, fun _ => htl, hy.symm, hl.symm⟩
    · rw [machineT_call_def hf' hb hi hCF htl hnmt] at hstep
      injection hstep with hl hy
      injection hy with hy
      exact ⟨false, fun h => absurd h Bool.false_ne_true, hy.symm, hl.symm⟩
  obtain ⟨tl, htl, hy', hl⟩ := hy
  exact ⟨fng, vs, tl, hy', hl,
    ⟨fr, g2, fng, vs, tl, cl.fn, b, s, rfl, hf', hb, hi, hCF, fun _ => hcb,
      fun h => hhlT (htl h)⟩, hG'⟩

/-- **Case 4, the entry arm, core** (F6 `ArgvStrEq.chainStep4_enter`'s proof up to the chain's
clauses): a pending call of a defined function `g` whose entry premises hold (`CallF4AtG`'s, at
`ArgsOKrP`) steps, with no event, to the callee's running frame `runFr g 0 0 vs.toArray` above the same
frames at `enterSt`; the frame's pair is `MidF4P` at block 0 with the empty prefix (`atBlock_mid4_at`),
at the same `μ`, `x`, `cv`, `cl`, and the frame's position facts hold (`cl.f` is the frame's function and
the prefix has the frame's `pc`). -/
theorem chainStep4F4_enter_core (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {g : FnId} {fng : Func} {vs : List Val}
    {tys : List Ty} {st : List CallFrame} {s : St} {l : List Event} {y' : MCfg}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false)
    (hA : Equiv.Whole.GlueF3.ArgsOKrP s.mem (argPairs fng.paramAttrs vs)) (hnr : NorecOK m g s)
    (hclf : cl.f = g)
    (hAt : AtF4P q ws m F genv o 0 vs.toArray
      (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl)
    (hstep : machineT {} m o (.call ⟨.fn g, vs, tys, {}⟩ st, s) = .ret l (.inl y')) :
    y' = (.exec (.fn (runFr g 0 0 vs.toArray)) st,
      (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s)) ∧ l = [] ∧
    cl.f = (runFr g 0 0 vs.toArray).fn ∧ ([] : List Inst).length = (runFr g 0 0 vs.toArray).pc ∧
    MidF4P q ws m F genv o (runFr g 0 0 vs.toArray).blk [] (runFr g 0 0 vs.toArray).env
      (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl := by
  rw [machineT_init_fn (wild := false) hg hok hrn hA hnr] at hstep
  injection hstep with hl hy
  injection hy with hy
  obtain ⟨hS, d, w, b, hH, hG, hGL, hLib, hA', hos⟩ := hAt
  exact ⟨hy.symm, hl.symm, hclf, rfl, hS, d, w, b, b.insts, hH, hG, hGL, hLib,
    Equiv.Whole.RelF4.atBlock_mid4_at q ws m F genv o hH hA', hos⟩

end ChainCall

/-! ## Case 4's defined-callee arm against the skeleton (`ChainStep4Def4`)

The stand-ins `AtF4P`/`MidF4P` are the skeleton's `AtF4R`/`MidF4R` without the last conjunct
`Reach4 p F x` (`atF4R_of_P`, `midF4R_of_P`, `midF4P_of_R`); `Reach4` moves along `VSteps4`
(`reach4_of_vSteps4`). `CallF4AtG`'s resume conjunct is `CallResumeF4` at `MidF4P`; with `Reach4` at
the callee's entry it is `CallResumeF4` at `CallerRr4` (`callResumeF4_reach`). The suspended caller's
push onto `StackF4` is `CallerPush4`. -/

namespace ChainDef
open Equiv.Whole.StartLinkRoomUChain (AtF4R MidF4R CallF4c CallResumeF4 CallerRr4 StackF4 ChainF4
  ChainCtx4 ChainSetting4 ChainStep4Def4)
open Equiv.Whole.ArgvStrEq (Link LinkSeg callSusp CallSuspPin)
open Equiv.Whole.GlueF4 (Reach4)

/-- `Reach4` moves along `VSteps4`. -/
theorem reach4_of_vSteps4 {p : Equiv.Fragment.Prog}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {x y : VPos} (h : Reach4 p F x)
    (hs : VSteps4 (Equiv.Corr.lower p) F x y) : Reach4 p F y := by
  obtain ⟨fv, a, s0, x0, ht, he, hx, h1, h2, h3, h4⟩ := h
  exact ⟨fv, a, s0, x0, ht, he, hx.trans hs, h1, h2, h3, h4⟩

theorem atF4R_of_P {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {lb : Label} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : AtF4P (Equiv.Corr.lower p) ws m F genv o lb ρ s μ x cv cl) (hR : Reach4 p F x) :
    AtF4R p ws m F genv o lb ρ s μ x cv cl := by
  obtain ⟨hS, d, w, b, hH, hG, hGL, hL, hA, hos⟩ := h
  exact ⟨hS, d, w, b, hH, hG, hGL, hL, hA, hos, hR⟩

theorem midF4R_of_P {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : MidF4P (Equiv.Corr.lower p) ws m F genv o lb isp ρ s μ x cv cl) (hR : Reach4 p F x) :
    MidF4R p ws m F genv o lb isp ρ s μ x cv cl := by
  obtain ⟨hS, d, w, b, isr, hH, hG, hGL, hL, hM, hos⟩ := h
  exact ⟨hS, d, w, b, isr, hH, hG, hGL, hL, hM, hos, hR⟩

theorem midF4P_of_R {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : MidF4R p ws m F genv o lb isp ρ s μ x cv cl) :
    MidF4P (Equiv.Corr.lower p) ws m F genv o lb isp ρ s μ x cv cl ∧ Reach4 p F x := by
  obtain ⟨hS, d, w, b, isr, hH, hG, hGL, hL, hM, hos, hR⟩ := h
  exact ⟨⟨hS, d, w, b, isr, hH, hG, hGL, hL, hM, hos⟩, hR⟩

/-- **The resume closure at `CallerRr4`**: `CallF4AtG`'s resume conjunct (at `MidF4P`) with `Reach4`
at the callee's entry `x1`. -/
theorem callResumeF4_reach {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {fr : FnFrame} {isp : List Inst} {c : LLVM2Lean.IR.Call} {μ1 : MemMap} {x x1 : VPos}
    {cv : SegV} {cl : SegL} {dt' : dtyp} {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)}
    {st1 : FusedS} {s1 : St}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hR1 : Reach4 p F x1)
    (h : CallResumeF4 (Equiv.Corr.lower p) F
      (fun μ' x2 cv2 cl2 w2 s2 => MidF4P (Equiv.Corr.lower p) ws m F genv o fr.blk (isp ++ [.call c])
        (fr.env.push w2) s2 μ' x2 cv2 cl2) μ1 x x1 cv cl dt' kV st1 s1 kL) :
    CallResumeF4 (Equiv.Corr.lower p) F (CallerRr4 p ws m F genv o fr isp c) μ1 x x1 cv cl dt' kV
      st1 s1 kL := by
  intro μ' v w st2 fm s2 y hle hv hys a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  obtain ⟨x2, hst, hc2, hl2, n, hn, hM⟩ :=
    h μ' v w st2 fm s2 y hle hv hys a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  exact ⟨x2, hst, hc2, hl2, n, hn,
    midF4R_of_P hM (reach4_of_vSteps4 hR1 (hys.trans (.step hst (.refl _))))⟩

/-- **The suspended caller's push** (case 4): the `CallerAt4` fn arm
of the suspended frame `callSusp {} fr c vs tl` at the callee's entry `(μ1, x1)`, link
`.fn st1 s1 dt'`, over the old stack moved to `μ1`. -/
def CallerPush4 : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ μ1 : MemMap) (x x1 : VPos) (lk : Link) (fr : FnFrame) (st : List CallFrame)
    (c : LLVM2Lean.IR.Call) (vs : List Val) (tl : Bool) (cv : SegV) (cl : SegL) (isp : List Inst)
    (st1 : FusedS) (s1 : St) (dt' : dtyp) (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue))
    (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    StackF4 p ws m F genv o μ x lk st → μ.Le μ1 → VSteps4 (Equiv.Corr.lower p) F x x1 →
    LogExt x.log x1.log → LinkSeg lk cv cl → cl.f = fr.fn → isp.length = fr.pc →
    (haveI : Who := Who.main; CallSuspPin o m (callSusp {} fr c vs tl) c) →
    CallResumeF4 (Equiv.Corr.lower p) F (CallerRr4 p ws m F genv o (callSusp {} fr c vs tl) isp c)
      μ1 x x1 cv cl dt' kV st1 s1 kL →
    StackF4 p ws m F genv o μ1 x1 (.fn st1 s1 dt') (.fn (callSusp {} fr c vs tl) :: st)

/-- **Case 4, defined callee, from the caller push** (F6 `ArgvStrEq.chainStep4_call` over the
skeleton): the step pushes `callSusp {} fr c vs tl` and leaves the pending call of `g`, which is
`CallF4c`'s fn arm at the callee's entry `(μ1, x1)`, link `.fn st1 s dt'`. -/
theorem chainStep4Def4_of_push (hP : CallerPush4) : ChainStep4Def4 := by
  intro p ws m lm file f args o F genv hS oU _hLo y y' l' _hy hC _hA hk hst
  letI : Who := Who.main
  obtain ⟨fr, st, c, g, hy1, hhd, hce⟩ := hk
  obtain ⟨μ, x, lk, hCtx, hAt⟩ := hC
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨⟨cv, cl, isp, hLS, hfn, hlen, hM⟩, hSt⟩ := hAt
  obtain ⟨hSg, d, w, b, isr, hH, hG, hGL, hLib, hMB, hos, hR⟩ := hM
  obtain ⟨hCW, hp4, hrun⟩ := hCtx
  obtain ⟨hHyp, -⟩ := hS
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F4 p hp4
  have hL0 := Equiv.Corr.inF4L_of_corrP hD hp4 hHyp.sp hHyp.corr
  have hL : Equiv.Corr.bodyL4? false m = true ∧ Equiv.Corr.sigL4a? m = true :=
    ⟨hL0.1, Equiv.Corr.sigL4a?_of_sigL4? hL0.2⟩
  obtain ⟨fng, vs, tl, rfl, -, hPin, hG'⟩ :=
    ChainCall.chainStep4F4_call_core (Equiv.Corr.lower p) ws m F genv oU hCW hD hL hH hSg hG hGL
      hLib hfn hlen hMB hos hhd hce hst
  obtain ⟨dt', cc, fv, args', kV, st1, dfg, b0, μ1, kL, -, -, -, -, -, -, -, -, -, hfg', hok, hrn,
    hA, hnr, -, hle, x1, hVS, -, hLg, ⟨n, hRe⟩, hRes⟩ := hG'
  have hR1 : Reach4 p F x1 := reach4_of_vSteps4 hR hVS
  refine ⟨μ1, x1, .fn st1 s dt', ⟨hCW, hp4, hrun⟩, ?_, ?_⟩
  · refine ⟨rfl, fng, hfg', hok, hrn, hA, hnr, _, _, ?_, ?_, atF4R_of_P hRe hR1⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rfl
  · exact hP p ws m F genv oU μ μ1 x x1 lk fr st c vs tl cv cl isp st1 s dt' kV kL hSt hle hVS hLg
      hLS hfn hlen hPin (callResumeF4_reach hR1 hRes)

/-- `callerAt4_fn_push` is `CallerPush4`. -/
theorem callerPush4 : CallerPush4 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSt hle hVS hLg hLS hfn hlen hPin hR =>
    Equiv.Whole.StartLinkRoomUChain.callerAt4_fn_push hSt hle hVS hLg hLS hfn hlen hPin hR

/-- **`ChainStep4Def4`**: case 4's defined-callee arm (skeleton :328), proved. -/
theorem chainStep4Def4 : ChainStep4Def4 := chainStep4Def4_of_push callerPush4

end ChainDef
end Equiv.Whole.StartLinkRoomUCall
