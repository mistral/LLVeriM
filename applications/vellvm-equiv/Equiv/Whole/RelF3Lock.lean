import Equiv.Whole.RelF3
import Equiv.Sim.InstrF3Code
import Equiv.Sim.CallF3
import Equiv.Sim.TermF3
import Equiv.Ops.VHeap
import Equiv.Ops.MemF3
import Equiv.Whole.LiveBridgeF3
import Equiv.Whole.RelF3AlignStep
import Equiv.Whole.RelF3Excused
import Equiv.Whole.WalkSideF3
import LLVM2Lean.IR.CallKept.Inst
import Equiv.Whole.AggArgShape
import Equiv.Corr.FragmentAggSig

/-!
# the block lock `blockLockF3_of_sim` and the locks

The case lemmas of `blockLockF3_of_sim` ((b) `blk_prefix3`, (e) `atTerm_step3`, (c)+(d)
`blk_call3`), the lock itself and the two `@main` locks are defined outside `RelF3.lean` so that
their proofs can use `Equiv.Sim.InstrF3`'s code steps
(`prefix_sim3`, `code_call_sim3`): `InstrF3` imports `RelF3` (`FramesF3`, `LogMatch`,
`valNoprov`). The definitions (`R_F3`, `AtBlockF3`, `MidBlockF3`, `AtTermF3`, `PosAt`), the
entries and (a) `atBlock_mid3` stay in `RelF3.lean`.
-/

namespace Equiv.Whole.RelF3

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock findBlock phiIds codeSlots CodeRel InF3D InF3L)
open Equiv.Ops (MemInv)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Ops (PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF3 (StepF3 mainPos0 mainPosArgc)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Whole.RelF1 (HeadF1 FramesV nCalls)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Sim.InstrF2 (phiVals2)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **No loss from the call pin** (condition (b)): the real run's call step
is a pinned step. At a direct call of a defined, non-intrinsic `@sN` with attribute-free arguments
read by `atomVal3` in `x.st`, the step `VRun_call_to_event3` gives (callee `fv` bound to `@sN`,
arguments `callArgs args dvs`, call state `x.st`, continuation `callPost`) is a `VStep.call` and
satisfies `CallPin`. `blk_call3` builds this same step from `call_sim3`'s facts. It covers the
operand-bundle-free call (`CallPin`'s `obs = []`, the `[]` in `hcode`), the only form every fragment's
`callOk` admits. -/
theorem vstepN_real_call (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (iid : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp)
    (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp) (sN : string) (fv : dvalue) (dvs : List dvalue)
    (hcode : x.top.code = ((iid, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md) :: c)
    (hname : dc_name (df_prototype dfg) = Name sN)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic sN = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hfa : ann_fun_attributes anns = [])
    (hdvs : args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals x.st) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name sN) (Equiv.Sim.VInstr.globals x.st) = some fv)
    (hlk : Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function dfg))
    (hdm : dfg ∈ q.m_definitions)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0) :
    Equiv.Whole.RunHypF3.VStepN q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost iid dt anns md, x.st⟩ :: x.callers,
        callSt x.st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
  refine ⟨Equiv.Whole.RunHypF3.VStep.call x.top _ c x.callers x.st x.st x.log dt (anns_cconv anns) fv
    (Equiv.Sim.Call.callArgs args dvs) _ dfg b0 hcode rfl ?_ hlk hdm ?_ hb0, ?_⟩
  · intro T O r _ k
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    exact Equiv.Sim.CallF3.VRun_call_to_event3 r iid dt sN args anns md x.top.va hint hpa hfa k x.st dvs fv
      hdvs hfv
  · rw [hname]; exact hfv
  · intro i c' hc' _
    rw [hcode] at hc'; cases hc'
    exact ⟨iid, dt, args, anns, [], md, dvs, dfg, b0, by rw [hname], hdm, hb0,
      Equiv.Whole.RelF3Excused.forall2_evalTo_args hdvs, rfl⟩

/-- **The log after a non-call instruction exists** (`walk_step3`'s `log'`): an `alloca` with no
element count that returns binds its local to a pointer of Vellvm's fresh id
(`RunHypF3.alloca_run_ret_aid`), which `logAfter` logs; any other instruction keeps the log. -/
theorem logAfter_exists (F : Equiv.Whole.RunHypF3.FTab) (i : Equiv.Whole.RunHypF3.VInstrT)
    (va : Option ptr) (s s' : FusedS) (log : N → Option Equiv.Whole.RunHypF3.LogE)
    (hr : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i va) s () s')
    (hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none) :
    ∃ log', Equiv.Whole.RunHypF3.logAfter F i s s' log log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases iid with
  | IVoid _ => exact ⟨log, by simp only [Equiv.Whole.RunHypF3.logAfter]⟩
  | IId y =>
    cases ins with
    | INSTR_Alloca t anns =>
      have hf := hcnt y t anns rfl
      have h0 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
      simp only [VRunner, VRun_ret] at h0
      simp only [denote_instr, hf, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l] at h0
      obtain ⟨a, hp, -⟩ := Equiv.Whole.RunHypF3.alloca_run_ret_aid _ y t 1 _ s s' h0
      exact ⟨_, 1, _, a, Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance,
        by simp [Equiv.Whole.RunHypF3.AllocaCount, hf], hp,
        by simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?], rfl⟩
    | _ => exact ⟨log, by simp only [Equiv.Whole.RunHypF3.logAfter]⟩

/-- A jump keeps `CallKept` (W7c). -/
theorem keeps_jumpB [Who] (fn : Func) (ρ : Env) (j : Jump) :
    CallKept.Keeps (blockStep (jumpB fn ρ [] [] j : BMl Ret)) := by
  simp only [jumpB, blockStep_lift_bind, blockStep_jump]
  refine CallKept.Keeps.bind ?_ fun _ =>
    CallKept.Keeps.bind CallKept.keeps_opdEvalList fun _ => CallKept.Keeps.pure _
  unfold Func.block?; split
  · exact CallKept.Keeps.pure _
  · exact CallKept.Keeps.throwIllFormed _

/-- A non-call, non-`alloca` instruction step keeps `CallKept`, given its continuation does
(W7c; `CallKept.inst_exec_keeps` and the checks of `execMemK`/`execCasK`). -/
theorem keeps_stepI [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (i : Inst)
    (hc : ∀ c, i ≠ .call c) (ha : Equiv.Corr.isAllocaL i = false)
    (hk : ∀ v, CallKept.Keeps (blockStep (k v))) :
    CallKept.Keeps (blockStep (stepI cfg m call f fn l ρ k i)) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => simp [Equiv.Corr.isAllocaL] at ha
  | _ =>
    simp only [stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK, LLVM2Lean.IR.execCasK, blockStep_lift_bind]
    repeat' (first
      | exact hk _
      | exact CallKept.inst_exec_keeps _ _ _ _ _ _
      | exact CallKept.checkInstEffect_keeps _ _
      | exact CallKept.keeps_poisonInits
      | exact CallKept.keeps_nosyncLate _ _
      | exact CallKept.keeps_checkCasWrite _ _ _
      | keeps_struct)

/-- **A non-call, non-`alloca` step keeps LLVM2Lean's frames** (W7c): read off `CodeOk3`'s
blockStep equation at a jump terminator, through `CallKept.frames`. -/
theorem frames_of_instsB_eq [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c) (ha : Equiv.Corr.isAllocaL iL = false)
    (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    s'.mem.frames = s.mem.frames := by
  have e := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  have hK : CallKept.Keeps
      (blockStep (instsB cfg m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) ρ ([iL] ++ []))) := by
    simp only [List.cons_append, List.nil_append, instsB]
    exact keeps_stepI _ _ _ _ _ _ _ _ _ hc ha fun _ => keeps_jumpB _ _ _
  have hr := (hK s).run (o := o) rfl
  rw [e] at hr
  simp only [instsB, termB, jumpB, blockStep_lift_bind, blockStep_jump, Func.block?, hb,
    Opd.evalList, List.mapM_nil] at hr
  simp at hr
  exact hr.frames

/-- **`FramesF3` across a non-call step** (W7c, shared by `walk_step3` and F3fr's `walk_step3_fr`):
the step's `LFrameStep` (from `CodeSim3`'s ok alternative) keeps every clause but the top frame's
emptiness for an `alloca`-free function, which `frames_of_instsB_eq` gives (`iL` is in an `alloca`-free
function, so it is no `alloca`). -/
theorem framesF3_step3 [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s0 s s' : St}
    (hFL : Equiv.Whole.RelF3.FramesF3 m f s0 s) (hLF : Equiv.Sim.InstrF3.LFrameStep s s')
    (hfn : m.funcs[f]? = some fn) (hb : fn.blocks[lb]? = some b) (hiL : iL ∈ b.insts)
    (hc : ∀ c, iL ≠ .call c)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    Equiv.Whole.RelF3.FramesF3 m f s0 s' := by
  obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, her⟩ := hLF
  obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
  rw [h0] at e; cases e
  refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
  · intro g hg; rw [ha] at hg; exact h4 g hg
  · -- LLVM2Lean's `accessFree` reads only `tagged` and `acts`, which the step keeps
    simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
    rw [hacts, htg, her]; exact h5
  · -- a function without `alloca` keeps its top frame empty across a non-call step:
    -- `iL` is neither a call nor an `alloca`, so the step keeps LLVM2Lean's frames
    intro fn' hfn' hna
    obtain ⟨fr1, frs1, e1, hbl⟩ := h6 fn' hfn' hna
    rw [hfn] at hfn'; cases hfn'
    have hnaI : Equiv.Corr.isAllocaL iL = false := by
      cases hx : Equiv.Corr.isAllocaL iL
      · rfl
      · exfalso
        have : Equiv.Corr.hasAllocaL fn = true :=
          List.any_eq_true.2 ⟨b, Array.mem_toList_iff.2 (Array.mem_of_getElem? hb),
            List.any_eq_true.2 ⟨iL, hiL, hx⟩⟩
        rw [this] at hna; cases hna
    have hfr := frames_of_instsB_eq hc hnaI hb h
    exact ⟨fr1, frs1, hfr.trans e1, hbl⟩

/-- **One non-call instruction of the walk, F3** (`blk_walk3`'s step): `InstrF3.instr_sim3` at the
head instruction `i` of `x`'s code, read as one `VStep.instr` (its `RunsTo` from `CodeSim3`'s
`TauTo`, the log entry from `AllocaNew`) to `x'` with code `c`, `MidBlockF3` there at some `μ' ≥ μ`;
or UB on both sides; or `ExcusedV` at `x` (`InstrF3.ExcusedI3` via `excusedI3_bad`). -/
theorem walk_step3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall i = false) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.RunHypF3.VStepsN q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF3 μ' F m o genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.RunHypF3.ExcusedV q F x cv := by
  letI : Who := Who.main
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hinv, hrunL, hfuel, hpos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  -- the premises of `InstrF3.instr_sim3` at the head instruction
  have hInv := hinv
  obtain ⟨hLive, hSK, hFK⟩ := hinv
  have hLL3 : Equiv.Sim.InstrF3.LocalsLive μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := Equiv.Whole.LiveBridgeF3.instrLive_of_relLive hLive; rwa [hst] at this
  -- (W1) `instrOkD3` at the head instruction, from `InF3D q` (the definition `d` of `hH`)
  have hF : ∃ ha, Equiv.Corr.instrOkD3 false [] ha (id, ins) = true :=
    Equiv.Whole.WalkSideF3.instrOk_walk3 hD hH hvb hcodeV hnc
  obtain ⟨ha, hF⟩ := hF
  -- (W2) the scope's slots are distinct after `id` (SSA, `FuncRel`'s scope witness)
  have hN : (((sc0 ++ codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  -- (W3) LLVM2Lean's well-formedness of the head instruction (`Func.wf`'s block clause)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  -- (W4) the instruction does not mention `argv` (`ArgvOnly`'s fragment clause)
  have hxa : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.instrMentionsD y ins = false :=
    Equiv.Whole.WalkSideF3.argvFree_walk3 hD hH hvb hcodeV
  -- (W5) LLVM2Lean's `accessFree`, Vellvm's frame stack is a `Snoc`, LLVM2Lean's frames nonempty
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  -- (W6) the operands' pointer types are F3's
  have hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true :=
    Equiv.Whole.WalkSideF3.opdPtrOk_walk3 hD hH hvb hcodeV
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hsim := Equiv.Sim.InstrF3.instr_sim3 (cfg := {}) cl.f cl.fn lb o ha rfl hE hI hF hN hw hLL3
    hxa hMF3 hA hVf hfr hP
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen, hok1, hex⟩
  · -- ok: one `VStep.instr` (`prefix_pos3`), then `MidBlockF3` at `pre ++ [i]`
    obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL'⟩ := hok
    let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
    let st' : FusedS := withLocals (σ', st.2) l'
    have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
      intro T O r _ k
      have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst])
      rw [hst] at h ⊢
      simpa [denote_code_cons, bind_bind, i, st'] using h
    have hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
        Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
      intro y t anns h
      simp only [i, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
        anns.all Equiv.Corr.allocaAnnD = true := by
      intro y t anns h
      simp only [i, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Equiv.Corr.instrOkD3, Bool.and_eq_true] at hF
      exact hF.2
    obtain ⟨log', hlog⟩ := logAfter_exists F i x.top.va x.st st' x.log hrun hcnt
    obtain ⟨hVS, hSeg, hPos⟩ := prefix_pos3 q F x i c st' log' hcode hnc hrun hlog
    have hMFx : Equiv.Ops.MemF3 μ x.st.1 s.mem := by rw [hst]; exact hMF
    have hmeta : MetaKept s.mem s'.mem := MetaKept.of_codeKeep hK hLF.1
    -- (W7a) the step keeps `argv` (a parameter, so not `id`: SSA)
    have hex : ∀ y, Equiv.Corr.argvOf d = some y →
        Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
      intro y hy
      obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
      obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
      rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
      have hargs : ∃ a0, d.df_args = [a0, y] := by
        unfold Equiv.Corr.argvOf at hy
        split at hy
        · split at hy
          · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
          · cases hy
        · cases hy
      obtain ⟨a0, hargs⟩ := hargs
      obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
      rw [hvb] at hvb'; cases hvb'
      obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
        (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
      rw [hsc] at hsc'
      have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
      subst hsc0
      have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
      have hy' : some y ∉ codeSlots [i] := by
        intro hm
        rw [hcodeV] at hNd
        simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd hm
        have hm' : y ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1) (i :: c)).filterMap _root_.id := by
          simp only [List.map_cons, List.filterMap_cons]
          simp only [List.map_nil, List.mem_singleton] at hm
          rw [← hm]; simp
        have hy0 : y ∈ sc0'.filterMap _root_.id :=
          List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
        have := (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
        exact this
      rw [hst]; exact hK.1 y hy'
    obtain ⟨hLM', hLL'', hSL'⟩ := logMatch_step3 F μ μ' x i c st' log' s.mem s'.mem ρ ρ'
      (Equiv.Corr.argvOf d) hle hnc hrun hlog hMFx hLive.2.1 hcnt hex hLive.1 hLL' hnew hmeta
    have hAI' := alignInv_step3 F μ μ' x i c st' log' s.mem s'.mem hle hrun hlog hMFx hann hnew hmeta
      hLive.2.2.2.2
    have hLx : x.top.va = cv.va := hS.2.1.symm
    obtain ⟨hpc, -, hpt, -⟩ := hpos x rfl
    refine Or.inl ⟨μ', nextPos x c st' log', hle, hVS, rfl,
      logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog, rfl,
      hSeg cv hS, ?_⟩
    refine ⟨lb, b, vb, sc0, pre ++ [i], c, isp ++ [iL], isr', st', ρ', s', hb, hvb, hcur, hsc,
      by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_,
      ⟨hMF'.inv, hMF'.sb, hMF'.nc, hMF'.canon, ⟨hMF'.vab.base, hMF'.vab.zero⟩, hMF'.nofrag,
        hMF'.padG⟩, ?_, ?_, ?_, ?_⟩
    · simpa [codeSlots, List.append_assoc] using hCR'
    · simpa [codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st'] using hE'
    · intro T O r hr k
      have h := (hSeg cv hS).2.2 r hr k
      simpa [nextPos, hLx, hpt] using h
    · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
      obtain ⟨f', hf'⟩ := hVF _ _ hf0
      exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
        by simpa [st', withLocals, globals] using h2, h3⟩
    · have hcI : ∀ c, iL ≠ .call c := by
        intro c hc'; subst hc'
        cases hI with
        | call => simp [Equiv.Whole.RunHypF3.isCall] at hnc
        | op hx => cases hx
      exact framesF3_step3 hFL hLF hH.1 hb (by rw [hins]; simp) hcI hrunL'
    · refine ⟨⟨hLL'', hSL', ?_, hMF'.padG, hAI'⟩, (keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).1,
        (keepF3_of_meta ⟨hSK, hFK⟩ hK.2.1).2⟩
      intro j v hv hej aid ha ⟨b', r, k', hb', hk', hg⟩
      obtain ⟨b0, base, k, hb0, hk, hs, -⟩ :=
        Equiv.Whole.LiveBridgeF3.live_of_aid hLL' (by simpa [nextPos, st'] using hv) hej ha
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; cases hg
    · intro X; rw [hrunL X]; exact hrunL' X b.term isr'
    · -- `i` is not a call
      refine Nat.le_trans ?_ hfuel
      simp only [nCalls, List.filter_cons]
      split <;> simp
    · intro y hy; cases hy
      have := hPos _ rfl
      rwa [hpc, hpt] at this
  · -- UB on both sides: compose the segment's `TauTo` with the instruction's (W8)
    refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub X b.term isr'
  · -- excused: `pre1 = []` (one instruction), so `vi` is the head; `excusedI3_excusedV`
    have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    -- (W9) an excuse at the head is read at the input state (`CodeSim3`'s pin), then
    -- `RelF3Excused.excusedI3_excusedV` at `x`
    obtain ⟨hpex, hpin⟩ := hex
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hpin rfl
    refine Or.inr (Or.inr ?_)
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hLL3 hpex
    exact Equiv.Whole.RelF3Excused.excusedI3_excusedV hS hcx hF hMF3 hLive hLL3 hxa hpex

/-- `walk_step3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem walk_step3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall i = false) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.RunHypF3.VStepsN q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF3 μ' F m o genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.RunHypF3.ExcusedV q F x cv :=
  walk_step3_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL) hH hS hM i c hcode hnc

/-- **The shared walk over a call-free stretch, F3**: from
`MidBlockF3` at `x` whose code is `pre ++ rest` with `pre` call-free, to
`MidBlockF3` at a later position `x'` of the same frame whose code is `rest`, at some `μ' ≥ μ` (the
`alloca`s); or UB on both sides; or an excused instruction of `pre` (`ExcusedV`, read at `x`). By
induction on `pre` with `InstrF3.instr_sim3` (one `VStep.instr` per instruction, the log entry from
`AllocaNew`). The segments `cv`/`cl` stay: `MidBlockF3` and `SegAt` read them only through
`TauTo`/`run` equations to the current state, which compose. `blk_prefix3` is the case `rest = []` followed by `MidBlockF3 → AtTermF3`;
`blk_call3` uses it up to the call. -/
theorem blk_walk3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.RunHypF3.VStepsN q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAt F cv x' ∧
      MidBlockF3 μ' F m o genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.RunHypF3.ExcusedV q F x cv := by
  induction pre generalizing μ x with
  | nil =>
    exact .inl ⟨μ, x, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _, by simpa using hcode, hS, hM⟩
  | cons i pre ih =>
    have hi : Equiv.Whole.RunHypF3.isCall i = false := by
      obtain ⟨⟨id, ins⟩, md⟩ := i
      cases ins <;> simp_all [nCalls, Equiv.Whole.RelF1.isCallD, Equiv.Whole.RunHypF3.isCall]
    have hpre : nCalls pre = 0 := by
      have := ((List.sublist_cons_self i pre).filter (fun p => Equiv.Whole.RelF1.isCallD p.1.2)).length_le
      unfold nCalls at hnc ⊢; omega
    rcases walk_step3_a q ws m F genv o hC hD hL hH hS hM i (pre ++ rest) (by simpa using hcode) hi with
      ⟨μ1, x1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1⟩ | hub | hex
    · rcases ih hS1 hM1 hcode1 hpre with ⟨μ', x', hμ', hx', hc', hl', hcode', hS', hM'⟩ | hub | ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1, hl1.trans hl', hcode', hS', hM'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- `blk_walk3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem blk_walk3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.RunHypF3.VStepsN q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = rest ∧ SegAt F cv x' ∧
      MidBlockF3 μ' F m o genv w d cv cl (InvF3 μ' (Equiv.Corr.argvOf d) x' cl) (some x')) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.RunHypF3.ExcusedV q F x cv :=
  blk_walk3_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL) hH hS hM pre rest hcode hnc

/-- A code with no first call (no call preceded by a call-free stretch) has no call. -/
theorem nCalls_eq_zero_of_noCall (c : code dtyp)
    (h : ¬ ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      c = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    nCalls c = 0 := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    obtain ⟨⟨id, ins⟩, md⟩ := p
    cases ins with
    | INSTR_Call fn args anns obs =>
      obtain ⟨dt, fe⟩ := fn
      exact absurd ⟨[], c, id, dt, fe, args, anns, obs, md, rfl, rfl⟩ h
    | _ =>
      have ih' := ih (fun ⟨pre, rest', id', dt, fe, args, anns, obs, md', hc, hn⟩ =>
        h ⟨((id, _), md) :: pre, rest', id', dt, fe, args, anns, obs, md', by rw [hc]; rfl,
          by simpa [nCalls, Equiv.Whole.RelF1.isCallD] using hn⟩)
      simpa [nCalls, Equiv.Whole.RelF1.isCallD] using ih'

/-- **The end of a block's code, F3** (`RelF1.mid_step`'s `atTerm_step` premise): `MidBlockF3`
at a position whose code is empty is `AtTermF3` there. -/
theorem mid_term3 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hC : CorrWith ws q m) (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x)) (hx : x.top.code = []) :
    AtTermF3 μ F m o genv w d x cv cl := by
  letI : Who := Who.main
  obtain ⟨hf, -, -, -, -, -, -⟩ := hH
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode, hins, hCR, hE, hV,
    hFV, hFL, hMF, hLL, hrun, -, hpos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hr : rest = [] := hpcode ▸ hx
  subst hr
  cases hCR
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
    exact hW
  -- `AtTermF3` carries `InvF3` (rel-term), as MidBlockF3 does.
  refine ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, ?_, fun r hr k => ?_, ?_, hFL, hMF, hLL,
    fun X => ?_, hS, fun y hy => ?_⟩
  · have hctx : cl.fn.endCtx lb = cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray := by
      rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
      simp only [LLVM2Lean.IR.Block.ctx]
      rw [hins]
      simp [Array.append_assoc, List.take_of_length_le]
    rw [hctx, hcode]
    simpa [codeSlots] using hE
  · refine (hV r hr k).trans ?_
    rw [denote_code_nil, bind_ret_l]
    exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; rfl
  · cases hy
    exact ⟨hpc, hx, hpt, hpst⟩

/-- **(b) A call-free stretch of code, F3** (`RelF2.mid_step2`'s first case with `InstrF3`'s code
steps): to the terminator at a later position `x'` of the same frame and some `μ' ≥ μ` (the
`alloca`s), or UB, or an excused instruction on the way (`ExcusedV`, read at `x`). -/
theorem blk_prefix3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hnc : ¬ ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.RunHypF3.VStepsN q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ AtTermF3 μ' F m o genv w d x' cv cl) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.RunHypF3.ExcusedV q F x cv := by
  rcases blk_walk3_a q ws m F genv o hC hD hL hH hS hM x.top.code [] (by simp)
      (nCalls_eq_zero_of_noCall _ hnc) with
    ⟨μ', x', hμ, hxx, hcx, hlx, hcode, hS', hM'⟩ | hub | hex
  · exact .inl ⟨μ', x', hμ, hxx, hcx, hlx, mid_term3 hC hH hS' hM' hcode⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr hex)

/-- `blk_prefix3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem blk_prefix3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hnc : ¬ ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    (∃ μ' x', μ.Le μ' ∧ Equiv.Whole.RunHypF3.VStepsN q F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ AtTermF3 μ' F m o genv w d x' cv cl) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    Equiv.Whole.RunHypF3.ExcusedV q F x cv :=
  blk_prefix3_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL) hH hS hM hnc

/-- `LogMatch` survives a frame pop: `popFrame` only marks the frame's blocks dead
(`meta?_popFrame`), so each logged block still exists with the same alignment. -/
theorem logMatch_popFrame {μ : MemMap} {x : VPos} {m m' : Mem} (h : LogMatch μ x m)
    (hp : m.popFrame = .ok m') : LogMatch μ x m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro aid le hl
  obtain ⟨b, k, hb, hk, hs, ha⟩ := h aid le hl
  refine ⟨b, if b ∈ fr.blks then { k with live := .dead } else k, hb, ?_, hs, ?_⟩
  · rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp, hk]; rfl
  · intro al hal hd
    have := ha al hal hd
    split <;> exact this

/-- `StackLogged` survives a frame pop: `popFrame` only marks the frame's blocks dead, so every
block keeps its kind (`meta?_popFrame`). -/
theorem stackLogged_popFrame {μ : MemMap} {x : VPos} {m m' : Mem} (h : StackLogged μ x m)
    (hp : m.popFrame = .ok m') : StackLogged μ x m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro aid b base k hb hk hs
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp] at hk
  obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 hk
  refine h aid b base k0 hb hk0 ?_
  split at hs <;> exact hs

/-- `AlignInv` survives `popFrame`: the pop only marks the frame's blocks dead (`Mem.meta?_popFrame`),
so kinds and alignments stay, and the log does not change (delta (8)). -/
theorem alignInv_popFrame {μ : MemMap} {x : VPos} {m m' : Mem} (h : AlignInv μ x m)
    (hp : m.popFrame = .ok m') : AlignInv μ x m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  refine ⟨?_, h.2.1, h.2.2⟩
  intro aid b base k hb hk hs
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp] at hk
  obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 hk
  split at hs <;> split <;> exact h.1 aid b base k0 hb hk0 hs

/-- `VState.pop` of a returning callee's state is `memAfter` (`retSt`'s memory). -/
theorem vpop_memAfter {s0 st : FusedS} {fm : Vellvm.Semantics.Implementations.Memory.Frame}
    (hfs : st.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack fm) :
    Equiv.Bridge.VState.pop st.1 = some (Equiv.Whole.GlueF3.memAfter s0 st fm) := by
  unfold Equiv.Bridge.VState.pop
  rw [hfs]
  rfl

/-- **`ret`, F3** (`RelF1.atTerm_ret` with `FramesF3`, `MemF3` and `InvF3`): a block that returns
`w` on LLVM2Lean's side and `v` on Vellvm's makes `StepF3G`'s alternative 1 at `μ' = μ`, with the
returning position `y = x` (the run machine is at the `ret`). -/
theorem atTerm_ret3 {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : Equiv.Whole.RunHypF3.RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF3 m cl.f cl.s0 s) (hMF : Equiv.Ops.MemF3 μ st.1 s.mem)
    (hInv : InvF3 μ ex x cl ρ s.mem)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s) :
    StepF3 q F m o R μ x cv cl := by
  letI : Who := Who.main
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, hat, -, hAF, -⟩ := hFL
  obtain ⟨s', hlv, hm', h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := cl.fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s'.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  -- the pop keeps the fast path: `leaveU` only sets the memory, drops the top activation
  have hAF' : s'.accessFree = true := by
    have hlv' := Equiv.Sim.L.run_leaveU_ret (fn := cl.fn) (ρ := ρ) (v := w) (o := o) hva hnr
      (Equiv.Sim.L.exitParams_plain _ _ hpa)
      (by rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl)
      (by rw [Equiv.Sim.L.capRestr_plain _ hpa]; rfl) hp
    rw [hlv'] at hlv
    have hs' := (Prod.mk.inj (FVM.T.ret.inj hlv).2).2
    rw [← hs']
    simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hAF ⊢
    refine ⟨hAF.1, ⟨hAF.2.1.1, fun a ha =>
      hAF.2.1.2 a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩, ?_⟩
    have he := hAF.2.2
    simp only [Bool.or_eq_true, List.all_eq_true] at he ⊢
    rcases he with he | he
    · exact Or.inl he
    · exact Or.inr fun a ha => he a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))
  have hdt : dt = cv.dt := TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl ⟨v, w, st, s', μ, hV, hRF, ?_, fun X => ?_, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2 hfr hp, trivial, hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, logMatch_popFrame hInv.1.1.2.2.2 hp,
    stackLogged_popFrame hInv.1.2.1 hp, alignInv_popFrame hInv.1.2.2.2.2 hp, trivial⟩
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [vpop_memAfter hfs] at hσ
    cases hσ
    exact Equiv.Ops.MemF3.pop hMF hp (vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp

/-! ### `LiveF3` across a jump: where a φ value's pointers come from -/

section JumpLive
open Vellvm.Semantics.EOU
open Vellvm.Utils.ListUtil (map_monad)
open Equiv.Corr (mentionsD mentionsDL)
open Equiv.Sim.AtomF3 (atomValT3 atomValT3L phiVals3)
open Equiv.Sim.InstrF2 (atomVal2 atomVal2L)

theorem dvPtrsL_eq_nil {vs : List dvalue} (h : ∀ v ∈ vs, dvPtrs v = []) : dvPtrs.dvPtrsL vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [dvPtrs.dvPtrsL, List.append_eq_nil_iff]
    exact ⟨h v (List.mem_cons_self ..), ih fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

theorem mem_dvPtrsL {p : Equiv.Bridge.VPtr} {vs : List dvalue} (h : p ∈ dvPtrs.dvPtrsL vs) :
    ∃ v ∈ vs, p ∈ dvPtrs v := by
  induction vs with
  | nil => simp [dvPtrs.dvPtrsL] at h
  | cons v vs ih =>
    simp only [dvPtrs.dvPtrsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨w, hw, hp⟩ := ih h; exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩

theorem dvPtrs_empty (dt : dtyp) : dvPtrs (empty_dvalue_of_dtyp dt) = [] := by
  induction dt using empty_dvalue_of_dtyp.induct with
  | case1 b => rw [empty_dvalue_of_dtyp]; rfl
  | case2 p fs ih =>
    rw [empty_dvalue_of_dtyp]; simp only [dvPtrs]
    exact dvPtrsL_eq_nil fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact ih x hx
  | case3 vc sz t ih =>
    rw [empty_dvalue_of_dtyp]; simp only [dvPtrs]
    exact dvPtrsL_eq_nil fun v hv => by rw [List.eq_of_mem_replicate hv]; exact ih

theorem dvPtrs_poison (dt : dtyp) : dvPtrs (poison_of_dtyp dt) = [] := by
  unfold poison_of_dtyp; split
  · exact dvPtrs_empty dt
  · rfl

theorem map_monad_EOU_mem {A B : Type} (f : A → EOU B) :
    ∀ (l : List A) (vs : List B), map_monad f l = raise_ret vs → ∀ v ∈ vs, ∃ a ∈ l, f a = raise_ret v
  | [], vs, h, v, hv => by cases h; cases hv
  | a :: l, vs, h, v, hv => by
    simp only [map_monad] at h
    cases hfa : f a with
    | raise_ret b =>
      rw [hfa] at h
      cases hm : map_monad f l with
      | raise_ret bs =>
        rw [hm] at h; cases h
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨a, List.mem_cons_self .., hfa⟩
        · obtain ⟨a', ha', h'⟩ := map_monad_EOU_mem f l bs hm v hv
          exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
      | _ => rw [hm] at h; cases h
    | _ => rw [hfa] at h; cases h

set_option linter.unusedSimpArgs false in
theorem dvPtrs_default (dt : dtyp) : ∀ v, default_dvalue_of_dtyp dt = raise_ret v →
    ∀ p ∈ dvPtrs v, p.2 = some [] := by
  induction dt using default_dvalue_of_dtyp.induct with
  | case1 b =>
    intro v hv p hp
    rw [default_dvalue_of_dtyp] at hv
    cases b with
    | DTYPE_Pointer =>
      cases hv; simp [dvPtrs] at hp; subst hp; rfl
    | DTYPE_FP fp => cases fp <;> (cases hv <;> simp [dvPtrs] at hp)
    | _ => (cases hv <;> simp [dvPtrs, default_dvalue_of_dtyp_i] at hp)
  | case2 pk fs ih =>
    intro v hv p hp
    rw [default_dvalue_of_dtyp] at hv
    cases hm : map_monad default_dvalue_of_dtyp fs with
    | raise_ret vs =>
      rw [hm] at hv; cases hv
      simp only [dvPtrs] at hp
      obtain ⟨w, hw, hp⟩ := mem_dvPtrsL hp
      obtain ⟨x, hx, hxw⟩ := map_monad_EOU_mem _ fs vs hm w hw
      exact ih x hx w hxw p hp
    | _ => rw [hm] at hv; cases hv
  | case3 vc sz t ih =>
    intro v hv p hp
    rw [default_dvalue_of_dtyp] at hv
    cases hm : default_dvalue_of_dtyp t with
    | raise_ret w =>
      rw [hm] at hv; cases hv
      simp only [dvPtrs] at hp
      obtain ⟨u, hu, hp⟩ := mem_dvPtrsL hp
      rw [Equiv.Sim.InstrF2.repeat_acc_eq] at hu
      rw [List.eq_of_mem_replicate hu] at hp
      exact ih w hm p hp
    | _ => rw [hm] at hv; cases hv

theorem dvPtrs_int (dt : dtyp) (n : int_syntax) (v : dvalue)
    (h : denote_int_syntax_as_int dt n = raise_ret v) : dvPtrs v = [] := by
  unfold denote_int_syntax_as_int at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem dvPtrs_canon {dt : dtyp} {vs : List dvalue} {p : Equiv.Bridge.VPtr}
    (h : p ∈ dvPtrs (canonicalize_agg dt vs)) : p ∈ dvPtrs.dvPtrsL vs := by
  unfold canonicalize_agg at h
  split at h
  · simp [dvPtrs] at h
  · split at h <;> simp_all [dvPtrs]


/-- Where a pointer leaf of an atom's value comes from. -/
def PtrOrigin (l : Vellvm.Semantics.Handlers.local_env) (e : exp dtyp) (v : dvalue) : Prop :=
  ∀ p ∈ dvPtrs v, p.2 = some [] ∨
    ∃ y v', mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v'

theorem ptrOrigin_atomVal (l : Vellvm.Semantics.Handlers.local_env) (t : Option dtyp) (e : exp dtyp) (v : dvalue)
    (h : atomVal l t e = some v) : PtrOrigin l e v := by
  intro p hp
  unfold atomVal at h
  split at h
  · rename_i y
    exact .inr ⟨y, v, by simp [mentionsD], h, hp⟩
  · split at h
    · cases h; rename_i hw; rw [dvPtrs_int _ _ _ hw] at hp; cases hp
    all_goals cases h
  all_goals first
    | (cases h; simp [dvPtrs] at hp; done)
    | (cases h; rw [dvPtrs_poison] at hp; cases hp)
    | cases h

theorem ptrOrigin_atomVal2 (l : Vellvm.Semantics.Handlers.local_env) (t : Option dtyp) (e : exp dtyp) (v : dvalue)
    (h : atomVal2 l t e = some v)
    (hn : ∀ fs, e ≠ EXP_Struct fs ∧ e ≠ EXP_Array fs ∧ e ≠ EXP_Vector fs ∧ e ≠ EXP_Cstring fs) :
    PtrOrigin l e v := by
  unfold atomVal2 at h
  split at h
  · exact absurd rfl (hn _).1
  · exact absurd rfl (hn _).2.1
  · exact absurd rfl (hn _).2.2.1
  · exact absurd rfl (hn _).2.2.2
  · split at h
    · cases h; rename_i hd; exact fun p hp => .inl (dvPtrs_default _ _ hd p hp)
    · cases h
  · exact ptrOrigin_atomVal l _ _ v h

theorem mentionsDL_of_mem {y : local_id} {es : List (dtyp × exp dtyp)} {te : dtyp × exp dtyp}
    (hm : te ∈ es) (h : mentionsD y te.2 = true) : mentionsDL y es = true := by
  induction es with
  | nil => cases hm
  | cons a es ih =>
    obtain ⟨t, e⟩ := a
    simp only [mentionsDL, Bool.or_eq_true]
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inl h
    · exact .inr (ih hm)

mutual
theorem ptrOrigin_atomT3 (l : Vellvm.Semantics.Handlers.local_env) (t : Option dtyp) (e : exp dtyp) (v : dvalue)
    (h : atomValT3 l t e = some v) : PtrOrigin l e v := by
  cases e with
  | EXP_Null =>
    rw [atomValT3.eq_1] at h; cases h
    intro p hp; simp [dvPtrs] at hp; subst hp; exact .inl rfl
  | EXP_Struct es =>
    rw [atomValT3.eq_2, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomT3L l es vs hvs p (dvPtrs_canon hp) with h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩
  | EXP_Array es =>
    rw [atomValT3.eq_3, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomT3L l es vs hvs p (dvPtrs_canon hp) with h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩
  | EXP_Vector es =>
    rw [atomValT3.eq_4, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomT3L l es vs hvs p (dvPtrs_canon hp) with h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩
  | EXP_Cstring es =>
    rw [atomValT3.eq_5, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    simp only [dvPtrs] at hp
    rcases ptrOrigin_atomT3L l es vs hvs p hp with h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩
  | _ =>
    refine ptrOrigin_atomVal2 l t _ v ?_ (fun fs => ⟨nofun, nofun, nofun, nofun⟩)
    rwa [atomValT3.eq_6 _ _ _ (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h)] at h
theorem ptrOrigin_atomT3L (l : Vellvm.Semantics.Handlers.local_env) (es : List (dtyp × exp dtyp))
    (vs : List dvalue) (h : atomValT3L l es = some vs) :
    ∀ p ∈ dvPtrs.dvPtrsL vs, p.2 = some [] ∨
      ∃ y v', mentionsDL y es = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  match es, h with
  | [], h =>
    simp only [atomValT3L, Option.some.injEq] at h; subst h
    intro p hp; simp [dvPtrs.dvPtrsL] at hp
  | (t, e) :: es, h =>
    rw [atomValT3L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      intro p hp
      simp only [dvPtrs.dvPtrsL, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases ptrOrigin_atomT3 l (some t) e v hv p hp with h | ⟨y, v', hy, hl, hp⟩
        · exact .inl h
        · exact .inr ⟨y, v', by simp [mentionsDL, hy], hl, hp⟩
      · rcases ptrOrigin_atomT3L l es vs' hvs p hp with h | ⟨y, v', hy, hl, hp⟩
        · exact .inl h
        · exact .inr ⟨y, v', by simp [mentionsDL, hy], hl, hp⟩
    · cases h
end

theorem assoc_mem {A B : Type} [RD : RelDec A (@Eq A)] (a : A) :
    ∀ (l : List (A × B)) (b : B), Vellvm.Utils.Assoc.assoc a l = some b → ∃ k, (k, b) ∈ l
  | [], _, h => by cases h
  | (a', b') :: l, b, h => by
    unfold Vellvm.Utils.Assoc.assoc at h
    split at h
    · cases h; exact ⟨a', List.mem_cons_self ..⟩
    · obtain ⟨k, hk⟩ := assoc_mem a l b h; exact ⟨k, List.mem_cons_of_mem _ hk⟩

theorem lookup_addAll_cases (x : raw_id) (v : dvalue) :
    ∀ (vs : List (local_id × dvalue)) (l : Vellvm.Semantics.Handlers.local_env),
    Maps.lookup x (addAll l vs) = some v → (x, v) ∈ vs ∨ Maps.lookup x l = some v
  | [], _, h => .inr h
  | (y, w) :: vs, l, h => by
    change Maps.lookup x (addAll (Maps.add y w l) vs) = some v at h
    rcases lookup_addAll_cases x v vs _ h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · by_cases hy : y = x
      · subst hy; rw [Equiv.Sim.RMLaw.lookup_add_eq] at h; cases h
        exact .inl (List.mem_cons_self ..)
      · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hy] at h; exact .inr h

theorem phiVals3_mem (l : Vellvm.Semantics.Handlers.local_env) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (vs : List (local_id × dvalue)),
    phiVals3 l f ps = some vs → ∀ iv ∈ vs, ∃ fm dt args md k e,
      ((iv.1, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧ atomValT3 l (some dt) e = some iv.2
  | [], vs, h, iv, hiv => by cases h; cases hiv
  | ((id, Phi fm dt args), md) :: ps, vs, h, iv, hiv => by
    unfold phiVals3 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        rcases List.mem_cons.1 hiv with rfl | hiv
        · obtain ⟨k, hk⟩ := assoc_mem _ _ _ hop
          exact ⟨fm, dt, args, md, k, op, List.mem_cons_self .., hk, hv⟩
        · obtain ⟨fm', dt', args', md', k, e, hm, hk, he⟩ := phiVals3_mem l f ps vs' hvs iv hiv
          exact ⟨fm', dt', args', md', k, e, List.mem_cons_of_mem _ hm, hk, he⟩
      · cases h
    · cases h

/-- A pointer leaf of a φ-extended local: empty provenance, or a leaf of a local of the source
state that a φ operand mentions (or the local itself, unchanged). -/
theorem ptr_of_phis {l : Vellvm.Semantics.Handlers.local_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hφ : phiVals3 l f ps = some vs) {i : raw_id} {v : dvalue}
    (hv : Maps.lookup i (addAll l vs) = some v) :
    Maps.lookup i l = some v ∨ ∀ p ∈ dvPtrs v, p.2 = some [] ∨
      ∃ y v' fm dt args md k e, ((i, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧
        mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  rcases lookup_addAll_cases i v vs l hv with hm | hl
  · obtain ⟨fm, dt, args, md, k, e, hps, hk, he⟩ := phiVals3_mem l f ps vs hφ (i, v) hm
    refine .inr fun p hp => ?_
    rcases ptrOrigin_atomT3 l (some dt) e v he p hp with h | ⟨y, v', hy, hl, hp'⟩
    · exact .inl h
    · exact .inr ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
  · exact .inl hl

/-- **`LiveF3` across a jump** (the φ-extended locals at the target's entry): the log, `μ` and the
memory are unchanged, and each pointer leaf of a φ value is `null`'s (empty provenance: `null`,
`zeroinitializer`, `undef`/`poison` have no other) or a leaf of a source local that the φ operand
mentions (`ptrOrigin_atomT3`), so (L0)/(L1)/(L3) carry over from the source's locals. `ArgvOnly`
needs `argv` out of the φ operands (`hxa`, from `FragX.argvUnused` via `argvUnusedD`), and (L4) at
LLVM2Lean's new environment `ρ'` is the premise `hN` (`TermF3.term_sim_edge3`'s jump case gives it
from the source's (L4)). -/
theorem liveF3_jump {μ : MemMap} {ex : Option local_id} {x x' : VPos} {ρ' : Env} {ρ : Env} {mem : Mem}
    {f : block_id} {ps : List ((local_id × phi dtyp) × List (metadata dtyp))}
    {vs : List (local_id × dvalue)}
    (hL : LiveF3 μ ex x ρ mem) (hφ : phiVals3 (locals x.st) f ps = some vs)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hN : ∀ u ∈ ρ'.toList, valNoprov u = false)
    (hlog : x'.log = x.log) (hst : locals x'.st = addAll (locals x.st) vs) :
    LiveF3 μ ex x' ρ' mem := by
  obtain ⟨⟨hL0, -, hL1, hLM⟩, hSL, hAO, hPG, hAI⟩ := hL
  refine ⟨⟨fun i v hv p hp => ?_, hN, fun i v hv aid ha => ?_, fun aid le h => hLM aid le (hlog ▸ h)⟩,
    fun aid b base k h1 h2 h3 => hlog ▸ hSL aid b base k h1 h2 h3, fun i v hv hi aid ha => ?_, hPG, ⟨hAI.1, hlog ▸ hAI.2.1, hlog ▸ hAI.2.2⟩⟩
  · rw [hst] at hv
    rcases ptr_of_phis hφ hv with hv | h
    · exact hL0 i v hv p hp
    · rcases h p hp with h | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · exact .inr h
      · exact hL0 y v' hl p hp'
  · rw [hst] at hv
    rw [hlog]
    rcases ptr_of_phis hφ hv with hv | h
    · exact hL1 i v hv aid ha
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · rw [hpa] at h; cases h
      · exact hL1 y v' hl aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
  · rw [hst] at hv
    rcases ptr_of_phis hφ hv with hv | h
    · exact hAO i v hv hi aid ha
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
      · rw [hpa] at h; cases h
      · refine hAO y v' hl (fun hey => ?_) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
        have := hxa y hey i fm dt args md hps (k, e) hk
        rw [hy] at this; cases this


end JumpLive

/-- **(e) At the terminator, F3** (`RelF2.atTerm_step2`): `ret` (alternative 1, `μ' = μ`, with
`FramesF3`'s pop), a jump (alternative 3, `VStep.jump`, `R_F3` at the target's entry), or UB. -/
theorem atTerm_step3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF3 μ F m o genv w d x cv cl) :
    StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH0 := hH
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hInv, hrun, hS,
    hpos⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hdef' : Equiv.Corr.defOkD3 false (Equiv.Corr.defNamesD q) d = true := by
    have h := hD
    unfold InF3D Equiv.Corr.f3frD? at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.2 d hdm
  simp only [Equiv.Corr.defOkD3, Bool.and_eq_true] at hdef'
  have hblk := List.all_eq_true.1 hdef'.2
  have hok := hblk vb hmem
  have hokt : Equiv.Corr.termOkD3 vb.blk_term.1.2 = true := by
    simp only [Equiv.Corr.blockOkD3, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD3 p.1.2) = true := by
    intro v hv
    have h := Equiv.Corr.phis_of_blockOk3 (hblk v hv)
    rw [List.all_eq_true] at h ⊢
    intro x hx; exact h x hx
  have hva := hR.va
  have hra := hR.retAttrs_empty (List.isEmpty_iff.1 hdef'.1.1.1.1)
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hdef'.1.1.1.2
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hdef'.1.1.2)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  rcases Equiv.Sim.TermF3.term_sim_edge3 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) hE hterm hokt hφall hra hfacts.term o s
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge⟩
  · -- ret
    refine atTerm_ret3 hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl)) ?_ hpcode ⟨hFV.1, hFV.2.1, hFV.2.2⟩ hFL hMF
      hInv (fun X => (hLX X).trans hL')
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret3 hTy (hvoid ▸ TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode ⟨hFV.1, hFV.2.1, hFV.2.2⟩ hFL hMF hInv
      (fun X => by rw [hrun X, ht]; rfl)
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩)
  · -- jump (alternative 3): `VStep.jump`, `R_F3` at the target's entry with the same `μ`
    obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : vblockOf w d jj.target = some vbt := by simp [vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hp hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hp hdom
    have hEj := hEnv hpp hnd
    rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.AtomF3.phiVals3 (locals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur]; exact hφ'
    have hφx : Equiv.Sim.AtomF3.phiVals3 (locals x.st) x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : Equiv.Whole.RunHypF3.VStep q F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3.VStep.jump (q := q) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.AtomF3.VRun_phis3 r _ _ k x.st vs' hφx)
      show Equiv.Whole.RunHypF3.VStep q F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    refine .inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, μ, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      MemMap.Le.refl μ, x', nCalls vbt.blk_code, (hstep.vstepN_of_nil hpcode).one, rfl,
      Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩))
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, Or.inl ?_⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.AtomF3.VRun_phis3 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, tb, vbt, _, vs', ρ'', s, htb, hvbt, hid, rfl, hsc2, hφc, hEj,
        ⟨hFV.1, hFV.2.1, hFV.2.2⟩, hFL, hMF, ⟨?_, hInv.2⟩, fun _ => rfl, Nat.le_refl _, ?_⟩
      · refine liveF3_jump (x := x) hInv.1 hφx ?_ (hN4 hInv.1.1.2.1) rfl (by rw [hpst]; rfl)
        intro y hy i fm dt args md hps a ha
        have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.argvUnusedD_of_f3frD hD hdm) hy
        rw [List.any_eq_false] at hnm
        have hb : Equiv.Corr.blockMentionsD y vbt = false := by
          cases h : Equiv.Corr.blockMentionsD y vbt
          · rfl
          · exact absurd h (by simpa using hnm vbt hvbt_mem)
        unfold Equiv.Corr.blockMentionsD at hb
        simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
        have h1 := hb.1.1 _ hps
        simp only [List.any_eq_true, not_exists, not_and] at h1
        cases hc : Equiv.Corr.mentionsD y a.2
        · rfl
        · exact absurd hc (h1 a ha)
      · intro y hy; cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩

/-- `atTerm_step3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem atTerm_step3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF3 μ F m o genv w d x cv cl) :
    StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl :=
  atTerm_step3_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL) hH hA

/-! ### F3 module facts for the call case (`RelF2`'s `inF2L_*` helpers on `InF3L`/`InF3D`) -/

theorem inF3L_decls {m : Module} (hL : InF3L m) : m.decls.size = 0 := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3L, Equiv.Corr.bodyL3?, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.2

theorem inF3L_func {m : Module} (hL : InF3L m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL3 false fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3L, Equiv.Corr.bodyL3?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

section ResultPlain
open LLVM2Lean LLVM2Lean.IR Equiv.Bridge Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues

/-! Helper facts: a callee's result type is `tyL2` or `void` (`sigL3?`), so its
related value is plain (`PlainV`). -/


mutual
theorem tyD2_of_tyRel_tyL2 : ∀ {dt t}, TyRel dt t → Equiv.Corr.tyL2 t = true → Equiv.Corr.tyD2 dt = true
  | _, _, .int _, _ => by simp [Equiv.Corr.tyD2]
  | _, _, .vec _ _ _ h, hd => by cases h <;> simp_all [Equiv.Corr.tyD2, Equiv.Corr.tyL2]
  | _, _, .arr _ _ _ h, hd => by
      simp only [Equiv.Corr.tyD2, Equiv.Corr.tyL2] at hd ⊢; exact tyD2_of_tyRel_tyL2 h hd
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [Equiv.Corr.tyD2, Equiv.Corr.tyL2] at hd ⊢; exact tyD2L_of_tyRelL_tyL2L h hd
      · simp [Equiv.Corr.tyL2] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by
      simp [Equiv.Corr.tyL2] at hd
theorem tyD2L_of_tyRelL_tyL2L : ∀ {dts ts}, TyRelList dts ts → Equiv.Corr.tyL2L ts = true →
    Equiv.Corr.tyD2L dts = true
  | _, _, .nil, _ => by simp [Equiv.Corr.tyD2L]
  | _, _, .cons h hs, hd => by
      simp only [Equiv.Corr.tyD2L, Equiv.Corr.tyL2L, Bool.and_eq_true] at hd ⊢
      exact ⟨tyD2_of_tyRel_tyL2 h hd.1, tyD2L_of_tyRelL_tyL2L hs hd.2⟩
end

section
variable [Who]
theorem plainV_of_ret3 {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {w : Val}
    (ht : TyRel dt t) (hv : ValRel ι dt v w) (hr : Equiv.Corr.tyL2 t = true ∨ t = .void) :
    Equiv.Sim.InstrF2.PlainV w := by
  rcases hr with hr | rfl
  · exact Equiv.Sim.InstrF2.plainV_of_tyD2' hv (tyD2_of_tyRel_tyL2 ht hr)
  · cases ht
    cases hv with
    | none => exact Equiv.Sim.InstrF2.plainV_unit
    | poison _ t' h => simp [Equiv.Bridge.toTy?] at h; subst h; exact Equiv.Sim.InstrF2.plainV_unit

end

theorem inF3L_ret {m : Module} (hL : Equiv.Corr.InF3L m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.tyL2 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigF3L, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

end ResultPlain

theorem hM_of_InF3L {m : Module} (hL : InF3L m) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF3L_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.1.1.1.2⟩
  simpa using this.1.1.2

theorem hcb_of_InF3L {m : Module} (hL : InF3L m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF3L hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

theorem inF3L_norec {m : Module} (hL : InF3L m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [Equiv.Corr.inertAttrsL.norecurse (inF3L_attrs hL hg)]

/-! ### The module facts at `InF3aL`

`InF3aL` (`Corr/FragmentAggSig.lean`) has `InF3L`'s body check `bodyF3L` and the signature check
`sigL3a?`, which admits `aggTyL` parameters (`ptr 0` or `tyL2`). The body facts are proved as for
`InF3L`; `inF3aL_ret` and `inF3aL_params` read `sigL3a?`. -/

theorem inF3aL_func {m : Module} (hL : Equiv.Corr.InF3aL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.funcL3 false fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3L, Equiv.Corr.bodyL3?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

theorem inF3aL_decls {m : Module} (hL : Equiv.Corr.InF3aL m) : m.decls.size = 0 := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3L, Equiv.Corr.bodyL3?, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.2

theorem inF3aL_attrs {m : Module} (hL : Equiv.Corr.InF3aL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  have := inF3aL_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

theorem hM_of_InF3aL {m : Module} (hL : Equiv.Corr.InF3aL m) : ∀ (g : FnId) (fn : Func),
    m.funcs[g]? = some fn → fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF3aL_func hL hg
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.1.1.1.2⟩
  simpa using this.1.1.2

theorem hcb_of_InF3aL {m : Module} (hL : Equiv.Corr.InF3aL m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF3aL hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

theorem inF3aL_norec {m : Module} (hL : Equiv.Corr.InF3aL m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [Equiv.Corr.inertAttrsL.norecurse (inF3aL_attrs hL hg)]

theorem inF3aL_ret {m : Module} (hL : Equiv.Corr.InF3aL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.tyL2 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL3a?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- The parameters of a function of an `InF3aL` module are of an aggregate-parameter type
(`Corr.aggTyL`: `ptr 0` or `tyL2`). -/
theorem inF3aL_params {m : Module} (hL : Equiv.Corr.InF3aL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all Equiv.Corr.aggTyL = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigL3a?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> decide
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

open Equiv.Corr (defOkD3 blockOkD3 instrOkD3 defNamesD) in
theorem inF3D_hA {q : mcfg dtyp} (hD : InF3D q) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have h := Equiv.Corr.defOkD3_of_f3frD hD hd
  simp only [defOkD3, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

open Equiv.Corr (defOkD3 blockOkD3 instrOkD3 defNamesD) in
/-- The `call` instruction of a block of an F3 definition passes `callOkD3`. -/
theorem callOkD3_of_inF3D {q : mcfg dtyp} (hD : InF3D q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md : Equiv.Corr.VMd}
    (hi : ((id, i), md) ∈ vb.blk_code) (hc : Equiv.Whole.RunHypF3.isCall ((id, i), md) = true) :
    Equiv.Corr.callOkD3 (defNamesD q) (Equiv.Corr.hasAllocaD d) id i = true := by
  have h := Equiv.Corr.defOkD3_of_f3frD hD hd
  simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at h
  have hb := h.2 vb hvb
  simp only [blockOkD3, Bool.and_eq_true, List.all_eq_true] at hb
  have := (hb.1.2 _ hi).1
  cases i <;> simp_all [Equiv.Whole.RunHypF3.isCall, instrOkD3]

/-- `argsOk3_of_f3frD`'s three cases are `CallF3.argOk3`. -/
theorem argOk3_of_cases {a : dtyp × exp dtyp}
    (h : Equiv.Corr.ptrD a.1 = true ∨ Equiv.Corr.isLocalD a.2 = true ∨ Equiv.Corr.tatomD2 a = true) :
    Equiv.Sim.CallF3.argOk3 a = true := by
  obtain ⟨t, e⟩ := a
  unfold Equiv.Sim.CallF3.argOk3
  rcases h with h | h | h
  · cases t <;> simp_all [Equiv.Corr.ptrD]
    rename_i bt; cases bt <;> simp_all
  · cases e <;> simp_all [Equiv.Corr.isLocalD]
    rename_i x; cases x <;> simp_all
    split <;> simp_all
  · split <;> simp_all

/-- `rootsNeeded` is `false` for an F3 callee: no parameter attribute, and inert function
attributes (whose `memory(...)` does not tell `argmem` apart). -/
theorem rootsNeeded_F3 (fng : Func) (vs : List Val) (ha : Equiv.Corr.inertAttrsL fng.attrs = true)
    (hp : fng.paramAttrs.all (· == {}) = true) : rootsNeeded {} fng {} vs = false := by
  have hA := of_decide_eq_true ha
  unfold rootsNeeded
  rw [List.any_eq_false]
  rintro ⟨v, a⟩ hm
  have ha0 : a = {} := by
    have := List.of_mem_zip hm
    rcases List.mem_append.1 this.2 with h | h
    · simpa using List.all_eq_true.1 hp a h
    · exact List.eq_of_mem_replicate h
  subst ha0
  rw [hA]
  cases v <;> simp [needsRoot] <;> rename_i p <;> cases p <;> simp [ParamAttrs.rooted] <;> intro _ <;>
    exact ⟨rfl, rfl⟩

/-- **`FramesF3` after a callee's return** (`RelF1.framesF1_resume`): `FrameBack` keeps the
frames (hence `TopFrameEmpty`), the active list, the acts and `atexit`; `s2.accessFree` is
`StepF3G`'s resume premise (GAP(accessFree-resume), closed). -/
theorem framesF3_resume {m : Module} {g : FnId} {s0 s s2 : St} (hF : FramesF3 m g s0 s)
    (hb : FrameBack s s2) (hAF : s2.accessFree = true) : FramesF3 m g s0 s2 := by
  obtain ⟨⟨fr, hfr⟩, hac, ⟨x, hxs⟩, hat, hok, -, htf⟩ := hF
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨⟨fr, b4.trans hfr⟩, b1.trans hac, ⟨x, b2.trans hxs⟩, b3.trans hat, ?_, hAF, ?_⟩
  · intro y hy; rw [b1] at hy; exact hok y hy
  · intro fn hf hn
    obtain ⟨fr', frs, h1, h2⟩ := htf fn hf hn
    exact ⟨fr', frs, b4.trans h1, h2⟩

section ResumeLive
open LLVM2Lean.IR (Ty Val)

mutual
theorem valNoprov_poisonFill : ∀ t : Ty, valNoprov (Val.fill ⟨fun _ => .poison, .poison⟩ t) = false
  | .void | .int _ | .byte _ | .fp _ | .ptr _ => by simp [Val.fill, valNoprov]
  | .vec n t => by
      simp only [Val.fill, valNoprov]
      induction n with
      | zero => simp [valNoprov.valNoprovL]
      | succ n ih => simp [List.replicate_succ, valNoprov.valNoprovL, valNoprov_poisonFill t, ih]
  | .arr n t => by
      simp only [Val.fill, valNoprov]
      induction n with
      | zero => simp [valNoprov.valNoprovL]
      | succ n ih => simp [List.replicate_succ, valNoprov.valNoprovL, valNoprov_poisonFill t, ih]
  | .struct _ ts => by simp only [Val.fill, valNoprov]; exact valNoprovL_poisonFill ts
theorem valNoprovL_poisonFill : ∀ ts : List Ty,
    valNoprov.valNoprovL (Val.fillList ⟨fun _ => .poison, .poison⟩ ts) = false
  | [] => by simp [Val.fillList, valNoprov.valNoprovL]
  | t :: ts => by
      simp [Val.fillList, valNoprov.valNoprovL, valNoprov_poisonFill t, valNoprovL_poisonFill ts]
end

mutual
theorem plain_of_tyD2 {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : Val}, ValRel ι dt v w →
    Equiv.Corr.tyD2 dt = true → dvPtrs v = [] ∧ valNoprov w = false
  | _, _, _, .int _ _, _ => by simp [dvPtrs, valNoprov]
  | _, _, _, .float _, h | _, _, _, .double _, h | _, _, _, .ptr _ _ _, h | _, _, _, .none, h => by
      simp [Equiv.Corr.tyD2] at h
  | _, _, _, .poison _ t _, _ => ⟨by simp [dvPtrs], valNoprov_poisonFill t⟩
  | _, _, _, .struct p _ _ _ hs, h => by
      cases p
      · simp only [Equiv.Corr.tyD2] at h
        have := plain_of_tyD2F hs h
        simpa [dvPtrs, valNoprov] using this
      · simp [Equiv.Corr.tyD2] at h
  | _, _, _, .arr _ _ _ _ _ _ _ he, h => by
      simp only [Equiv.Corr.tyD2] at h
      have := plain_of_tyD2E he h
      simpa [dvPtrs, valNoprov] using this
  | _, _, _, .vec _ dt _ _ _ _ _ he, h => by
      match dt, h with
      | .DTYPE_Base (.DTYPE_I _), h =>
        have := plain_of_tyD2E he (by simp [Equiv.Corr.tyD2])
        simpa [dvPtrs, valNoprov] using this
theorem plain_of_tyD2F {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelFields ι dts vs ws → Equiv.Corr.tyD2L dts = true →
    dvPtrs.dvPtrsL vs = [] ∧ valNoprov.valNoprovL ws = false
  | _, _, _, .nil, _ => by simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL]
  | _, _, _, .cons hv hs, h => by
      simp only [Equiv.Corr.tyD2L, Bool.and_eq_true] at h
      have h1 := plain_of_tyD2 hv h.1
      have h2 := plain_of_tyD2F hs h.2
      simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL, h1.1, h1.2, h2.1, h2.2]
theorem plain_of_tyD2E {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelElts ι dt vs ws → Equiv.Corr.tyD2 dt = true →
    dvPtrs.dvPtrsL vs = [] ∧ valNoprov.valNoprovL ws = false
  | _, _, _, .nil _, _ => by simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL]
  | _, _, _, .cons hv hs, h => by
      have h1 := plain_of_tyD2 hv h
      have h2 := plain_of_tyD2E hs h
      simp [dvPtrs.dvPtrsL, valNoprov.valNoprovL, h1.1, h1.2, h2.1, h2.2]
end

/-- Every block keeps its fixed fields. -/
def FixedKept (m m' : Mem) : Prop :=
  ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k'.fixed = k.fixed

theorem globalAid_resume {μ μ' : MemMap} {m m' : Mem} {aid : N} (hle : μ.Le μ') (hFK : FixedKept m m')
    (h : GlobalAid μ m aid) : GlobalAid μ' m' aid := by
  obtain ⟨b, r, k, hb, hk, hg⟩ := h
  obtain ⟨k', hk', hf⟩ := hFK b k hk
  exact ⟨b, r, k', hle.ι _ _ hb, hk', by
    have : k'.fixed.kind = k.fixed.kind := by rw [hf]
    exact this.trans hg⟩

/-- **`LiveF3` after a call's resume**: the caller's `LiveF3` at the call
(`μ`, `x`, `ρ`, `m1`), the new local `v`/`wr` pointer-free (the result type is `tyL2` or `void`),
and the callee-side facts at the returning position: `LogMatch`, `StackLogged`, `AlignInv` and
`PadG` at `μ'`/`x2`/`m2`, the caller's stack kept (`StackKept`, `FixedKept`) and the frames back. -/
theorem liveF3_resume {μ μ' : MemMap} {ex : Option local_id} {x x2 : VPos} {ρ : Env} {m1 m2 : Mem}
    {v : dvalue} {wr : Val}
    (hold : LiveF3 μ ex x ρ m1) (hle : μ.Le μ')
    (hlocs : ∀ i u, Maps.lookup i (locals x2.st) = some u →
      Maps.lookup i (locals x.st) = some u ∨ u = v)
    (hvp : dvPtrs v = []) (hva : dvAids v = []) (hw : valNoprov wr = false)
    (hlog : Equiv.Whole.RunHypF3.LogExt x.log x2.log)
    (hSK : Equiv.Whole.GlueF3.StackKept m1 m2) (hFK : FixedKept m1 m2) (hfr : m2.frames = m1.frames)
    (hLM : LogMatch μ' x2 m2) (hSL : StackLogged μ' x2 m2) (hAI : AlignInv μ' x2 m2)
    (hPG : PadG μ' m2) :
    LiveF3 μ' ex x2 (ρ.push wr) m2 := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, hAO, -, -⟩ := hold
  -- (L1)/(L3) of an old local, at the new state
  have hL1 : ∀ i u, Maps.lookup i (locals x.st) = some u → ∀ aid ∈ dvAids u,
      GlobalAid μ' m2 aid ∨
      ∃ le b k, x2.log aid = some le ∧ μ'.ι.blockOf aid = some (b, le.base) ∧ m2.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
        (∃ fr ∈ m2.frames, b ∈ fr.blks) ∧ ∀ o, μ'.pad b o = false := by
    intro i u hu aid ha
    rcases h1 i u hu aid ha with hG | ⟨le, b, k, hle', hb, hk, hl, hh, -, hs, ⟨fr, hfr1, hbf⟩, hpad⟩
    · exact .inl (globalAid_resume hle hFK hG)
    · obtain ⟨k', hk', hl', hh', hf⟩ := hSK fr hfr1 b hbf k hk hl hh hs
      have hs' : k'.kind = .stack := by
        have : k'.fixed.kind = k.fixed.kind := by rw [hf]
        exact this.trans hs
      refine .inr ⟨le, b, k', hlog _ _ hle', hle.ι _ _ hb, hk', hl', hh', ?_, hs', ⟨fr, hfr ▸ hfr1, hbf⟩,
        fun o => by rw [hle.pad]; exact hpad o⟩
      simp [LLVM2Lean.IR.BlockMeta.readOnly, hs']
  refine ⟨⟨fun i u hu p hp => ?_, fun w' hw' => ?_, fun i u hu aid ha => ?_, hLM⟩, hSL, ?_, hPG, hAI⟩
  · rcases hlocs i u hu with h | rfl
    · exact h0 i u h p hp
    · rw [hvp] at hp; cases hp
  · rcases Array.mem_push.1 (Array.mem_toList_iff.1 hw') with h | rfl
    · exact h4 w' (Array.mem_toList_iff.2 h)
    · exact hw
  · rcases hlocs i u hu with h | rfl
    · exact hL1 i u h aid ha
    · rw [hva] at ha; cases ha
  · intro i u hu hex aid ha hG
    rcases hlocs i u hu with h | rfl
    · rcases h1 i u h aid ha with hG0 | ⟨le, b, k, -, hb, hk, hl, hh, -, hs, ⟨fr, hfr1, hbf⟩, -⟩
      · exact hAO i u h hex aid ha hG0
      · obtain ⟨k', hk', -, -, hf⟩ := hSK fr hfr1 b hbf k hk hl hh hs
        obtain ⟨b2, r2, k2, hb2, hk2, hg2⟩ := hG
        rw [hle.ι _ _ hb] at hb2
        cases hb2
        rw [hk'] at hk2; cases hk2
        have : k'.fixed.kind = k.fixed.kind := by rw [hf]
        have h3 : k'.kind = .stack := this.trans hs
        rw [h3] at hg2; cases hg2
    · rw [hva] at ha; cases ha

/-- The callee's result is pointer-free on both sides (its type is `tyL2` or `void`, `sigL3?`). -/
theorem plain_of_ret3 {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {w : Val}
    (ht : TyRel dt t) (hv : ValRel ι dt v w) (hr : Equiv.Corr.tyL2 t = true ∨ t = .void) :
    dvPtrs v = [] ∧ dvAids v = [] ∧ valNoprov w = false := by
  have h : dvPtrs v = [] ∧ valNoprov w = false := by
    rcases hr with hr | rfl
    · exact plain_of_tyD2 hv (tyD2_of_tyRel_tyL2 ht hr)
    · cases ht
      cases hv with
      | none => simp [dvPtrs, valNoprov]
      | poison _ t' h => simp [Equiv.Bridge.toTy?] at h; subst h; simp [dvPtrs, valNoprov, Val.poisonOf, Val.fill]
  refine ⟨h.1, ?_, h.2⟩
  cases ha : dvAids v with
  | nil => rfl
  | cons aid _ =>
    obtain ⟨p, hp, -⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids (v := v) (aid := aid) (by rw [ha]; simp)
    rw [h.1] at hp; cases hp

end ResumeLive

section EntryArgs
open LLVM2Lean.IR (Ty Val)

theorem pure_inj_M [Who] (o : Orc) (s : St) {w w' : Val} (h : (pure w : M Val) = pure w') : w = w' := by
  have := congrArg (fun t : M Val => SemM.run t o s) h
  simp only [SemM.run_pure] at this
  cases this; rfl

theorem dvAids_nil_of_dvPtrs {v : dvalue} (h : ∀ p ∈ dvPtrs v, p.2 = some []) : dvAids v = [] := by
  cases ha : dvAids v with
  | nil => rfl
  | cons aid _ =>
    obtain ⟨p, hp, hp2⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids (v := v) (aid := aid)
      (by rw [ha]; simp)
    rw [h p hp] at hp2; cases hp2

/-- **Where a call argument comes from**: an F3 argument (`tatomD3`, `argOk3`)
is a local of the caller, or a value with only null pointers (`(a, some [])`) and no allocation; and
LLVM2Lean's value is in `ρ` or has no provenance-free pointer. -/
theorem argSrc3 [Who] (o : Orc) (s : St) {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : Env} {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} {dv : dvalue} {w : Val}
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ) (hok : Equiv.Sim.CallF3.argOk3 (dt, e) = true)
    (hF : Equiv.Corr.tatomD3 (dt, e) = true)
    (hO : Equiv.Corr.OpdRel m sc dt e a) (hv : Equiv.Sim.InstrF3.atomVal3 l (some dt) e = some dv)
    (hev : (Opd.eval ρ a : M Val) = pure w) (hrel : ValRel μ.ι dt dv w) :
    ((∃ i, e = .EXP_Ident (.ID_Local i) ∧ Maps.lookup i l = some dv) ∨
      ((∀ p ∈ dvPtrs dv, p.2 = some []) ∧ dvAids dv = [])) ∧
    (w ∈ ρ.toList ∨ valNoprov w = false) := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv', w', t', hl, hρ, -⟩ := hE.2.2 lvl x hx
    have hw : w' = w := pure_inj_M o s ((LLVM2Lean.IR.Opd.eval_loc hρ).symm.trans hev)
    subst hw
    refine ⟨.inl ⟨x, rfl, ?_⟩, .inl (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))⟩
    simpa [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hv
  | const hK =>
    by_cases hp : dt = .DTYPE_Base .DTYPE_Pointer
    · subst hp
      have hnp : ∀ (v : dvalue), (dvPtrs v = [] ∨ ∃ z, v = Equiv.Ops.vptr (z, some [])) →
          (∀ p ∈ dvPtrs v, p.2 = some []) ∧ dvAids v = [] := by
        rintro v (h | ⟨z, rfl⟩)
        · have hn : ∀ p ∈ dvPtrs v, p.2 = some [] := by simp [h]
          exact ⟨hn, dvAids_nil_of_dvPtrs hn⟩
        · have hn : ∀ p ∈ dvPtrs (Equiv.Ops.vptr (z, some [])), p.2 = some [] := by simp [dvPtrs]
          exact ⟨hn, dvAids_nil_of_dvPtrs hn⟩
      cases hK with
      | undef ht =>
        cases ht
        simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, poison_of_dtyp,
          dtyp_is_empty] at hv
        subst hv
        have hw := pure_inj_M o s ((by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl :
          (Opd.eval ρ (.const (.undef (.ptr 0))) : M Val) = pure (.ptr .poison)).symm.trans hev)
        subst hw
        exact ⟨.inr (hnp _ (.inl (by simp [dvPtrs]))), .inr (by simp [valNoprov])⟩
      | poison ht =>
        cases ht
        simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, poison_of_dtyp,
          dtyp_is_empty] at hv
        subst hv
        have hw := pure_inj_M o s ((by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl :
          (Opd.eval ρ (.const (.poison (.ptr 0))) : M Val) = pure (.ptr .poison)).symm.trans hev)
        subst hw
        exact ⟨.inr (hnp _ (.inl (by simp [dvPtrs]))), .inr (by simp [valNoprov])⟩
      | zero ht hz =>
        cases ht
        cases hz with
        | zero =>
          have hw := pure_inj_M o s ((by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl :
            (Opd.eval ρ (.const (.zero (.ptr 0))) : M Val) = pure (.ptr (.val ⟨0, 0, []⟩))).symm.trans hev)
          subst hw
          refine ⟨.inr (hnp _ (.inr ⟨0, ?_⟩)), .inr (by simp [valNoprov])⟩
          have h' : some (Equiv.Ops.vptr (0, some [])) = some dv := by
            rw [← hv]; simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2]
            rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
            simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl
          cases h'; rfl
        | null =>
          have hw := pure_inj_M o s ((by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl :
            (Opd.eval ρ (.const (.null 0)) : M Val) = pure (.ptr (.val ⟨0, 0, []⟩))).symm.trans hev)
          subst hw
          refine ⟨.inr (hnp _ (.inr ⟨0, ?_⟩)), .inr (by simp [valNoprov])⟩
          have h' : some (Equiv.Ops.vptr (0, some [])) = some dv := by
            rw [← hv]; simp only [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2]
            rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
            simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl
          cases h'; rfl
      | null =>
        have hw := pure_inj_M o s ((by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl :
          (Opd.eval ρ (.const (.null 0)) : M Val) = pure (.ptr (.val ⟨0, 0, []⟩))).symm.trans hev)
        subst hw
        refine ⟨.inr (hnp _ (.inr ⟨0, ?_⟩)), .inr (by simp [valNoprov])⟩
        have h' : some (Equiv.Ops.vptr (0, some [])) = some dv := by rw [← hv]; rfl
        cases h'; rfl
      | func => simp [Equiv.Corr.tatomD3, Equiv.Corr.atomD3, Equiv.Corr.atomD] at hF
      | global => simp [Equiv.Corr.tatomD3, Equiv.Corr.atomD3, Equiv.Corr.atomD] at hF
      | decl => simp [Equiv.Corr.tatomD3, Equiv.Corr.atomD3, Equiv.Corr.atomD] at hF
    · have hnl : ∀ x, e ≠ .EXP_Ident (.ID_Local x) := by rintro x rfl; cases hK
      have h2 : Equiv.Corr.tatomD2 (dt, e) = true := by
        rw [← Equiv.Sim.CallF3.argOk3_eq hp hnl]; exact hok
      simp only [Equiv.Corr.tatomD2, Bool.and_eq_true] at h2
      obtain ⟨h1, h3⟩ := plain_of_tyD2 hrel h2.1
      have hn : ∀ p ∈ dvPtrs dv, p.2 = some [] := by simp [h1]
      exact ⟨.inr ⟨hn, dvAids_nil_of_dvPtrs hn⟩, .inr h3⟩

/-- The per-index facts of `call_sim3` read per argument of `callArgs` and per LLVM2Lean value. -/
theorem callArgs_index {α β : Type} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {dvs : List dvalue} {cas : List α} {ws : List β}
    (Q : (dtyp × exp dtyp) × List param_attr → dvalue → β → Prop)
    (hl1 : dvs.length = args.length) (hl2 : ws.length = cas.length) (hl3 : cas.length = args.length)
    (hQ : ∀ (j : Nat) p a dv w, args[j]? = some p → cas[j]? = some a → dvs[j]? = some dv →
      ws[j]? = some w → Q p dv w) :
    (∀ x ∈ Equiv.Sim.Call.callArgs args dvs, ∃ p ∈ args, ∃ w, Q p x.2 w) ∧
    (∀ w ∈ ws, ∃ p dv, Q p dv w) := by
  constructor
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [Equiv.Sim.Call.callArgs, List.length_zip, List.length_map] at hj
    have hja : j < args.length := by omega
    refine ⟨args[j], List.getElem_mem _, ws[j]'(by omega), hQ j _ (cas[j]'(by omega)) _ _
      (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem (by omega)) ?_
      (List.getElem?_eq_getElem (by omega))⟩
    simp [Equiv.Sim.Call.callArgs, List.getElem_zip]
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
    exact ⟨_, _, hQ j (args[j]'(by omega)) (cas[j]'(by omega)) (dvs[j]'(by omega)) _
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hj)⟩

end EntryArgs

/-! `argsOKr`'s helpers: the callee's parameters are scalar (`sigL3?`), so each argument is an
integer, a pointer with metadata (`PtrShape`) or a poison pointer. -/


theorem inF3L_params {m : Module} (hL : Equiv.Corr.InF3L m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all Equiv.Corr.scalarTyL = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigF3L, Equiv.Corr.sigL3?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

theorem argsOKr_plainP {m : Mem} {pas : List ParamAttrs} {vs : List Val}
    (hp : pas.all (· == {}) = true)
    (hv : ∀ v ∈ vs, (∃ w x, v = .int w x) ∨ ∃ p, v = .ptr (.val p) ∧ (m.meta? p.blk).isSome = true) :
    ArgsOKr m (argPairs pas vs) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨⟨v, a⟩, hm, rfl⟩ := hx
  have ha0 : a = {} := by
    have := List.of_mem_zip hm
    rcases List.mem_append.1 this.2 with h | h
    · simpa using List.all_eq_true.1 hp a h
    · exact List.eq_of_mem_replicate h
  subst ha0
  rcases hv v (List.of_mem_zip hm).1 with ⟨w, x, rfl⟩ | ⟨p, rfl, hk⟩
  · left; cases x <;> rfl
  · exact ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta hk rfl rfl rfl rfl)

/-- `argsOKr_plainP` with poison pointers (`GlueF3.ArgsOKrP`'s second alternative): an argument of
an attribute-free parameter that is `.ptr .poison` passes as poison (GAP(argsOKr-poison), closed). -/
theorem argsOKrP_plainP {m : Mem} {pas : List ParamAttrs} {vs : List Val}
    (hp : pas.all (· == {}) = true)
    (hv : ∀ v ∈ vs, ((∃ w x, v = .int w x) ∨ ∃ p, v = .ptr (.val p) ∧ (m.meta? p.blk).isSome = true) ∨
      v = .ptr .poison) :
    Equiv.Whole.GlueF3.ArgsOKrP m (argPairs pas vs) := by
  rintro ⟨v, a⟩ hm
  have ha0 : a = {} := by
    have := List.of_mem_zip hm
    rcases List.mem_append.1 this.2 with h | h
    · simpa using List.all_eq_true.1 hp a h
    · exact List.eq_of_mem_replicate h
  subst ha0
  rcases hv v (List.of_mem_zip hm).1 with h | rfl
  · left
    rcases h with ⟨w, x, rfl⟩ | ⟨p, rfl, hk⟩
    · left; cases x <;> rfl
    · exact ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta hk rfl rfl rfl rfl)
  · exact .inr (.inl ⟨rfl, rfl⟩)

/-- A value of a scalar parameter type, related by `ValRel` and `PtrShape`: an integer, a pointer
into a block with metadata, or a poison pointer. -/
theorem scalar_shape {ι} {s : St} {dt : dtyp} {t : Ty} {dv : dvalue} {w : Val}
    (ht : Equiv.Corr.scalarTyL t = true) (hT : Equiv.Bridge.TyRel dt t)
    (hV : Equiv.Bridge.ValRel ι dt dv w) (hP : Equiv.Sim.CallF3.PtrShape s dt w) :
    ((∃ n x, w = .int n x) ∨ ∃ p, w = .ptr (.val p) ∧ (s.mem.meta? p.blk).isSome = true) ∨
      w = .ptr .poison := by
  cases hT with
  | int sz =>
    cases hV with
    | int _ x => exact .inl (.inl ⟨_, _, rfl⟩)
    | poison _ t' h =>
      simp [Equiv.Bridge.toTy?] at h; subst h
      exact .inl (.inl ⟨_, _, rfl⟩)
  | ptr =>
    rcases hP rfl with h | ⟨q, k, rfl, hk⟩
    · exact .inr h
    · exact .inl (.inr ⟨q, rfl, by simp [hk]⟩)
  | _ => simp [Equiv.Corr.scalarTyL] at ht

/-- `argsOKrP_plainP` with the third alternative of `GlueF3.ArgsOKrP`:
under empty attributes, an argument may also be a value without a pointer at its top level
(`L.Val.ptrFreeTop`), as an aggregate or vector argument of an `aggTyL` parameter is. -/
theorem argsOKrP_aggP {m : Mem} {pas : List ParamAttrs} {vs : List Val}
    (hp : pas.all (· == {}) = true)
    (hv : ∀ v ∈ vs, (((∃ w x, v = .int w x) ∨ ∃ p, v = .ptr (.val p) ∧ (m.meta? p.blk).isSome = true) ∨
      v = .ptr .poison) ∨ Equiv.Sim.L.Val.ptrFreeTop v = true) :
    Equiv.Whole.GlueF3.ArgsOKrP m (argPairs pas vs) := by
  rintro ⟨v, a⟩ hm
  have ha0 : a = {} := by
    have := List.of_mem_zip hm
    rcases List.mem_append.1 this.2 with h | h
    · simpa using List.all_eq_true.1 hp a h
    · exact List.eq_of_mem_replicate h
  subst ha0
  rcases hv v (List.of_mem_zip hm).1 with (h | rfl) | h
  · left
    rcases h with ⟨w, x, rfl⟩ | ⟨p, rfl, hk⟩
    · left; cases x <;> rfl
    · exact ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta hk rfl rfl rfl rfl)
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, h⟩)

/-- **The shape of an argument of an aggregate-parameter type** (`scalar_shape` over `aggTyL`):
an integer, a pointer into a block with metadata, a poison pointer (the scalar cases, for `int`
and `ptr 0`), or, for a `tyL2` type, a value with no pointer at its top level and no `noprov`
pointer anywhere, related to a Vellvm value with no pointer leaf. -/
theorem agg_shape {ι} {s : St} {dt : dtyp} {t : Ty} {dv : dvalue} {w : Val}
    (ht : Equiv.Corr.aggTyL t = true) (hT : TyRel dt t)
    (hV : ValRel ι dt dv w) (hP : Equiv.Sim.CallF3.PtrShape s dt w) :
    (((∃ n x, w = .int n x) ∨ ∃ p, w = .ptr (.val p) ∧ (s.mem.meta? p.blk).isSome = true) ∨
      w = .ptr .poison) ∨
    (Equiv.Sim.L.Val.ptrFreeTop w = true ∧ dvPtrs dv = [] ∧ valNoprov w = false) := by
  simp only [Equiv.Corr.aggTyL, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with rfl | ht
  · exact .inl (scalar_shape rfl hT hV hP)
  · have hd := tyD2_of_tyRel_tyL2 hT ht
    exact .inr ⟨ptrFreeTop_of_tyD2 hV hd, plain_of_tyD2 hV hd⟩

set_option maxHeartbeats 1600000 in
/-- **(d) A call at the head of the code, F3** (`RelF2.mid_step2`'s call branch with
`CallF3.call_sim3`): `StepF3`'s alternative 4 at `x`, whose code starts with the `call`, at
`μ1 = μ`. No gap left: `tail-hide` (`hasAllocaL_le` and `FramesF3`'s `TopFrameEmpty`),
`argsOKr-poison` (`argsOKrP_plainP`), `accessFree-resume` and the resume's
`FixedKept`/`StackLogged`/`AlignInv` (`StepF3G`'s premises). `call_sim3`'s module premises come from
`InF3L`: `hM` (no parameter or return attributes) from `hM_of_InF3L` and
`hnd : m.decls.size = 0` from `inF3L_decls`. Its argument premise `hk` comes from the decider,
through `Corr.argsOk3_of_f3frD` and `argOk3_of_cases`. -/
theorem call_step3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest') :
    StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hf, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hInv, hrun, hfuel, hpos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' := hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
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
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := callOkD3_of_inF3D hD hdm hmem hci rfl
  have hk : args.all (fun p => Equiv.Sim.CallF3.argOk3 p.1) = true :=
    List.all_eq_true.2 fun a ha => argOk3_of_cases (Equiv.Corr.argsOk3_of_f3frD hD hdm hmem hci a ha)
  have hxa : ∀ p ∈ args, Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) p.1.2 := by
    intro p hp y hy
    have h0 := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f3frD hD hdm) hy hmem hci
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    exact Equiv.Corr.not_ident_of_mentionsD (by simpa using h0.2 p hp)
  have hni : (Equiv.Corr.defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
    have h := hD
    simp only [InF3D, Equiv.Corr.f3frD?, Bool.and_eq_true] at h
    exact h.2.1
  have hLL : Equiv.Sim.InstrF3.LocalsLive μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := Equiv.Whole.LiveBridgeF3.instrLive_of_relLive hInv.1
    rwa [hpst] at this
  obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, htha, hdvs, hdl, hwl, hfty,
    hpar, hva, hpw, hCF, hVev, hVpost, hLnt, hLt, hpost⟩ :=
    Equiv.Sim.CallF3.call_sim3 (o := o) hE hLL hMF.inv.wf.nonnull hI hcall hk hxa hwc
      (hM_of_InF3aL hL) (inF3aL_decls hL) hni
  subst hfe; subst hobs
  obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
    Equiv.Whole.CallGlue.callee_defn hC hT hg (inF3D_hA hD)
  obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
  obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
  have hcl_len : c.args.length = args.length := Equiv.Whole.RelF1.argsRel_len hAR
  have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
    simp [Equiv.Sim.Call.callArgs, hdl]
  -- Facts: where each argument comes from (`argSrc3`), per index of `call_sim3`
  have hFt : ∀ p ∈ args, Equiv.Corr.tatomD3 p.1 = true := by
    have h := hcall
    simp only [Equiv.Corr.callOkD3, Bool.and_eq_true, List.all_eq_true] at h
    intro p hp; exact (h.1.1.2 p hp).1
  have hsrc := callArgs_index (cas := c.args) (ws := vsL)
    (fun p dv w => ((∃ i, p.1.2 = .EXP_Ident (.ID_Local i) ∧ Maps.lookup i (locals st) = some dv) ∨
      ((∀ p ∈ dvPtrs dv, p.2 = some []) ∧ dvAids dv = [])) ∧ (w ∈ ρ.toList ∨ valNoprov w = false))
    hdl (by rw [hwl]) hcl_len (fun j p a dv w h1 h2 h3 h4 => by
      obtain ⟨-, hrel, hO, hv, hev, -⟩ := hpw j p a dv w h1 h2 h3 h4
      have hpm := List.mem_of_getElem? h1
      exact argSrc3 o s hE (List.all_eq_true.1 hk p hpm) (hFt p hpm) hO hv hev hrel)
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
  obtain ⟨b0, hb0'⟩ := hb0 bg hbg
  -- (tail-hide, closed): a `tail` call is only in a function without `alloca` (`callOkD3`'s
  -- `ANN_tail Tail => !ha`, here `htha`); `hasAllocaL_le` transfers it to `cl.fn`, and `FramesF3`'s
  -- last conjunct gives `TopFrameEmpty`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := htha ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hf hhl
  -- LLVM2Lean: the call step, `tail` or not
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
        (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ.push v) isr2) (hcb_of_InF3aL hL hf)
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
      exact hVev r x.top.va k st fv rfl hfv'
    · rw [hpst, hnmg]
      show RM.find _ (globals st) = _
      rw [hgst]; exact hfv
  -- the call pin: `call_sim3`'s `hdvs`, `hnm`/`hnmg`, `hpst` and `hpost`
  have hpin : Equiv.Whole.RunHypF3.CallPin q F x
      ⟨Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st)),
        ⟨{ x.top with code := rest' }, post, st⟩ :: x.callers,
        callSt st dfg (Equiv.Sim.Call.callArgs args dvs), x.log⟩ := by
    intro i' c' hc' _
    rw [hcode] at hc'; cases hc'
    refine ⟨id, dt, args, anns, [], md, dvs, dfg, b0, ?_, hdgm, hb0', ?_, ?_⟩
    · rw [hnmg, hnm]
    · rw [hpst]; exact Equiv.Whole.RelF3Excused.forall2_evalTo_args hdvs
    · rw [hpst, hpost]
  refine .inr (.inr (.inr (.inl ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
    fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term)),
    st, dfg, b0, g, fng, vsL, c.args.map (·.ty), s, μ,
    fun X => Classical.choose (hLc X), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg, ?_, ?_, ?_,
    ?_, ?_, Equiv.Bridge.MemMap.Le.refl μ, _, Equiv.Whole.RunHypF3.VStepN.one ⟨hstep, hpin⟩, by simp,
    Equiv.Whole.RunHypF3.LogExt.refl _, ?_, ?_⟩)))
  · -- Vellvm up to the call event
    intro T O r hr k
    refine (hV r hr k).trans ?_
    rw [bind_bind, denote_code_cons, bind_bind]
    refine (hVev r cv.va _ st fv rfl hfv').trans ?_
    simp only [bind_bind]
    exact TauTo.refl _
  · rw [hccs]; exact hccv
  · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
  · -- `entryOKr`: inert attributes, the arity, no varargs
    have hsp := Equiv.Corr.inertAttrsL.meet_speculatable (inF3aL_attrs hL hg)
    have hlen : vsL.length = fng.ty.params.length := by rw [hwl, hfty, hpar, List.length_map]
    simp [entryOKr, FnAttrs.unchecked, hsp, hlen, hfty ▸ hva]
  · exact rootsNeeded_F3 fng vsL (inF3aL_attrs hL hg) (hM_of_InF3aL hL g fng hg).1
  · -- `argsOKr`: every argument passes its (attribute-free) entry check in `s.mem`: an integer, or
    -- a pointer into a block with metadata (`PtrShape`); a poison pointer is GAP(argsOKr-poison)
    refine argsOKrP_aggP (hM_of_InF3aL hL g fng hg).1 (fun v hv => ?_)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjc : j < c.args.length := hwl ▸ hj
    have hja : j < args.length := hcl_len ▸ hjc
    have hjd : j < dvs.length := hdl ▸ hja
    obtain ⟨hT, hV, -, -, -, hP⟩ := hpw j args[j] c.args[j] dvs[j] v (List.getElem?_eq_getElem hja)
      (List.getElem?_eq_getElem hjc) (List.getElem?_eq_getElem hjd) (hjv ▸ List.getElem?_eq_getElem hj)
    have hsc : Equiv.Corr.aggTyL c.args[j].ty = true := by
      have h := inF3aL_params hL hg
      rw [hfty, hpar] at h
      exact List.all_eq_true.1 h _ (List.mem_map.2 ⟨_, List.getElem_mem hjc, rfl⟩)
    exact (agg_shape hsc hT hV hP).imp_right And.left
  · exact NorecOK.of_module (inF3aL_norec hL) hFL.2.2.2.2.1
  · intro X
    rw [hrun]
    exact (Classical.choose_spec (hLc X)).1
  · -- the callee's entry: `R_F3_callee_entry` at `μ`
    refine R_F3_callee_entry q ws m F genv o μ hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL ?_ st hgst s
      hFL.2.2.2.2.1 hMF (inF3aL_attrs hL hg) hFL.2.2.2.2.2.1 _ rfl rfl
      hInv.1.1.2.2.2 ?_ hInv.1.2.1 ?_ hInv.1.2.2.2.1 ?_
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
    · -- the arguments' pointers are live: each argument is a local of `x` or has only null
      -- pointers (`argSrc3`), and LLVM2Lean's values are in `ρ` or provenance-free-pointer free
      refine argsLive_of_localsLive hInv.1.1 rfl (fun a ha => ?_) (fun w hw => ?_)
      · obtain ⟨p, -, w, h1 | h2, -⟩ := (hsrc).1 a ha
        · obtain ⟨i, -, hi⟩ := h1; exact .inl ⟨i, by rw [hpst]; exact hi⟩
        · exact .inr h2
      · obtain ⟨p, dv, -, h⟩ := (hsrc).2 w hw; exact h
    · -- `ArgvOnly` at the callee's entry: its locals are the arguments, none `argv`
      intro i v hv _ aid hai
      obtain ⟨a, ha, rfl⟩ := lookup_argFrame dfg _ i v hv
      obtain ⟨p, hp, w, h1 | h2, -⟩ := (hsrc).1 a ha
      · obtain ⟨i', he, hi⟩ := h1
        refine hInv.1.2.2.1 i' a.2 (by rw [hpst]; exact hi) ?_ aid hai
        intro hx; exact hxa p hp i' hx he
      · rw [h2.2] at hai; cases hai
    · -- `AlignInv` at the callee's entry: the caller's log and memory
      exact hInv.1.2.2.2.2
  · -- the resume after the callee's `ret`
    intro μ' v wr st2 fm s2 y hle hv hSy hcy hcy0 hterm hfs hls hgl hfb hAF2 hMF2 hSK hFK _ hlx hLM2 hSL2 hAI2 _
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
    have hfuel' : nCalls rest' < cl.fuel := by
      have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      simp only [List.nil_append] at hfn
      omega
    refine ⟨_, hret.vstepN_of_nil hcy0, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, nCalls rest', hfuel', ?_, d, w, hH, Or.inr ?_⟩
    · -- `SegAt` after the resume
      refine ⟨hS.1, hS.2.1, fun r hr k => ?_⟩
      simp only [bind_bind]
      rw [hpt, ← hS.2.1]
      exact hVpost r _ _ v
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    refine ⟨lb, b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)],
      rest', isp ++ [.call c], isr2,
      Equiv.Sim.Call.callWrite id v (retSt st st2 fm), ρ.push wr, s2,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
      framesF3_resume hFL hfb hAF2, ?_, ⟨?_, ?_, ?_⟩, fun X => ?_, Nat.le_refl _, ?_⟩
    · simpa [codeSlots, List.append_assoc] using hCR2
    · have hE' := envRel_mono hle.ι hE
      rw [Equiv.Whole.RelF1.locals_callWrite, locals_retSt]
      cases id with
      | IId x' =>
        have := EnvRel.push hE' (hx x' rfl) htyr hv
        simpa [codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf, Inst.resultTy]
          using this
      | IVoid n =>
        have := EnvRel.push_none (ι := μ'.ι) (t := c.fty.ret) (w := wr) hE'
        simpa [codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf, Inst.resultTy]
          using this
    · intro T O r hr k
      simp only [bind_bind]
      exact hVpost r _ _ v
    · exact (Equiv.Whole.RelF1.framesV_resume (s0 := cv.s0) (st1 := st) ⟨hFV0, hgst, hgs0⟩ hgl id v).1
    · cases id <;> exact hMF2
    · -- `LiveF3` after the resume (the caller's locals and the result, at `μ'`)
      obtain ⟨hvp, hva', hwn⟩ := plain_of_ret3 htyr hv (hfty ▸ inF3aL_ret hL hg)
      refine liveF3_resume hInv.1 hle ?_ hvp hva' hwn hlx hSK ?_ hfb.2.2.2 (fun aid le h => hLM2 aid le h)
        ?_ ?_ hMF2.padG
      · intro i u hu
        simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          simp only [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · exact .inr (Option.some.inj hu).symm
          · exact .inl hu
        | IVoid _ => exact .inl hu
      -- delta (8): the caller's blocks keep their fixed fields across the call (`StepF3G`'s premise)
      · exact hFK
      -- delta (8): the callee's `StackLogged` at its `ret`, after the pop (`StepF3G`'s premise)
      · exact fun aid b base k h1 h2 h3 => hSL2 aid b base k h1 h2 h3
      -- delta (8): the callee's `AlignInv` at its `ret`, after the pop (`StepF3G`'s premise)
      · exact hAI2
    · obtain ⟨⟨fr0, hfr0⟩, -⟩ := hFL
      refine Equiv.Whole.GlueF3.StackKept.trans hInv.2.1 hSK fun fr hfr bb hbb => ⟨fr, ?_, hbb⟩
      rw [hfr0]; exact List.mem_cons_of_mem _ hfr
    · exact Equiv.Whole.GlueF3.FixedKept.trans hInv.2.2 hFK
    · -- the result's empty checks pass at `s2` (`PlainVS`)
      have hpl : Equiv.Sim.CallF3.PlainVS (o := o) s2 wr :=
        Equiv.Sim.CallF3.plainVS_of_plainV (plainV_of_ret3 htyr hv (hfty ▸ inF3aL_ret hL hg))
      exact (Classical.choose_spec (hLc X)).2 wr s2 hpl hfb
    · intro x2 hx2
      cases hx2
      exact ⟨hpc, rfl, hpt, rfl⟩

/-- `call_step3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem call_step3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest') :
    StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl :=
  call_step3_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL) hH hS hM id dt fe args anns obs md rest' hcode

/-- **(c)+(d) A stretch of code ending in a call, F3** (`RelF2.mid_step2`'s second case): the
stretch by (b)'s code steps, the call (alternative 4: `R_F3_callee_entry` at `μ1`, with `LogMatch`
and `ArgsLive` from the caller's `LocalsLive` via `argsLive_of_localsLive`), and the resume after
the callee's `ret` at `μ' ≥ μ1` (`MidBlockF3` after the call, fuel `nCalls rest' < cl.fuel`). -/
theorem blk_call3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hcall : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl := by
  obtain ⟨pre, rest', id, dt, fe, args, anns, obs, md, hcode, hnc⟩ := hcall
  rcases blk_walk3_a q ws m F genv o hC hD hL hH hS hM pre _ hcode hnc with
    ⟨μ', x', hμ, hxx, hcx, hlx, hcode', hS', hM'⟩ | hub | hex
  · exact stepF3_pre hxx hcx hlx hμ
      (call_step3_a q ws m F genv o hC hD hL hH hS' hM' id dt fe args anns obs md rest' hcode')
  · exact .inr (.inl hub)
  · exact .inr (.inr (.inr (.inr hex)))

/-- `blk_call3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem blk_call3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (hcall : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0) :
    StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl :=
  blk_call3_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL) hH hS hM hcall

/-- **`R_F3` is closed under `StepF3`** (`RelF2.blockLockF2_of_sim` with the memory code step):
(a), then (c)+(d) if a call is left in the block, else (b) and (e). -/
theorem blockLockF3_of_sim_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m) :
    ∀ μ x cv cl, R_F3 q ws m F genv o μ x cv cl → StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl := by
  rintro μ x cv cl ⟨hS, d, w, hH, hA⟩
  have hM : MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x) := by
    rcases hA with hA | hM
    · exact atBlock_mid3 q ws m F genv o hH hA
    · exact hM
  by_cases hc : ∃ (pre rest' : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      x.top.code = pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest' ∧ nCalls pre = 0
  · exact blk_call3_a q ws m F genv o hC hD hL hH hS hM hc
  · rcases blk_prefix3_a q ws m F genv o hC hD hL hH hS hM hc with
      ⟨μ', x', hμ, hxx, hcx, hlx, hT⟩ | hub | hex
    · exact stepF3_pre hxx hcx hlx hμ (atTerm_step3_a q ws m F genv o hC hD hL hH hT)
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inr (.inr hex)))

/-- `blockLockF3_of_sim_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem blockLockF3_of_sim (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m) :
    ∀ μ x cv cl, R_F3 q ws m F genv o μ x cv cl → StepF3 q F m o (R_F3 q ws m F genv o) μ x cv cl :=
  blockLockF3_of_sim_a q ws m F genv o hC hD (Equiv.Corr.inF3aL_of_inF3L hL)

/-! ## The locks -/

/-- **The lock for `i32 main()` in F3**: the `hlock` premise of `GlueF3.e1_main0_F3`. -/
theorem lock_main0_F3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      Equiv.Ops.MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3 q F m o R μ x cv cl := by
  intro o F s0 σ2 va f' s1 μ0 hT _ _ _ hact hσ hMF hAF hNS hPG
  exact ⟨R_F3 q ws m F s0.2.2 o,
    R_F3_main_entry0 q ws m hC df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 μ0 hT hact hσ hMF (inF3aL_attrs hL hf) hAF hNS hPG,
    blockLockF3_of_sim_a q ws m F s0.2.2 o hC hD hL⟩

/-- `lock_main0_F3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem lock_main0_F3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      Equiv.Ops.MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3 q F m o R μ x cv cl :=
  lock_main0_F3_a q ws m hC hD (Equiv.Corr.inF3aL_of_inF3L hL) df b0 f fn hdf hf hb0 hargs hty

/-- **The lock for `i32 main(i32, ptr)` in F3**: the `hlock` premise of `GlueF3.e1_main_argc_F3`.
`argv` is related at the glue's `μ0`, so the entry is `R_F3_callee_entry` (no `argvMap`), at
`mainPosArgc` (empty log). `ArgsLive`'s (L1) for `argv` is `GlobalAid`: argv's block has kind
`global` (premise `hkind`; LLVM2Lean's `argvSetupL` uses `allocGlobal`, read-write). `hkind` is
needed only because the log is empty at `@main`'s entry, so argv's allocation cannot be `ArgsLive`
through a log entry. `ArgvOnly` holds since `argvOf df` is `argv`, and
`StackLogged` holds by `NoStack`. Mutation:
`RelF3Examples.stack_argv_not_argsLive`. Proof: through `R_F3_callee_entry` (which takes `MemF3`);
it depends only on `blockLockF3_of_sim`.
-/
theorem lock_main_argc_F3_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : Equiv.Corr.InF3aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      PtrRel μ0.ι pv (.val pl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3 q F m o R μ x cv cl := by
  intro o F s0 pv pl s1 μ0 hT _ _ _ hact hmeta hkind ⟨a, aid, hpv⟩ _ hM hAF hNS hPG hpr
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  refine ⟨R_F3 q ws m F s0.2.2 o, ?_, blockLockF3_of_sim_a q ws m F s0.2.2 o hC hD hL⟩
  have hA : ArgsRel μ0.ι (mainArgs pv) fn.ty.params [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨rfl, by rw [hty]; rfl, ?_⟩
    intro j x v t hx hv ht
    rw [hty] at hv
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.int 32, Equiv.Whole.RelInit.valRel_argc μ0.ι⟩
    | 1, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.ptr, .ptr _ _ hpr⟩
    | n+2, _, hv, _ => simp at hv
  have hgl : GlobalAid μ0 s1.mem aid := by
    subst hpv
    cases hpr with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hmeta
      exact ⟨b, base, k, hb, hk, hkind k hk⟩
  have hAL : ArgsLive μ0 (mainPosArgc df b0 s0 pv) s1.mem (mainArgs pv)
      [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨fun x hx p hp => ?_, fun w hw => ?_, fun x hx aid' ha => ?_⟩
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [dvPtrs] at hp
      · simp only [dvPtrs, List.mem_singleton] at hp; subst hp hpv; exact Or.inl ⟨aid, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [dvAids] at ha
      · subst hpv
        simp [dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha; exact Or.inl hgl
  -- `ArgvOnly`: the locals are `argc` (no allocation) and `argv`, which is `argvOf df`
  obtain ⟨x0, x1, hxs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  have hex : Equiv.Corr.argvOf df = some x1 := by
    simp [Equiv.Corr.argvOf, hxs, hn, Equiv.Fragment.isMain]; decide +kernel
  have hAO : ArgvOnly μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) s1.mem := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  exact R_F3_callee_entry q ws m F s0.2.2 o μ0 hC hT hf hdf hb0 _ hret _ _ hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (inF3aL_attrs hL hf) hAF _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩

/-- `lock_main_argc_F3_a` at `InF3L` (`Corr.inF3aL_of_inF3L`): the statement is unchanged. -/
theorem lock_main_argc_F3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3D q) (hL : InF3L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      PtrRel μ0.ι pv (.val pl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3 q F m o R μ x cv cl :=
  lock_main_argc_F3_a q ws m hC hD (Equiv.Corr.inF3aL_of_inF3L hL) df b0 f fn hdf hf hb0 hlen hty hn

end Equiv.Whole.RelF3
