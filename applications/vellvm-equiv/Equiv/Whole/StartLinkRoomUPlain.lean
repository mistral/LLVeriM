import Equiv.Whole.WalkPin4Alloca
import Equiv.Whole.ArgvStrChainBlock

/-!
# One non-call instruction of a running F4 frame

Case 2 of the RoomU chain `ChainF4` (`StartLinkRoomULock`, `reachL_lockPairAt_stmt`), non-call half
(`ChainStep2Plain4`; the intrinsic-call half is `ChainStep2Intr4`).

* `chainBlock4_plain`: at a pinned F4 position (`MidBlockF4At` at the frame's block `fr.blk`,
  registers `fr.env`, prefix `isp` of length `fr.pc`), a non-call head `iL` and a continuing machine
  step `machineT {} m o (.exec (.fn fr) stk, s) = .ret l (.inl y)`, at a position `x` that is not
  excused (`¬ ExcusedV4`, which `GlueF4.runHypF4_not_excused` gives from `RunHypF4` and `Reach4`):
  the step is the frame's own, `l = []` and `y = (.exec (.fn {fr with pc := fr.pc + 1, env := ρ'})
  stk, s')`, and Vellvm moves `x → x'` (`VSteps4`, same callers, `LogExt`) with the cursor pinned
  at `(isp ++ [iL]) isr' ρ' s'` (`MidBlockF4At`) and the OS state unstarted. No cursor `CurL`: the
  chain `ChainF4` carries LLVM2Lean's machine configuration itself.

  The proof is `RelF4WalkPin.walk_step4_instr_pin`'s (at `WalkPin4Alloca.instrSim4AP_holds`), with the
  ok arm's block-step equation (`CodeOk4A`) turned into the machine step by
  `ArgvStrEq.machineT_of_instsB_eq` (as `ArgvStrEq.chainBlock_class`), the UB arm refuted by
  `ArgvStrEq.machineT_of_instsB_ub` against the `.inl` step, and the excused arm by `hNE`.

No new premise: `CorrWith`, `InF4D`, `InF4aL` are the `Hyp`'s.
-/

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Sim.InstrF3 (CodeSim3 NotArgv)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RelF4
open Equiv.Whole.RelF4WalkPin

set_option autoImplicit false

/-- **One non-call instruction of a running F4 frame** (module docstring). -/
theorem chainBlock4_plain (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv) (hNE : ¬ GlueF4.ExcusedV4 q F x cv)
    {fr : FnFrame} {stk : List CallFrame}
    {b : Block} {isp isr : List Inst} {s : St}
    (hM : LibOkExactF4Stmt.MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) fr.blk b isp isr fr.env s)
    (hos : s.os.started = false)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    {iL : Inst} (hiL : ∀ b', cl.fn.blocks[fr.blk]? = some b' → b'.insts[fr.pc]? = some iL)
    (hcL : ∀ c, iL ≠ .call c)
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) stk, s) = .ret l (.inl y)) :
    ∃ μ' x' isr' ρ' s', isr = iL :: isr' ∧ μ.Le μ' ∧ GlueF4.VSteps4 q F x x' ∧
      x'.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) stk, s') ∧
      LibOkExactF4Stmt.MidBlockF4At q μ' F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (InvF4 μ' (Equiv.Corr.argvOf d) x' cl) (some x') fr.blk b (isp ++ [iL]) isr' ρ' s' ∧
      s'.os.started = false := by
  letI : Who := Who.main
  have hP : InstrSim4AP := Equiv.Whole.WalkPin4Alloca.instrSim4AP_holds
  have hfnL : m.funcs[cl.f]? = some cl.fn := hH.1
  have hM0 := hM
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hiL' := hiL b hb
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c iL0 isr'
  have e : iL0 = iL := by simpa using hiL'
  subst iL0
  have hcode : x.top.code = ((id, ins), md) :: c := hcx
  have hnc : isUCall ((id, ins), md) = false ∧ GlueF4.libIntr? ((id, ins), md) = none := by
    cases hI with
    | call => exact absurd rfl (hcL _)
    | _ => exact ⟨rfl, rfl⟩
  obtain ⟨hnc, hli⟩ := hnc
  have hnf : ∀ x0, ((id, ins), md).1.2 ≠ INSTR_Op (OP_Freeze x0) :=
    nofrz_walk4 hD hH ((midBlockF4_iff _ _ _ _ _ _ _ _ _ _ _ _ _).2 ⟨_, _, _, _, _, _, hM0⟩) hcode
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hfnL
  have hi : b.insts[fr.pc]? = some iL := by rw [hins, ← hlen]; simp
  let lb := fr.blk
  let ρ := fr.env
  have hpos' := hpos
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hL4 : LocalsLive4 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ := by
    have := WalkSideF4.instrLive4_of_liveF4 hinv.1; rwa [hst] at this
  have hF := WalkSideF4.instrOkD4_false_of_nofrz (WalkSideF4.instrOk_walk4 hD hH hvb hcodeV) hnf
  have hN0 : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup :=
    WalkSideF3.nodup_walk3 hC hH hsc hcodeV
  have hN : ((maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
      [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup := by
    refine hN0.sublist ?_
    rw [List.filterMap_append, List.filterMap_append]
    exact (filterMap_mask_sublist _ _).append (List.Sublist.refl _)
  have hw : LLVM2Lean.IR.Inst.wf m (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hxa := WalkSideF4.argvFree_walk4 hD hH hvb hcodeV
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hVf : ∃ fs fr, st.1.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
    ⟨_, hFV.1.1⟩
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hMF3 : Equiv.Sim.InstrF3.MemF3 μ st.1 s.mem :=
    ⟨hMF.inv, hMF.sb, hMF.nc, hMF.canon, ⟨hMF.vab.base, hMF.vab.zero⟩, hMF.nofrag, hMF.padG⟩
  have hgo := globalOpd_walk4 hC hD hH hvb hcodeV
  have hNF : NoFrag4 μ s (Equiv.Corr.argvOf d) (locals st) := by
    have := noFrag4_walk4 hinv hAd; rwa [hst] at this
  -- the head instruction mentions no dead local (D-0019), and an `alloca` has no count
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 q d, Equiv.Corr.instrMentionsD y ins = false := by
    intro y hy
    have h0 := Equiv.Corr.noDead_of_f4frD hD hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hcnt : ∀ dt anns, ins = INSTR_Alloca dt anns →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none := by
    intro dt anns h; subst h
    cases id with
    | IId _ =>
      simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF
      exact Equiv.Corr.count_none_of_allocaAnnD hF.2
    | IVoid _ => simp [Equiv.Corr.instrOkD4] at hF
  have hIm := instRel_mask hnm hcnt hI
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  have hsim := hP cl.f cl.fn lb o genv hb hE hIm hnc' hF hN hw hL4
    hxa hGL hgo (WalkSideF4.opdPtrOk_walk4 hD hH hvb hcodeV) hMF3 hNF hA hVf hfr
  have hld : ∀ id' t pt p anns, (id, ins) = (IId id', INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone md = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a := by
    intro id' t pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    cases hIm with
    | load ht hann hO hal hmd =>
      obtain ⟨hwo, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) _ (.ptr 0) = .ok () :=
        hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hF'.1.2) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      refine ⟨hmd, a, ?_⟩
      rw [hst, hFV.2.1]; exact hav
  have hsv : ∀ n t v pt p anns, (id, ins) = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [] := by
    intro n t v pt p anns he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hF' := hF
    simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hF'
    obtain ⟨⟨⟨⟨hd, hav4⟩, -⟩, hat⟩, -⟩ := hF'
    cases hIm with
    | store ht hann hvo hO hal =>
      rename_i tL vo pL aL
      have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
      have hsh := hwf.2
      simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
      have hcv : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) vo tL = .ok () :=
        hwf.1 (vo, tL) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hc : LLVM2Lean.IR.Opd.check m (cl.fn.inCtx lb ++ b.params.toArray ++
          (isp.map Inst.resultTy).toArray) pL (.ptr 0) = .ok () :=
        hwf.1 (pL, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
      have hav3 := atomD3_of_atomD4_memTy hvo hd hav4
      have hav2 := Equiv.Sim.InstrF3.atomD2_of_opdRel3 hvo hd hav3
      obtain ⟨dv, wL, hdv, -, hvr⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hvo hav2
        (Equiv.Sim.InstrF3.memTyD_tyD2 _ hd) ht hcv
      have hdv3 : Equiv.Sim.InstrF3.atomVal3 (locals st) (some t) v = some dv := by
        cases v with
        | EXP_Null =>
          exfalso; cases hvo with
          | const hK => cases hK; simp [Equiv.Corr.memTyD] at hd
        | _ => rw [Equiv.Sim.InstrF3.atomVal3]; exact hdv; intro h; cases h
      have hng : Equiv.Sim.LocalsLive4.isGlobalD v = false := by
        cases v <;> try rfl
        rename_i i; cases i
        · simp [Equiv.Corr.atomD3, Equiv.Corr.atomD] at hav3
        · rfl
      obtain ⟨a, -, hav, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO
        (atomD4_of_opdRel_ptr hO hat) hL4
        (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
          exact this.2))
        hGL (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hc
      have hsz : tL.sized = true := hsh.1
      obtain ⟨-, hstor⟩ := Equiv.Sim.InstrF3.layEq_of ht hd hsz
      obtain ⟨hla, hbv⟩ := Equiv.Sim.InstrF3.layAgree_ofS ht hd hsz
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr tL hla.1 hla.2 hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t dv none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      refine ⟨dv, a, ?_, ?_, ?_⟩
      · rw [atomVal4_of_not_global hng, hst]; exact hdv3
      · rw [hst, hFV.2.1]; exact hav
      · intro bs hbs
        rw [hdvb] at hbs; cases hbs
        exact mbAids_of_bytesRel hbr
          (Equiv.Sim.InstrF3.encode_bits tL (Equiv.Sim.InstrF3.bitsTy_of_memTyD ht hd) wL)
  rcases hsim with ⟨μ', l', ρ', σ', s', hok⟩ | ⟨msg, why, s', hV, hLub⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, hisp, hlen1, hok1, hex⟩
  · have hEq := Equiv.Whole.ArgvStrEq.machineT_of_instsB_eq (st := stk) hf hb hi hcL
      (hfn ▸ hok.1.2.2.2.2.2.2.2.2.2.2.1)
    rw [hEq] at hstep
    injection hstep with hl hy
    injection hy with hy
    obtain ⟨x', h1, h2, h3, h4, -, h6, h7⟩ := walk_ok4_at q ws m F genv o hC hD hL hH hS hG hGLog hLib
      hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos' hRt hAc
      hcode hnc hli hF (hLG x rfl) hCG hld hsv hok.1
    have hos' : s'.os.started = false :=
      os_of_instRun (noOsCalls_of_setting hC hD hL.1) hfnL hb (by rw [hins]; simp) (fun _ => ub "")
        (fun _ => keepsOs_ub _) (hok.1.2.2.2.2.2.2.2.2.2.2.1 (fun _ => ub "") .unreachable []) hos
    exact ⟨μ', x', isr', ρ', s', rfl, h1, h2, h3, h4, h6, hl.symm, hy.symm, h7, hos'⟩
  · have hU := Equiv.Whole.ArgvStrEq.machineT_of_instsB_ub (st := stk) hf hb hi hcL
      (fun call t r => hfn ▸ hLub call t r)
    rw [hU] at hstep
    cases hstep
  · exfalso
    have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, rfl⟩ := hpre
    obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hex.1 rfl
    apply hNE
    have hcx : x.top.code = ((id, ins), md) :: c := hcode
    rw [← hst] at hMF3 hL4 hex
    exact excusedI4_excusedV4 hS hcx hF hnc' hMF3 hinv hL4 hxa hGL (by rw [hst]; exact hFV.2.1) hGLog
      (hLG x rfl).1 hCG (globPtr_walk4 hC hGL hF) (globalAlign_walk4 hD hinv) hex.2

end Equiv.Whole.StartLinkRoomUChain
