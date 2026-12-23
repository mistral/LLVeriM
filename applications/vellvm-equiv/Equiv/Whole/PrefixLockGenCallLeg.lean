import Equiv.Whole.PrefixLockCallLegL4
import Equiv.Whole.PrefixLockGenJumpLeg
import Equiv.Whole.PrefixLockGenCallStep

/-!
# the call leg at `LkJ J`

`PrefixLockCallLegL4.leg_call` over an abstract position invariant `J`: `leg_call_gen` proves
`PrefixLockGen.leg_call_gen_stmt Kp J` from an `ExactThread` for `J` and the lock's context
(`CtxLock Kp Ctx`), like `PrefixLockGenRetLeg.leg_ret_gen`. The call step is
`PrefixLockGenCallStep.call_step4_defXJ` (`call_step4_defX_alt4_st` at `InvXJ J`/`R_F4XJ J`/
`logKXJ J`); its two `J` premises are `ExactThread.step` at the lock's position (`Ctx z`, from
`CtxLock`) and `ExactThread.meta`. The rest is `leg_call_core`'s proof: `leg_call_coreJ` takes the
call step at the lock's position as `hX` and never reads `J`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenCallLeg

open Equiv.Corr (CorrWith FnWit InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VCaller VStep isCall entryFrm VInstrT)
open Equiv.Whole.GlueF4 (Reach4 VStep4 VSteps4 NoLibHead)
open Equiv.Whole.UBFreePrefixLockProofF4 (CallStep SimPos CallerSim CallersSim DoneL R_F4X)
open Equiv.Whole.PrefixLockL4 (resumeK)
open Equiv.Whole.PrefixLockExactThread (ExactThread)
open Equiv.Whole.PrefixLockGen (PosInv InvXJ R_F4XJ logKXJ CallSimXJ ResumeOKJ LkJ CtxLock leg_call_gen_stmt)
open Equiv.Whole.PrefixLockCallLegL4 (vstep_call_shape)
open Equiv.Whole.PrefixLockCallStepX (CallAlt4)
open Equiv.Corr (VDef)
open Equiv.Whole.RunHypF3 (SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 MidBlockF4Os)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.UBFreeF4 (Setting)
open Equiv.Whole.VNormRunner (CallPrem NWalkOneCall)

set_option autoImplicit false

/-- At an `R_F4XJ J` position (`PrefixLockCallLegL4`'s private `callOk_head`; the invariant is not read), a head `call` instruction is `callOkD4` (it is in a block of `d`). -/
theorem callOk_headJ {J : PosInv} {q : mcfg dtyp} {ws : List FnWit} {m : LLVM2Lean.IR.Module} {F : FTab}
    {genv : rmap dvalue} {o : FVM.Orc} {μ : Equiv.Bridge.MemMap} {z : VPos}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} (hD : InF4D q)
    (hR : R_F4XJ J q ws m F genv o μ z cv cl) {i : VInstrT} {c : code dtyp} (hcode : z.top.code = i :: c) :
    ∃ d : Equiv.Corr.VDef, ∀ fn as anns obs, i.1.2 = .INSTR_Call fn as anns obs →
      Equiv.Corr.callOkD4 (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q) (Equiv.Corr.declNamesD q)
        (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) i.1.1 (.INSTR_Call fn as anns obs) = true := by
  obtain ⟨-, d, w, hH, -, -, -, hB⟩ := hR
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hH.2.1
  have hmem : ∃ vb, vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code := by
    rcases hB.imp Equiv.Whole.RelF4.AtBlockF4Os.toAt Equiv.Whole.RelF4.MidBlockF4Os.toMid with hB | hB
    · obtain ⟨lb, b, vb, sc0, vs, ρ, s, -, hvb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpos, -⟩ := hB
      refine ⟨vb, (Equiv.Whole.Scope.vblockOf_mem hvb).1, ?_⟩
      rw [← (hpos z rfl).2.1, hcode]; exact List.mem_cons_self
    · obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, -, hvb, -, -, hc0, -, -, -, -, -, -, -,
        -, -, -, -, -, -, hpos, -⟩ := hB
      refine ⟨vb, (Equiv.Whole.Scope.vblockOf_mem hvb).1, ?_⟩
      rw [hc0, ← (hpos z rfl).2.1, hcode]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨vb, hvb, hiv⟩ := hmem
  refine ⟨d, fun fn as anns obs he => ?_⟩
  obtain ⟨⟨id, ins⟩, md⟩ := i
  simp only at he; subst he
  exact Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hiv ⟨fn, as, anns, obs, rfl⟩

/-- A call of a declaration of an F4 program that is not an intrinsic is a `libIO?` head
(`libName_of_decl`: `puts` or `putchar`). -/
private theorem libIO_of_declJ {q : mcfg dtyp} (hD : InF4D q) {f : function_id}
    (hf : f ∈ Equiv.Corr.declNamesD q)
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (.EXP_Ident (.ID_Global f) : exp dtyp) = none)
    (id : instr_id) (dt : dtyp) (as : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) :
    Equiv.Whole.GlueF4.libIO? q ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) as anns obs), md) =
      true := by
  obtain ⟨dcl, hdm, hdn⟩ := List.mem_map.1 hf
  have hany : ∀ n, f = Name n →
      q.m_declarations.any (fun d => decide (dc_name d = Name n)) = true := fun n hn =>
    List.any_eq_true.2 ⟨dcl, hdm, by simp [hdn, hn]⟩
  rcases Equiv.Whole.RelF4.libName_of_decl hD hf hni with h | h <;> rw [h] at hany ⊢ <;>
    simp only [Equiv.Whole.GlueF4.libIO?, Equiv.FragX.nm, hany _ rfl, Bool.and_true,
      Equiv.Whole.RelF4.string_eqb_refl', Bool.true_or, Bool.or_true]

/-- **Fact 3 at an `R_F4XJ J` position** (`PrefixLockCallLegL4.callHeadNWalk_of_D`) (`PrefixLockL4.callHeadNWalk`'s proof, which uses only
`InF4D`): a call head walks one call node. -/
theorem callHeadNWalkJ {J : PosInv} {q : mcfg dtyp} {ws : List FnWit} {m : LLVM2Lean.IR.Module} {F : FTab}
    {genv : rmap dvalue} {o : FVM.Orc} {μ : Equiv.Bridge.MemMap} {z : VPos}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} (hD : InF4D q)
    (hR : R_F4XJ J q ws m F genv o μ z cv cl) {i : VInstrT} {c : code dtyp} (hcode : z.top.code = i :: c)
    (hi : isCall i = true) : NWalkOneCall F (denote_instr i z.top.va) z.st := by
  obtain ⟨dV, hok⟩ := callOk_headJ hD hR hcode
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn as anns obs =>
    exact Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
      (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD dV) hi
      (hok fn as anns obs rfl) _ _
  | _ => simp [isCall] at hi

/-- **The call leg at `LkJ J`** (`PrefixLockCallLegL4.leg_call_core` at `J`), from the call step at
`J` at the lock's position (`hX`, `call_step4_defXJ`'s conclusion there). The real step's
environment premise is not used. -/
theorem leg_call_coreJ {J : PosInv} {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {ws : List FnWit}
    {o : FVM.Orc} {f : LLVM2Lean.IR.FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)}
    (hp : Equiv.Fragment.InF4 p) (hsc : Equiv.Corr.scalarParamsD p = true)
    (hcP : Equiv.Corr.CorrP p m) (_hC : CorrWith ws (Equiv.Corr.lower p) m)
    {F : FTab} {genv : rmap dvalue} {x x' z : VPos} (hx : Reach4 p F x)
    (hz : LkJ J (Equiv.Corr.lower p) ws m F genv o f args z) (hsim : UBFreePrefixLockProofF4.SimPos F x z)
    (hCS : CallStep (Equiv.Corr.lower p) F x x')
    (hX : ∀ {μ : Equiv.Bridge.MemMap} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
      HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv z →
      GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
      Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
      LibTable (Equiv.Corr.lower p) F genv →
      MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
        (InvXJ J (Equiv.Corr.lower p) genv μ d z cl) (some z) →
      ∀ (id : instr_id) (dt : dtyp) (f : function_id)
        (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
        (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      z.top.code = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' →
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (.EXP_Ident (.ID_Global f) : exp dtyp) = none →
      f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) →
      CallAlt4 (fun a b => VStep (Equiv.Corr.lower p) F a b ∧ VStep4 (Equiv.Corr.lower p) F a b ∧
          ∃ c : VCaller, b.callers = c :: a.callers ∧ c.st = a.st)
        (VSteps4 (Equiv.Corr.lower p) F) (VStep4 (Equiv.Corr.lower p) F) F m o
        (R_F4XJ J (Equiv.Corr.lower p) ws m F genv o) μ z cv cl (Equiv.Whole.GlueF4.declFix m)
        Equiv.Whole.GlueF4.CalleeKeep4Os (logKXJ J (Equiv.Corr.lower p) F)) :
    ∃ z', LkJ J (Equiv.Corr.lower p) ws m F genv o f args z' ∧ SimPos F x' z' := by
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hp hsc hcP
  obtain ⟨μ, cv, cl, evs, K, hRX, hK0, hrun, hRes⟩ := hz
  have hRX' := hRX
  obtain ⟨hSeg, d, w, hH, hG, hGLog, hLib, hA⟩ := hRX'
  have hM := hA.elim (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH) id
  obtain ⟨hv, hnl, i, c, hc, hic⟩ := hCS
  obtain ⟨htop, hst, hlog, hcs⟩ := hsim
  have hcz : z.top.code = i :: c := htop ▸ hc
  -- fact 3 at `z`: the head walks one call node
  have hNW : NWalkOneCall F (denote_instr i z.top.va) z.st :=
    callHeadNWalkJ hD hRX hcz hic
  -- the real step and the lock's step are `VStep.call`s of `i`
  obtain ⟨s1x, dtx, ccx, fvx, argsx, kVx, dfgx, b0x, hpx, hdx, hlx, hbx, rfl⟩ :=
    vstep_call_shape hv hc hic
  -- the head: a direct call of a defined function
  obtain ⟨dV, hokf⟩ := callOk_headJ hD hRX hcz
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn as anns obs => ?_
  | _ => simp [isCall] at hic
  obtain ⟨dt, fe⟩ := fn
  have hok := hokf (dt, fe) as anns obs rfl
  obtain ⟨g0, rfl⟩ : ∃ g0, fe = .EXP_Ident (.ID_Global g0) := by
    cases fe with
    | EXP_Ident x0 =>
      cases x0 with
      | ID_Global g0 => exact ⟨g0, rfl⟩
      | ID_Local _ => simp [Equiv.Corr.callOkD4] at hok
    | _ => simp [Equiv.Corr.callOkD4] at hok
  have hnl0 := hnl _ c hc
  have hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global g0) : exp dtyp) = none := hnl0.1
  simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hok
  rcases hok.1.1.1.1.1.1.1.1 with hfd | hfl
  rotate_left
  · -- a declaration: a `libIO?` head, excluded by `NoLibHead`
    have := libIO_of_declJ hD hfl hni id dt as anns obs md
    rw [hnl0.2] at this; cases this
  -- `StepF3G`'s alternative 4 at the lock
  obtain ⟨dt', cc, fv, args', kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      hg', hok', hrn, hArgs, hnr, hcl, hμ1, x1, ⟨hV1, h41, cz, hcz1, hczst⟩, -, hlog1, ⟨n, hR1⟩, hsim1⟩ :=
    hX hH hSeg hG hGLog hLib hM id dt g0 as anns obs md c hcz hni hfd
  -- the lock's callee entry `x1`
  obtain ⟨s1z, dtz, ccz, fvz, argsz, kVz, dfgz, b0z, hpz, hdz, hlz, hbz, rfl⟩ :=
    vstep_call_shape hV1 hcz rfl
  -- the call-time state is `z`'s (the pushed caller's state, `call_step4_defX_alt4_st`)
  have hs1z : s1z = z.st := by
    simp only [List.cons.injEq] at hcz1; rw [← hcz1.1] at hczst; exact hczst
  -- the two calls agree (`vstep_call_real`)
  have hpx' : CallPrem F (denote_instr ((id, INSTR_Call (dt, EXP_Ident (ID_Global g0)) as anns obs), md)
      z.top.va) z.st dtx ccx fvx argsx kVx s1x := by rw [← htop, ← hst]; exact hpx
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    Equiv.Whole.VNormRunner.vstep_call_real hpx' hpz hNW
  have hlx' : Maps.lookup (dc_name (df_prototype dfgz)) x.st.2.2 = some fvx := by rw [hst]; exact hlz
  obtain ⟨rfl, rfl⟩ := Equiv.Whole.UBFreePrefixLockCallTarget.call_target_unique_reach4 hp
    hcP hx hdx hdz hlx hlx' hbx hbz
  refine ⟨_, ⟨μ1, Equiv.Whole.GlueF1.entryV dfg b0 dt' args' st1,
    Equiv.Whole.GlueF4.entryL4 m o g fng vs s1 n, evs, resumeK m o cl kL K, hR1,
    fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · -- fact 2: the callee's entry segment, then `resumeK`
    rw [hrun, Equiv.Whole.UBFreePrefixLockCallRetL4.restL_call_resumeK m o hcl n
      (Equiv.Whole.GlueF3.callL_eqR m o n hg' hok' hrn hArgs hnr) K hK0]
  · -- fact 4: the call pushed on the resume stack
    exact ⟨μ, μ1, z, _, cv, cl, dt', kV, st1, s1, kL, K, Equiv.Bridge.MemMap.Le.refl μ1,
      .refl _, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, rfl, rfl, rfl, hμ1,
      VSteps4.single h41, hlog1, rfl, hsim1, rfl, hK0, hRes⟩
  · -- `SimPos F x' x1`
    -- the call site, pinned through `x`'s block (`callSite_of_reach4`, from `Reach4.codeSuffix`)
    obtain ⟨b, pre, hb, hbc⟩ := Equiv.Whole.PrefixLockL4.callSite_of_reach4 hx hc
    subst hs1z
    refine ⟨rfl, rfl, hlog, ⟨by simp only [htop], rfl, b, pre, _, dtx, ccx, fvx, argsx, ?_, hbc, ?_, ?_, ?_⟩,
      hcs⟩
    · exact hb
    · simp only [htop]; exact hpx'
    · simp only [htop]; exact hpz
    · simp only [htop]; exact hNW

/-- **The call leg at `LkJ J`** (C), from an `ExactThread` for `J` and the lock's context: after a
real call step `x ⟶ x'` the lock moves to its own callee entry, where `LkJ J` holds and which
simulates `x'` (`leg_call_coreJ`, with `call_step4_defXJ` at `z`). -/
theorem leg_call_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    {Ctx : mcfg dtyp → FTab → VPos → Prop}
    (hT : ∀ p F, ExactThread p F (Ctx (Equiv.Corr.lower p) F) (J (Equiv.Corr.lower p)))
    (hCL : CtxLock Kp Ctx) : leg_call_gen_stmt Kp J := by
  intro p m file ws o f args hctx F genv x x' z hx hz hsim hCS _
  have hCz : Ctx (Equiv.Corr.lower p) F z := hCL p m file F x z hctx.1 hctx.2.1 hx hsim
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hctx.1.1
  have hLm : InF4L m := Equiv.Corr.inF4L_of_corrP hD hctx.1.1 hctx.1.2.1 hctx.1.2.2.1
  exact .inr (leg_call_coreJ hctx.1.1 hctx.1.2.1 hctx.1.2.2.1 hctx.2.2.1 hx hz hsim hCS
    (fun hH hS hG hGLog hLib hM =>
      Equiv.Whole.PrefixLockGenCallStep.call_step4_defXJ J (Equiv.Corr.lower p) ws m F genv o
        (Ss := VSteps4 (Equiv.Corr.lower p) F) (S1 := VStep4 (Equiv.Corr.lower p) F)
        (S0 := fun a b => VStep (Equiv.Corr.lower p) F a b ∧ VStep4 (Equiv.Corr.lower p) F a b ∧
          ∃ c : VCaller, b.callers = c :: a.callers ∧ c.st = a.st)
        (fun h => VSteps4.single h) (fun h => h) (fun h1 h2 h3 => ⟨h1, h2, h3⟩)
        (fun h => VSteps4.genv_eq h) hctx.2.2.1 hD hLm hH hS hG hGLog hLib hM
        (fun _ _ _ h1 h2 h3 h4 h5 h6 h7 => (hT p F).step hCz h1 h2 h3 h4 h5 h6 h7)
        (fun _ _ _ hm h => (hT p F).meta (Equiv.Bridge.MemMap.Le.refl _) hm h)))

end Equiv.Whole.PrefixLockGenCallLeg
