import Equiv.Whole.UBFreePrefixLockCallRetL4
import Equiv.Whole.PrefixLockCallStepX
import Equiv.Whole.WalkLibF4

/-!
# Layer 4: the call leg at `Lk` (C)

This file proves
`PrefixLockL4.leg_call_stmt`. Every call step does both of the following:

* **The lock's own call.** At the lock position `z`, the head is a direct call of a name of `q`
  (`callOkD4`). It is not a declaration, because `puts`/`putchar` heads are `libIO?` heads and
  `CallStep` excludes them through `NoLibHead`. It is not an intrinsic, by `NoLibHead`'s
  `libIntr?`. So the head calls a definition, and `call_step4_defX_alt4` (`StepF3G`'s alternative 4
  at `R_F4X`, `CallAlt4`) gives the following: the callee entry `x1`, one `VStep` (and `VStep4`)
  after `z`; `R_F4X` at `x1` with the entry segments `entryV`/`entryL4`; and `call_sim`
  (`CallSimX`).
* **The lock state at `x1`.** Fact 1 is the entry `R_F4X`. Fact 2 moves from `cl` to the entry
  segment, with continuation `resumeK m o cl kL K` (`restL_call_resumeK`, `GlueF3.callL_eqR`).
  Fact 4 pushes the call on `ResumeOK`. The caller position is `z`, the callee's frame is empty so
  far (`VSteps4.refl`), and the caller's own stack is `Lk`'s at `z`.
* **`SimPos F x' x1`.** The real step `x ⟶ x'` and the lock's `z ⟶ x1` are both `VStep.call`s of
  the same instruction from the same frame and state. Their call data and call-time state agree
  (`vstep_call_real`, with fact 3, `callHeadNWalk`). Their callee definition and entry block agree
  (`call_target_unique_reach4`). The new head callers are `CallerSim` (the two call
  premises). The rest is `SimPos F x z`'s.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockCallLegL4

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
open Equiv.Whole.PrefixLockL4 (Lk ResumeOK resumeK LegCtx leg_call_stmt)
open Equiv.Whole.VNormRunner (CallPrem NWalkOneCall)

set_option autoImplicit false

/-- **The shape of a call step**: a `VStep` from a call head is `VStep.call`'s, with its premises. -/
theorem vstep_call_shape {q : mcfg dtyp} {F : FTab} {z y : VPos} (h : VStep q F z y) {i : VInstrT}
    {c : code dtyp} (hc : z.top.code = i :: c) (hic : isCall i = true) :
    ∃ (s1 : FusedS) (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop Unit) (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp),
      CallPrem F (denote_instr i z.top.va) z.st dt cc fv args kV s1 ∧
      dfg ∈ q.m_definitions ∧ Maps.lookup (dc_name (df_prototype dfg)) z.st.2.2 = some fv ∧
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
      y = ⟨entryFrm dfg b0 (some (Equiv.Sim.VInstr.callVa s1)), ⟨{ z.top with code := c }, kV, s1⟩ :: z.callers,
        Equiv.Sim.VInstr.callSt s1 dfg args, z.log⟩ := by
  obtain ⟨zt, zc, zs, zl⟩ := z
  simp only at hc
  cases h with
  | instr fr i' c' cs s s' log log' hc' hic' _ _ =>
    rw [hc'] at hc; cases hc; rw [hic'] at hic; cases hic
  | jump fr cs s s' s'' log tgt b hc' _ _ _ => rw [hc'] at hc; cases hc
  | ret fr c' cs s s2 s3 log v fm hc' _ _ _ => rw [hc'] at hc; cases hc
  | call fr i' c' cs s s1 log dt cc fv args kV dfg b0 hc' _ hp _ hd hn hb =>
    rw [hc'] at hc; cases hc
    exact ⟨s1, dt, cc, fv, args, kV, dfg, b0, fun r hr k => hp r hr k, hd, hn, hb, rfl⟩

/-- At an `R_F4X` position, a head `call` instruction is `callOkD4` (it is in a block of `d`). -/
private theorem callOk_head {q : mcfg dtyp} {ws : List FnWit} {m : LLVM2Lean.IR.Module} {F : FTab}
    {genv : rmap dvalue} {o : FVM.Orc} {μ : Equiv.Bridge.MemMap} {z : VPos}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} (hD : InF4D q)
    (hR : R_F4X q ws m F genv o μ z cv cl) {i : VInstrT} {c : code dtyp} (hcode : z.top.code = i :: c) :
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
private theorem libIO_of_decl {q : mcfg dtyp} (hD : InF4D q) {f : function_id}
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

/-- **Fact 3 at an `R_F4X` position** (`PrefixLockL4.callHeadNWalk`'s proof, which uses only
`InF4D`): a call head walks one call node. -/
theorem callHeadNWalk_of_D {q : mcfg dtyp} {ws : List FnWit} {m : LLVM2Lean.IR.Module} {F : FTab}
    {genv : rmap dvalue} {o : FVM.Orc} {μ : Equiv.Bridge.MemMap} {z : VPos}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL} (hD : InF4D q)
    (hR : R_F4X q ws m F genv o μ z cv cl) {i : VInstrT} {c : code dtyp} (hcode : z.top.code = i :: c)
    (hi : isCall i = true) : NWalkOneCall F (denote_instr i z.top.va) z.st := by
  obtain ⟨dV, hok⟩ := callOk_head hD hR hcode
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn as anns obs =>
    exact Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F
      (fr := false) (names := _) (libs := _) (gl := _) (ha := Equiv.Corr.hasAllocaD dV) hi
      (hok fn as anns obs rfl) _ _
  | _ => simp [isCall] at hi

/-- **The call leg at `Lk`, from the program facts it uses** (`leg_call`'s proof): `InF4 p`,
`scalarParamsD`, `CorrP` and `CorrWith`. `LegCtx`'s other conjuncts (`Kept`, the file, `startL`,
`LibOk`) are not used, so a concrete program (`PrefixLockCallLegExamples`) can apply it without
them. The real step's environment premise is not used either. -/
theorem leg_call_core {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {ws : List FnWit}
    {o : FVM.Orc} {f : LLVM2Lean.IR.FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)}
    (hp : Equiv.Fragment.InF4 p) (hsc : Equiv.Corr.scalarParamsD p = true)
    (hcP : Equiv.Corr.CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    {F : FTab} {genv : rmap dvalue} {x x' z : VPos} (hx : Reach4 p F x)
    (hz : Lk (Equiv.Corr.lower p) ws m F genv o f args z) (hsim : UBFreePrefixLockProofF4.SimPos F x z)
    (hCS : CallStep (Equiv.Corr.lower p) F x x') :
    ∃ z', Lk (Equiv.Corr.lower p) ws m F genv o f args z' ∧ SimPos F x' z' := by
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
    callHeadNWalk_of_D hD hRX hcz hic
  -- the real step and the lock's step are `VStep.call`s of `i`
  obtain ⟨s1x, dtx, ccx, fvx, argsx, kVx, dfgx, b0x, hpx, hdx, hlx, hbx, rfl⟩ :=
    vstep_call_shape hv hc hic
  -- the head: a direct call of a defined function
  obtain ⟨dV, hokf⟩ := callOk_head hD hRX hcz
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
    have := libIO_of_decl hD hfl hni id dt as anns obs md
    rw [hnl0.2] at this; cases this
  -- `StepF3G`'s alternative 4 at the lock
  obtain ⟨dt', cc, fv, args', kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      hg', hok', hrn, hArgs, hnr, hcl, hμ1, x1, ⟨hV1, h41, cz, hcz1, hczst⟩, -, hlog1, ⟨n, hR1⟩, hsim1⟩ :=
    Equiv.Whole.PrefixLockCallStepX.call_step4_defX_alt4_st (Equiv.Corr.lower p) ws m F genv o
      (Ss := VSteps4 (Equiv.Corr.lower p) F) (S1 := VStep4 (Equiv.Corr.lower p) F)
      (S0 := fun a b => VStep (Equiv.Corr.lower p) F a b ∧ VStep4 (Equiv.Corr.lower p) F a b ∧
        ∃ c : VCaller, b.callers = c :: a.callers ∧ c.st = a.st)
      (fun h => VSteps4.single h) (fun h => h) (fun h1 h2 h3 => ⟨h1, h2, h3⟩) (fun h => VSteps4.genv_eq h)
      hC hD hLm hH hSeg hG hGLog hLib hM id dt g0 as anns obs md c hcz hni hfd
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

/-- **The call leg at `Lk`** (C): after a real call step `x ⟶ x'`, the lock moves to its own callee
entry `x1`, where `Lk` holds and which simulates `x'` (`leg_call_core`). -/
theorem leg_call : leg_call_stmt := by
  intro p m file ws o f args hctx F genv x x' z hx hz hsim hCS _
  exact .inr (leg_call_core hctx.1.1 hctx.1.2.1 hctx.1.2.2.1 hctx.2.2.1 hx hz hsim hCS)

end Equiv.Whole.PrefixLockCallLegL4
