import Equiv.Whole.ArgvStrChainPinDeclMalloc
import Equiv.Whole.OtherIntrStepF6
import Equiv.Whole.HeapF6Sites
import Equiv.Whole.PlaceF6
import Equiv.Sim.CallF3
import Equiv.Differences.D0044E3ac

/-!
# `MallocRunPin`, proved

`MallocRunPin` (ArgvStrChainPinDeclMalloc) is the L-only part of the `malloc` arm of
`DeclResumeArm`. At the arm's premises, the premise run of `Module.call {} m c` at `s0` is
`.ret [] (.ok (.ret w), s')`, `w` is `PlainVS` at `s'`, and the caller's block step at the head
`.call c'` equals the block step of the continuation at `w`. It is consumed in
`declResumeArm_malloc_of`, so `declResumeArm_malloc` below is unconditional.

* `mallocCallL6` (any `Who`): the L side of F6's `malloc` call site, corresponding to
  `HeapF6Sites.mallocCall_sim6` without its Vellvm side. From the call-site relation, `MemF6`,
  the decoded literal size, `o.int (tick s) ≠ 1` and the `PlaceOk` placement at the oracle's
  address, it gives the `beginCall` run (state kept), the `Module.call` run
  (`HeapCallSite.mallocSite_run`), `PlainVS` (`CallF3.plainVS_ptr` at the fresh block's meta
  record, `D0044E3.A.malloc_ok_meta`) and the block-step equation (`HeapCallSim4.blockStep_declCall`
  at `l = []`).
* `mallocRunPin`: the caller's `MidF6R` gives the head (`MidBlockF6At`'s `CodeRel`), so the head is
  decoded as `malloc` by `OtherIntrF6.mallocHead6_decode`. Its oracle answers (`Rq6` at a malloc head,
  `OracleFrom6`) give `o.int (tick s0) ≠ 1` and the placement address. `PlaceOk` holds since the
  Vellvm side is not a bad malloc (`runHypF6_not_bad6`), as in `mallocArm6`. The pin's `beginCall`
  premise then fixes `c`, and determinism against `mallocCallL6`'s run fixes `l`, `r` and `s'`.

**Null.** `Mem.malloc` can return `Ptr.null` at `oracleOf6`. At a
reached F6 malloc head this does not happen: the oracle answer is not `1`, and `PlaceOk` gives a
fresh block, so `w` is a pointer into block `s0.mem.blocks.size`. The statement does not need the
null case.

`applyPoison` leaves `malloc`'s fresh
mapped pointer unchanged, which is what `PlainVS` at the fresh block records.

Tested at
`argc_malloc_free.ll`'s reached malloc return, with a `mallocSite_null` mutation.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6 ArgvAid)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.MallocRun

section Core
variable [Who]

open Equiv.Sim.MallocSim4 in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `malloc` call site, L side only.** -/
theorem mallocCallL6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) {wild : Bool}
    (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hM : MemF6 μ σ s.mem wild) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hplace : ∀ x dt fname t n anns pa, id = .IId x →
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) [((t, .EXP_Integer n), pa)] anns [] →
      F6.PlaceOk σ (Equiv.Corr.litInt n % 2 ^ 64).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr σ 8))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
      (Equiv.Whole.RunHypF3.nextAddr σ 8).toNat) :
    ∃ (d : DeclId) (vs : List Val) (tys : List LLVM2Lean.IR.Ty) (q : LLVM2Lean.IR.Ptr) (s' : St),
      (LLVM2Lean.IR.beginCall cfg m fn ρ c : M _).run o s =
        .ret [] (.ok (.inl ⟨.decl d, vs, tys, {}⟩), s) ∧
      (LLVM2Lean.IR.Module.call {} m ⟨.decl d, vs, tys, {}⟩ : M Ret).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') ∧
      Equiv.Sim.CallF3.PlainVS (o := o) s' (.ptr (.val q)) ∧
      ∀ (k : Val → LLVM2Lean.IR.BMl Ret),
        (FVM.blockStep (LLVM2Lean.IR.stepI cfg m (LLVM2Lean.IR.Module.call {} m) f fn lb ρ k
          (.call c))).run o s =
        (FVM.blockStep (k (.ptr (.val q)))).run o s' := by
  obtain ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ := mallocCallOk_parts hcall
  have hpl := hplace x dt fname t n anns pa rfl rfl
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_malloc
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "malloc" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "malloc" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  generalize hLit : Equiv.Corr.litInt n % 2 ^ 64 = L at hn0 hpl
  have hnb : (Equiv.Corr.litBV 64 n).toNat = L.toNat := by
    simp only [Equiv.Corr.litBV, BitVec.toNat_ofInt]
    simp only [Equiv.Corr.litInt] at hLit
    rw [← hLit]; norm_cast
  have hpl' : F6.PlaceOk σ (Equiv.Corr.litBV 64 n).toNat F6.mallocAlignL
      (Equiv.Whole.RunHypF3.nextAddr σ 8) := by rw [hnb]; exact hpl
  have hmax : (Equiv.Corr.litBV 64 n).toNat < LLVM2Lean.IR.Mem.maxAlloc := by
    have h1 := hpl'.2.2.2.1
    have h2 : F6.argvLow = 2 ^ 46 := rfl
    have h3 : LLVM2Lean.IR.Mem.maxAlloc = 2 ^ 63 := rfl
    omega
  have hev : ∀ p ∈ [a].zip [LLVM2Lean.IR.Val.int 64 (.val (Equiv.Corr.litBV 64 n))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    refine ⟨?_, Equiv.Sim.HeapCallSim4.plainVAt_of (Equiv.Sim.HeapCallSim4.plainV_int _) o s⟩
    simp only [hav, const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int]
    rfl
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hat : [a].all (fun a => a.attrs == {}) = true := by simp [hpsa]
  -- LLVM2Lean's block, at Vellvm's address
  obtain ⟨m', -, hL', -⟩ := Equiv.Whole.RelF6.malloc_eq_vellvm hM hpl' hmax
  have hr : s.mem.malloc .malloc (Equiv.Corr.litBV 64 n).toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by rw [hans]; exact hL'
  obtain ⟨s', hmc, hm, -⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc (Equiv.Corr.litBV 64 n)
    ([a].map (·.ty)) {} o s _ m' hd hb hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr
  obtain ⟨k0, hk0, -⟩ := Equiv.Differences.D0044E3.A.malloc_ok_meta hmax hr
  have hw' : Equiv.Sim.HeapCallSim4.PlainVAt o s' (.ptr (.val ⟨s.mem.blocks.size, 0, []⟩)) :=
    Equiv.Sim.HeapCallSim4.plainVAt_ptr (hm ▸ Equiv.Sim.HeapCallSim4.malloc_addrOf hmax hr)
  refine ⟨d, _, _, _, s', Equiv.Sim.HeapCallSim4.beginCall_decl hd rfl (by rw [hdty]) hat hpa' hra' hrt
    rfl (fun p hp => hev p hp), hmc, Equiv.Sim.CallF3.plainVS_ptr (hm ▸ hk0), fun k => ?_⟩
  rw [Equiv.Sim.HeapCallSim4.blockStep_declCall (l := []) hd rfl (by rw [hdty]) hat hpa' hra' hrt htk
    rfl hev hmc hw', FVM.T.prepend_nil]

end Core

open Equiv.Whole.F6 (Rq6 oracleOf6)

/-- **`MallocRunPin`, proved**: the `malloc` arm's L-side run pin (see the module docstring for
the route). -/
theorem mallocRunPin : MallocRunPin := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc hB hfn hlen
    hhead hcal hbc hMid hrun
  letI : Who := Who.main
  obtain ⟨hCW, hp, hrh, -, -, -⟩ := hCtx
  obtain ⟨hS, dd, ww, hH, hG, hGLog, hLib, hMB, -, hR⟩ := hMid
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩ := hMB
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL' : b.insts[fc.pc]? = some (.call c') := by
    simpa [headInst, hf, hb] using hhead
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c0 := hcx
  have hname : dc.name = "malloc" := name_malloc' hB
  have hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc") := by
    cases hI with
    | op h => cases h
    | call hCl =>
      obtain ⟨s0', hf0, -, hCe, -⟩ := hCl
      rw [hcal] at hCe
      cases hCe with
      | external hd' hnm =>
        rw [hdc] at hd'
        cases hd'
        rw [hname] at hnm
        subst hnm
        subst hf0
        simp [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
          Equiv.Sim.MallocSim4.lookup_malloc]
  obtain ⟨y, t, sz, nn, anns, pa, cc, rfl, rfl, hcc, h64, -, -, hw, hcall, -, hdcOk, hdeclM, hrep,
    hthr, -, hOA⟩ := OtherIntrF6.mallocHead6_decode p ws m F genv (oracleOf6 p m "todo") hCW hp hH hb hvb
      hsc hcodeV (by rw [hins]) hI hT hst hcode hli
  cases hcc
  obtain ⟨xv, hxv⟩ : ∃ v, v = Vellvm.Numeric.Integers.repr sz
      (Vellvm.Semantics.Attributes.denote_int_syntax nn) := ⟨_, rfl⟩
  have hhm : (GlueF4.headMalloc x).isSome = true := by
    unfold GlueF4.headMalloc; rw [hcode]
    simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
  have hRq : Rq6 x = [.base .free, .place (Equiv.Whole.RunHypF3.nextAddr x.st.1
      GlueF4.mallocAlign.toNat).toNat] := by
    unfold Rq6; rw [hcode]; simp only [hhm, ite_true]
  rw [hRq] at hOA
  have hok : (oracleOf6 p m "todo").int (FVM.HasTicks.tick s0 .int) ≠ 1 := by
    have := hOA 0 (by simp [Equiv.Whole.F6.ansList6])
    simp only [Nat.add_zero] at this
    rw [this]; simp [Equiv.Whole.F6.ansList6, Equiv.Whole.F6.Req6.ans, Equiv.Ops.FOracle.Req.ans]
  have hans : (oracleOf6 p m "todo").int (FVM.HasTicks.tick (FVM.HasTicks.bump s0 .int) .int) =
      (Equiv.Whole.RunHypF3.nextAddr stV.1 8).toNat := by
    have := hOA 1 (by simp [Equiv.Whole.F6.ansList6])
    rw [FVM.HasTicks.tick_bump_self, this, hst]
    simp [Equiv.Whole.F6.ansList6, Equiv.Whole.F6.Req6.ans]; rfl
  have hBad := Equiv.Whole.GlueF6Step.runHypF6_not_bad6 hrh hR
  have hplace : ∀ x' dt' fname t' n' anns'' pa', IId y = .IId x' →
      INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), EXP_Integer nn), pa)] anns [] =
        INSTR_Call (dt', .EXP_Ident (.ID_Global (.Name fname))) [((t', .EXP_Integer n'), pa')] anns'' [] →
      F6.PlaceOk stV.1 (Equiv.Corr.litInt n' % 2 ^ 64).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr stV.1 8) := by
    intro x' dt' fname t' n' anns'' pa' _ heq
    simp only [instr.INSTR_Call.injEq, Prod.mk.injEq, List.cons.injEq] at heq
    obtain ⟨-, ⟨⟨⟨-, heq⟩, -⟩, -⟩, -⟩ := heq
    injection heq with heq
    subst heq
    refine Classical.byContradiction fun hno => hBad ?_
    refine .inr (.inl (.inr ⟨DTYPE_Base (DTYPE_I sz), EXP_Integer nn,
      DVALUE_Base (.DVALUE_I sz xv), .DVALUE_I sz xv, ?_, ?_, rfl, ?_⟩))
    · unfold GlueF4.headMalloc; rw [hcode]
      simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
    · apply Equiv.Whole.RelF3Excused.evalTo_atom3
      rw [hst]
      simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
        denote_int_syntax_as_int, coerce_integer_to_int, hxv]
      rfl
    · rw [hst]
      have hun : (Vellvm.Numeric.Integers.unsigned sz xv).toInt = Equiv.Corr.litInt nn % 2 ^ 64 := by
        rw [hxv, Equiv.Bridge.Int.unsigned_repr_toInt]
        simp only [Equiv.Corr.litInt]
        simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
      rw [dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
      exact fun h => hno (by rw [← hun]; exact h)
  obtain ⟨d', vs, tys, q, s'', hbc', hmc, hPV, hstep⟩ := mallocCallL6 {} cl.f cl.fn fc.blk
    (oracleOf6 p m "todo") (ρ := fc.env) hI hli hw hMF hAc.1.1 hdcOk hrep hthr hcall hdeclM hok hplace hans
  rw [hbc'] at hbc
  simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq, true_and, and_true] at hbc
  subst hbc
  rw [hmc] at hrun
  simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hrun
  obtain ⟨rfl, rfl, rfl⟩ := hrun
  exact ⟨rfl, _, rfl, hPV, hstep⟩

/-- **The `malloc` arm of `DeclResumeArm`, unconditional**:
`declResumeArm_malloc_of` at `mallocRunPin`. -/
theorem declResumeArm_malloc : DeclResumeArm fun b => b = .malloc :=
  declResumeArm_malloc_of mallocRunPin

end Equiv.Whole.ArgvStrEq.MallocRun
