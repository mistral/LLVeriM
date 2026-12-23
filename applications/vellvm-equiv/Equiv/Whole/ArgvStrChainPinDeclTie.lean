import Equiv.Whole.ArgvStrChainPinDecl
import Equiv.Whole.CallLibF6
import Equiv.Whole.OtherIntrStepF6
import Equiv.Sim.HeapDeclF4

/-!
# The block-step tie of a declaration call

The block-step part of `FreeRunPin` (and of `MallocRunPin`), stated for any declaration. At
`DeclResumeArm`'s premises without the built-in and run hypotheses, given that the premise run of
`Module.call {} m c` at `s0` returns `.ret w` with no event at `s'`, and that `w` is plain at `s'`
(`HeapCallSim4.PlainVAt`), the caller's call instruction `c'` steps its block to the continuation at
`w` and `s'`:

  `∀ k, (blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run o s0 =
     (blockStep (k w)).run o s'`   (`Who.main`, `o = oracleOf6 p m "todo"`).

* `declCallTie`: the caller's `MidF6R` relates the head `.call c'` to Vellvm's call (`CodeRel.cons`,
  `InstRel.call`), so `c'` has no call or return attribute, no value metadata, plain argument
  attributes (`callOkD5`'s `argsOk`, `ArgsRel.attrs`) and is not `musttail`. The declaration `dc`
  has no parameter or return attribute (`declOkD`, `DeclRel`). `c` comes from the `beginCall`
  premise (no argument evaluation is needed), and the step is `L.run_blockStep_call` (no `tail`) or
  `L.run_blockStep_call_tail` (`tail`, in an `alloca`-free function, so the caller's top frame is
  empty at `s0` by `FramesF3` and the hide is the identity), with `resumeI` at a plain result.
  The `tail` case also needs the top frame empty at `s'` (the reveal after the call). That is the
  premise `hT : c'.tail = .tail → TopFrameEmpty s'.mem`.
* `declCall_notail_heap`: at a `malloc` or `free` declaration, `c'` is not `tail`
  (`FragX.heapNoTail`), so `hT` holds vacuously.
* `declCallTie_heap`: `declCallTie` without `hT`, for `dc.builtin?` `malloc` or `free`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit VDef CorrWith)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos LogExt)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Whole.F6 (VSteps6 Rq6 oracleOf6)

/-- **The call head's facts**, read off the caller's `MidF6R` at a declaration callee: the related
Vellvm call is a direct call of a declared name `s` (with its annotations), `c'` has no attribute
and no metadata, plain argument attributes, is not `musttail`, a `tail` call is in an
`alloca`-free caller (top frame empty at `s0`, no `byval` parameter), and `dc` has no parameter or
return attribute. -/
theorem declCallHead :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 : St),
      ChainCtx p ws m μ s1.mem.blocks.size → m.decls[d]? = some dc →
      cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      c'.attrs = {} ∧ c'.retAttrs = {} ∧ c'.md = {} ∧ c'.args.all (fun a => a.attrs == {}) = true ∧
      c'.tail ≠ .musttail ∧
      (c'.tail = .tail → cl.fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s0.mem) ∧
      dc.paramAttrs.all (· == {}) = true ∧ dc.retAttrs = {} ∧
      ∃ (s : string) (anns : List (annotation dtyp)),
        string.ofString dc.name = s ∧
        Name s ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) ∧
        Equiv.FragX.heapNoTail (Equiv.Corr.declNamesD (Equiv.Corr.lower p)) (Name s) anns = true ∧
        Equiv.Corr.tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) = c'.tail := by
  intro p ws m F genv f fn l1 s1 _hSet μ x d dc c' fc cv cl isp s0 hCtx hdc hfn hlen hhead hcal hMid
  obtain ⟨hCW, hp, -, -, -, -⟩ := hCtx
  obtain ⟨-, dd, ww, hH, -, -, -, hMB, -⟩ := hMid
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, -, -, hcodeV, hins, hCR, -, -, -, hFL, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -⟩ := hMB
  obtain ⟨hf, hdd, -, hR, -⟩ := hH
  have hf' : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hf
  have hiL : b.insts[isp.length]? = some (.call c') := by
    rw [hlen]; simpa [headInst, hf', hb] using hhead
  have hiL' := hiL
  rw [hins] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd0 hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  cases hI with
  | op h => cases h
  | call hCl =>
  rename_i dt fe args anns obs
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : dd ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hdd
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcodeV]; simp
  obtain ⟨sN, hfe, hcno, hcE, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCl
  subst hfe
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  -- the declaration
  rw [hcal] at hcE
  have hdn : string.ofString dc.name = sN := by
    cases hcE with
    | external hd' hnm => rw [hdc] at hd'; cases hd'; exact hnm
  obtain ⟨vd, hvd, hrel⟩ := hCW.decl_at hdc
  have hvdm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hdecl : Name sN ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.mem_map.2 ⟨vd, hvdm, by rw [hrel.1, hdn]⟩
  obtain ⟨hpaE, hraE⟩ := Equiv.Whole.CallLibF6.declAttrs_of_inF6 hp hvdm hrel
  -- the call
  have hFa := hparts.argsOk
  have hpa0 : args.all (fun pr => pr.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨-, hat, -⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c'.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  have hrattrs : c'.retAttrs = {} := hrs.nil_eq.1
  have hmt : c'.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have htl : c'.tail = .tail → cl.fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s0.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD dd = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact ⟨Equiv.Whole.CallLibF6.hcb_of_inF6 hp hR hdm, hFL.2.2.2.2.2.2 cl.fn hf hhl⟩
  exact ⟨hattrs, hrattrs, hmd, hat, hmt, htl,
    List.all_eq_true.2 fun a ha => by simp [hpaE a ha], hraE, sN, anns, hdn, hdecl,
    hparts.heapNoTail, htail⟩

section L
variable [Who] {cfg : SemCfg} {m : Module} {o : Orc}

/-- `HeapCallSim4.resumeI_decl_ret` for a `tail` call: the reveal of the caller's frame is the
identity on an empty top frame (`St.hideMem_of_empty`). -/
theorem resumeI_decl_ret_tail {caller : Func} {ρ : Env} {d : DeclId} {fty : FnTy} {args : List Arg}
    {cc : Option CallConv} {vs : List Val} {w : Val} {s₁ : St}
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true) (hte : TopFrameEmpty s₁.mem)
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : Equiv.Sim.HeapCallSim4.PlainVAt o s₁ w) :
    (resumeI caller ρ ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ {} vs {}
      true (Call.copyCharge ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ cfg)
      (.ret w) : M _).run o s₁ = .ret [] (.ok (.inl w), s₁) := by
  have hs2 : s₁.setMem (s₁.hideMem false) = s₁ := by rw [St.hideMem_of_empty hte]; rfl
  have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, .tail, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  have h0 := Equiv.Sim.HeapCallSim4.resumeI_decl_ret (cfg := cfg) (caller := caller) (ρ := ρ) (d := d)
    (fty := fty) (tk := .tail) (cc := cc) (vs := vs) hat hw
  simp only [resumeI, hch, releaseCopies_zero, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 ⊢
  rw [FVM.SemM.run_bind, Equiv.Sim.L.run_hideFrame hcb s₁, hs2]
  simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
  exact h0

end L

/-- **The block-step tie of a declaration call** (decl-generic; see the module docstring). -/
theorem declCallTie :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (w : Val),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d → m.decls[d]? = some dc →
      cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run (oracleOf6 p m "todo") s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret [] (.ok (.ret w), s') →
      (haveI : Who := Who.main; Equiv.Sim.HeapCallSim4.PlainVAt (oracleOf6 p m "todo") s' w) →
      (c'.tail = .tail → TopFrameEmpty s'.mem) →
      ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run
            (oracleOf6 p m "todo") s0 =
        (haveI : Who := Who.main; blockStep (k w)).run (oracleOf6 p m "todo") s' := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' w hCtx hc hdc hfn hlen hhead
    hcal hbc hMid hrun hw hT k
  letI : Who := Who.main
  obtain ⟨hattrs, hrattrs, hmd, hat, hmt, htl, hpa, hra, -⟩ :=
    declCallHead p ws m F genv f fn l1 s1 hSet μ x d dc c' fc cv cl isp s0 hCtx hdc hfn hlen hhead hcal
      hMid
  obtain ⟨code, vs, tys, site⟩ := c
  simp only at hc
  subst hc
  obtain ⟨callee, fty, args, cattrs, crattrs, tk, cmd, cc⟩ := c'
  simp only at hattrs hrattrs hmd hat hmt htl hcal hT
  subst hattrs hrattrs hmd hcal
  have hR : (CallTarget.retAttrs m ⟨.decl d, vs, tys, site⟩ : M _).run (oracleOf6 p m "todo") s0 =
      .ret [] (.ok {}, s0) := by
    simp only [CallTarget.retAttrs, Code.retAttrs, Equiv.Sim.HeapCallSim4.decl?_of hdc, pure_bind, hra]
    rfl
  have hcl := Equiv.Sim.HeapCallSim4.calleeLate_decl (m := m) (vs := vs) hdc hpa
  by_cases ht : tk = .tail
  · subst ht
    obtain ⟨hcb, hte⟩ := htl rfl
    have hs : s0.setMem (s0.hideMem true) = s0 := by rw [St.hideMem_of_empty hte]; rfl
    rw [Equiv.Sim.L.run_blockStep_call_tail hbc rfl hcb (by rw [hs]; exact hR) (by rw [hs]; exact hrun)
      (by
        simp only [hcl]
        exact resumeI_decl_ret_tail hcb (hT rfl) hat hw), FVM.T.prepend_nil]
  · have htlb : (tk == .tail || tk == .musttail) = false := by
      cases tk <;> simp_all
    rw [Equiv.Sim.L.run_blockStep_call hbc htlb hR hrun (by
        simp only [hcl]
        exact Equiv.Sim.HeapCallSim4.resumeI_decl_ret hat hw), FVM.T.prepend_nil]

/-- **No `tail` at a `malloc`/`free` call** (`FragX.heapNoTail`): at the
caller's `MidF6R`, a head `.call c'` of a declaration whose built-in is `malloc` or `free` is not
`tail`. -/
theorem declCall_notail_heap :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 : St),
      ChainCtx p ws m μ s1.mem.blocks.size → m.decls[d]? = some dc →
      (dc.builtin? = some .malloc ∨ dc.builtin? = some .free) →
      cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      c'.tail ≠ .tail := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c' fc cv cl isp s0 hCtx hdc hB hfn hlen hhead hcal hMid
  obtain ⟨-, -, -, -, -, -, -, -, sN, anns, hdn, hdecl, hnt, htail⟩ :=
    declCallHead p ws m F genv f fn l1 s1 hSet μ x d dc c' fc cv cl isp s0 hCtx hdc hfn hlen hhead hcal
      hMid
  have hheap : Equiv.FragX.heapFn (Name sN) = true := by
    rcases hB with hb | hb
    · rw [← hdn, Equiv.Sim.HeapDeclF4.name_malloc hb]; simp [Equiv.FragX.heapFn, Equiv.FragX.nm]
    · rw [← hdn, Equiv.Sim.HeapDeclF4.name_free hb]; simp [Equiv.FragX.heapFn, Equiv.FragX.nm]
  have hl : ((Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Name sN) &&
      Equiv.FragX.heapFn (Name sN)) = true := by
    rw [List.contains_iff_mem.2 hdecl, hheap]; rfl
  unfold Equiv.FragX.heapNoTail at hnt
  rw [hl] at hnt
  simp only [Bool.not_true, Bool.false_or] at hnt
  rw [← htail]
  clear htail hl
  induction anns with
  | nil => simp [Vellvm.Utils.ListUtil.find_option, Equiv.Corr.tailTr]
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnt
    have ih := ih hnt.2
    have h1 := hnt.1
    simp only [Vellvm.Utils.ListUtil.find_option]
    rcases a <;> simp only [ann_tail] <;> try exact ih
    rename_i t
    rcases t <;> simp_all [Equiv.Corr.tailTr]

/-- **`declCallTie` at `malloc`/`free`**, without the `tail` premise (`declCall_notail_heap`). -/
theorem declCallTie_heap :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (w : Val),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d → m.decls[d]? = some dc →
      (dc.builtin? = some .malloc ∨ dc.builtin? = some .free) →
      cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run (oracleOf6 p m "todo") s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret [] (.ok (.ret w), s') →
      (haveI : Who := Who.main; Equiv.Sim.HeapCallSim4.PlainVAt (oracleOf6 p m "todo") s' w) →
      ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run
            (oracleOf6 p m "todo") s0 =
        (haveI : Who := Who.main; blockStep (k w)).run (oracleOf6 p m "todo") s' := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' w hCtx hc hdc hB hfn hlen hhead
    hcal hbc hMid hrun hw
  exact declCallTie p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' w hCtx hc hdc hfn
    hlen hhead hcal hbc hMid hrun hw (fun ht => absurd ht
      (declCall_notail_heap p ws m F genv f fn l1 s1 hSet μ x d dc c' fc cv cl isp s0 hCtx hdc hB hfn
        hlen hhead hcal hMid))

end Equiv.Whole.ArgvStrEq
