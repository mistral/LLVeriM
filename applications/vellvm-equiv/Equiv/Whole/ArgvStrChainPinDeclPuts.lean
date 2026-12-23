import Equiv.Whole.ArgvStrChainPinDecl
import Equiv.Whole.CallLibF6
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.MemF6InitF6Ext6

/-!
# The `puts`/`putchar` arm of `RetF6OfCallDecl`

`ArgvStrChainPinDecl` states `DeclResumeArm B`: at a declaration call whose built-in satisfies `B`,
the suspended caller's `MidF6R` at the head call resumes after `Module.call` returns. This file proves
the arm for `B := puts ∨ putchar`.

**Route.** `CallLibF6.callPutchar6_rq` and `CallLibF6.callPuts6_scan` close one
library step of the walk, but they consume the caller's `MidBlockF6` through an existential and so lose
the pinned witnesses `(lb, isp, ρ, s)` that `MidF6R` fixes. They are factored here at a pinned
`MidBlockF6At`, with `Module.call`'s run equation as a premise and the oracle's `env` at `0`
(`oracleOf6`), so that no `ExcusedL4` case split is needed:

1. `putcharSite_core6` / `putsSite_core6`: from `MidBlockF6At … lb isp ρ s` at a head
   `.call c0` with `c0.callee = .external dI` (`dI` the built-in), `beginCall` at `s` giving `c`, and
   `Module.call {} m c` at `s` returning `r` at `s'`: `r = .ret w`, one `VStep6` from `x`, `Reach6`
   kept, and `MidBlockF6At … lb (isp ++ [.call c0]) (ρ.push w) s'` (the UB alternatives are refuted
   by the `.ok` run, the `ExcusedV6` ones by `RunHypF6`).
2. `declResumeArm_puts : DeclResumeArm fun b => b = .puts ∨ b = .putchar`: unpack `MidF6R`, identify
   the head call through `headInst`/`PosAt`/`CallRel` and the built-in through `name_of_builtin`, and
   rebuild `MidF6R` on the moved segment (`SegAt` from the step, `HeadF1`/globals/`LibTable` kept).

Status: `putcharSite_core6`, `declResume_of_site` (the arm at one built-in from its site core) and
`declResumeArm_puts_of (hPuts : SiteCore6 "puts") : DeclResumeArmPuts` are proved here.
`putsSite_core6` and the closed arm `declResumeArm_puts := declResumeArm_puts_of putsSite_core6` are
proved in `ArgvStrChainPinDeclPutsCore`, so the arm has no open premise.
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
open Equiv.Whole.F6 (VStep6 VSteps6 Rq6 oracleOf6 RunHypF6)

/-- **One library call site, pinned** (the common statement of `putcharSite_core6` and
`putsSite_core6`, `g` = `"putchar"` / `"puts"`): at the caller's `MidF6R` at pinned `lb`, `isp`, `ρ`,
`s`, whose Vellvm head is a direct call of `@g` (a declaration of `lower p`) and whose LLVM2Lean head
`b.insts[isp.length]` is `.call c'`, which `beginCall` turns into `c` at `s` (state kept), a run of
`Module.call {} m c` at `s` returning `r` at `s'` under an oracle whose `env` answers are `0`
(`oracleOf6`) gives: `r = .ret w` with `w` plain at `s'`, one `VStep6` from `x` (same callers and
log), and `MidF6R` at `isp ++ [.call c']`, `ρ.push w`, `s'`, at the same `μ`, on a segment with the
same `s0`, `dt` and function. `PutsArgv6` is `callPuts6`'s `hargv` (unused by `putchar`). -/
def SiteCore6 (g : String) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (genv : rmap dvalue) (o : Orc),
    CorrWith ws (Equiv.Corr.lower p) m → Equiv.Fragment.InF6 p → RunHypF6 p →
    Equiv.Whole.PutsStrF6.PutsArgv6 p F → (∀ n, o.env n = 0) →
    ∀ (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (lb : Label) (isp : List Inst) (ρ : Env)
      (s : St) (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd)
      (rest' : code dtyp) (c' : Call) (c : CallTarget) (l : List Event) (r : Ret) (s' : St),
      MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv lb isp ρ s μ x cv cl →
      x.top.code =
        ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm g))) args anns obs), md) :: rest' →
      Equiv.FragX.nm g ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) →
      (∃ b, cl.fn.blocks[lb]? = some b ∧ b.insts[isp.length]? = some (.call c')) →
      (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c' : M (CallTarget ⊕ Val)).run o s) =
        .ret [] (.ok (.inl c), s) →
      (haveI : Who := Who.main; Module.call {} m c).run o s = .ret l (.ok r, s') →
      ∃ (w : Val) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s' w) ∧
        VStep6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ x'.log = x.log ∧
        cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
        MidF6R p ws m F genv o Rq6 AddrAgreeNoArgv lb (isp ++ [.call c']) (ρ.push w) s' μ x' cv' cl'

/-! ## The `putchar` site, pinned -/

section Putchar
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.CallStepF6 (CallPuts6 CallPutchar6)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6 LiveF6 LocalsLiveF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6Lib R_F6R LibStep6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Bridge (TyRel ValRel)
open Equiv.Sim.CallF3 (PlainVS)
open Equiv.Sim.InstrF4Mem (EvalsTo)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Whole.CallLibF6

/-- **`putchar(x)` at pinned witnesses** (`CallLibF6.callPutchar6_rq`'s proof at the caller's
`MidBlockF6At … lb isp ρ s`): `SiteCore6 "putchar"`. The `ExcusedL4` alternative is gone (the
oracle's `env` answers are `0`), the poison alternative (`CallUb4`) is refuted by the `.ok` run
(`L.putchar_call_poison`), and `beginCall_decl` identifies `c` with the call that the step runs. -/
theorem putcharSite_core6 : SiteCore6 "putchar" := by
  intro p ws m F genv o hC hp _hRH _hargv h0 μ x cv cl lb isp ρ s id dt args anns obs md rest' c' cT lR rR
    sR hMR hcode hf hhd hbc hrunL
  open Equiv.Whole.RelF4 Equiv.Sim.Instr in
  letI : Who := Who.main
  obtain ⟨hS, d, w, hH, hG, hGLog, hLib, hM, hos, hRx⟩ := hMR
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG, hUO, hTr⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest' :=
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
  -- the pinned LLVM2Lean head is the related call
  obtain ⟨b', hb', hi'⟩ := hhd
  rw [hb] at hb'
  cases hb'
  rw [hins] at hi'
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at hi'
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  injection hi' with hcc'
  subst hcc'
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := hcb_of_inF6 hp hR hdm
  have hRq6 : Rq6 x = [] := rq6_putchar hcode
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  -- the callee is the declaration `putchar`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "putchar" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
      have hdef : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      exact decl_not_def6 hp hf hdef
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "putchar") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "putchar" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .putchar := by rw [hname]; rfl
  have hbi : dc.builtin? = some .putchar := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.putchar.ty := hrel.ty_eq hpin
  have hdok := declOkD_of_inF6 hp vd hvdm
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
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hFa := hparts.argsOk
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun pr => pr.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hpo : ∀ pr ∈ args, Equiv.Corr.opdPtrOkD pr.1 = true := by
    intro pr hpr
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pr, hpr, rfl⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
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
  -- the single `i32` argument
  have hpars : c.args.map (·.ty) = [.int 32] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .int 32 := by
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
  -- the argument (`arg_sim6`: a non-pointer F5 atom, no `LocalsLive4` needed)
  rw [ha0] at hARm
  obtain ⟨hT0', hO0⟩ := argsRel_single hARm
  have hF0 : Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) p0.1 = true := by
    have h := List.all_eq_true.1 hFa p0 (List.mem_singleton_self _)
    simp only [Bool.and_eq_true] at h
    exact h.1
  obtain ⟨dv0, w0, hv0, hev0, hV0, hpl0⟩ := arg_sim6 (o := o) (genv := globals st) hE.toEnvRel hT0' hO0 hF0
    (hpo p0 (List.mem_singleton_self _)) (hc a0 (by rw [ha0]; exact List.mem_singleton_self _))
    (fun h => by rw [h, ha0t] at hT0'; cases hT0')
  have hT0 := hT0'
  rw [ha0t] at hT0
  have hvs : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
      some [dv0] := by simp [hv0]
  -- (tail-hide): a `tail` call is only in a function without `alloca`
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
  have hev : ∀ pr ∈ [a0].zip [w0],
      (pr.1.val.eval ρ : M Val).run o s = .ret [] (.ok pr.2, s) ∧ LibCallL4.PlainVAt o s pr.2 := by
    intro pr hpr
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hpr
    subst hpr
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨hcb, htfe ht⟩) rfl hev
  -- `beginCall` turns the head call into `⟨.decl dI, [w0], …⟩` (`LibCallL4.beginCall_decl`)
  have hbd := LibCallL4.beginCall_decl (cfg := {}) (m := m) (o := o) (caller := cl.fn) (ρ := ρ)
    (tk := ctk) (cc := none) hdI hfty hva hat hpaB hraE hplain.returnsTwice rfl hev
  rw [hbd] at hbc
  cases hbc
  -- Vellvm: `putchar`'s library entry, bound at `fv`
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar"),
      Vellvm.Semantics.Libraries.putchar_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions (Equiv.Corr.lower p).m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton.2 (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- LLVM2Lean: `putchar`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "putchar") = none := by
    decide +kernel
  -- the argument is an `i32` or `poison` (`i32_inv`; an integer of another width, `putchar_body`'s
  -- `isFalse` UB branch, is excluded by `TyRel`)
  rcases i32_inv hT0 hV0 with ⟨x32, rfl, rfl⟩ | ⟨rfl, rfl⟩
  rotate_left
  · -- putchar-poison: LLVM2Lean's `Libc.prelude` raises UB at a poison argument
    -- (`L.putchar_call_poison`), which the `.ok` run excludes
    exfalso
    rw [Equiv.Whole.LibIOF4.L.putchar_call_poison m dI dc _ {} o s hdI hbi hpaE] at hrunL
    cases hrunL
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    Equiv.Whole.LibIOPlainF4.putchar_call m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK ((mayRunThreads_F6 hC hp)) hos
  rw [hs'] at hrunL
  injection hrunL with hlR hpR
  injection hpR with hokR hsR
  subst hsR
  injection hokR with hrR
  subst hrR
  -- Vellvm: the call instruction up to its call event, `putchar`'s output, and the call's write
  have hdvs : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
      some [DVALUE_Base (DVALUE_I 32 x32)] := hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)])) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 st
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    putchar_call_tick5 m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s s' _ _ h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK ((mayRunThreads_F6 hC hp)) hos hs'
  -- F5's run machine: the `putchar` call as one `LibCallStep.io` at a library head
  have hstep : VStep6 (Equiv.Corr.lower p) F x ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩ := by
    have hLH : GlueF4.LibHeadOK (Equiv.Corr.lower p) x := GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_putchar hf)
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))] (Equiv.Sim.Call.callPost id dt anns md) _
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inr rfl), hLH⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 xst)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  have htr' : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩
      (FVM.HasTicks.tick s' .int) := by
    have h1 := Equiv.Whole.F6.oracleFrom6_step hTr hstep
    rw [hRq6] at h1
    rw [htick]; simpa using h1
  let wR : Val := .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))
  let cv' : SegV := { cv with seg := kV (.inr v8), st := st }
  let runR : (CallTarget → M LLVM2Lean.IR.Ret) → FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St) :=
    fun X => Classical.choose (hLc X) (.ret wR) s'
  let cl' : SegL := { cl with run := runR, fuel := Equiv.Whole.RelF1.nCalls rest' }
  refine ⟨wR, ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    cv', cl', rfl, Equiv.Sim.CallF3.plainVS_of_plainV hpw, hstep, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · -- the resumed pair: `R_F5` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "putchar") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    -- the call keeps the OS state: the module makes no system call (`CallLibF6.noOsCalls_F6`, C2)
    have hos' : s'.os.started = false :=
      Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m (noOsCalls_F6 hC hp) _) hs' hos
    refine ⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, ?_,
      hos', Equiv.Whole.F6Mutations.Reach6.steps hRx (.step hstep (.refl _))⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    refine ⟨b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := Equiv.Whole.WildPairsF6.EnvRel6.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel6_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF6_resume_same (v := v8) hInv.1 ?_ rfl rfl rfl rfl (by rw [hpst]; cases id <;> rfl)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm']; exact hInv.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨⟨hac' ▸ hActs.1.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.1.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
          hActs.2.of_acts_eq hac'⟩,
        ?_, by rw [hm']; exact hCG,
        fun x2 hx2 => by
          cases hx2
          rw [hm']
          exact Equiv.Whole.RelF6Unnamed.UnnamedOk6.of_genv (hUO x rfl) (by rw [hpst]; cases id <;> rfl),
        htr'⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- putchar-roots: closed by `rootsF4_push_nonptr` (an `i8` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by simp only [wR] at h; cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, ite_true, v8]
          · simp only [h, ite_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- putchar-loglocals: `LocalsInLogG`/`MemInLogG` after `putchar` (the new local is an
        -- `i8`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu


end Putchar

/-- The `puts`/`putchar` arm of `RetF6OfCallDecl`. -/
def DeclResumeArmPuts : Prop := DeclResumeArm fun b => b = .puts ∨ b = .putchar

/-! ## The arm from the two site cores -/

theorem name_puts' {dc : Decl} (h : dc.builtin? = some .puts) : dc.name = "puts" := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin h
  unfold Libc.Fn.ofName? at h1
  split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)

theorem name_putchar' {dc : Decl} (h : dc.builtin? = some .putchar) : dc.name = "putchar" := by
  have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin h
  unfold Libc.Fn.ofName? at h1
  split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)

/-- **`DeclResumeArm` at one declared built-in, from its pinned site core**: `DeclResumeArm`'s
premises at a declaration `dc` named `g` give `SiteCore6 g`'s: the oracle `oracleOf6` answers `0`
at `env`; `CorrWith`, `InF6` and `RunHypF6` are `ChainCtx`'s; `PutsArgv6` is
`GlueF6Argv.putsArgv6_of_F6` (`EntrySealedP` from `InF6` and `CorrP`, `NoWildAccess` from
`RunHypF6`); the Vellvm head is the related call (`CodeRel.cons`, `InstRel.call`, `CallRel`,
`CalleeRel.external` at `dc`) of `@g`, which `CorrWith.decls` puts in `declNamesD`; and the
LLVM2Lean head is `headInst`'s. The site's one `VStep6` at the same `μ` and log is `VSteps6`,
`μ.Le μ` and `LogExt.refl`. -/
theorem declResume_of_site {g : String} (hsite : SiteCore6 g) :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d → m.decls[d]? = some dc →
      dc.name = g → cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run (oracleOf6 p m "todo") s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret l (.ok r, s') →
      ∃ (w : Val) (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := oracleOf6 p m "todo") s' w) ∧ μ.Le μ' ∧
        VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ LogExt x.log x'.log ∧
        cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
        MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk (isp ++ [.call c'])
          (fc.env.push w) s' μ' x' cv' cl' := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx _hc hdc hname hfn hlen
    hhead hcal hbc hMid hrun
  obtain ⟨hCW, hp, hrh, -, -, -⟩ := hCtx
  have hcP : Equiv.Corr.CorrP p m := hSet.1.2.1
  have h0 : ∀ n, (oracleOf6 p m "todo").env n = 0 := by
    intro n; unfold oracleOf6; split <;> rfl
  have hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F :=
    Equiv.Whole.GlueF6Argv.putsArgv6_of_F6 hCW hp
      (Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hcP) hrh.2.2.2.1
  have hMid' := hMid
  obtain ⟨-, dd, ww, hH, -, -, -, hMB, -⟩ := hMid'
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, -, -, -, -, -, -,
    -, -, -, -, -, hpos, -⟩ := hMB
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL : b.insts[isp.length]? = some (.call c') := by
    rw [hlen]; simpa [headInst, hf, hb] using hhead
  have hiL' := hiL
  rw [hins] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  cases hI with
  | op h => cases h
  | call hCl =>
  rename_i dt fe args anns obs
  obtain ⟨s0', hf0, -, hCe, -⟩ := hCl
  rw [hcal] at hCe
  cases hCe with
  | external hd' hnm =>
  rw [hdc] at hd'
  cases hd'
  subst hf0
  have hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm g))) args anns obs), md) :: c0 := by
    rw [← hname, ← hnm] at *
    exact hcx
  have hdecl : Equiv.FragX.nm g ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) := by
    have hm : dc ∈ m.decls.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hdc
    obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hCW.decls hm
    refine List.mem_map.2 ⟨vd, (List.mem_filter.1 hvd).1, ?_⟩
    rw [hr.1, hname]; rfl
  obtain ⟨w, x', cv', cl', hr, hPV, hstep, hcal', hlog, h1, h2, h3, h4, hM'⟩ :=
    hsite p ws m F genv (oracleOf6 p m "todo") hCW hp hrh hargv h0 μ x cv cl fc.blk isp fc.env s0
      id dt args anns obs md c0 c' c l r s' hMid hcode hdecl ⟨b, hb, hiL⟩ hbc hrun
  exact ⟨w, μ, x', cv', cl', hr, hPV, Equiv.Bridge.MemMap.Le.refl μ, .step hstep (.refl _), hcal',
    by rw [hlog]; exact LogExt.refl _, h1, h2, h3, h4, hM'⟩

/-- **The `puts`/`putchar` arm, from the `puts` site core** (`putsSite_core6`): `declResume_of_site`
at `putcharSite_core6` and at `hPuts`, split by the built-in's name. -/
theorem declResumeArm_puts_of (hPuts : SiteCore6 "puts") : DeclResumeArmPuts := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc hB
  obtain ⟨b0, hb0, rfl | rfl⟩ := hB
  · exact declResume_of_site hPuts p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r
      hCtx hc hdc (name_puts' hb0)
  · exact declResume_of_site putcharSite_core6 p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl
      isp s0 s' l r hCtx hc hdc (name_putchar' hb0)

end Equiv.Whole.ArgvStrEq
