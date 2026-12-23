import Equiv.Whole.ArgvStrChainRetProof
import Equiv.Whole.ArgvStrAvoidResume
import Equiv.Whole.ArgvStrAvoidResumeShape
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.UBFreeOracleIndepBResume

/-!
# Case 5, the `decl` arm: `retResumeDecl`

`RetResumeDecl` (ArgvStrChainRetArms): a declaration (a library call) returned `.ret w` into the
suspended caller `fc` (`lk = decl c s0 sv sl dt fc`). `RetF6Decl` carries the resumed caller's
`MidF6R` at `fc.blk`, `isp ++ [.call c']`, `fc.env.push w`, `s`, at `μ` and `x`; `CallerF6`'s `decl`
arm gives `fr = fc`, `VSteps6 xc x` with the same callers and an extended log, and the tie of the
caller's link `lkc` at `sv`/`sl`/`dt` (`callerF6_decl_elim`).

* Vellvm: nothing moves. The answer is `μ' = μ`, `x' = x`; `ChainCtx` is unchanged.
* LLVM2Lean: one machine step `.ret (.ret w) (.fn fc :: st) → .exec (.fn (resumeFr fc w)) st` at
  the same state (`machineT_ret_decl`). `fc` is F4-shaped (`FrameF4`, `stackF4_of_reach`), so
  `releaseCopies` is `pure ()` and `callResult` is `checkAttrsAll` at empty attributes
  (`R.callResult_plain`), which returns `w` when `w` is plain (`PlainVS`). A `tail` suspension
  reveals the caller's frame (`hideFrame … false`), which changes nothing when the top frame owns no
  block (`TopFrameEmpty`; the caller has no `byval` parameter, `hA_of_inF6`).
* The head of the successor is `FrameF6At … lkc (resumeFr fc w) s`
  (`frameF6At_resume_of_retF6Decl`).

`retResumeDecl_of` proves the arm from one named fact: `DeclRetTail`
(gap b, `fc.tail = true → TopFrameEmpty s.mem`, a `ReachL` invariant, proved in
ArgvStrChainRetDeclTail). Gap a, `PlainVS s w` for the returned value, is `RetF6Decl`'s conjunct,
read off `retF6_decl_iff`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.ChainRet

open Equiv.Sim.CallF3 (PlainVS)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)

section L
variable [Who]

/-- **`fnResume` at a suspended F4-shaped frame** (`FrameF4`: not an `invoke`, a call site without
attributes or metadata, no copy charged, empty callee return and late attributes) on a plain result
`w`: the caller resumes after the call with `w` bound, at the same state. A `tail` suspension
reveals the caller's frame first, which is the identity at `TopFrameEmpty`. -/
theorem fnResume_frameF4 {o : Orc} {m : Module} {fr : FnFrame} {caller : Func} {s : St} {w : Val}
    (hf : m.funcs[fr.fn]? = some caller) (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hF4 : FrameF4 fr) (hT : fr.tail = true → TopFrameEmpty s.mem) (hw : PlainVS (o := o) s w) :
    (fnResume m fr (.ret w) : M (CallFrame ⊕ Ret)).run o s =
      .ret [] (.ok (.inl (.fn (resumeFr fr w))), s) := by
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF4
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  have hres : (callResult fr.site fr.calleeRet fr.callArgs w fr.calleeLate : M Val).run o s =
      .ret [] (.ok w, s) := by
    rw [hcr, hcl, UBFreeOracleIndepB.R.callResult_plain w hsa hsr hmd harg]
    exact hw _ false
  unfold fnResume
  rw [hcc, releaseCopies_zero, pure_bind, func?_of hf, pure_bind]
  cases htl : fr.tail with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind_ret hres, hk']
    rfl
  | true =>
    have hTE := hT htl
    simp only [↓reduceIte]
    rw [run_bind_ret (by rw [Equiv.Sim.L.run_hideFrame hbv s, CallGlue.hide_of_topFrameEmpty hTE])]
    rw [run_bind_ret hres, hk']
    rfl

end L

/-- **One machine step at a return into a suspended F4-shaped frame** (`fnResume_frameF4`). -/
theorem machineT_ret_frameF4 {m : Module} {o : Orc} {fr : FnFrame} {caller : Func}
    {st : List CallFrame} {s : St} {w : Val}
    (hf : m.funcs[fr.fn]? = some caller) (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hF4 : FrameF4 fr) (hT : fr.tail = true → TopFrameEmpty s.mem)
    (hw : haveI : Who := Who.main; PlainVS (o := o) s w) :
    machineT {} m o (.ret (.ret w) (.fn fr :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fr w)) st, s)) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_ret_cons, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.retK st) p.fst, p.snd)) <$>
    (fnResume m fr (.ret w) : M (CallFrame ⊕ Ret)).run o s = _
  rw [fnResume_frameF4 hf hbv hF4 hT hw]
  rfl

section Chain
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`RetResumeDecl`'s head from its two clauses**:
`RetF6` at the link `decl c s0 sv sl dt fc` returning `.ret w` at `s`, with the caller's link `lkc`
tied at `sv`/`sl`/`dt` (`CallerF6`'s `decl` arm), is `FrameF6At` of the resumed caller
`resumeFr fc w` at `lkc`, at the same `μ`, `x` and `s`. -/
theorem frameF6At_resume_of_retF6Decl {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {c : CallTarget} {s0 : St} {sv : FusedS} {sl : St} {dt : dtyp}
    {fc : FnFrame} {lkc : Link} {w : Val} {s : St}
    (hR : RetF6 p ws m F genv o μ x (.decl c s0 sv sl dt fc) (.ret w) s)
    (hL : ∀ (cv : SegV) (cl : SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt → LinkSeg lkc cv cl) :
    FrameF6At p ws m F genv o μ x lkc (resumeFr fc w) s := by
  obtain ⟨w', hw, -, cv', cl', isp, c', hf, hpc, hM, hv, hl, hd⟩ := retF6_decl_iff.1 hR
  cases hw
  refine ⟨cv', cl', isp ++ [.call c'], hL cv' cl' hv hl hd, hf, by simp [resumeFr, hpc], ?_⟩
  exact hM

/-- In the setting, no defined function has a `byval` parameter (`hA_of_inF6`, as
`byvalFree_of_avCtx`). -/
theorem byvalFree_of_chainSetting {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {f : FnId}
    {fn : Func} {l : List Event} {s1 : St} (hS : ChainSetting p ws m F genv f fn l s1)
    {g : FnId} {gfn : Func} (hg : m.funcs[g]? = some gfn) :
    gfn.paramAttrs.all (·.byval.isNone) = true := by
  obtain ⟨⟨hp, -⟩, hCW, -⟩ := hS
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨-, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d (List.mem_of_getElem? hd)
  have h := hR.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h ⊢
  intro a ha
  have h' := h a ha
  simp only [decide_eq_true_eq] at h'
  subst h'; rfl

/-- **Gap (b)**: a declaration returning into a `tail` suspension leaves no block in the top frame.
Proved by a `ReachL` invariant (`declRetTail`: a suspended frame's `tail` is its `call` instruction's, then
`tail_ok3`/`hasAllocaL_le` at the resumed `MidF6R`'s `CodeRel` and `FramesF3`'s last conjunct). -/
def DeclRetTail : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ (μ : MemMap) (x : VPos) (c : CallTarget) (s0 : St) (sv : FusedS) (sl : St) (dt : dtyp)
      (fc : FnFrame) (r : Ret) (st : List CallFrame) (s : St),
      ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") (.ret r (.fn fc :: st), s) →
      RetF6 p ws m F genv (oracleOf6 p m "todo") μ x (.decl c s0 sv sl dt fc) r s →
      fc.tail = true → TopFrameEmpty s.mem

/-- **Case 5, the `decl` arm**, from gap (b) (`DeclRetTail`); the returned value is plain by
`RetF6Decl`'s `PlainVS` conjunct (gap a). -/
theorem retResumeDecl_of (hTail : DeclRetTail) : RetResumeDecl := by
  intro p ws m F genv f fn l s1 hS μ x xc lk lkc r fr st s y' l' hK hR hctx hret hc _hAF hT
  obtain ⟨c, s0, sv, sl, dt, fc, rfl⟩ := hK
  obtain ⟨rfl, hxcx, hcl, hlog, hL⟩ := callerF6_decl_elim hc
  have hTE := hTail p ws m F genv f fn l s1 hS μ x c s0 sv sl dt fr r st s hR hret
  obtain ⟨w, rfl, hw, cv', cl', isp, c', hf, hpc, hMid, hv, hl, hd⟩ := retF6_decl_iff.1 hret
  -- the suspended caller is F4-shaped
  have hF4 : FrameF4 fr := by
    have h := stackF4_of_reach (shapeCtx_of_strShape strShape_reach hS.1) hR
    exact h _ List.mem_cons_self
  obtain ⟨-, d0, w0, hH, -⟩ := hMid
  have hfn : m.funcs[fr.fn]? = some cl'.fn := by rw [← hf]; exact hH.1
  have hstepL := machineT_ret_frameF4 (st := st) hfn (byvalFree_of_chainSetting hS hfn) hF4 hTE hw
  rw [hstepL] at hT
  simp only [T.ret.injEq, Sum.inl.injEq] at hT
  obtain ⟨-, rfl⟩ := hT
  exact ⟨μ, x, MemMap.Le.refl μ, hxcx, hcl, hlog, hctx,
    frameF6At_resume_of_retF6Decl hret hL⟩

-- Gap (b) is proved in ArgvStrChainRetDeclTail (`declRetTail`), which also states
-- `retResumeDecl` and `retResumeF6 := retResumeF6_of_arms retResumeFn retResumeDecl`.

end Chain

end Equiv.Whole.ArgvStrEq.ChainRet
