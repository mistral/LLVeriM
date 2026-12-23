import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.ArgvStrChain
import Equiv.Sim.CallF4

/-!
# argc-drop C, case 5: a return into a suspended defined caller

The chain invariant `ChainF6` relates each ReachL function frame to an F6 block
position (`ArgvStrAccInst.MidBlockF6At` / `AtBlockF6At`). Case 5 is the machine step
`.ret r (.fn fr :: st)`: the result `r` (from whichever frame produced it, cases 3 and 6 make the
`RetF6` clause) resumes the suspended caller `fr` (`CallerF6`, made by case 4's push) by
`fnResume`, and the caller is again a running frame at the instruction after its `call`. On the
Vellvm side this is `StepF6G` clause 4's `call_sim` continuation, which gives
`MidBlockF6At μ' lb (isp ++ [iCall]) (ρ.push w) s'`.

Case 5 is exactly `.ret r (.fn fr :: st)`; `.ret r (.env e :: st)` is case 6.

## 1. The L bridge

* `fnResume_call_def`: `fnResume` at the frame `callSusp {} fr c ws false` that case 4 pushes
  (`ArgvStrEq.callSusp`, ArgvStrChainClauses), for a plain result `w`:
  the caller resumes at `pc + 1` with `w` bound, the state unchanged.
* `machineT_ret_fn`: the machine step `.ret (.ret w) (.fn (callSusp …) :: st)` to
  `.exec (.fn (resumeFr fr w)) st`.

## 2. Case 5 against `ChainF6` (`ArgvStrChain`: the link record)

`CallerF6` and `RetF6` are opaque there. A
configuration is related at `μ`, a position `x` and the top frame's link `lk`; `StackF6 μ x lk`
indexes each suspended caller by the position `xc` of its own call and its link `lkc`.
`ChainStep5` is reduced to a frame-local obligation over them:

* `machineT_ret_cons_cases`: a continuing step at `.ret r (susp :: st)` is a running frame or a
  returned frame above the same `st`.
* `RetResumeF6` (statement): from `RetF6 μ x lk r s` and `CallerF6 μ x xc lk lkc fr` at a reached,
  `accessFree` configuration `.ret r (.fn fr :: st)`, a continuing step gives some `μ' ≥ μ` and `x'`
  reached from `xc` (`VSteps6`, the same callers, `LogExt`) with `ChainCtx` and `HeadF6` of the
  successor at the caller's link `lkc` (`FrameF6At` of the resumed frame, or `RetF6` when it ends
  at once). It covers returns from a defined function (`lk = fn …`) and from a declaration
  (`lk = decl …`).
* `chainStep5_of_retResume : RetResumeF6 → (∀ p m, StackMove …) → ChainStep5`: the frames below
  `fr` (`StackF6 μ xc lkc st`) move to `(μ', x')` by `StackMove`, a named `Prop` that
  proved separately.

Proof obligation: `retResumeF6` itself, by `machineT_ret_fn` / `machineT_ret_fn_tail`
(L) and `call_sim`'s continuation (`CallResumeF6`) at `CallerF6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.ChainRet

open Equiv.Sim.CallF4 (CallF4)
open Equiv.Sim.CallF3 (PlainVS)

section L
variable [Who]

-- `callSusp` is `ArgvStrEq.callSusp` (ArgvStrChainClauses).

/-- The resumed caller: `fnResume`'s frame after a returned value `w` at a `call` instruction. -/
def resumeFr (fr : FnFrame) (w : Val) : FnFrame :=
  { fr with pc := fr.pc + 1, env := fr.env.push w, k := .inst, tail := false, site := default,
            calleeRet := {}, callArgs := [], copyCharge := 0, calleeLate := {} }

/-- **`fnResume` at a suspended direct, non-`tail` call of a defined function** (F4's `CallF4`)
on a plain result `w`: the caller resumes after the call with `w` bound, the state unchanged. -/
theorem fnResume_call_def {o : Orc} {m : Module} {fr : FnFrame} {caller : Func}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {s0 s : St} {w : Val}
    (hf : m.funcs[fr.fn]? = some caller) (hC : CallF4 (o := o) m fr.env c g fn ws s0)
    (hw : PlainVS (o := o) s w) :
    (fnResume m (callSusp {} fr c ws false) (.ret w) : M (CallFrame ⊕ Ret)).run o s =
      .ret [] (.ok (.inl (.fn (resumeFr (callSusp {} fr c ws false) w))), s) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen
  subst hce hattrs hra hmd hcc
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ {} = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [fnResume, callSusp, hch, releaseCopies_zero, func?_of hf, pure_bind,
    Bool.false_eq_true, ↓reduceIte, callResult, Equiv.Sim.L.checkReturnedArgs_plain _ _ hat,
    Equiv.Sim.L.returnedArgsBad_plain _ _ hat]
  have h1 : ({} : CalleeLate).retdBad w = false := rfl
  have h2 : ({} : CalleeLate).why? w = none := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bind_pure]
  rw [run_bind_ret (hw _ false)]
  rfl

end L

/-- **One machine step at a return into a suspended direct, non-`tail` call of a defined
function**: the caller is popped and runs again after its `call`, with `w` bound. -/
theorem machineT_ret_fn {m : Module} {o : Orc} {fr : FnFrame} {caller : Func}
    {c : Call} {g : FnId} {fn : Func} {ws : List Val} {st : List CallFrame} {s0 s : St} {w : Val}
    (hf : m.funcs[fr.fn]? = some caller)
    (hC : haveI : Who := Who.main; CallF4 (o := o) m fr.env c g fn ws s0)
    (hw : haveI : Who := Who.main; PlainVS (o := o) s w) :
    machineT {} m o (.ret (.ret w) (.fn (haveI : Who := Who.main; callSusp {} fr c ws false) :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr (haveI : Who := Who.main; callSusp {} fr c ws false) w)) st, s)) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_ret_cons, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.retK st) p.fst, p.snd)) <$>
    (fnResume m (callSusp {} fr c ws false) (.ret w) : M (CallFrame ⊕ Ret)).run o s = _
  rw [fnResume_call_def hf hC hw]
  rfl

/-! ## 3. Case 5 against `ChainF6` -/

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
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6 (MemF6 InvF6 AddrAgreeNoArgv)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A continuing machine step at a return into a suspended frame** keeps the rest of the stack:
the successor is a running frame or a returned frame, above `st`. -/
theorem machineT_ret_cons_cases {m : Module} {o : Orc} {r : Ret} {susp : CallFrame}
    {st : List CallFrame} {s : St} {l' : List Event} {y' : MCfg}
    (h : machineT {} m o (.ret r (susp :: st), s) = .ret l' (.inl y')) :
    (∃ fr' s', y' = (.exec fr' st, s')) ∨ (∃ r' s', y' = (.ret r' st, s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep at h
  simp only [mstep_ret_cons, SemM.run_map] at h
  generalize ((sem {} m).resume susp r).run o s = t at h
  cases t with
  | div d => cases h
  | ret l q =>
    obtain ⟨e, s''⟩ := q
    rw [T.map_ret, T.map_ret] at h
    cases e with
    | error _ => cases h
    | ok v =>
      cases v with
      | inl fr' => cases h; exact .inl ⟨fr', s'', rfl⟩
      | inr r' => cases h; exact .inr ⟨r', s'', rfl⟩

/-- **The head of a configuration after a resume**: a running function frame at its position and
link, or a returned frame (when `fnResume` ends the frame at once). The stack is not read. The
`False` arm is the env-frame head, which `fnResume` never produces (it returns `.inl (.fn …)` or
`.inr`), so `RetResumeF6` asks for nothing unsatisfiable there. -/
def HeadF6 (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Link) : MCfg → Prop
  | (.exec (.fn fr) _, s) => FrameF6At p ws m F genv o μ x lk fr s
  | (.ret r _, s) => RetF6 p ws m F genv o μ x lk r s
  | _ => False

/-- **Case 5's frame-local obligation**: a returned frame `r` (`RetF6` at the top position `x` and
link `lk`) resumed into a suspended caller `fr` (`CallerF6`, whose own call position is `xc` and
whose link is `lkc`) by one continuing machine step gives, at an extended `μ'` and a position `x'`
reached from `xc` with the caller's callers and an extended log, the head of the successor at the
caller's link `lkc`. The frames below `fr` are not read; `StackMove` carries them from `(μ, xc)` to
`(μ', x')`. It covers a return from a defined function (`lk = fn …`) and from a declaration
(`lk = decl …`). -/
def RetResumeF6 : Prop :=
  ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 →
    ∀ (μ : MemMap) (x xc : VPos) (lk lkc : Link) (r : Ret) (fr : FnFrame) (st : List CallFrame)
      (s : St) (y' : MCfg) (l' : List Event),
      ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") (.ret r (.fn fr :: st), s) →
      ChainCtx p ws m μ s1.mem.blocks.size →
      RetF6 p ws m F genv (oracleOf6 p m "todo") μ x lk r s →
      CallerF6 p ws m F genv (oracleOf6 p m "todo") μ x xc lk lkc fr →
      s.accessFree = true →
      machineT {} m (oracleOf6 p m "todo") (.ret r (.fn fr :: st), s) = .ret l' (.inl y') →
      ∃ (μ' : MemMap) (x' : VPos), μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F xc x' ∧
        x'.callers = xc.callers ∧ Equiv.Whole.RunHypF3.LogExt xc.log x'.log ∧
        ChainCtx p ws m μ' s1.mem.blocks.size ∧
        HeadF6 p ws m F genv (oracleOf6 p m "todo") μ' x' lkc y'

/-- **Case 5 from its frame-local obligation** and `StackMove` (`ArgvStrChainCaller.stackMove`). -/
theorem chainStep5_of_retResume (h : RetResumeF6)
    (hM : ∀ p m, StackMove p m (oracleOf6 p m "todo")) : ChainStep5 := by
  intro p ws m F genv f fn l s1 hS y y' l' hR hC _ hK hT
  obtain ⟨r, fr, st, hy⟩ := hK
  obtain ⟨y1, s⟩ := y
  simp only at hy
  subst hy
  obtain ⟨μ, x, lk, hctx, hAt⟩ := hC
  obtain ⟨hret, hstk⟩ := hAt.resolve_right (List.cons_ne_nil _ _)
  cases hstk with
  | @caller _ xc _ lkc _ _ hc hs =>
    obtain ⟨μ', x', hle, hv, hcl, hlog, hctx', hH⟩ :=
      h p ws m F genv f fn l s1 hS μ x xc lk lkc r fr st s y' l' hR hctx hret hc ‹_› hT
    have hs' := hM p m ws F genv μ μ' xc x' lkc st hs hle hv hcl hlog
    refine ⟨μ', x', lkc, hctx', ?_⟩
    rcases machineT_ret_cons_cases hT with ⟨fr', s', rfl⟩ | ⟨r', s', rfl⟩
    · cases fr' with
      | fn fr' => exact ⟨hH, hs'⟩
      | env e => exact hH.elim
    · exact .inl ⟨hH, hs'⟩

end Chain

end Equiv.Whole.ArgvStrEq.ChainRet
