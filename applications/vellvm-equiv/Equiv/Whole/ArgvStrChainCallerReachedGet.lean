import Equiv.Whole.ArgvStrSimTopPcoExamples
import Equiv.Whole.ArgvStrChainInstExamples
import Equiv.Whole.ArgvStrChainCallerExamples
import Equiv.Ops.InitModuleNoOom
import Equiv.Whole.ArgvStrChainRetDeclTail
import Equiv.Whole.ArgvStrChainPinDeclFreePin
import Equiv.Whole.RunHypPcoF6Main

/-!
# A reached `CallerF6` at `@get`

The second rule-6 instance of `CallerF6`'s `fn` arm (ArgvStrChain),
after `ArgvStrChainCallerReached.dp_callerF6_reached` (first call of `deep_ptr_slots.ll`'s `@main`).
Here the caller is suspended at its **second** call, after an earlier callee has returned into it.

The program is `docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll`: `@main(i32 %argc, ptr %argv)`
(L function 2) stores `argc` into `%x`, calls `@put(ptr %slot, ptr %x)` (function 0, at `pc = 3`)
and then `%v = call i32 @get(ptr %slot)` (function 1, at `pc = 4`), and returns `%v`.

**Instance at the real oracle** (`pco_callerF6_call`). It is universal: at `oracleOf6 pcoP pcoM
"todo"`, every reached configuration `.call t (.fn fr :: st)` with a defined callee (`t.code = .fn
g`) has, at its `ChainF6` witnesses `μ x`, a link `.fn st1 s1' dt'` with `CallF6` at `t`, and
`CallerF6 … μ x xc (.fn st1 s1' dt') lkc fr` for the suspended caller `fr`, whose frame is
`CallSuspPin` at a call `c`. The proof reads it off `chainF6_pco`: the
`call` arm of `ChainAt` gives `StackF6 … (.fn fr :: st)`, whose only constructor there is
`StackF6.caller`. `CallF6`'s `fn` arm forces the top link to be `.fn …` (`LinkSeg` is `False` at a
`decl` link), and `CallerAt` is `False` at `.base`, so the caller is in `CallerF6`'s `fn` arm. The
setting is `ChainSetting pcoP …`, from `StrCtx pcoP` (`strCtx_pco`, as
`ArgvStrSimAsmExamples.strCtx_mainargs`) and `chainSetting_of_strCtx`.

**Hypotheses**: `pco_callerF6_call` keeps only `RunHypF6 pcoP`.
`chainF6_pco` does not take `ChainRet.RetResumeF6` and `RetF6OfCallDecl` as
premises, so they are not binders here either. `pco_callerF6_call_of_run` is the
same statement, and `pco_callerF6_call_uncond` also discharges
`RunHypF6 pcoP` with `RunHypPcoF6.runHypF6_pco`: it has no
premise.

**The `@get` configuration is reached** (`pco_get_reached`), at the stand-in oracle `oP` of
`oracleOf6`'s shape (`ArgvStrChainExamples.oP`, the pattern of `chainF6_pco_cut`): the run's 11th
configuration is `.call t (.fn fr :: st)` with `t.code = .fn 1` (`@get`), `fr.pc = 4`, after the
return from `@put`, and `fr` is `CallSuspPin oP pcoM fr fr.site`
(`ArgvStrChainCallerExamples.pco_callSuspPin`).

**Mutations.**
* `pco_not_callerF6_next` (statement level, at `oracleOf6`, every reached call): the caller frame
  moved to `pc + 1` is `CallerF6` at no `xc`, `lkc`, because `pcoM` has no two consecutive
  instructions that are the same call (`noRepeatCallB`), and `CallSuspPin`'s pin reads the call at
  `fr.pc` and its site. At `@put`'s frame the next instruction is `@get`'s call
  (`ArgvStrChainCallerExamples.pco_pc_succ_not_pin`).
* In `pco_get_reached` (at `oP`): `@get`'s suspended frame moved back to `pc - 1 = 3` sits at
  `@put`'s call, a call, but not the frame's site, so it is `CallSuspPin` at no call.

**Owed**: the existence of the `@get` configuration at `oracleOf6 pcoP pcoM "todo"`
itself. Here `oracleOf6` agrees with `oP` on this run; with it the `oP` witness transfers.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainCallerReachedGet

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (oracleOf6 RunHypF6)
open Equiv.Whole.ArgvStrChainExamples (pcoM oP runG)
open Equiv.Whole.ArgvStrSimTopPcoExamples (pcoP inF6_pco)
open Equiv.Whole.ArgvStrChainCallerExamples (callSuspPin_site offSiteB not_pin_of_offSite
  pco_callSuspPin reach_of_runG)
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The two `ptr_callee_out.ll` modules are the same. -/
theorem pcoM_eq : Equiv.Whole.ArgvStrSimTopPcoExamples.pcoM = pcoM := rfl

theorem corrP_pco : Equiv.Corr.CorrP pcoP pcoM := pcoM_eq ▸ Equiv.Whole.ArgvStrSimTopPcoExamples.corrP_pco

theorem mainIdx_pco : Equiv.Whole.mainIdx pcoM = some 2 :=
  pcoM_eq ▸ Equiv.Whole.ArgvStrSimTopPcoExamples.mainIdx_pco

theorem fn_pco : ∃ fn, pcoM.funcs[2]? = some fn ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ :=
  pcoM_eq ▸ Equiv.Whole.ArgvStrSimTopPcoExamples.fn_pco

/-- `initModule pcoM` returns at every oracle (no globals, no kernels). -/
theorem init_pco_any (o : Orc) :
    ∃ s1, (letI : Who := Who.main; (IR.initModule pcoM : M Unit)).run o St.init =
      .ret [] (.ok (), s1) :=
  have hg : pcoM.globals.toList = [] := by decide +kernel
  Equiv.Ops.InitModuleNoOom.initModule_ret (by decide +kernel) (by simp [hg]) (by simp [hg])
    (by simp [hg]) (by decide +kernel) o

/-- **`StrCtx` at `ptr_callee_out.ll`**, from `RunHypF6 pcoP`. -/
theorem strCtx_pco (hrun : RunHypF6 pcoP) : ∃ fn l s1, StrCtx pcoP pcoM 2 fn l s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_pco
  obtain ⟨s1, hi⟩ := init_pco_any (oracleOf6 pcoP pcoM "todo")
  exact ⟨fn, [], s1, inF6_pco, corrP_pco, hrun, mainIdx_pco, hf, hty, hi⟩

/-- **`ChainSetting` at `ptr_callee_out.ll`**, from `RunHypF6 pcoP`. -/
theorem chainSetting_pco (hrun : RunHypF6 pcoP) :
    ∃ ws F genv fn l s1, ChainSetting pcoP ws pcoM F genv 2 fn l s1 := by
  obtain ⟨fn, l, s1, hS⟩ := strCtx_pco hrun
  obtain ⟨ws, hC⟩ := corrP_pco.1
  obtain ⟨F, genv, hSet⟩ := chainSetting_of_strCtx hS hC
  exact ⟨ws, F, genv, fn, l, s1, hSet⟩

/-! ## No call follows the same call -/

/-- No block of `m` has the same call at two consecutive positions. -/
def noRepeatCallB (m : Module) : Bool :=
  m.funcs.all fun fn => fn.blocks.all fun b =>
    (List.range b.insts.length).all fun i => match b.insts[i]?, b.insts[i + 1]? with
      | some (.call c), some (.call c') => decide (c ≠ c')
      | _, _ => true

theorem noRepeat_of {m : Module} (h : noRepeatCallB m = true) {f : FnId} {caller : Func}
    {l : Label} {b : Block} {i : Nat} {c : Call} (hf : m.funcs[f]? = some caller)
    (hb : caller.blocks[l]? = some b) (hi : b.insts[i]? = some (.call c)) :
    b.insts[i + 1]? ≠ some (.call c) := by
  intro hi'
  obtain ⟨hf1, hf2⟩ := Array.getElem?_eq_some_iff.1 hf
  obtain ⟨hb1, hb2⟩ := Array.getElem?_eq_some_iff.1 hb
  have h1 := Array.all_eq_true.1 h f hf1
  simp only [hf2] at h1
  have h2 := Array.all_eq_true.1 h1 l hb1
  simp only [hb2] at h2
  have h3 := List.all_eq_true.1 h2 i (List.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1)
  simp [hi, hi'] at h3

theorem noRepeat_pco : noRepeatCallB pcoM = true := by decide +kernel

/-- **A pinned frame moved one instruction on is pinned at no call**, in `pcoM`. -/
theorem pco_not_pin_next [Who] {o : Orc} {fr : FnFrame} {c : Call} (h : CallSuspPin o pcoM fr c) :
    ∀ c', ¬ CallSuspPin o pcoM { fr with pc := fr.pc + 1 } c' := by
  intro c' h'
  have hs := callSuspPin_site h
  have hs' := callSuspPin_site h'
  obtain ⟨caller, b, hf, hb, hi⟩ := h.inst
  obtain ⟨caller', b', hf', hb', hi'⟩ := h'.inst
  simp only at hf' hb' hi' hs'
  rw [hf] at hf'; cases hf'
  rw [hb] at hb'; cases hb'
  rw [← hs', hs] at hi'
  exact noRepeat_of noRepeat_pco hf hb hi hi'

/-- **The `CallerF6` mutation** at a function link: the caller frame moved one instruction on is
the suspended caller at no `xc`, `lkc` (`CallerAt`'s `fn` arm needs `CallSuspPin` at `fr.pc`). -/
theorem pco_not_callerF6_next {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation}
    {genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue} {o : Orc}
    {μ : Equiv.Bridge.MemMap} {x : Equiv.Whole.RunHypF3.VPos} {st1 : FusedS} {s1 : St}
    {dt' : Vellvm.Syntax.DynamicTypes.dtyp} {fr : FnFrame} {c : Call}
    (h : haveI : Who := Who.main; CallSuspPin o pcoM fr c) :
    ∀ xc lkc, ¬ CallerF6 p ws pcoM F genv o μ x xc (.fn st1 s1 dt') lkc { fr with pc := fr.pc + 1 } := by
  letI : Who := Who.main
  rintro xc lkc ⟨-, -, -, -, -, -, -, -, -, -, -, c', -, -, -, -, -, hS, -⟩
  exact pco_not_pin_next h c' hS

/-! ## The instance at `oracleOf6` -/

/-- **A reached `CallerF6` at every defined call of `ptr_callee_out.ll`** (in particular `@get`'s,
the caller's second call): at `oracleOf6 pcoP pcoM "todo"`, in a `ChainSetting`, every reached
`.call t (.fn fr :: st)` with `t.code = .fn g` has `CallF6` at a function link `.fn st1 s1' dt'`,
and the suspended `fr` is `CallerF6` there (its `fn` arm, with `CallSuspPin` at a call `c`), while
`fr` moved to `pc + 1` is `CallerF6` at no `xc`, `lkc`. -/
theorem pco_callerF6_call (hrun : RunHypF6 pcoP) :
    ∃ ws F genv fn l s1, ChainSetting pcoP ws pcoM F genv 2 fn l s1 ∧
      ∀ (t : CallTarget) (fr : FnFrame) (st : List CallFrame) (s : St) (g : FnId),
        ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 pcoP pcoM "todo") (.call t (.fn fr :: st), s) →
        t.code = .fn g →
        ∃ (μ : Equiv.Bridge.MemMap) (x xc : Equiv.Whole.RunHypF3.VPos) (st1 : FusedS) (s1' : St)
          (dt' : Vellvm.Syntax.DynamicTypes.dtyp) (lkc : Link) (c : Call),
          CallF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x (.fn st1 s1' dt') t s ∧
          CallerF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x xc (.fn st1 s1' dt') lkc fr ∧
          (haveI : Who := Who.main; CallSuspPin (oracleOf6 pcoP pcoM "todo") pcoM fr c) ∧
          ∀ xc' lkc', ¬ CallerF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x xc'
            (.fn st1 s1' dt') lkc' { fr with pc := fr.pc + 1 } := by
  obtain ⟨ws, F, genv, fn, l, s1, hSet⟩ := chainSetting_pco hrun
  refine ⟨ws, F, genv, fn, l, s1, hSet, ?_⟩
  intro t fr st s g hy hg
  obtain ⟨μ, x, lk, -, hCF, hSt⟩ :=
    Equiv.Whole.ArgvStrChainInstExamples.chainF6_pco pcoP ws F genv fn l s1 hSet _ hy
  obtain ⟨-, -, -, -, -, -, -, cv, cl, hLS, -⟩ := (callF6_fn_iff hg).1 hCF
  cases hSt with
  | @caller _ xc _ lkc _ _ hCl _ =>
    cases lk with
    | base => simp [CallerF6, CallerAt] at hCl
    | decl => exact hLS.elim
    | fn st1 s1' dt' =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, c, _, _, _, _, _, hPin, _⟩ := id hCl
      exact ⟨μ, x, xc, st1, s1', dt', lkc, c, hCF, hCl, hPin,
        fun _ _ => pco_not_callerF6_next hPin _ _⟩

/-- The statement of **`pco_callerF6_call`**: `ChainRet.RetResumeF6` and
`RetF6OfCallDecl` are not premises; `RunHypF6 pcoP` is the one premise. -/
theorem pco_callerF6_call_of_run (hrun : RunHypF6 pcoP) :
    ∃ ws F genv fn l s1, ChainSetting pcoP ws pcoM F genv 2 fn l s1 ∧
      ∀ (t : CallTarget) (fr : FnFrame) (st : List CallFrame) (s : St) (g : FnId),
        ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 pcoP pcoM "todo") (.call t (.fn fr :: st), s) →
        t.code = .fn g →
        ∃ (μ : Equiv.Bridge.MemMap) (x xc : Equiv.Whole.RunHypF3.VPos) (st1 : FusedS) (s1' : St)
          (dt' : Vellvm.Syntax.DynamicTypes.dtyp) (lkc : Link) (c : Call),
          CallF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x (.fn st1 s1' dt') t s ∧
          CallerF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x xc (.fn st1 s1' dt') lkc fr ∧
          (haveI : Who := Who.main; CallSuspPin (oracleOf6 pcoP pcoM "todo") pcoM fr c) ∧
          ∀ xc' lkc', ¬ CallerF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x xc'
            (.fn st1 s1' dt') lkc' { fr with pc := fr.pc + 1 } :=
  pco_callerF6_call hrun

/-- `RunHypF6 pcoP` (`RunHypPcoF6.runHypF6_pco`), at this file's
`pcoP`: both are `vellvm_ast%` of the same `.v.ast` file, so they agree definitionally. -/
theorem runHypF6_pco : RunHypF6 pcoP := Equiv.Whole.RunHypPcoF6.runHypF6_pco

/-- **`pco_callerF6_call`, unconditional**: `pco_callerF6_call_of_run` at `runHypF6_pco`. -/
theorem pco_callerF6_call_uncond :
    ∃ ws F genv fn l s1, ChainSetting pcoP ws pcoM F genv 2 fn l s1 ∧
      ∀ (t : CallTarget) (fr : FnFrame) (st : List CallFrame) (s : St) (g : FnId),
        ReachL pcoM 2 (argcArgsL "todo") (oracleOf6 pcoP pcoM "todo") (.call t (.fn fr :: st), s) →
        t.code = .fn g →
        ∃ (μ : Equiv.Bridge.MemMap) (x xc : Equiv.Whole.RunHypF3.VPos) (st1 : FusedS) (s1' : St)
          (dt' : Vellvm.Syntax.DynamicTypes.dtyp) (lkc : Link) (c : Call),
          CallF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x (.fn st1 s1' dt') t s ∧
          CallerF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x xc (.fn st1 s1' dt') lkc fr ∧
          (haveI : Who := Who.main; CallSuspPin (oracleOf6 pcoP pcoM "todo") pcoM fr c) ∧
          ∀ xc' lkc', ¬ CallerF6 pcoP ws pcoM F genv (oracleOf6 pcoP pcoM "todo") μ x xc'
            (.fn st1 s1' dt') lkc' { fr with pc := fr.pc + 1 } :=
  pco_callerF6_call_of_run runHypF6_pco

/-! ## The `@get` configuration is reached (at `oP`) -/

/-- The run's 11th configuration: `@get`'s pending call above `@main`'s suspended frame. -/
def at10 : Option MCfg := (runG pcoM 2 "todo" oP 40)[10]?

/-- `at10` is `.call t (.fn fr :: _)` with `t.code = .fn 1`, `fr.pc = 4`, and `fr` moved back to
`pc - 1` sits at a call (`@put`'s) other than its site. -/
def at10B : Bool :=
  match at10 with
  | some (.call t (.fn fr :: _), _) =>
    decide (t.code = .fn 1) && fr.pc == 4 && offSiteB pcoM { fr with pc := fr.pc - 1 } &&
      (match pcoM.funcs[fr.fn]?.bind (·.blocks[fr.blk]?) |>.bind (·.insts[fr.pc - 1]?) with
       | some (.call _) => true
       | _ => false)
  | _ => false

theorem at10B_true : at10B = true := by decide +kernel

/-- **`@get`'s call is reached** (at `oP`), after `@put` returned: the configuration is
`.call t (.fn fr :: st)` with `t.code = .fn 1`, the caller frame at `pc = 4` is `CallSuspPin` at its
site, and (**mutation**) the frame moved back to `pc - 1`, onto `@put`'s call, is pinned at no
call. -/
theorem pco_get_reached [Who] : ∃ t fr st s,
    ReachL pcoM 2 (argcArgsL "todo") oP (.call t (.fn fr :: st), s) ∧ t.code = .fn 1 ∧ fr.pc = 4 ∧
    CallSuspPin oP pcoM fr fr.site ∧
    (∃ caller b c', pcoM.funcs[fr.fn]? = some caller ∧ caller.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc - 1]? = some (.call c')) ∧
    ∀ c, ¬ CallSuspPin oP pcoM { fr with pc := fr.pc - 1 } c := by
  have h := at10B_true
  unfold at10B at h
  split at h
  · rename_i t fr st s h10
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hg, hpc⟩, hoff⟩, hcall⟩ := h
    have hm : ((MState.call t (.fn fr :: st), s) : MCfg) ∈ runG pcoM 2 "todo" oP 40 :=
      List.mem_of_getElem? h10
    have hr := reach_of_runG hm
    refine ⟨t, fr, st, s, hr, hg, hpc, pco_callSuspPin _ hr fr (by simp [Equiv.Whole.ArgvStrChainCallerExamples.belowTop]), ?_,
      not_pin_of_offSite hoff⟩
    cases hf : pcoM.funcs[fr.fn]? with
    | none => simp [hf] at hcall
    | some caller =>
      cases hb : caller.blocks[fr.blk]? with
      | none => simp [hf, hb] at hcall
      | some b =>
        cases hi : b.insts[fr.pc - 1]? with
        | none => simp [hf, hb, hi] at hcall
        | some i =>
          cases i <;> simp [hf, hb, hi] at hcall
          rename_i c'
          exact ⟨caller, b, c', rfl, hb, hi⟩
  · cases h

end Equiv.Whole.ArgvStrChainCallerReachedGet
