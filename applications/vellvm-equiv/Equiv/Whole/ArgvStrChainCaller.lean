import Equiv.Whole.ArgvStrChain

/-!
# The suspended caller `CallerF6`: intro lemmas and `StackMove`

`ArgvStrChain` pins `CallerF6 … μ x xc lk lkc fr` as `∃ μ0 x1, μ0.Le μ ∧ VSteps6 x1 x ∧
x.callers = x1.callers ∧ LogExt x1.log x.log ∧ CallerAt … μ0 x1 xc lkc fr lk`, with `CallerAt` by the
link `lk` (`fn`: `VSteps6 xc x1`, the caller's segment at `LinkSeg lkc`, its frame pins and
`CallResumeF6` at `CallerRr`; `decl`: frame identity only; `base`: `False`). Here:

* `callerF6_fn_intro`: the `fn` arm, `x = x1` allowed (`callerF6_fn_intro_at`);
* `callerF6_decl_intro`, `callerF6_base`: the other arms;
* `callerF6_fn_elim` / `callerF6_decl_elim`: the elimination lemmas;
* `CallerF6.move`: one caller moves along `μ ≤ μ'`, `VSteps6 x x'`, same callers, `LogExt`;
* `stackMove : StackMove p m o` for every `o` (induction on `StackF6`: the top caller moves by
  `CallerF6.move`, and the frames below it are indexed by `xc`, which does not move, so they need only
  the `μ` move, by the same induction at `x = x'`); `stackMove_todo` at `oracleOf6 p m "todo"`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit)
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

/-- `VSteps6` is transitive (as `F6.VSteps6.trans` in EndsF6, which this file does not import). -/
private theorem vsteps6_trans {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {x y z : VPos} (h1 : VSteps6 q F x y) (h2 : VSteps6 q F y z) : VSteps6 q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

/-- `LinkSeg` reads only the segments' `s0` and `dt`. -/
theorem linkSeg_congr {lk : Link} {cv cv' : SegV} {cl cl' : SegL} (hv : cv'.s0 = cv.s0)
    (hl : cl'.s0 = cl.s0) (hd : cv'.dt = cv.dt) (h : LinkSeg lk cv cl) : LinkSeg lk cv' cl' := by
  cases lk with
  | base => trivial
  | fn st1 s1 dt' => exact ⟨hv.trans h.1, hl.trans h.2.1, hd.trans h.2.2⟩
  | decl => exact h.elim

section Intro
variable {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
  {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}

/-- **The `fn` arm from case 4's data**: the caller's segment `cv`/`cl` at the call `c` that
suspended `fr` (`CallSuspPin`, its frame pins), the callee's entry position `x1` reached from the
call position `xc`, and `call_sim`'s resume closure at `μ0 ≤ μ` (`callF6AtG_split`), with the top
frame moved from `x1` to `x` (same callers, extended log). -/
theorem callerF6_fn_intro {μ μ0 : MemMap} {x x1 xc : VPos} {lkc : Link} {fr : FnFrame}
    {st1 : FusedS} {s1 : St} {dt' : dtyp} {cv : SegV} {cl : SegL} {isp : List Inst} {c : Call}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hle : μ0.Le μ) (hxc : VSteps6 (Equiv.Corr.lower p) F xc x1) (hlc : LogExt xc.log x1.log)
    (hx : VSteps6 (Equiv.Corr.lower p) F x1 x) (hcl : x.callers = x1.callers)
    (hlog : LogExt x1.log x.log) (hL : LinkSeg lkc cv cl) (hf : cl.f = fr.fn)
    (hpc : isp.length = fr.pc) (hS : haveI : Who := Who.main; CallSuspPin o m fr c)
    (hR : CallResumeF6 (Equiv.Corr.lower p) F o (CallerRr p ws m F genv o fr isp c) μ0 xc x1 cv cl
      true Rq6 AddrAgreeNoArgv dt' kV st1 s1 kL) :
    CallerF6 p ws m F genv o μ x xc (.fn st1 s1 dt') lkc fr :=
  ⟨μ0, x1, hle, hx, hcl, hlog, hxc, hlc, cv, cl, isp, c, kV, kL, hL, hf, hpc, hS, hR⟩

/-- **The `fn` arm at the callee's entry itself** (`x = x1`, `μ = μ0`). -/
theorem callerF6_fn_intro_at {μ0 : MemMap} {x1 xc : VPos} {lkc : Link} {fr : FnFrame}
    {st1 : FusedS} {s1 : St} {dt' : dtyp} {cv : SegV} {cl : SegL} {isp : List Inst} {c : Call}
    {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)}
    {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
    (hxc : VSteps6 (Equiv.Corr.lower p) F xc x1) (hlc : LogExt xc.log x1.log)
    (hL : LinkSeg lkc cv cl) (hf : cl.f = fr.fn)
    (hpc : isp.length = fr.pc) (hS : haveI : Who := Who.main; CallSuspPin o m fr c)
    (hR : CallResumeF6 (Equiv.Corr.lower p) F o (CallerRr p ws m F genv o fr isp c) μ0 xc x1 cv cl
      true Rq6 AddrAgreeNoArgv dt' kV st1 s1 kL) :
    CallerF6 p ws m F genv o μ0 x1 xc (.fn st1 s1 dt') lkc fr :=
  callerF6_fn_intro (MemMap.Le.refl _) hxc hlc (.refl _) rfl (LogExt.refl _) hL hf hpc hS hR

/-- **The `decl` arm**: the suspended caller is the link's frame `fc`, the top position is the
caller's own (moved to `x`), and the caller's segments at `sv`/`sl`/`dt` meet its link `lkc`. -/
theorem callerF6_decl_intro {μ : MemMap} {x xc : VPos} {lkc : Link} {c : CallTarget} {s0 : St}
    {sv : FusedS} {sl : St} {dt : dtyp} {fc : FnFrame} {cv : SegV} {cl : SegL}
    (hx : VSteps6 (Equiv.Corr.lower p) F xc x) (hcl : x.callers = xc.callers)
    (hlog : LogExt xc.log x.log) (hv : cv.s0 = sv) (hl : cl.s0 = sl) (hd : cv.dt = dt)
    (hL : LinkSeg lkc cv cl) :
    CallerF6 p ws m F genv o μ x xc (.decl c s0 sv sl dt fc) lkc fc :=
  ⟨μ, xc, MemMap.Le.refl _, hx, hcl, hlog, rfl, rfl, fun _ _ hv' hl' hd' =>
    linkSeg_congr (hv'.trans hv.symm) (hl'.trans hl.symm) (hd'.trans hd.symm) hL⟩

/-- **No caller above the entry function.** -/
theorem callerF6_base {μ : MemMap} {x xc : VPos} {lkc : Link} {fr : FnFrame} :
    ¬ CallerF6 p ws m F genv o μ x xc .base lkc fr := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact h

/-- **Reading the `fn` arm** (case 5): the resume closure at `μ0 ≤ μ`, the top frame's moves, the
caller's segment and frame pins. -/
theorem callerF6_fn_elim {μ : MemMap} {x xc : VPos} {lkc : Link} {fr : FnFrame}
    {st1 : FusedS} {s1 : St} {dt' : dtyp}
    (h : CallerF6 p ws m F genv o μ x xc (.fn st1 s1 dt') lkc fr) :
    ∃ (μ0 : MemMap) (x1 : VPos), μ0.Le μ ∧ VSteps6 (Equiv.Corr.lower p) F x1 x ∧
      x.callers = x1.callers ∧ LogExt x1.log x.log ∧ VSteps6 (Equiv.Corr.lower p) F xc x1 ∧
      LogExt xc.log x1.log ∧
      ∃ (cv : SegV) (cl : SegL) (isp : List Inst) (c : Call)
        (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue))
        (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
        LinkSeg lkc cv cl ∧ cl.f = fr.fn ∧ isp.length = fr.pc ∧
        (haveI : Who := Who.main; CallSuspPin o m fr c) ∧
        CallResumeF6 (Equiv.Corr.lower p) F o (CallerRr p ws m F genv o fr isp c) μ0 xc x1 cv cl true
          Rq6 AddrAgreeNoArgv dt' kV st1 s1 kL := h

/-- **Reading the `decl` arm** (case 5 after a library return). -/
theorem callerF6_decl_elim {μ : MemMap} {x xc : VPos} {lkc : Link} {fr : FnFrame} {c : CallTarget}
    {s0 : St} {sv : FusedS} {sl : St} {dt : dtyp} {fc : FnFrame}
    (h : CallerF6 p ws m F genv o μ x xc (.decl c s0 sv sl dt fc) lkc fr) :
    fr = fc ∧ VSteps6 (Equiv.Corr.lower p) F xc x ∧ x.callers = xc.callers ∧ LogExt xc.log x.log ∧
      ∀ (cv : SegV) (cl : SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt → LinkSeg lkc cv cl := by
  obtain ⟨_, x1, _, hx, hcl, hlog, rfl, rfl, hL⟩ := h
  exact ⟨rfl, hx, hcl, hlog, hL⟩

/-- **One suspended caller moves** with the frame above it: `μ ≤ μ'`, `VSteps6 x x'` with the same
callers and an extended log. -/
theorem CallerF6.move {μ μ' : MemMap} {x x' xc : VPos} {lk lkc : Link} {fr : FnFrame}
    (h : CallerF6 p ws m F genv o μ x xc lk lkc fr) (hle : μ.Le μ')
    (hx : VSteps6 (Equiv.Corr.lower p) F x x') (hcl : x'.callers = x.callers)
    (hlog : LogExt x.log x'.log) : CallerF6 p ws m F genv o μ' x' xc lk lkc fr := by
  obtain ⟨μ0, x1, h0, h1, h2, h3, h4⟩ := h
  exact ⟨μ0, x1, h0.trans hle, vsteps6_trans h1 hx, hcl.trans h2, h3.trans hlog, h4⟩

/-- **The stack moves along `μ ≤ μ'` at a fixed top position.** -/
private theorem stackF6_mono {μ μ' : MemMap} (hle : μ.Le μ') :
    ∀ {x : VPos} {lk : Link} {st : List CallFrame}, StackF6 p ws m F genv o μ x lk st →
      StackF6 p ws m F genv o μ' x lk st := by
  intro x lk st h
  induction h with
  | bottom he => exact .bottom he
  | caller hc _ ih => exact .caller (hc.move hle (.refl _) rfl (LogExt.refl _)) ih

end Intro

/-- **`StackMove` holds** at every oracle: the top caller moves by
`CallerF6.move`; the frames below it stay at its call position and only take the `μ` move. -/
theorem stackMove (p : Equiv.Fragment.Prog) (m : Module) (o : Orc) : StackMove p m o := by
  intro ws F genv μ μ' x x' lk st h hle hx hcl hlog
  cases h with
  | bottom he => exact .bottom he
  | caller hc hs => exact .caller (hc.move hle hx hcl hlog) (stackF6_mono hle hs)

/-- `StackMove` at the `"todo"` run's oracle (case 5's `hM`). -/
theorem stackMove_todo : ∀ p m, StackMove p m (oracleOf6 p m "todo") :=
  fun p m => stackMove p m _

end Equiv.Whole.ArgvStrEq
