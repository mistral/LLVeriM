import Equiv.Whole.GlueF4

/-!
# `StackMove4`, the F4 stack moves with its top frame

The F4 analogue of F6's `ArgvStrEq.stackMove` (`ArgvStrChainCaller.lean`), for the chain `ChainF4` of
`reachL_lockPairAt_stmt` (`StartLinkRoomULock`). Cases 2 and 3 of the chain carry the stack of
suspended callers across a step of the top frame: a `μ` extension, Vellvm steps `x → x'` (`VSteps4`)
with the same callers, and a log extension.

The caller clause is written once here, generic in its frame-specific part `At` (the F4 `CallerAt`):
`CallerF4G … At μ x xc lk lkc fr := ∃ μ0 x1, μ0.Le μ ∧ VSteps4 x1 x ∧ x.callers = x1.callers ∧
LogExt x1.log x.log ∧ At μ0 x1 xc lkc fr lk`, as `ArgvStrEq.CallerF6` is over `CallerAt`. It reads `μ`
and `x` only through `μ0.Le μ` and the `x1 → x` move, so whatever `At` is, moving the stack is
transitivity (`MemMap.Le.trans`, `VSteps4.trans`, `LogExt.trans`):

* `CallerF4G.move`: one caller moves along `μ ≤ μ'`, `VSteps4 x x'`, same callers, `LogExt`;
* `stackF4G_mono`: the whole stack moves along `μ ≤ μ'` at a fixed top position (the frames below
  the top caller are indexed by its call position `xc`, which does not move);
* `stackMove4G`: `StackMove4G q F At Bot` for every `At`, `Bot`; the skeleton's `StackMove4` is its
  instance at the F4 `CallerAt` (no premise beyond the move's own).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (VSteps4)

section Generic
variable {L : Type} (q : mcfg dtyp) (F : FTab)

/-- **A suspended caller, generic in its own clause `At`** (the F4 form of `ArgvStrEq.CallerF6`):
`fr` is suspended below a top frame at position `x` linked by `lk`; `xc` is the caller's position at
its call, `lkc` the caller's own link; the top frame entered at `x1` (at `μ0 ≤ μ`) and moved to `x`
by `VSteps4` with the same callers and an extended log. -/
def CallerF4G (At : MemMap → VPos → VPos → L → FnFrame → L → Prop)
    (μ : MemMap) (x xc : VPos) (lk lkc : L) (fr : FnFrame) : Prop :=
  ∃ (μ0 : MemMap) (x1 : VPos), μ0.Le μ ∧ VSteps4 q F x1 x ∧ x.callers = x1.callers ∧
    LogExt x1.log x.log ∧ At μ0 x1 xc lkc fr lk

/-- **The suspended frames, generic** (the F4 form of `ArgvStrEq.StackF6`): each caller carries
`CallerF4G … At`, down to the start frame `[.env e]` with `Bot e`. -/
inductive StackF4G (At : MemMap → VPos → VPos → L → FnFrame → L → Prop) (Bot : EnvFrame → Prop)
    (μ : MemMap) : VPos → L → List CallFrame → Prop
  | bottom {x : VPos} {lk : L} {e : EnvFrame} : Bot e → StackF4G At Bot μ x lk [.env e]
  | caller {x xc : VPos} {lk lkc : L} {fr : FnFrame} {st : List CallFrame} :
      CallerF4G q F At μ x xc lk lkc fr → StackF4G At Bot μ xc lkc st →
      StackF4G At Bot μ x lk (.fn fr :: st)

/-- **Moving the stack, generic**: a `μ` extension, Vellvm steps `x → x'` (`VSteps4`) with the same
callers, and a log extension carry `StackF4G` from the top position `x` to `x'`. -/
def StackMove4G (At : MemMap → VPos → VPos → L → FnFrame → L → Prop) (Bot : EnvFrame → Prop) :
    Prop :=
  ∀ (μ μ' : MemMap) (x x' : VPos) (lk : L) (st : List CallFrame),
    StackF4G q F At Bot μ x lk st → μ.Le μ' → VSteps4 q F x x' →
    x'.callers = x.callers → LogExt x.log x'.log →
    StackF4G q F At Bot μ' x' lk st

variable {q F}

/-- **One suspended caller moves** with the frame above it. -/
theorem CallerF4G.move {At : MemMap → VPos → VPos → L → FnFrame → L → Prop} {μ μ' : MemMap}
    {x x' xc : VPos} {lk lkc : L} {fr : FnFrame} (h : CallerF4G q F At μ x xc lk lkc fr)
    (hle : μ.Le μ') (hx : VSteps4 q F x x') (hcl : x'.callers = x.callers)
    (hlog : LogExt x.log x'.log) : CallerF4G q F At μ' x' xc lk lkc fr := by
  obtain ⟨μ0, x1, h0, h1, h2, h3, h4⟩ := h
  exact ⟨μ0, x1, h0.trans hle, h1.trans hx, hcl.trans h2, h3.trans hlog, h4⟩

/-- **The stack moves along `μ ≤ μ'` at a fixed top position.** -/
theorem stackF4G_mono {At : MemMap → VPos → VPos → L → FnFrame → L → Prop}
    {Bot : EnvFrame → Prop} {μ μ' : MemMap} (hle : μ.Le μ') :
    ∀ {x : VPos} {lk : L} {st : List CallFrame}, StackF4G q F At Bot μ x lk st →
      StackF4G q F At Bot μ' x lk st := by
  intro x lk st h
  induction h with
  | bottom he => exact .bottom he
  | caller hc _ ih => exact .caller (hc.move hle (.refl _) rfl (LogExt.refl _)) ih

/-- **`StackMove4G` holds** for every caller clause `At` and bottom clause `Bot`: the top caller
moves by `CallerF4G.move`; the frames below it stay at its call position and take the `μ` move. -/
theorem stackMove4G (At : MemMap → VPos → VPos → L → FnFrame → L → Prop)
    (Bot : EnvFrame → Prop) : StackMove4G q F At Bot := by
  intro μ μ' x x' lk st h hle hx hcl hlog
  cases h with
  | bottom he => exact .bottom he
  | caller hc hs => exact .caller (hc.move hle hx hcl hlog) (stackF4G_mono hle hs)

end Generic

end Equiv.Whole.StartLinkRoomUChain
