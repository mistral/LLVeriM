import Equiv.Whole.ArgvStrAvoidCallStep
import Equiv.Whole.ArgvStrAvoidAssemblyExamples

/-!
# Rule 6 for the call

`callCase_of` (`ArgvStrAvoidCallStep`) keeps `StrAvAt` across a call instruction. This file checks
the invariant on a whole real run with calls of both kinds `fnStep` distinguishes in the callee arm
(a plain call and a `tail` call, which hides the caller's frame). It also shows that the call step
breaks the invariant when `@main` passes `argv`, which F6 excludes.

**Instances** (kernel evaluation over the run's closed list of configurations, as
`ArgvStrAvoidAssemblyExamples.runAv_of`):
* `avAt_call`: on `argc_call.ll` (`call void @set(i32 %argc)`, then `%v = tail call i32 @get()`,
  then `ret`), at `oC` and `sb = 8` (`initTicks = 7`), `StrAvAt` and `StrLockL` hold at every
  reached configuration (15 of them).
* `avAt_call_step` and `avAt_tailcall_step` name the two call steps. In each, the reached
  configuration has a call at its head and its successor is a pending call (`.call tgt _`, the
  callee arm), with `StrAvAt` at both.

**Mutation**
* `not_avAt_callargv`: on `argc_callargv.ll` (outside F6: `call void @use(ptr %argv)`), `StrAvAt`
  holds at the reached configuration whose head is the call. The step's successor is a pending
  call whose argument `0` points into the `argv` array `sb + 1`, at a callee argument that is not
  `@main`'s `argv` (`ArgvArg`). F1's `target` clause, and so `StrAvAt`, fail there. In
  `callRel_of`, F6's `argvUnusedD` is what rules this out.

**Stand-in oracles.** As in `ArgvStrAvoidAssemblyExamples`, `oC` and `oV` have `oracleOf6`'s shape
(`initModule`'s answers, then `argvLow` and `argvLow + 2^33`) but are not `oracleOf6 p m "todo"`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAvoidCallStepExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrAvoidAssemblyExamples

/-- `argc_call.ll`: `call void @set(i32 %argc)`, `%v = tail call i32 @get()`, `ret i32 %v`. -/
def cM : Module := ll_file% "docs/hypotheses/argc-drop-lockex/argc_call.ll"

/-- `oracleOf6`'s shape at `argc_call.ll`: `initTicks cM = 7`, then `argv`'s two answers. -/
def oC : Orc := ⟨fun n => if n = 7 then argvLow else if n = 8 then argvLow + 2^33 else 0, fun _ => 0⟩

theorem initTicks_cM : Equiv.Whole.F6OracleTick.initTicks cM = 7 := by decide +kernel

/-- The string block: the start configuration has 10 blocks, `initModule`'s 8 and then the two
`argv` blocks `sb = 8`, `sb + 1 = 9`. -/
theorem sb_cM : (match start? cM "todo" oC with
    | some x => some x.2.mem.blocks.size | none => none) = some 10 := by decide +kernel

/-- **Instance on `argc_call.ll`**: the invariant and the conclusion at every reached
configuration of the `"todo"` run, at `sb = 8`. -/
theorem avAt_call :
    ∀ x, ReachL cM 0 (argcArgsL "todo") oC x → StrAvAt cM 8 x ∧ StrLockL cM 8 x :=
  runAv_of (fuel := 40) (by decide +kernel)

/-- `x`'s head is a call; `tl` selects its `tail` kind. -/
def callHeadB (m : Module) (tl : Bool) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some (.call c) => (c.tail == .tail) == tl
    | _ => false
  | _ => false

/-- `x` is a pending call (`fnStep`'s callee arm's result). -/
def pendingB (x : MCfg) : Bool := x.1 matches .call ..

/-- The call step at the `n`-th configuration of `argc_call.ll`'s run. -/
theorem callStep_of {n : Nat} {tl : Bool}
    (h : (match at? cM "todo" oC n with
      | some x => match step? cM oC x with
        | some (_, y) => callHeadB cM tl x && pendingB y
        | none => false
      | none => false) = true) :
    ∃ x y l, ReachL cM 0 (argcArgsL "todo") oC x ∧ callHeadB cM tl x = true ∧
      machineT {} cM oC x = .ret l (.inl y) ∧ pendingB y = true ∧
      StrAvAt cM 8 x ∧ StrAvAt cM 8 y := by
  split at h
  · rename_i x hx
    split at h
    · rename_i l y hy
      simp only [Bool.and_eq_true] at h
      have hxr := reach_at hx
      have hm := step?_eq hy
      exact ⟨x, y, l, hxr, h.1, hm, h.2, (avAt_call x hxr).1, (avAt_call y (.step hxr hm)).1⟩
    · cases h
  · cases h

/-- **The plain call step** (`call void @set(i32 %argc)`, one step in). -/
theorem avAt_call_step :
    ∃ x y l, ReachL cM 0 (argcArgsL "todo") oC x ∧ callHeadB cM false x = true ∧
      machineT {} cM oC x = .ret l (.inl y) ∧ pendingB y = true ∧
      StrAvAt cM 8 x ∧ StrAvAt cM 8 y :=
  callStep_of (n := 1) (by decide +kernel)

/-- **The `tail` call step** (`%v = tail call i32 @get()`, six steps in): the caller's frame is
hidden (`St.hideMem`) and `StrAvAt` holds after. -/
theorem avAt_tailcall_step :
    ∃ x y l, ReachL cM 0 (argcArgsL "todo") oC x ∧ callHeadB cM true x = true ∧
      machineT {} cM oC x = .ret l (.inl y) ∧ pendingB y = true ∧
      StrAvAt cM 8 x ∧ StrAvAt cM 8 y :=
  callStep_of (n := 6) (by decide +kernel)

/-! ## Mutation -/

/-- `argc_callargv.ll`: `call void @use(ptr %argv)`, `ret i32 0`. Outside F6. -/
def vM : Module := ll_file% "docs/hypotheses/argc-drop-lockex/argc_callargv.ll"

/-- `oracleOf6`'s shape at `argc_callargv.ll`: `initTicks vM = 4`, then `argv`'s two answers. -/
def oV : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

theorem argvArgB_of {m : Module} {c : CallTarget} {i : Nat} (h : ArgvArg m c i) :
    argvArgB m c i = true := by
  obtain ⟨f, hf, hl⟩ := h
  simp [argvArgB, hf, argvLvlB_of hl]

/-- A pending call with an argument that points into the `argv` blocks, at an argument that is not
`@main`'s `argv`. -/
def targetIntoB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .call c _ => (List.range c.args.length).any fun i => match c.args[i]? with
    | some (.ptr (.val r)) => decide (r.blk ∈ argvBlks sb) && !argvArgB m c i
    | _ => false
  | _ => false

theorem not_strRegs_of_target {m : Module} {sb : BlockId} {x : MCfg}
    (h : targetIntoB m sb x = true) : ¬ StrRegs m sb x := by
  intro hR
  unfold targetIntoB at h
  split at h
  · rename_i c st hx
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    split at hi
    · rename_i r hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi
      rcases hR.target c st hx i _ hv with h1 | ⟨h1, -⟩
      · cases h1 with
        | ptr _ hp => exact hp hi.1
      · rw [argvArgB_of h1] at hi; cases hi.2
    · cases hi
  · cases h

/-- **Mutation, F1 at the call** (`argc_callargv.ll`, outside F6): `StrAvAt vM 5` holds at the
reached configuration one step in, whose head is `call void @use(ptr %argv)`. Its step continues to a
pending call whose argument `0` points into the `argv` array, so `StrAvAt` fails after the step. -/
theorem not_avAt_callargv :
    ∃ x y l, ReachL vM 0 (argcArgsL "todo") oV x ∧ callHeadB vM false x = true ∧
      StrAvAt vM 5 x ∧ machineT {} vM oV x = .ret l (.inl y) ∧
      ReachL vM 0 (argcArgsL "todo") oV y ∧ ¬ StrAvAt vM 5 y := by
  have h : (match at? vM "todo" oV 1 with
      | some x => match step? vM oV x with
        | some (_, y) => callHeadB vM false x && avB vM 5 x && targetIntoB vM 5 y
        | none => false
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    split at h
    · rename_i l y hy
      simp only [Bool.and_eq_true] at h
      have hxr := reach_at hx
      have hm := step?_eq hy
      exact ⟨x, y, l, hxr, h.1.1, strAvAt_of h.1.2, hm, .step hxr hm,
        fun hA => not_strRegs_of_target h.2 hA.regs⟩
    · cases h
  · cases h

end Equiv.Whole.ArgvStrAvoidCallStepExamples
