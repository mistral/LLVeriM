import Equiv.Whole.ArgvStrAvoidOpsCases
import Equiv.Whole.ArgvStrAvoidAssemblyExamples

/-!
# Rule 6 for `OpCase`

`opCase_of_cast`/`opRunOn_rest` (`ArgvStrAvoidOpsCases`): at an operation of the `@main`, the step
keeps `StrAvAt`, the value written to the register being off the `argv` blocks. This file checks it
on a whole real run whose body is the operations of `opRunOn_rest`, and shows that it fails when the
fragment's restriction (`argv` unused) is broken.

**Instance** (kernel evaluation over the closed run, `ArgvStrAvoidAssemblyExamples.runAv_of`):
* `avAt_ops`: on `argc_ops.ll` (`add`, `icmp`, `select`, `freeze`, `trunc`, `zext`, `sext`,
  `bitcast`, `fpext`, `fadd`, `fneg`, `fcmp`, `fptosi` on `%argc`'s value, an `add`, then `ret`),
  at `ArgvStrSimExamples.oM`'s oracle and `sb = 3`, `StrAvAt` and `StrLockL` hold at every `ReachL`
  configuration of the `"todo"` run. `avAt_ops_steps` names the operation steps: 14 reached
  configurations whose head is an operation, each step continuing, with `StrAvAt` before and after.
  Scalars only: the checker (`ArgvStrLockExamples.valOffB`) does not check vector or aggregate
  registers, so the vector and aggregate arms are not instanced here.

**Mutation**
* `not_strRegs_selargv`: on `argc_selargv.ll` (`%p = select i1 %c, ptr %argv, ptr null`),
  after the `select` step register `%p` (not the `argv` level) holds `%argv`, a pointer into the
  `argv` array (block `sb + 1 = 4`),
  so `StrAvAt` and `StrLockL` fail at that reached configuration. `argvUnusedD`, which
  `instRel_of` reads, is what excludes it: without it the operation's value is not off the `argv`
  blocks.

**Stand-in oracle.** As in `ArgvStrAvoidAssemblyExamples`: `oM` has `oracleOf6`'s shape but is not
`oracleOf6 p m "todo"`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAvoidOpsExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ArgvStrAvoidAssemblyExamples (runAv_of regIntoB argvLvlB_of)

/-- `argc_ops.ll`: `opRunOn_rest`'s operations on `%argc`. -/
def opsM : Module := ll_file% "docs/hypotheses/argc-drop-avoid-ops/argc_ops.ll"

/-- `argc_selargv.ll`: `%p = select i1 %c, ptr %argv, ptr null` (outside F6). -/
def selM : Module := ll_file% "docs/hypotheses/argc-drop-avoid-ops/argc_selargv.ll"

/-- The string block of `argc_ops.ll` at `oM` is block 3 (`initModule` makes blocks 0 to 2). -/
theorem sb_opsM : (Equiv.Whole.ArgvStrSimExamples.stOf
    ((letI : Who := Who.main; (IR.initModule opsM : M Unit)).run oM St.init)).mem.blocks.size = 3 := by
  decide +kernel

/-- **Instance on `argc_ops.ll`**: the invariant and the conclusion at every reached configuration
of the `"todo"` run, at `sb = 3`. -/
theorem avAt_ops :
    ∀ x, ReachL opsM 0 (argcArgsL "todo") oM x → StrAvAt opsM 3 x ∧ StrLockL opsM 3 x :=
  runAv_of (fuel := 40) (by decide +kernel)

/-- `x`'s head is an operation: not a `call`, `alloca`, `load` or `store` (`OpCase`'s arm). -/
def opHeadB (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some (.call ..) | some (.alloca ..) | some (.load ..) | some (.store ..) | none => false
    | some _ => true
  | _ => false

/-- The `n`-th configuration of the run has an operation at its head and continues. -/
def opStepB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some x => opHeadB m x && (step? m o x).isSome
  | none => false

/-- **The operation steps** of `argc_ops.ll`'s run: configurations 1 to 14 have an operation at
their head; each step continues, and `StrAvAt opsM 3` holds before and after it. -/
theorem avAt_ops_steps : ∀ n, 1 ≤ n → n ≤ 14 →
    ∃ x y l, ReachL opsM 0 (argcArgsL "todo") oM x ∧ opHeadB opsM x = true ∧
      machineT {} opsM oM x = .ret l (.inl y) ∧ StrAvAt opsM 3 x ∧ StrAvAt opsM 3 y := by
  have hall : (List.range' 1 14).all (opStepB opsM oM) = true := by decide +kernel
  intro n h1 h2
  have hn : opStepB opsM oM n = true :=
    List.all_eq_true.mp hall n (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  unfold opStepB at hn
  split at hn
  · rename_i x hx
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hn
    obtain ⟨hop, ⟨l, y⟩, hy⟩ := hn
    have hxr := reach_at hx
    have hm := step?_eq hy
    exact ⟨x, y, l, hxr, hop, hm, (avAt_ops x hxr).1, (avAt_ops y (.step hxr hm)).1⟩
  · cases hn

/-- A register into the `argv` array `sb + 1`, not at the `argv` level, breaks `StrRegs m sb`
(`ArgvStrAvoidAssemblyExamples.not_strRegs_of` at the string block). -/
theorem not_strRegs_of_succ {m : Module} {sb : BlockId} {x : MCfg} (h : regIntoB m (sb + 1) x = true) :
    ¬ StrRegs m sb x := by
  intro hR
  unfold regIntoB at h
  split at h
  · rename_i fr st hx
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
    split at hk
    · rename_i r hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
      have hfr : CallFrame.fn fr ∈ cfgFrames x.1 := by rw [hx]; exact List.mem_cons_self ..
      rcases hR.env fr hfr k _ hv with h1 | ⟨h1, -⟩
      · cases h1 with
        | ptr _ hp => exact hp (by simp [argvBlks, hk.1])
      · rw [argvLvlB_of h1] at hk; cases hk.2
    · cases hk
  · cases h

/-- **Mutation** (`argc_selargv.ll`, outside F6): after the `select` step, register `%p` holds
`%argv`, a pointer into the `argv` array (block `sb + 1 = 4`), so `StrAvAt` and `StrLockL` at
`sb = 3` fail there. -/
theorem not_strRegs_selargv :
    ∃ x, ReachL selM 0 (argcArgsL "todo") oM x ∧ ¬ StrAvAt selM 3 x ∧ ¬ StrLockL selM 3 x := by
  have h : (match at? selM "todo" oM 3 with
      | some x => regIntoB selM 4 x
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, fun hA => not_strRegs_of_succ h hA.regs, fun hL => not_strRegs_of_succ h hL.regs⟩
  · cases h

end Equiv.Whole.ArgvStrAvoidOpsExamples
