import Equiv.Whole.ArgvStrAvoidOpsCast
import Equiv.Whole.ArgvStrAvoidOpsExamples

/-!
# Rule 6 for `opRunOn_gep`, `opRunOn_ptrtoint`, `opRunOn_inttoptr`

**Instance** (kernel evaluation over the closed run, `ArgvStrAvoidAssemblyExamples.runAv_of`):
* `avAt_cast`: on `argc_cast.ll` (`%q = getelementptr i8, ptr @g, i64 1`, `%i = ptrtoint ptr %q`,
  `%r = inttoptr i64 %i`, a load through `%r`, then `ret`), at `LockEx.oG` and `sb = 4`, `StrAvAt`
  and `StrLockL` hold at every `ReachL` configuration of the `"todo"` run. `avAt_cast_steps`: the
  configurations 1, 2, 3 have the `gep`, `ptrtoint` and `inttoptr` at their head, each step
  continues, and `StrAvAt` holds before and after. The `ptrtoint` escapes `@g`'s block, and the
  `inttoptr`'s result resolves to `@g`'s block through its slice: both off the `argv` blocks.

**Mutations** (`argv_cast.ll`, outside F6: `argv` is used), at `ArgvStrSimExamples.oM` and `sb = 3`
(the `argv` array is block 4), one per arm, each after its step:
* `not_avAt_gep`: `%q = getelementptr i8, ptr %argv, i64 8` holds a pointer into block 4
  (`StrRegs`).
* `not_avAt_ptrtoint`: `ptrtoint ptr %argv` escapes block 4 (`StrMem.notEscaped`).
* `not_avAt_inttoptr`: `%r = inttoptr i64 %i` is a `noprov` pointer whose resolved contributor is
  in block 4 (`StrRegs`): its slice names `%argv`, the operand `hall` excludes in F6.

**Stand-in oracles.** As in `ArgvStrAvoidAssemblyExamples`: `oG`/`oM` are not
`oracleOf6 p m "todo"`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAvoidOpsCastExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ArgvStrAvoidAssemblyExamples (runAv_of regIntoB argvLvlB_of)
open Equiv.Whole.ArgvStrAvoidOpsExamples (opHeadB not_strRegs_of_succ)

/-- `argc_cast.ll`: a `gep`, `ptrtoint`, `inttoptr` chain off `@g`. -/
def castM : Module := ll_file% "docs/hypotheses/argc-drop-avoid-ops/argc_cast.ll"

/-- `argv_cast.ll`: the same three operations on `%argv` (outside F6). -/
def argvCastM : Module := ll_file% "docs/hypotheses/argc-drop-avoid-ops/argv_cast.ll"

/-- **Instance on `argc_cast.ll`**: the invariant and the conclusion at every reached configuration
of the `"todo"` run, at `sb = 4`. -/
theorem avAt_cast :
    ∀ x, ReachL castM 0 (argcArgsL "todo") oG x → StrAvAt castM 4 x ∧ StrLockL castM 4 x :=
  runAv_of (fuel := 20) (by decide +kernel)

/-- The `n`-th configuration's head is the instruction picked by `sel`, and it continues. -/
def headStepB (m : Module) (o : Orc) (sel : Inst → Bool) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some x => (match x.1 with
      | .exec (.fn fr) _ => (headInst m fr).any sel
      | _ => false) && opHeadB m x && (step? m o x).isSome
  | none => false

/-- A `gep`. -/
def isGepB : Inst → Bool | .gep .. => true | _ => false

/-- A conversion `op`. -/
def isCastB (op : CastOp) : Inst → Bool
  | .cast op' .. => op' == op
  | _ => false

/-- A `headStepB` configuration: reached, an operation, a continuing step, `P` before and after. -/
theorem step_of {m : Module} {o : Orc} {sel : Inst → Bool} {n : Nat} {P : MCfg → Prop}
    (hP : ∀ x, ReachL m 0 (argcArgsL "todo") o x → P x) (h : headStepB m o sel n = true) :
    ∃ x y l, ReachL m 0 (argcArgsL "todo") o x ∧ opHeadB m x = true ∧
      machineT {} m o x = .ret l (.inl y) ∧ P x ∧ P y := by
  unfold headStepB at h
  split at h
  · rename_i x hx
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨-, hop⟩, ⟨l, y⟩, hy⟩ := h
    have hxr := reach_at hx
    have hm := step?_eq hy
    exact ⟨x, y, l, hxr, hop, hm, hP x hxr, hP y (.step hxr hm)⟩
  · cases h

/-- **The three steps** of `argc_cast.ll`'s run: configuration 1 has the `gep` at its head, 2 the
`ptrtoint`, 3 the `inttoptr`; each step continues, with `StrAvAt castM 4` before and after. -/
theorem avAt_cast_steps :
    (∃ x y l, ReachL castM 0 (argcArgsL "todo") oG x ∧ opHeadB castM x = true ∧
      machineT {} castM oG x = .ret l (.inl y) ∧ StrAvAt castM 4 x ∧ StrAvAt castM 4 y) ∧
    (∃ x y l, ReachL castM 0 (argcArgsL "todo") oG x ∧ opHeadB castM x = true ∧
      machineT {} castM oG x = .ret l (.inl y) ∧ StrAvAt castM 4 x ∧ StrAvAt castM 4 y) ∧
    (∃ x y l, ReachL castM 0 (argcArgsL "todo") oG x ∧ opHeadB castM x = true ∧
      machineT {} castM oG x = .ret l (.inl y) ∧ StrAvAt castM 4 x ∧ StrAvAt castM 4 y) := by
  have hA := fun x h => (avAt_cast x h).1
  exact ⟨step_of hA (sel := isGepB) (n := 1) (by decide +kernel),
    step_of hA (sel := isCastB .ptrtoint) (n := 2) (by decide +kernel),
    step_of hA (sel := isCastB .inttoptr) (n := 3) (by decide +kernel)⟩

/-- Block `sb + 1` is escaped: `StrMem sb` fails. -/
def escB (sb : BlockId) (x : MCfg) : Bool :=
  match x.2.mem.meta? (sb + 1) with
  | some k => k.escaped
  | none => false

/-- `escB` breaks `StrMem`. -/
theorem not_strMem_of_esc {sb : BlockId} {x : MCfg} (h : escB sb x = true) :
    ¬ StrMem sb x.2.mem := by
  intro hM
  unfold escB at h
  split at h
  · rename_i k hk
    rw [hM.notEscaped (sb + 1) (by simp [argvBlks]) k hk] at h
    cases h
  · cases h

/-- A register (not at the `argv` level) holds a `noprov` pointer resolved into block `b`. -/
def noprovIntoB (m : Module) (b : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => (List.range fr.env.size).any fun k => match fr.env[k]? with
    | some (.ptr (.noprov _ (some r) _ _)) => decide (r.blk = b) && !argvLvlB m fr.fn k
    | _ => false
  | _ => false

/-- `noprovIntoB` at the `argv` array breaks `StrRegs`. -/
theorem not_strRegs_of_noprov {m : Module} {sb : BlockId} {x : MCfg}
    (h : noprovIntoB m (sb + 1) x = true) : ¬ StrRegs m sb x := by
  intro hR
  unfold noprovIntoB at h
  split at h
  · rename_i fr st hx
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
    split at hk
    · rename_i a r s t hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
      have hfr : CallFrame.fn fr ∈ cfgFrames x.1 := by rw [hx]; exact List.mem_cons_self ..
      rcases hR.env fr hfr k _ hv with h1 | ⟨h1, -⟩
      · cases h1 with
        | ptr _ hp => exact hp r rfl (by simp [argvBlks, hk.1])
      · rw [argvLvlB_of h1] at hk; cases hk.2
    · cases hk
  · cases h

/-- **Mutation, `gep`** (`argv_cast.ll`): after the `gep` step, `%q` points into the `argv` array
(block `sb + 1 = 4`), so `StrAvAt` and `StrLockL` at `sb = 3` fail there. -/
theorem not_avAt_gep :
    ∃ x, ReachL argvCastM 0 (argcArgsL "todo") oM x ∧ ¬ StrAvAt argvCastM 3 x ∧
      ¬ StrLockL argvCastM 3 x := by
  have h : (match at? argvCastM "todo" oM 2 with
      | some x => regIntoB argvCastM 4 x
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, fun hA => not_strRegs_of_succ h hA.regs,
      fun hL => not_strRegs_of_succ h hL.regs⟩
  · cases h

/-- **Mutation, `ptrtoint`** (`argv_cast.ll`): after the `ptrtoint ptr %argv` step, the `argv`
array's block is escaped, so `StrAvAt`'s and `StrLockL`'s `StrMem` at `sb = 3` fail there. -/
theorem not_avAt_ptrtoint :
    ∃ x, ReachL argvCastM 0 (argcArgsL "todo") oM x ∧ ¬ StrAvAt argvCastM 3 x ∧
      ¬ StrLockL argvCastM 3 x := by
  have h : (match at? argvCastM "todo" oM 3 with
      | some x => escB 3 x
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, fun hA => not_strMem_of_esc h hA.mem,
      fun hL => not_strMem_of_esc h hL.mem⟩
  · cases h

/-- **Mutation, `inttoptr`** (`argv_cast.ll`): after the `inttoptr` step, `%r` is a `noprov`
pointer resolved into the `argv` array (its slice names `%argv`), so `StrRegs` at `sb = 3` fails. -/
theorem not_avAt_inttoptr :
    ∃ x, ReachL argvCastM 0 (argcArgsL "todo") oM x ∧ ¬ StrAvAt argvCastM 3 x ∧
      ¬ StrLockL argvCastM 3 x := by
  have h : (match at? argvCastM "todo" oM 4 with
      | some x => noprovIntoB argvCastM 4 x
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, fun hA => not_strRegs_of_noprov h hA.regs,
      fun hL => not_strRegs_of_noprov h hL.regs⟩
  · cases h

end Equiv.Whole.ArgvStrAvoidOpsCastExamples
