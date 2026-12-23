import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.UBFreeOracleIndepAAuxGlobExamples

/-!
# Rule-6 instances and mutations of `StackOkL`

`StackOkL` / `SuspF4` hold at F4-shaped stacks and fail at the shapes they exclude, so the
invariant behind `resumeF4_of_reach` is not trivially true.

* Instances: `stackOkL_root` (the set-up's `rootStack`), `stackOkL_ret_suspended` (a value
  returned to a suspended call-instruction frame with the default call fields above `rootStack`).
* Mutations: `not_stackOkL_unwind` (an unwind being returned), `not_suspF4_invoke` (a frame
  suspended at an `invoke`, `fnResume`'s landing-pad arm), `not_suspF4_copyCharge` (a pending call
  with `byval` copies charged) and `not_suspF4_calleeRet` (non-empty callee return attributes).

* Reached instance (a rule-6 pair for `ResumeF4Stmt`): `resumeF4_global`. On `putsglobal.ll` (in
  `InSetting`, `inSetting_global`), the set-up and four machine steps at the zero oracle (kernel-run)
  return `puts`'s value to `@main`'s suspended frame, and `resumeF4_of_reach` gives `FrameF4` of
  that frame. `not_suspF4_invoke` is the mutation.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStackExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole.UBFreeOracleIndepAStack
open Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)
open Equiv.Whole.PutsF4Examples (globalM)

set_option autoImplicit false

/-- A function frame suspended at a `call` instruction, with the default call fields. -/
def fr0 : FnFrame := { fn := 0, blk := 0, pc := 0, env := default }

theorem suspF4_fr0 : SuspF4 (.fn fr0) :=
  FrameF4.of_default fr0 (by intro n u h; cases h) rfl rfl rfl rfl

/-- **Instance**: the set-up's stack (one environment frame). -/
theorem stackOkL_root (c : CallTarget) : StackOkL (.call c rootStack) := by
  intro f hf
  simp only [rootStack, List.mem_singleton] at hf
  subst hf; trivial

/-- **Instance**: a value returned to `fr0`, suspended above `rootStack`. -/
theorem stackOkL_ret_suspended (v : Val) : StackOkL (.ret (.ret v) (.fn fr0 :: rootStack)) := by
  refine ⟨?_, fun e h => by cases h⟩
  intro f hf
  simp only [rootStack, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact suspF4_fr0
  · trivial

/-- **Mutation**: an unwind being returned is excluded (`fnResume`'s unwind arms). -/
theorem not_stackOkL_unwind (e : Val) (st : List CallFrame) : ¬ StackOkL (.ret (.unwind e) st) :=
  fun h => h.2 e rfl

/-- **Mutation**: a frame suspended at an `invoke` is not `SuspF4` (`fnResume`'s `.invoke` arm). -/
theorem not_suspF4_invoke (n u : Jump) : ¬ SuspF4 (.fn { fr0 with k := .invoke n u }) :=
  fun h => h.1 n u rfl

/-- **Mutation**: a pending call with charged `byval` copies is not `SuspF4`. -/
theorem not_suspF4_copyCharge : ¬ SuspF4 (.fn { fr0 with copyCharge := 8 }) :=
  fun h => absurd h.2.2.2.2.2.1 (by decide)

/-- **Mutation**: a pending call with callee return attributes is not `SuspF4`. -/
theorem not_suspF4_calleeRet : ¬ SuspF4 (.fn { fr0 with calleeRet := { noundef := true } }) :=
  fun h => absurd h.2.2.2.2.2.2.1 (by decide)

/-! ## A reached instance -/

/-- `k` machine steps at fixed oracles, each continuing. -/
def stepsK (m : Module) (o : Orc) : Nat → MCfg → Option MCfg
  | 0, x => some x
  | k + 1, x => match machineT {} m o x with
    | .ret _ (.inl x') => stepsK m o k x'
    | _ => none

theorem reach_stepsK {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} :
    ∀ (k : Nat) {x x' : MCfg}, ReachL m f args o x → stepsK m o k x = some x' →
      ReachL m f args o x'
  | 0, _, _, hx, h => by cases h; exact hx
  | k + 1, x, x', hx, h => by
    unfold stepsK at h
    split at h
    · rename_i l y hy
      exact reach_stepsK k (.step hx hy) h
    · cases h

/-- `true` when the set-up and four machine steps of `putsglobal.ll` reach a value returned to a
suspended function frame (`puts`'s result, back in `@main`). -/
def retFnB : Bool :=
  match (mainSetupG globalM 0 (pure [])).run Orc.zero St.init with
  | .ret _ (.ok c, s) =>
    match stepsK globalM Orc.zero 4 (.call c rootStack, s) with
    | some (.ret (.ret _) (.fn _ :: _), _) => true
    | _ => false
  | _ => false

theorem retFnB_true : retFnB = true := by decide +kernel

/-- A value returned to a suspended function frame is reached on `putsglobal.ll`. -/
theorem reach_retFn : ∃ v fr st s,
    ReachL globalM 0 (pure []) Orc.zero (.ret (.ret v) (.fn fr :: st), s) := by
  have h := retFnB_true
  unfold retFnB at h
  split at h
  · rename_i l c s hr
    split at h
    · rename_i v fr st s' hk
      exact ⟨v, fr, st, s', reach_stepsK 4 (.start hr) hk⟩
    · cases h
  · cases h

/-- **Reached instance**: at that return, `ResumeF4Stmt`'s caller frame is `FrameF4`. -/
theorem resumeF4_global : ∃ v fr st s,
    ReachL globalM 0 (pure []) Orc.zero (.ret (.ret v) (.fn fr :: st), s) ∧ FrameF4 fr := by
  obtain ⟨v, fr, st, s, hx⟩ := reach_retFn
  exact ⟨v, fr, st, s, hx, (resumeF4_of_reach _ _ _ _
    (UBFreeOracleIndepAAuxGlobExamples.inSetting_global _ (libOk_zero _ _)) _ _ _ _ hx).1⟩

end Equiv.Whole.UBFreeOracleIndepAStackExamples
