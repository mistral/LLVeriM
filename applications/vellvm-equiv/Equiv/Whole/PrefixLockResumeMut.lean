import Equiv.Whole.PrefixLockLkPostCall

/-!
# Mutations of layer 4's resume stack

Rule 6 for `PrefixLockL4.ResumeOK`'s caller conjuncts:
`PrefixLockLkPostCall.recurse_lk_postcall` inhabits `Lk` with one caller at `recurse.ll`;
here, two ways of getting the resume stack wrong are refuted, at every non-empty caller list and at
that instance.

* **Wrong `resumeK` continuation** (`resumeK_error`, `not_resumeOK_swallow`): `resumeK m o clc kL K'`
  passes a callee's error (UB, `exit`, …) through unchanged, whatever `clc`, `kL` and `K'` are. So
  `swallowK`, which turns the callee's error into a normal return of `@main`, is not a `resumeK`,
  and `ResumeOK` at a non-empty caller list fails at it. At `recurse.ll`'s post-call position the
  lock's continuation `K` cannot be replaced by `swallowK` (`recurse_resume_mutations`, `recurse_lk_not_swallow`): the
  callee's UB stays the program's UB.
* **`CallSimX` at a different `xc`** (`resumeOK_caller_depth`, `not_caller_at_depth`,
  `resumeOK_caller_ne`): the caller position `xc` whose `CallSimX` the stack carries has exactly
  the rest `cs` of the callers. A position with the callee's own callers (the callee entry `x1`, the
  lock position `z`) cannot serve as `xc`. At `recurse.ll` (`recurse_resume_mutations`), every
  resume stack at the post-call position `x1` has its `CallSimX` at some `xc ≠ x1`, while
  `recurse_lk_postcall` takes `xc := mainPos0` (no callers).

  `xc` is pinned only up to depth and reachability (`xc.callers = cs`, `VSteps4 xc x1`,
  `LogExt xc.log x1.log` and the inner `ResumeOK`): any earlier position of the caller at the same
  depth that reaches the call is an equally valid witness, so there is no `xc`-identity mutation.
  The caller frame's content is pinned by `CallSimX`'s
  `R_F4X` at `cvc`/`clc`/`kV`/`kL`, not by `xc`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.PrefixLockResumeMut

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos VCaller)
open Equiv.Whole.PrefixLockL4 (KL Lk ResumeOK resumeK CallSimX)
open LLVM2Lean.IR (Module St Event Outcome Ret)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `resumeK` passes the callee's error through, for every caller segment and continuation. -/
theorem resumeK_error (m : Module) (o : Orc) (clc : SegL)
    (kL : (LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M Ret) → Ret → St →
      FVM.T Event (Except Outcome ((LLVM2Lean.IR.Label × LLVM2Lean.IR.Env) ⊕ Ret) × St))
    (K' : KL) (e : Outcome) (s : St) :
    resumeK m o clc kL K' (.error e, s) = .ret [] (.error e, s) := rfl

/-- **The wrong continuation**: the callee's error becomes a normal return `r0` in state `s0`. -/
def swallowK (r0 : Ret) (s0 : St) : KL
  | (.ok r, s) => .ret [] (.ok r, s)
  | (.error _, _) => .ret [] (.ok r0, s0)

/-- `swallowK` is no `resumeK`. -/
theorem swallowK_ne_resumeK (r0 : Ret) (s0 : St) (m : Module) (o : Orc) (clc : SegL)
    (kL : (LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M Ret) → Ret → St →
      FVM.T Event (Except Outcome ((LLVM2Lean.IR.Label × LLVM2Lean.IR.Env) ⊕ Ret) × St))
    (K' : KL) : swallowK r0 s0 ≠ resumeK m o clc kL K' := by
  intro h
  have h1 := congrFun h (.error (.ub "callee"), s0)
  rw [resumeK_error] at h1
  simp [swallowK] at h1

/-- **Mutation (wrong `resumeK` continuation).** At every non-empty caller list, `ResumeOK` fails at
`swallowK`. -/
theorem not_resumeOK_swallow (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (z : VPos) (c : VCaller) (cs : List VCaller)
    (sv0 : FusedS) (dt0 : dtyp) (sl0 : St) (r0 : Ret) (s0 : St) :
    ¬ ResumeOK q ws m F genv o μ z (c :: cs) sv0 dt0 sl0 (swallowK r0 s0) := by
  rintro ⟨-, -, -, -, -, clc, -, -, -, -, kL, K', -, -, -, -, -, -, -, -, -, -, -, -, hK, -⟩
  exact swallowK_ne_resumeK r0 s0 m o clc kL K' hK

/-- `ResumeOK`'s caller position has the rest of the callers, and the callee entry is reached from
it and reaches `z` in the callee's frame. -/
theorem resumeOK_caller_depth {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {z : VPos} {c : VCaller} {cs : List VCaller}
    {sv0 : FusedS} {dt0 : dtyp} {sl0 : St} {K : KL}
    (h : ResumeOK q ws m F genv o μ z (c :: cs) sv0 dt0 sl0 K) :
    ∃ (μ1 : MemMap) (xc x1 : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
      (kV : exc ⊕ dvalue →
        CFGtop (block_id ⊕ dvalue))
      (st1 : FusedS) (s1 : St)
      (kL : (LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M Ret) → Ret → St →
        FVM.T Event (Except Outcome ((LLVM2Lean.IR.Label × LLVM2Lean.IR.Env) ⊕ Ret) × St)),
      xc.callers = cs ∧ x1.callers = z.callers ∧
      CallSimX q ws m F genv o μ1 xc x1 cvc clc dt' kV st1 s1 kL := by
  obtain ⟨-, μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, -, -, -, hx1, -, -, -, -, -, -, -, hxc,
    hsim, -⟩ := h
  exact ⟨μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, hxc, hx1, hsim⟩

/-- **Mutation (`CallSimX` at a different `xc`).** A position with the callee's own callers
`c :: cs` is never the caller position of a resume stack at `c :: cs` (which has the rest `cs`):
`CallSimX` taken at the callee's side of the call is refuted. -/
theorem not_caller_at_depth {xc : VPos} {c : VCaller} {cs : List VCaller}
    (hxc : xc.callers = c :: cs) : ¬ xc.callers = cs := by
  rw [hxc]; exact List.cons_ne_self c cs

/-- Every resume stack at a non-empty caller list carries its `CallSimX` at a position other than
any position of the callee's depth. -/
theorem resumeOK_caller_ne {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {z : VPos} {c : VCaller} {cs : List VCaller}
    {sv0 : FusedS} {dt0 : dtyp} {sl0 : St} {K : KL}
    (h : ResumeOK q ws m F genv o μ z (c :: cs) sv0 dt0 sl0 K) (y : VPos) (hy : y.callers = c :: cs) :
    ∃ (μ1 : MemMap) (xc x1 : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
      (kL : (LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M Ret) → Ret → St →
        FVM.T Event (Except Outcome ((LLVM2Lean.IR.Label × LLVM2Lean.IR.Env) ⊕ Ret) × St)),
      xc ≠ y ∧ CallSimX q ws m F genv o μ1 xc x1 cvc clc dt' kV st1 s1 kL := by
  obtain ⟨μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, hxc, -, hsim⟩ := resumeOK_caller_depth h
  refine ⟨μ1, xc, x1, cvc, clc, dt', kV, st1, s1, kL, ?_, hsim⟩
  rintro rfl
  exact not_caller_at_depth hy hxc

/-! ## At `recurse.ll` -/

open Equiv.Corr.Examples (recurseV recurseM)
open Equiv.Whole.RelEntryExamples (recurseW)

/-- **Mutations at the instance.** `recurse_lk_postcall`'s position `x1` (callee entry of `@main`'s
`call @f(i32 1000)`, one caller) has a lock `Lk`. Its continuation is not `swallowK` (the callee's
UB is not turned into a return of `@main`), and its resume stack's `CallSimX` is at a caller
position other than `x1` (so not at the callee's side of the call). -/
theorem recurse_resume_mutations (o : Orc) :
    ∃ (F : FTab) (genv : rmap dvalue) (x1 : VPos),
      x1.callers.length = 1 ∧ Lk recurseV recurseW recurseM F genv o 1 (pure []) x1 ∧
      (∀ μ sv0 dt0 sl0 r0 s0,
        ¬ ResumeOK recurseV recurseW recurseM F genv o μ x1 x1.callers sv0 dt0 sl0 (swallowK r0 s0)) ∧
      (∀ μ sv0 dt0 sl0 K, ResumeOK recurseV recurseW recurseM F genv o μ x1 x1.callers sv0 dt0 sl0 K →
        ∃ (μ1 : MemMap) (xc x1' : VPos) (cvc : SegV) (clc : SegL) (dt' : dtyp)
          (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS) (s1 : St)
          (kL : (LLVM2Lean.IR.CallTarget → LLVM2Lean.IR.M Ret) → Ret → St →
            FVM.T Event (Except Outcome ((LLVM2Lean.IR.Label × LLVM2Lean.IR.Env) ⊕ Ret) × St)),
          xc ≠ x1 ∧ CallSimX recurseV recurseW recurseM F genv o μ1 xc x1' cvc clc dt' kV st1 s1 kL) := by
  obtain ⟨F, genv, x1, hlen, hLk⟩ := Equiv.Whole.PrefixLockLkPostCall.recurse_lk_postcall o
  obtain ⟨c, hc⟩ : ∃ c, x1.callers = [c] := List.length_eq_one_iff.mp hlen
  refine ⟨F, genv, x1, hlen, hLk, fun μ sv0 dt0 sl0 r0 s0 => ?_, fun μ sv0 dt0 sl0 K h => ?_⟩
  · rw [hc]; exact not_resumeOK_swallow _ _ _ _ _ _ μ x1 c [] sv0 dt0 sl0 r0 s0
  · rw [hc] at h
    exact resumeOK_caller_ne h x1 hc

/-- The lock at `recurse.ll`'s post-call position: its own continuation is not `swallowK`. -/
theorem recurse_lk_not_swallow (o : Orc) :
    ∃ (F : FTab) (genv : rmap dvalue) (x1 : VPos),
      x1.callers.length = 1 ∧ Lk recurseV recurseW recurseM F genv o 1 (pure []) x1 ∧
      ∀ r0 s0, ¬ ∃ (μ : MemMap) (cv : SegV) (cl : SegL),
        ResumeOK recurseV recurseW recurseM F genv o μ x1 x1.callers cv.s0 cv.dt cl.s0 (swallowK r0 s0) := by
  obtain ⟨F, genv, x1, hlen, hLk, hsw, -⟩ := recurse_resume_mutations o
  exact ⟨F, genv, x1, hlen, hLk, fun r0 s0 ⟨μ, cv, cl, h⟩ => hsw μ _ _ _ r0 s0 h⟩

end Equiv.Whole.PrefixLockResumeMut
