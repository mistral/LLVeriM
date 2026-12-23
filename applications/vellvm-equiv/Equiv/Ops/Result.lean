import Equiv.Bridge.Val
import Vellvm.Semantics.EOU
import LLVM2Lean.IR.Value.Dyn

/-!
# `ResultRel`: the result of one operation on both sides

An operation of Vellvm's executable semantics (`eval_iop`, `eval_icmp`, the conversions of
`Vellvm/Semantics/DynamicValues.lean`) returns in `EOU dvalue` (`Vellvm/Semantics/EOU.lean:25`): a
value, which may be `DVALUE_Poison`, or `raise_ub`, `raise_oom`, `raise_error`.

The same operation of LLVM2Lean (`Val.binOp`, `Val.icmp`, … of `LLVM2Lean/IR/Value/Dyn.lean`) is
generic in its monad `m` (`[Monad m] [MonadExceptOf Outcome m]`) and reads neither the oracle nor the
state: the instruction step `Inst.exec` (`LLVM2Lean/IR/Sem/Inst.lean:475`) runs it in `MG H`, at
whatever oracle. We take it at `m := Except Outcome`, the smallest such monad: the result is a value
(poison inside, `PVal.poison`), or an `Outcome` (`LLVM2Lean/IR/Outcome.lean:43`). (Lifting the
statement to `MG H` is proved, not assumed: `binOp_MG` in `Equiv/Ops/IntArith.lean`.)

`ResultRel ι dt r x`, at the result type `dt`:

| Vellvm `r` | LLVM2Lean `x` | |
|---|---|---|
| `raise_ub _` | `.error (.ub _)` | UB to UB (the messages are not compared) |
| `raise_oom _` | `.error .oom` | out of memory to out of memory |
| `raise_ret v` | `.ok w` with `ValRel ι dt v w` | values; poison to poison is the case `ValRel.poison`: `DVALUE_Poison` against `Val.poisonOf t`, at a scalar `.int w .poison` (`ResultRel.poison_iff`) |
| `raise_error _` | anything | no claim: Vellvm's failure (`FailureE` once lifted, `Obs.lean`) |
| anything | `.error (.unsupported _)`, `.error (.illFormed _)` | no claim: LLVM2Lean's |

Everything else is unrelated: UB against a value, a value against UB, poison against a defined
value, and so on.

`ResultRel` contains the no-claim cases, so on its own it says nothing about an operation that one
side refuses. `ResultRel.Strict` is the same relation without them: both sides make a claim and the
claims agree. The theorems prove `Strict` where both sides are in scope (for scalar integers of
every width, poison included), so that no case hides in a no-claim branch.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome)

attribute [local instance] IPZ IPZTheory

/-- LLVM2Lean makes no claim on this outcome: `unsupported` and `illFormed`. -/
def Outcome.NoClaim : Outcome → Prop
  | .unsupported _ | .illFormed _ => True
  | _ => False

/-- **The result relation** of one operation (module docstring).

Warning: its no-claim cases relate Vellvm's `raise_error` and LLVM2Lean's
`unsupported`/`illFormed` to anything, whereas `Agree` (`Equiv/Obs.lean`) never counts a no-claim as
agreement. So `ResultRel` must never be the premise of an `Agree` conclusion; use
`ResultRel.Strict`, which is what every theorem proves. -/
inductive ResultRel (ι : PtrMap) (dt : dtyp) : EOU dvalue → Except Outcome Val → Prop where
  /-- UB to UB. -/
  | ub (s : _root_.string) (why : String) : ResultRel ι dt (.raise_ub s) (.error (.ub why))
  /-- Out of memory to out of memory. -/
  | oom (s : _root_.string) : ResultRel ι dt (.raise_oom s) (.error .oom)
  /-- Values, by the value bridge; poison to poison included. -/
  | val (v : dvalue) (w : Val) : ValRel ι dt v w → ResultRel ι dt (.raise_ret v) (.ok w)
  /-- No claim: Vellvm fails. -/
  | noClaimV (s : _root_.string) (x : Except Outcome Val) : ResultRel ι dt (.raise_error s) x
  /-- No claim: LLVM2Lean does not support the operation, or finds it ill-formed. -/
  | noClaimL (r : EOU dvalue) (e : Outcome) : Outcome.NoClaim e → ResultRel ι dt r (.error e)

/-- **The result relation, with both sides in scope**: `ResultRel` without its no-claim cases. -/
inductive ResultRel.Strict (ι : PtrMap) (dt : dtyp) : EOU dvalue → Except Outcome Val → Prop where
  | ub (s : _root_.string) (why : String) : ResultRel.Strict ι dt (.raise_ub s) (.error (.ub why))
  | oom (s : _root_.string) : ResultRel.Strict ι dt (.raise_oom s) (.error .oom)
  | val (v : dvalue) (w : Val) : ValRel ι dt v w → ResultRel.Strict ι dt (.raise_ret v) (.ok w)

theorem ResultRel.Strict.toResultRel {ι : PtrMap} {dt : dtyp} {r : EOU dvalue}
    {x : Except Outcome Val} : ResultRel.Strict ι dt r x → ResultRel ι dt r x
  | .ub s why => .ub s why
  | .oom s => .oom s
  | .val v w h => .val v w h

/-- `Strict` is `ResultRel` with both sides in scope. -/
theorem ResultRel.strict_iff {ι : PtrMap} {dt : dtyp} {r : EOU dvalue} {x : Except Outcome Val} :
    ResultRel.Strict ι dt r x ↔
      ResultRel ι dt r x ∧ (∀ s, r ≠ .raise_error s) ∧ (∀ e, x = .error e → ¬ Outcome.NoClaim e) := by
  constructor
  · intro h
    refine ⟨h.toResultRel, ?_, ?_⟩
    · intro s e; cases h <;> cases e
    · intro e he; cases h <;> cases he <;> simp [Outcome.NoClaim]
  · rintro ⟨h, hv, hl⟩
    cases h with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
    | val v w h => exact .val v w h
    | noClaimV s x => exact absurd rfl (hv s)
    | noClaimL r e he => exact absurd he (hl e rfl)

/-- Poison to poison, at a type with a counterpart `t`: Vellvm's `DVALUE_Poison` is related exactly
to LLVM2Lean's poison of `t` (`ValRel.poison_iff`). -/
theorem ResultRel.Strict.poison_iff {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t)
    (x : Except Outcome Val) :
    ResultRel.Strict ι dt (.raise_ret (.DVALUE_Base .DVALUE_Poison)) x ↔ x = .ok (Val.poisonOf t) := by
  constructor
  · intro h; cases h with
    | val _ w hv => rw [(ValRel.poison_iff ht w).1 hv]
  · rintro rfl; exact .val _ _ ((ValRel.poison_iff ht _).2 rfl)

/-- The checker of `ResultRel.Strict`. -/
def resultRelStrict? (ι : PtrMap) (dt : dtyp) : EOU dvalue → Except Outcome Val → Bool
  | .raise_ub _, .error (.ub _) => true
  | .raise_oom _, .error .oom => true
  | .raise_ret v, .ok w => valRel? ι dt v w
  | _, _ => false

theorem resultRelStrict?_iff {ι : PtrMap} {dt : dtyp} {r : EOU dvalue} {x : Except Outcome Val} :
    resultRelStrict? ι dt r x = true ↔ ResultRel.Strict ι dt r x := by
  constructor
  · intro h
    rcases r with s | s | s | v <;> rcases x with (_ | _ | _ | _ | _ | _ | _ | _) | w <;>
      simp [resultRelStrict?] at h
    · exact .oom s
    · exact .ub s _
    · exact .val v w (valRel?_sound h)
  · intro h; cases h with
    | ub => rfl
    | oom => rfl
    | val v w h => exact valRel?_complete h

instance ResultRel.Strict.decide (ι : PtrMap) (dt : dtyp) (r : EOU dvalue) (x : Except Outcome Val) :
    Decidable (ResultRel.Strict ι dt r x) :=
  decidable_of_iff _ resultRelStrict?_iff

end Equiv.Ops
