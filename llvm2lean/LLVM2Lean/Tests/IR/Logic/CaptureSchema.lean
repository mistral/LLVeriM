import LLVM2Lean.IR.Syntax.Ast

/-!
# Experimental observational capture schema (test support only)

This schema studies address dependence and continuation access rights for one argument copy.
It is not an LLVM `captures` specification, changes no execution, and registers no call spec.
No library rule consumes it; the access histories and admissible variations are supplied by tests.

**Capture locations are not purely observational in LangRef.** Direct address inspection, such
as `ptrtoint`, is location-independent capture even when the integer only reaches the return
value (LangRef "Pointer Capture"). Ordinary return/trace observations cannot express that rule.
Tests modelling it must additionally record direct inspection on the other channel; accepting an
integer-return leak under this schema alone does not justify `captures(ret: address)`. A future
LLVM capture rule needs an execution-derived account of inspection and based-on pointer results.

An address variation keeps the rest of the call context fixed, including logical object contents,
other inputs and environment behavior. `valid` excludes layouts that cannot realize that context.
Observations must include every observable non-return effect: traces (finite or infinite), visible
memory, unwinding, exit/outcome and termination. They must not include private layout bookkeeping.
The return channel is the normal return value only; unwinding belongs to the other channel.

Behavior sets contain actual observations, not source-UB-as-top refinement behaviors. Matching
may choose different internal choices, but preserves restricted channels jointly. The schema is
model-relative until those choices of context and observation have a correspondence justification.
-/

namespace LLVM2Lean.Tests.IR.Logic.CaptureSchema

open LLVM2Lean.IR

/-- Allowed information on the normal-return and other channels of this test schema. A uniform
pair models the absence of a channel distinction; this does not elaborate an LLVM attribute. -/
structure Permissions where
  returned : Captures := .all
  other : Captures := .all
  deriving DecidableEq, Repr, Inhabited

def Permissions.uniform (c : Captures) : Permissions := ⟨c, c⟩

inductive Channel where
  | returned | other
  deriving DecidableEq, Repr, Inhabited

def Permissions.at (p : Permissions) : Channel → Captures
  | .returned => p.returned
  | .other => p.other

/-- Inputs indistinguishable by the address information this permission allows. Full capture
imposes no relation between different addresses; null-only capture hides every non-null bit. -/
def AddressEquivalent : CaptureAddress → BitVec 64 → BitVec 64 → Prop
  | .none, _, _ => True
  | .isNull, a, b => (a = 0 ↔ b = 0)
  | .all, a, b => a = b

/-- One whole-call observation. `returned = none` is not normal return: its outcome or divergence
is represented in `other`. The observation types may contain trace streams and visible memory. -/
structure Observation (R O : Type) where
  returned : Option R
  other : O

/-- Return values are compared only when both behaviors return normally. Whether either returns
is information on the other channel, not part of the returned value. -/
def ReturnValuesAgree {R : Type} : Option R → Option R → Prop
  | some r, some r' => r = r'
  | _, _ => True

/-- Every observed behavior at one admissible address has a behavior at the other address that
jointly matches the channels whose allowed information cannot distinguish the two inputs.
The other channel includes normal-return status as well as the supplied effects and outcomes.
Quantification over ordered address pairs gives both directions of behavior-set matching. -/
def AddressContract {R O : Type} (p : Permissions) (valid : BitVec 64 → Prop)
    (behaviors : BitVec 64 → Observation R O → Prop) : Prop :=
  ∀ a b, valid a → valid b →
    (AddressEquivalent p.returned.address a b ∨ AddressEquivalent p.other.address a b) →
    ∀ x, behaviors a x → ∃ y, behaviors b y ∧
      (AddressEquivalent p.returned.address a b → ReturnValuesAgree x.returned y.returned) ∧
      (AddressEquivalent p.other.address a b →
        x.returned.isSome = y.returned.isSome ∧ x.other = y.other)

/-- A potential memory access in a continuation. Its derivation must establish the particular
argument copy on which it is based and the channel through which it became available. Merely
storing or returning a pointer is not a memory access through that pointer. -/
structure Access where
  channel : Channel
  basedOnArgument : Bool
  afterExit : Bool
  write : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Rights after return or unwind: no provenance allows no access; read provenance forbids
stores only. Accesses during the call and through unrelated pointer copies are unaffected. -/
def AccessAllowed (p : Permissions) (a : Access) : Prop :=
  a.basedOnArgument = true → a.afterExit = true →
    match (p.at a.channel).provenance with
    | .none => False
    | .read => a.write = false
    | .all => True

/-- Every supplied based-on access after the call exits uses rights permitted on its channel.
This does not derive accesses from execution: tests must justify the predicate and its Boolean
fields. It restates the supplied rights obligation, rather than adding a runtime check. -/
def ProvenanceContract (p : Permissions) (accesses : Access → Prop) : Prop :=
  ∀ a, accesses a → AccessAllowed p a

/-- The two independent obligations for one argument in one fixed call context. Neither is
inferred from `Module.wf`, ordinary UB-freedom, or the permission-order laws. -/
structure Contract {R O : Type} (p : Permissions) (valid : BitVec 64 → Prop)
    (behaviors : BitVec 64 → Observation R O → Prop) (accesses : Access → Prop) : Prop where
  address : AddressContract p valid behaviors
  provenance : ProvenanceContract p accesses

end LLVM2Lean.Tests.IR.Logic.CaptureSchema
