import LLVM2Lean.IR.Sem.Operand

/-!
# Running `M` at fixed oracles

Runs a computation of the LLVM instance's monad at fixed oracles, by default the zero oracle on a
state whose memory is `Mem.empty` with one frame pushed (`st0`), and reports the result or
outcome, the events and the final state. For tests and for the `#guard` checks of proofs about
concrete programs (`LLVM2Lean/Tests/Bench/`): evaluation only, no lemma.
-/

namespace LLVM2Lean.IR.Harness
open LLVM2Lean FVM LLVM2Lean.IR

/-- A state with an empty memory and one frame (so `alloca` works). -/
def st0 : St := { mem := Mem.empty.pushFrame }

/-- Run `x` at oracles `o` from `s`: `none` if it diverges. -/
def runAt {α : Type} (x : M α) (o : Orc := Orc.zero) (s : St := st0) :
    Option (List Event × Except Outcome α × St) :=
  match x.run o s with
  | .ret l (r, s') => some (l, r, s')
  | .div _ => none

/-- The result or outcome of a run. -/
def res {α : Type} (x : M α) (o : Orc := Orc.zero) (s : St := st0) : Option (Except Outcome α) :=
  (runAt x o s).map (·.2.1)

/-- The run ended in UB. -/
def isUB {α : Type} (x : M α) (o : Orc := Orc.zero) (s : St := st0) : Bool :=
  match res x o s with
  | some (.error (.ub _)) => true
  | _ => false

/-- The run ended as unsupported. -/
def isUnsupported {α : Type} (x : M α) (o : Orc := Orc.zero) (s : St := st0) : Bool :=
  match res x o s with
  | some (.error (.unsupported _)) => true
  | _ => false

/-- The value a run returns, if it returns one. -/
def value? {α : Type} (x : M α) (o : Orc := Orc.zero) (s : St := st0) : Option α :=
  match res x o s with
  | some (.ok v) => some v
  | _ => none

end LLVM2Lean.IR.Harness
