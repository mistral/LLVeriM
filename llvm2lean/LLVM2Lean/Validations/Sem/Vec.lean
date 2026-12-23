import LLVM2Lean.IR.Sem.Step
import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.Tests.IR.Sem.EndToEnd
import LLVM2Lean.Validations.Value.Llubi.Part3

/-!
# Integer vector arithmetic: `Inst.bin` with a lane count

`bin` on `<n x iN>` runs lane by lane (`Val.binOp`, `IBinOp.runLanes`): poison stays in its lane,
and the instruction is UB when one lane is (`LangRef c46feed:11435-11436`).

* the instruction's types (`Inst.resultTy`, `Inst.opdTys`) and its shape check;
* every vector row (`vbin`) of the llubi-checked table, run as an instruction on constant vectors;
* programs through the front end, the checker and the run, against llubi 23.1.3.
-/

namespace LLVM2Lean.Validations.Sem.Vec

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness LLVM2Lean.Tests.IR.Sem.EndToEnd
open LLVM2Lean.Validations.Value.Llubi (parseBinOp parseIFlags parseLanes showLanes sameValue
  table43 table44 table45)

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- A constant vector of `iN` lanes; a poison lane is `poison`. -/
def vecLit {w : Nat} (xs : List (PVal w)) : Opd :=
  .const (.vec (.int w) (xs.map fun
    | .poison => .poison (.int w)
    | .val x => .int w x))

/-! ## Types and shape -/

#guard (Inst.bin .add {} 32 (.loc 0) (.loc 1) (some 4)).resultTy == .vec 4 (.int 32)
#guard (Inst.bin .add {} 32 (.loc 0) (.loc 1)).resultTy == .int 32
#guard (Inst.bin .udiv {} 64 (.loc 0) (.loc 1) (some 2)).opdTys.map (·.2) ==
  [.vec 2 (.int 64), .vec 2 (.int 64)]
-- A vector has at least one lane; the flag rule is the scalar one.
#guard (Inst.shapeOk {} (.bin .add {} 32 (.loc 0) (.loc 1) (some 2))).toBool
#guard !(Inst.shapeOk {} (.bin .add {} 32 (.loc 0) (.loc 1) (some 0))).toBool
#guard !(Inst.shapeOk {} (.bin .add { exact := true } 32 (.loc 0) (.loc 1) (some 2))).toBool

/-! ## The llubi rows, as instructions -/

/-- `bin` on two constant vectors, as `Inst.exec` runs it: the lanes, or `ub`. -/
def runVbin (op : IBinOp) (fl : IFlags) {w : Nat} (as bs : List (PVal w)) : String :=
  let x : M (List (PVal w)) := do
    (← (Inst.bin op fl w (vecLit as) (vecLit bs) (some as.length)).exec #[]).asIntLanes w
  if isUB x then "ub" else match value? x with
    | some xs => showLanes xs
    | none => "error"

/-- The `vbin` rows of a table on which the instruction and llubi disagree, with the model's
answer. -/
def vbinFailures (table : String) : List String :=
  (table.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filter (· ≠ "") with
    | ["vbin", op, fl, w, as, bs, expected] =>
      match w.toNat?, parseBinOp op with
      | some w, some op =>
        match parseLanes w as, parseLanes w bs with
        | some as, some bs =>
          let got := runVbin op (parseIFlags fl) as bs
          if sameValue w expected got then none else some s!"{line}  (model: {got})"
        | _, _ => some s!"unparsed: {line}"
      | _, _ => some s!"unparsed: {line}"
    | _ => none

/-- The number of `vbin` rows of a table. -/
def vbinRows (table : String) : Nat :=
  ((table.splitOn "\n").filter (·.startsWith "vbin ")).length

-- The rows exist (the generated tables hold them in these three parts) and all agree.
#guard 0 < vbinRows table43 + vbinRows table44 + vbinRows table45
#guard vbinFailures table43 == []
#guard vbinFailures table44 == []
#guard vbinFailures table45 == []

/-! ## Instructions -/

def i8s (xs : List Int) : List (PVal 8) := xs.map fun x => .val (BitVec.ofInt 8 x)

-- A zero divisor lane is UB, even next to a defined lane.
#guard runVbin .udiv {} (i8s [1, 2]) (i8s [1, 0]) == "ub"
#guard runVbin .srem {} (i8s [-128, 4]) (i8s [-1, 2]) == "ub"
-- A poison divisor lane is UB, as in the scalar rule.
#guard runVbin .udiv {} (i8s [1, 2]) [.val 1, .poison] == "ub"
-- `add nsw` poisons the overflowing lane only; an over-wide shift likewise.
#guard runVbin .add { nsw := true } (i8s [127, 1]) (i8s [1, 1]) == "P;2"
#guard runVbin .shl {} (i8s [1, 1]) (i8s [8, 7]) == "P;-128"
-- Operands of different lane counts are ill-formed (the checker rejects them): neither a value
-- nor UB.
def mismatch : M Val := (Inst.bin .add {} 8 (vecLit (i8s [1, 2])) (vecLit (i8s [1])) (some 2)).exec #[]
#guard (value? mismatch).isNone && !isUB mismatch

/-! ## Programs (each expected result is llubi 23.1.3's: main's status, UB, or invalid IR) -/

#guard result (runText "
define i32 @main() {
  %v = add <2 x i32> <i32 1, i32 2>, <i32 10, i32 20>
  %w = mul nuw <2 x i32> %v, splat (i32 3)
  %a = extractelement <2 x i32> %w, i32 0
  %b = extractelement <2 x i32> %w, i32 1
  %r = sub i32 %b, %a
  ret i32 %r
}
" "main") == "33"

-- `<2 x i64>` as the SLP vectoriser emits it, on arguments.
#guard result (runText "
define <2 x i64> @f(<2 x i64> %x, <2 x i64> %y) {
  %s = shl nuw nsw <2 x i64> %x, <i64 1, i64 2>
  %o = or disjoint <2 x i64> %s, %y
  %d = lshr exact <2 x i64> %o, splat (i64 1)
  ret <2 x i64> %d
}
define i32 @main() {
  %v = call <2 x i64> @f(<2 x i64> <i64 3, i64 5>, <2 x i64> <i64 0, i64 0>)
  %a = extractelement <2 x i64> %v, i32 0
  %b = extractelement <2 x i64> %v, i32 1
  %s = add i64 %a, %b
  %r = trunc i64 %s to i32
  ret i32 %r
}
" "main") == "13"

-- One zero lane of the divisor: UB.
#guard result (runText "
define <2 x i32> @f(<2 x i32> %d) {
  %q = sdiv <2 x i32> <i32 7, i32 9>, %d
  ret <2 x i32> %q
}
define i32 @main() {
  %q = call <2 x i32> @f(<2 x i32> <i32 1, i32 0>)
  ret i32 0
}
" "main") == "ub"

-- The overflowing lane is poison (branching on it is UB); the other lane is defined.
#guard result (runText "
define i32 @main() {
  %v = add nsw <2 x i32> <i32 2147483647, i32 1>, splat (i32 1)
  %b = extractelement <2 x i32> %v, i32 1
  ret i32 %b
}
" "main") == "2"
#guard result (runText "
define i32 @main() {
  %v = add nsw <2 x i32> <i32 2147483647, i32 1>, splat (i32 1)
  %a = extractelement <2 x i32> %v, i32 0
  %c = icmp eq i32 %a, 0
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
" "main") == "ub"

-- Integer arithmetic on a floating-point vector is invalid IR (llubi: "invalid operand type for
-- instruction").
#guard ((result (runText "
define i32 @main() {
  %v = add <2 x float> <float 1.0, float 2.0>, <float 1.0, float 2.0>
  ret i32 0
}
" "main")).splitOn "integer arithmetic on <2 x float> (LLVM: invalid").length == 2

end LLVM2Lean.Validations.Sem.Vec
