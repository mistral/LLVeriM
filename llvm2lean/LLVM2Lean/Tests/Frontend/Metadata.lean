import LLVM2Lean.Tests.Frontend.Common

/-!
# Tests of `LLVM2Lean.Frontend.Metadata`
-/

namespace LLVM2Lean.Tests.Frontend

open LLVM2Lean.Frontend
open LLVM2Lean.Frontend.Raw

def mdModule : Module := parse! "define i32 @f(ptr %p, i32 %n) {
entry:
  %v = load i32, ptr %p, align 4, !range !0, !noundef !1
  %q = load ptr, ptr %p, align 8, !nonnull !1, !align !2
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %j, %loop ]
  %j = add nsw i32 %i, 1
  %c = icmp slt i32 %j, %n
  br i1 %c, label %loop, label %exit, !llvm.loop !3
exit:
  ret i32 %v
}
!0 = !{i32 0, i32 10, i32 20, i32 30}
!1 = !{}
!2 = !{i64 16}
!3 = distinct !{!3, !4, !5}
!4 = !{!\"llvm.loop.mustprogress\"}
!5 = !{!\"llvm.loop.unroll.disable\"}"

def attachments : List (List (String × Md)) :=
  match mdModule.functions with
  | [f] => match f.body with
    | some bs => bs.flatMap fun b => b.insts.map (·.md) ++ [b.term.md]
    | none => []
  | _ => []

def attachment (kind : String) : Option Md :=
  attachments.findSome? fun md => (md.find? (·.1 == kind)).map (·.2)

#guard (attachment "range").bind mdModule.rangeMd? == some (.int 32, [(0, 10), (20, 30)])
#guard ((attachment "noundef").map mdModule.isEmptyMd) == some true
#guard ((attachment "nonnull").map mdModule.isEmptyMd) == some true
#guard (attachment "align").bind mdModule.alignMd? == some 16
#guard ((attachment "llvm.loop").map mdModule.loopProps) ==
  some ["llvm.loop.mustprogress", "llvm.loop.unroll.disable"]
#guard ((attachment "llvm.loop").map mdModule.loopMustProgress) == some true
-- References are followed.
#guard (parse! "!0 = !{!1}\n!1 = !{i64 3}").mdTuple? (.ref 0) == some [.ref 1]

/-! ## Malformed payloads are errors, with LLVM's verifier messages -/

def rangeErr (s : String) (w : Nat := 32) : String :=
  match (parse! s).mdIndex.decodeRange w (.ref 0) with
  | .ok _ => "ok"
  | .error e => e

#guard rangeErr "!0 = !{i32 0}" == "Unfinished range!"
#guard rangeErr "!0 = !{}" == "It should have at least one range!"
#guard rangeErr "!0 = !{i32 0, i64 4}" == "Range types must match instruction type!"
#guard rangeErr "!0 = !{i64 0, i64 4}" == "Range types must match instruction type!"
-- `!{i32 0, i32 0}` is the empty set: rejected, not "the interval [0, 0)".
#guard rangeErr "!0 = !{i32 0, i32 0}" == "Range must not be empty!"
#guard rangeErr "!0 = !{i32 5, i32 5}" == "The upper and lower limits cannot be the same value"
#guard rangeErr "!0 = !{i32 0, i32 10, i32 5, i32 20}" == "Intervals are overlapping"
#guard rangeErr "!0 = !{i32 20, i32 30, i32 0, i32 10}" == "Intervals are not in order"
#guard rangeErr "!0 = !{i32 0, i32 10, i32 10, i32 20}" == "Intervals are contiguous"
#guard rangeErr "!0 = !{i32 0, i32 10, i32 20, i32 30}" == "ok"
-- Order is by signed lower bound (`-5 < 20`), as LLVM checks it.
#guard rangeErr "!0 = !{i32 0, i32 10, i32 20, i32 30, i32 -5, i32 -1}" ==
  "Intervals are not in order"
-- A wrapping last interval, checked against the first (verdicts of `llvm-as` 23.1.3).
#guard rangeErr "!0 = !{i32 -10, i32 -5, i32 0, i32 10, i32 20, i32 -20}" == "ok"
#guard rangeErr "!0 = !{i32 -10, i32 -5, i32 0, i32 10, i32 20, i32 -10}" ==
  "Intervals are contiguous"
-- Bounds are reduced to the width: `i8 -1` is 255, a wrapping interval.
#guard ((parse! "!0 = !{i8 -1, i8 1}").mdIndex.decodeRange 8 (.ref 0)).toOption == some [(255, 1)]

def alignErr (s : String) : String :=
  match (parse! s).mdIndex.decodeAlign (.ref 0) with
  | .ok n => s!"ok {n}"
  | .error e => e

#guard alignErr "!0 = !{i64 16}" == "ok 16"
#guard alignErr "!0 = !{i64 3}" == "align metadata value must be a power of 2!"
#guard alignErr "!0 = !{i32 16}" == "align metadata value must be an i64!"
#guard alignErr "!0 = !{i64 4, i64 8}" == "align takes one operand!"
#guard alignErr "!0 = !{i64 8589934592}" == "alignment is larger that implementation defined limit"
#guard (parse! "!0 = !{i64 3}").alignMd? (.ref 0) == none

-- `!noundef`/`!nonnull` with a payload are errors, not "absent".
#guard (match (parse! "!0 = !{i32 1}").mdIndex.decodeFlag "noundef" (.ref 0) with
  | .error e => e == "noundef metadata must be empty"
  | .ok _ => false)
#guard ((parse! "!0 = !{}").mdIndex.decodeFlag "nonnull" (.ref 0)).toBool
#guard !(parse! "!0 = !{i32 1}").isEmptyMd (.ref 0)

end LLVM2Lean.Tests.Frontend
