; D-0034: fast-math flag ninf with an infinite operand: the result is poison (LangRef c46feed:4474-4477).
; Branching on it is UB (c46feed: br on poison). Without the flag, the fcmp is false.
;
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %c = fcmp ninf ueq float 0x47EFFFFFE0000000, 0xFFF0000000000000
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 0
}
