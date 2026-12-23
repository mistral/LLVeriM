; reduced from a generated F3 program (seed 1254)
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

define i32 @main() {
entry:
  %p13 = alloca i64, align 16
  store i64 -4182470795218163037, ptr %p13
  %v14 = load i1, ptr %p13
  br i1 %v14, label %Lt1, label %Lf2
Lt1:
  br label %Lm3
Lf2:
  br label %Lm3
Lm3:
  ret i32 0
}
