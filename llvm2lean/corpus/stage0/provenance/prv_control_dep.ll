; Provenance through integers: the address is rebuilt bit by bit under branches on its bits, so it
; depends on ptrtoint %a by control only, which does not contribute. Ours: unsupported.
; llubi: ret 27.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = alloca i32, align 4
  store i32 27, ptr %a, align 4
  %x = ptrtoint ptr %a to i64
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %i1, %next ]
  %y = phi i64 [ 0, %entry ], [ %y2, %next ]
  %bits = lshr i64 %x, %i
  %bit = and i64 %bits, 1
  %set = icmp ne i64 %bit, 0
  br i1 %set, label %one, label %next
one:
  %m = shl i64 1, %i
  %y1 = or i64 %y, %m
  br label %next
next:
  %y2 = phi i64 [ %y1, %one ], [ %y, %loop ]
  %i1 = add i64 %i, 1
  %done = icmp eq i64 %i1, 64
  br i1 %done, label %exit, label %loop
exit:
  %r = inttoptr i64 %y2 to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
