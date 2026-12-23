; D-0038: an 8-byte load through inttoptr(ptrtoint @g4 + 4) reads the last 4 bytes of @g4 and the
; first 4 of the next global. The inttoptr result is based on @g4 only (the one pointer that
; contributes to its value), so the access is UB by LangRef c46feed:3838-3840 and :3869-3871.
;
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g4 = global i64 3334377052177515688
@g5 = global i64 7

define i32 @main() {
  %a = ptrtoint ptr @g4 to i64
  %b = add i64 %a, 4
  %p = inttoptr i64 %b to ptr
  %v = load i64, ptr %p, align 1
  %h = lshr i64 %v, 32
  %r = trunc i64 %h to i32
  ret i32 %r
}
