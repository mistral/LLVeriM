; Provenance through integers: a global initialised to ptrtoint(@g), loaded, then inttoptr;
; llubi exposes @g. Ours: unsupported, the integer reaches the cast through a load (integers
; carried through memory: stages 2-3). llubi: ret 5.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@g = global i32 5, align 4
@gp = global i64 ptrtoint (ptr @g to i64), align 8

define i32 @main() {
  %i = load i64, ptr @gp, align 8
  %r = inttoptr i64 %i to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
