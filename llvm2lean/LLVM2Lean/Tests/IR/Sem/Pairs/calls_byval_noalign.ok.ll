; Control of calls/byval_noalign.ll (unsupported, not UB): the byval argument has an align, and its
; source is the start of the 8-aligned object.
define i64 @take(ptr byval(i64) align 8 %c) noinline {
  %v = load i64, ptr %c, align 8
  ret i64 %v
}
define i32 @main() {
  %a = alloca [16 x i8], align 8
  store i64 4, ptr %a, align 8
  %r = call i64 @take(ptr byval(i64) align 8 %a)
  %t = trunc i64 %r to i32
  ret i32 %t
}
