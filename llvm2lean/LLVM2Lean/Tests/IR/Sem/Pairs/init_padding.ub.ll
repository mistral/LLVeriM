; A `store` of a struct fills its padding with undef (LangRef `store`), poison here: the `i64`
; over the padding byte 3 is poison, and the branch on it is UB (on undef, UB in LLVM as well).
%struct.s = type { [3 x i8], i32 }
define i32 @main() {
entry:
  %p = alloca %struct.s, align 8
  store %struct.s zeroinitializer, ptr %p, align 8
  %v = load i64, ptr %p, align 8
  %c = icmp eq i64 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
