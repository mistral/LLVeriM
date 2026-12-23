; A global's initialiser leaves its padding zero (`encodeInit`; LLVM's code generator and constant
; folder; GCC torture `921117-1`): the `i64` over the padding byte 3 is 0. 0.
%struct.s = type { [3 x i8], i32 }
@g = dso_local global %struct.s zeroinitializer, align 8
define i32 @main() {
entry:
  %v = load i64, ptr @g, align 8
  %c = icmp eq i64 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
