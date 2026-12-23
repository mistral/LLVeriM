; The same global zero-initialised: its padding is zero, as LLVM emits and folds it.
%struct.s = type { [3 x i8], i32 }
@g = dso_local global %struct.s zeroinitializer, align 8
define i32 @main() {
entry:
  %p = getelementptr inbounds i8, ptr @g, i64 3
  %v = load i8, ptr %p, align 1
  %c = icmp eq i8 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
