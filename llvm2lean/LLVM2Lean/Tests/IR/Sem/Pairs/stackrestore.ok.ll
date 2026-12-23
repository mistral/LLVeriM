; stacksave/stackrestore around a VLA in a loop: ret 4.
define i32 @main() {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %n, %loop ]
  %sp = call ptr @llvm.stacksave.p0()
  %buf = alloca i32, i32 %i
  call void @llvm.stackrestore.p0(ptr %sp)
  %n = add i32 %i, 1
  %c = icmp ult i32 %n, 4
  br i1 %c, label %loop, label %done
done:
  ret i32 %n
}
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
