; The source of `licm_write_unread.ok.ll`, before LICM: the load is in a loop that never runs.
@buf = global [8 x i8] c"\05\00\00\00\00\00\00\00"
define i8 @f(ptr dereferenceable(8) %ptr, i8 %start) memory(write) {
entry:
  br label %loop.header
loop.header:
  br i1 false, label %loop.latch, label %exit
loop.latch:
  %inc = load i8, ptr %ptr, align 1
  store i8 %inc, ptr null, align 1
  br label %loop.header
exit:
  ret i8 0
}
define i32 @main() {
  %r = call i8 @f(ptr @buf, i8 0)
  %v = load i8, ptr @buf, align 1
  %z = zext i8 %v to i32
  ret i32 %z
}
