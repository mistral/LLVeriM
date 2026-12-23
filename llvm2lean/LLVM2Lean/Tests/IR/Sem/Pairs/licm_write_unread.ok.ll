; Regression, from LICM (`LICM/scalar-promote.ll`, test_hoistable_existing_load_sinkable_store_
; writeonly, reduced): LICM hoists the load of %ptr out of a loop that never runs, in a
; memory(write) function. The hoisted load reads before any write, so it is poison, for itself
; only: main's buffer keeps its bytes after the call, and main reads its 5 back, as in the source
; (`licm_write_unread_src.ok.ll`), where the load stays in the loop and never runs.
@buf = global [8 x i8] c"\05\00\00\00\00\00\00\00"
define i8 @f(ptr dereferenceable(8) %ptr, i8 %start) memory(write) {
entry:
  %inc = load i8, ptr %ptr, align 1
  br label %loop.header
loop.header:
  br i1 false, label %loop.latch, label %exit
loop.latch:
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
