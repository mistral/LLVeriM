; memory(write) (LangRef `memory`): @f's load of the argument is a read before any write, poison for
; that load only ("Only writes to the location are observable outside the function call"), so
; main reads its buffer's 5 back after the call. The shape LICM makes when it hoists the load out
; of a loop that never runs (`LICM/scalar-promote.ll`,
; test_hoistable_existing_load_sinkable_store_writeonly).
@buf = global [8 x i8] c"\05\00\00\00\00\00\00\00"
define i8 @f(ptr dereferenceable(8) %ptr) memory(write) {
entry:
  %inc = load i8, ptr %ptr, align 1
  br label %loop
loop:
  br i1 false, label %body, label %exit
body:
  store i8 %inc, ptr %ptr, align 1
  br label %loop
exit:
  ret i8 0
}
define i32 @main() {
  %r = call i8 @f(ptr @buf)
  %v = load i8, ptr @buf, align 1
  %z = zext i8 %v to i32
  ret i32 %z
}
