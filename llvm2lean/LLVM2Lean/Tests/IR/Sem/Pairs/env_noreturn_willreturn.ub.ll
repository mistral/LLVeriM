; An external function declared noreturn, willreturn and nounwind: no end of the call is defined,
; so the call is UB whatever the environment answers (Callback.FnAttrs.envNoAction).
define i32 @main() {
  call void @g()
  ret i32 0
}
declare void @g() noreturn willreturn nounwind
