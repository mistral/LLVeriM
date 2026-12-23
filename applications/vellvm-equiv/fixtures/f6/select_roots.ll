; select_sim6's root branch: `%r` is a `select` of two
; malloc roots, so it is a root itself (mallocRootsD = [%a, %b, %r]) and select_sim6 takes the
; RelF4.rootCode_cases select arm of StepSideF6.stepSide6_fresh' (llF4_push_copy). Both sides return 7.
; 16-byte blocks, so both malloc addresses are 16-aligned and E3 is reached (no AddrAdmissible miss).
declare ptr @malloc(i64)
define i32 @main() {
  %a = call ptr @malloc(i64 16)
  %b = call ptr @malloc(i64 16)
  %c = icmp eq i32 1, 1
  %r = select i1 %c, ptr %a, ptr %b
  store i32 7, ptr %r, align 4
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
