define void @test(ptr %0) {
  call void %0(), !prof !0
  ret void
}
!0 = !{!"VP", i32 0, i64 100, !"oops", i64 50}
; INVALID-VALUE-NOT-CONST-INT: VP !prof value operand is not a const int
