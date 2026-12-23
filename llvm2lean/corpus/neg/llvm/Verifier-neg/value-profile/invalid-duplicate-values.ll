define void @test(ptr %0) {
  call void %0(), !prof !0
  ret void
}
!0 = !{!"VP", i32 0, i64 1234, i64 72657670687977694852, i64 1, i64 72657670687977694852, i64 2}
; INVALID-DUPLICATE-VALUES: VP !prof should not have duplicate profile values

