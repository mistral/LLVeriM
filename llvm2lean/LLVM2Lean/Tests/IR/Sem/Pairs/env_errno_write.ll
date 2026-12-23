; `@seterr` may write `errno` only and reads no block, so `@f`'s `other: none` is
; respected: defined.
@G = global i32 5
declare void @seterr() memory(errnomem: write)
define void @f() memory(errnomem: write) {
  call void @seterr()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
