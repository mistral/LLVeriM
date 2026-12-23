; Control: `@f` may read any memory.
@G = global i32 5
declare void @ext() memory(read, inaccessiblemem: none, errnomem: none)
define void @f() memory(read) {
  call void @ext()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
