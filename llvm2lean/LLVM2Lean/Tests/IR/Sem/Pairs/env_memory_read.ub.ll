; `@f` may read only argument memory; the external function it calls may read `@G`.
@G = global i32 5
declare void @ext() memory(read, inaccessiblemem: none, errnomem: none)
define void @f() memory(argmem: read) {
  call void @ext()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
