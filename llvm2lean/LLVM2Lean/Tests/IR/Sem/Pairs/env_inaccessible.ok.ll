; Control: `@f` may write inaccessible memory too.
declare void @ext() memory(inaccessiblemem: write)
define void @f() memory(argmem: readwrite, inaccessiblemem: write) {
  call void @ext()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
