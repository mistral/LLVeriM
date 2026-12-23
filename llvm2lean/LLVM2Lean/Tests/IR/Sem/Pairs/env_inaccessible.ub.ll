; `@f` may access only argument memory; the external function it calls writes inaccessible memory.
declare void @ext() memory(inaccessiblemem: write)
define void @f() memory(argmem: readwrite) {
  call void @ext()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
