; Control: `@cap` does not keep the argument; the environment reaches the block through `@G`,
; a pointer not based on `@f`'s argument, which `@f` may write through.
@G = global ptr null
declare void @cap(ptr captures(none))
declare void @ext()
define void @f(ptr %p) memory(readwrite, argmem: read) {
  call void @cap(ptr %p)
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  store ptr %a, ptr @G
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
