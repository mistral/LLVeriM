; `@f` may not write through its argument (`argmem: read`); `@cap`, which may write, so may keep
; the argument, keeps it, and a later external call writes the block through it.
@G = global ptr null
declare void @cap(ptr)
declare void @ext()
define void @f(ptr %p) memory(readwrite, argmem: read) {
  call void @cap(ptr %p)
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
