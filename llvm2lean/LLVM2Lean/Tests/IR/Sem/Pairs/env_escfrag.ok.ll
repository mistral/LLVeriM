; Control: `@take` may capture `@A`, which escapes, so `@poke` may write it.
@A = internal global i32 1
@G = global ptr null
declare void @take(ptr)
declare void @poke()
define void @put(ptr %p) {
  store ptr %p, ptr @G
  ret void
}
define i32 @main() {
  call void @take(ptr @A)
  call void @poke()
  %v = load i32, ptr @A
  ret i32 %v
}
