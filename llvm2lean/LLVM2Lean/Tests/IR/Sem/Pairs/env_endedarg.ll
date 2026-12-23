; `@keep` stores its `captures(none)` parameter in `@G`, which the environment can name, and
; returns; then `@ext` runs. The copy in `@G` carries `@keep`'s root, whose permissions ended at the
; return (LangRef c46feed:3914-3917): the environment may not use it, so `%a` does not escape and
; `@ext`'s havoc cannot write it.
@G = global ptr null
declare void @ext()
define void @keep(ptr captures(none) %p) {
  store ptr %p, ptr @G
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @keep(ptr %a)
  call void @ext()
  %v = load i32, ptr %a
  ret i32 %v
}
