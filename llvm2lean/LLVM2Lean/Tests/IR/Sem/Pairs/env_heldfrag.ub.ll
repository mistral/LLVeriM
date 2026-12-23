; `@ext` holds `%p` for the call only (`captures(none)`) and stores a pointer to the same block in
; `@G`, which LangRef allows; `@f` loads it after the call and writes through it. The copy's
; permissions ended when `@ext` returned (LangRef c46feed:3914-3917): UB.
@G = global ptr null
declare void @ext(ptr captures(none))
define void @f(ptr %p) {
  call void @ext(ptr %p)
  %q = load ptr, ptr @G
  store i32 7, ptr %q
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
