; `@ext` holds `%a` for the call only (`captures(none)`) and stores a pointer to the same block in
; `@G`, which LangRef allows; it then calls back `@cb`, which writes through that copy while the
; call still runs, when the copy keeps its permissions (LangRef c46feed:3914-3932): defined.
@G = global ptr null
declare void @ext(ptr captures(none), ptr)
define void @cb() {
  %q = load ptr, ptr @G
  store i32 7, ptr %q
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @ext(ptr %a, ptr @cb)
  %v = load i32, ptr %a
  ret i32 %v
}
