; `@take` holds `@A` for the call only (`captures(none)`) and hands a pointer into it to the
; callback `@put`, which stores it in `@G`. The environment may not use that pointer once `@take` has
; returned (LangRef c46feed:3914-3917), so `@A` does not escape through `@G`. `@poke` may still
; load that pointer, and an access through it is judged through a root set the environment may or
; may not hold: `unsupported`.
@A = internal global i32 1
@G = global ptr null
declare void @take(ptr captures(none))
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
