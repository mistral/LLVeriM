; `@g` is `memory(none)`, so a callback into `@cb`, which writes `@G`, may break its
; attributes (`callbackFits`): the environment's callback answer is `unsupported`.
@G = global i32 0
declare i32 @g(i32) memory(none) nounwind willreturn nosync
define void @cb() {
  store i32 5, ptr @G
  ret void
}
define i32 @f(i32 %x) memory(none) nosync {
  %r = call i32 @g(i32 %x)
  ret i32 %r
}
define i32 @main() {
  %r = call i32 @f(i32 1)
  ret i32 %r
}
