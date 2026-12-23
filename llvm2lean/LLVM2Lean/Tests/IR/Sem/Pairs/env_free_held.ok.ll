; Control: `@keep` does not keep `%p` (`captures(none)`); the environment holds `%m` only through
; `@G`, a pointer not based on `%p`, through which it may free the block (LangRef
; 23.1.3:1585-1586).
@G = global ptr null
declare ptr @malloc(i64)
declare void @keep(ptr captures(none))
declare void @rel()
define void @f(ptr nofree %p) {
  call void @keep(ptr %p)
  call void @rel()
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @G
  call void @f(ptr %m)
  ret i32 0
}
