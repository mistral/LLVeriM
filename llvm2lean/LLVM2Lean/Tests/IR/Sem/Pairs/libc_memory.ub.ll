; malloc declared memory(none): the built-in's allocation-state access breaks it (Libc.prelude).
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  ret i32 0
}
declare ptr @malloc(i64) memory(none)
