; memory(none) (LangRef "Function Attributes", `memory`): @f reads a global.
@g = global i32 7
define i32 @f() memory(none) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
