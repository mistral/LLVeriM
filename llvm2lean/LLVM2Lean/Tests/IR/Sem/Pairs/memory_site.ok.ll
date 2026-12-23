; memory(read) on a call site: the callee only reads.
@g = global i32 7
define i32 @f() {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f() memory(read)
  ret i32 %r
}
