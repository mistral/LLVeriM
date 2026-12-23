; A returns_twice declaration that is never called: the module runs.
declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
entry:
  ret i32 7
}
