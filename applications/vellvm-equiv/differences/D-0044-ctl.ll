define i32 @main() {
entry:
  %a = alloca i32, align 4
  store [0 x i32] zeroinitializer, ptr %a
  %v = load {}, ptr %a
  %q = getelementptr i8, ptr %a, i64 4
  store {} zeroinitializer, ptr %q
  %w = load [0 x i32], ptr %q
  ret i32 0
}
