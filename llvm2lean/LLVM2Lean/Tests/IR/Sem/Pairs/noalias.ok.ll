; noalias: the two arguments are distinct objects.
define i32 @na(ptr noalias %p, ptr %q) {
  store i32 1, ptr %p
  %v = load i32, ptr %q
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  %b = alloca i32
  store i32 7, ptr %b
  %v = call i32 @na(ptr %a, ptr %b)
  ret i32 %v
}
