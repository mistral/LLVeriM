; align (LangRef "Parameter Attributes"): an argument 4 bytes into an 8-aligned object is not
; 8-aligned, so poison, which noundef makes UB.
define i32 @f(ptr align 8 noundef %p) {
  ret i32 1
}
define i32 @main() {
  %a = alloca [2 x i64], align 8
  %q = getelementptr inbounds i8, ptr %a, i64 4
  %r = call i32 @f(ptr %q)
  ret i32 %r
}
