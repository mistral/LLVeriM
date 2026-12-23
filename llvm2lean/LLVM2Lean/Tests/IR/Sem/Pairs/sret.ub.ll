; sret (LangRef "Parameter Attributes"): the caller passes a 4-byte object for an 8-byte struct.
%struct.S = type { i32, i32 }
define void @mk(ptr sret(%struct.S) align 4 %r) {
  store i32 1, ptr %r, align 4
  %b = getelementptr inbounds i8, ptr %r, i64 4
  store i32 2, ptr %b, align 4
  ret void
}
define i32 @main() {
  %s = alloca i32, align 4
  call void @mk(ptr sret(%struct.S) align 4 %s)
  %v = load i32, ptr %s, align 4
  ret i32 %v
}
