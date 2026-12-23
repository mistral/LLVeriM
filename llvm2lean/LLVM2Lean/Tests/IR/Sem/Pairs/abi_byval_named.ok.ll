; byval(%A) on both sides of the call.
%A = type { i32 }
%B = type { i32 }
define i32 @g(ptr byval(%A) align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca %A, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr byval(%A) align 4 %a)
  ret i32 %r
}
