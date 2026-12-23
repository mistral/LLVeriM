; !noundef on a load: the loaded value is defined.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %v = load i32, ptr %a, align 4, !noundef !0
  ret i32 %v
}
!0 = !{}
