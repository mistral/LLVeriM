; !noundef on a load (LangRef "noundef Metadata"): the loaded value is poison.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 poison, ptr %a, align 4
  %v = load i32, ptr %a, align 4, !noundef !0
  ret i32 %v
}
!0 = !{}
