@a = global [2 x i32] [i32 1, i32 2]
@p = global ptr @a

define i32 @main() {
  %q = load ptr, ptr @p, align 8
  %x = load i32, ptr %q, align 4
  ret i32 %x
}
