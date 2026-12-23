; P3d F4: globalOk: getelementptr past a global's end, then a load (UB on both sides)
@g = global [2 x i32] [i32 1, i32 2]

define i32 @main() {
  %q = getelementptr [2 x i32], ptr @g, i64 0, i64 5
  %x = load i32, ptr %q, align 4
  ret i32 %x
}
