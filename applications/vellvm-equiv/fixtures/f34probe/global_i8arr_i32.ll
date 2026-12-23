; F34-probe: a [4 x i8] global (ABI alignment 1) read as an aligned i32.
@g = global [4 x i8] c"\01\02\03\04"
define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
