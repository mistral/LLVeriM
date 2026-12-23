; P3d F4: globalOk: a struct global (padFree, D-0027), field getelementptr
@s = global {i32, i32} {i32 4, i32 8}

define i32 @main() {
  %f = getelementptr inbounds {i32, i32}, ptr @s, i32 0, i32 1
  %x = load i32, ptr %f, align 4
  store i32 100, ptr @s, align 4
  %v = load {i32, i32}, ptr @s, align 4
  %y = extractvalue {i32, i32} %v, 0
  %r = add i32 %x, %y
  ret i32 %r
}
