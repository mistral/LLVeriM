%s = type { i8, i32 }
@g = global %s { i8 1, i32 2 }

define i32 @main(i32 %argc, ptr %argv) {
  %q = getelementptr i8, ptr @g, i64 1
  %b = load i8, ptr %q
  %c = icmp eq i8 %b, 0
  br i1 %c, label %z, label %nz
z:
  ret i32 0
nz:
  ret i32 1
}
