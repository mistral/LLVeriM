declare ptr @malloc(i64)

define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 0)
  %q = call ptr @malloc(i64 0)
  %c = icmp eq ptr %p, %q
  %z = zext i1 %c to i32
  %n = icmp eq ptr %p, null
  %nz = zext i1 %n to i32
  %nz2 = mul i32 %nz, 2
  %r = add i32 %z, %nz2
  ret i32 %r
}
