declare ptr @malloc(i64)

define i32 @main(i32 %argc, ptr %argv) {
  %p = call ptr @malloc(i64 65536)
  %n = icmp eq ptr %p, null
  %z = zext i1 %n to i32
  ret i32 %z
}
