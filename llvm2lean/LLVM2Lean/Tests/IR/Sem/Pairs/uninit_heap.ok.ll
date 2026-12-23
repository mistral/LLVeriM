; Uninitialised memory: calloc'd memory is zero.
declare ptr @calloc(i64, i64)
define i32 @main() {
  %m = call ptr @calloc(i64 1, i64 4)
  %v = load i32, ptr %m, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}
