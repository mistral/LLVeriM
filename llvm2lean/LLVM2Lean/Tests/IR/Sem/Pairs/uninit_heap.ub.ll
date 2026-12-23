; Over-approximation (allowlist rule 1): a branch on a load of uninitialised malloc'd memory.
declare ptr @malloc(i64)
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %v = load i32, ptr %m, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}
