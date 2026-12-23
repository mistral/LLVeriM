; Uninitialised memory: the alloca is initialised before the load.
define i32 @main() {
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  %v = load i32, ptr %a, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}
