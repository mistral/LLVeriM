; puts without noreturn: ret 0, prints ab.
@.s = private unnamed_addr constant [3 x i8] c"ab\00"
define i32 @main() {
  %r = call i32 @puts(ptr @.s)
  ret i32 0
}
declare i32 @puts(ptr)
