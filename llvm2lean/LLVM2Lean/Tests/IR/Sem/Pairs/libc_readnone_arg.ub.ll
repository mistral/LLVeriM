; puts declared with a readnone parameter: the built-in reads the string (Libc.prelude, Fn.argEffect).
@.s = private unnamed_addr constant [3 x i8] c"ab\00"
define i32 @main() {
  %r = call i32 @puts(ptr @.s)
  ret i32 0
}
declare i32 @puts(ptr readnone)
