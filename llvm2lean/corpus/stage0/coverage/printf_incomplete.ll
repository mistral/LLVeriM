; UB: printf("x%"), a conversion specification without its conversion specifier, Libc.parseSpec; llubi: missing conversion specifier.
@.fmt = private unnamed_addr constant [3 x i8] c"x%\00"
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt)
  ret i32 0
}
declare i32 @printf(ptr, ...)
