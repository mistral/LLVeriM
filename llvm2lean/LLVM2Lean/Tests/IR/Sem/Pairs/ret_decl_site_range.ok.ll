; A call-site range without noundef on either side: the result is poison, unused.
@.s = private constant [3 x i8] c"hi\00"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call range(i32 0, 1) i32 @puts(ptr @.s)
  ret i32 5
}
