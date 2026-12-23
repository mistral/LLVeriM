; !range metadata on a call to a declaration without noundef: the result is poison, unused.
@.s = private constant [3 x i8] c"hi\00"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @.s), !range !0
  ret i32 5
}
!0 = !{i32 0, i32 1}
