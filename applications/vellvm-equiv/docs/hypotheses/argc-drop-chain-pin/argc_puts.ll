; CallF6's .decl arm fixture: an argc @main that
; calls the declared library @puts on a string global (result unused) and returns %argc. In F6.
@s = private constant [3 x i8] c"hi\00"

declare i32 @puts(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %r = call i32 @puts(ptr @s)
  ret i32 %argc
}
