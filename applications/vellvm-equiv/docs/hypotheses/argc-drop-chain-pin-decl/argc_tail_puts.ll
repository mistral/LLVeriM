; rule 6 fixture (RetResumeDecl into a tail
; frame): an argc @main with no alloca and no byval parameter that `tail` calls the declared @puts on
; a global string, leaves the result unused (D-0019) and returns %argc. F4 admits `tail` here: callX
; allows it in an alloca-free function, and heapNoTail / memIntrNoTail only exclude malloc/free and the
; memory intrinsics. The declaration returns into @main's frame suspended with tail = true.
@s = global [3 x i8] c"hi\00"
declare i32 @puts(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %r = tail call i32 @puts(ptr @s)
  ret i32 %argc
}
