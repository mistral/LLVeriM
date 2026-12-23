; rule 6: argc_tail_puts.ll with an
; `alloca` in @main (D-0021's clause: `tail` only in a function without
; `alloca`). The `tail` call of @puts suspends @main's frame with tail = true while @main's memory frame
; owns a block, so the return's reveal moves the state.
@s = global [3 x i8] c"hi\00"
declare i32 @puts(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32
  %r = tail call i32 @puts(ptr @s)
  ret i32 %argc
}
