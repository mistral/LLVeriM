; Mutation fixture: @main passes argv[0], a pointer into
; the argv string block, to @puts. Its run reaches an acting @puts environment frame whose
; argument points into the string block, where PutsArgStr (and CStrOff) fails.
declare i32 @puts(ptr)

define i32 @main(i32 %argc, ptr %argv) {
  %p = load ptr, ptr %argv
  %a = call i32 @puts(ptr %p)
  ret i32 0
}
