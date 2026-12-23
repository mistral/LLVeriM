; argc-drop lockex mutation (F3): stores through argv[0] at offset 4, inside the string block of
; "todo" (5 bytes) and past the end of the string block of "x" (2 bytes). Outside F6 (argv is used).
define i32 @main(i32 %argc, ptr %argv) {
  %s = load ptr, ptr %argv
  %p = getelementptr i8, ptr %s, i64 4
  store i8 65, ptr %p
  ret i32 0
}
