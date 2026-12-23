; FragmentX argvUnused mutation (argvUnused, D-0020): @main reads argv's memory (the pointer array) at i64.
define i32 @main(i32 %argc, ptr %argv) {
  %x = load i64, ptr %argv, align 8
  %r = trunc i64 %x to i32
  ret i32 %r
}
