; Fixture: @main(argc, argv) calls the defined @f, whose
; body calls the declared library @puts on the string global @s (result unused, D-0019) and returns.
; Its run reaches each arm of CallArmsStmt: beginCall to a defined callee (@main's call @f),
; beginCall to a declaration (@f's call @puts), an acting @puts environment frame, and fnResume
; into @f and into @main.
@s = global [3 x i8] c"hi\00"

declare i32 @puts(ptr)

define i32 @f() {
  %a = call i32 @puts(ptr @s)
  ret i32 0
}

define i32 @main(i32 %argc, ptr %argv) {
  %r = call i32 @f()
  ret i32 %r
}
