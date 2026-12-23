; argc-drop avoid.ops.cast rule 6: an argc @main whose
; body runs opRunOn_gep, opRunOn_ptrtoint and opRunOn_inttoptr off the argv blocks: a gep into @g,
; its ptrtoint (which escapes @g's block) and an inttoptr of that integer, whose slice contributor
; is the gep's register; then a load through the result (argv unused).
@g = global [4 x i8] zeroinitializer

define i32 @main(i32 %argc, ptr %argv) {
  %q = getelementptr i8, ptr @g, i64 1
  %i = ptrtoint ptr %q to i64
  %r = inttoptr i64 %i to ptr
  %v = load i8, ptr %r
  %w = zext i8 %v to i32
  ret i32 %w
}
