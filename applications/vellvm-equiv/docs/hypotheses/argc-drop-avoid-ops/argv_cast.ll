; argc-drop avoid.ops.cast mutation (outside F6: argv is used). gep: %q points into the argv array;
; ptrtoint: converting %argv escapes the argv array's block; inttoptr: %r's resolved contributor
; (its slice names %argv) is the argv array. Each breaks StrAvAt after its step.
define i32 @main(i32 %argc, ptr %argv) {
  %q = getelementptr i8, ptr %argv, i64 8
  %i = ptrtoint ptr %argv to i64
  %r = inttoptr i64 %i to ptr
  ret i32 0
}
