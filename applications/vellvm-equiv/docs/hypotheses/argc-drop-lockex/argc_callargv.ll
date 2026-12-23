; argc-drop avoid.call mutation: @main passes %argv to a defined function. Outside F6 (argv is
; used), so callRel_of's "no argument is @main's argv level" fails: the new pending call's argument
; points into the argv array, and StrRegs' target clause (F1) fails at the call.
define i32 @main(i32 %argc, ptr %argv) {
  call void @use(ptr %argv)
  ret i32 0
}

define void @use(ptr %p) {
  ret void
}
