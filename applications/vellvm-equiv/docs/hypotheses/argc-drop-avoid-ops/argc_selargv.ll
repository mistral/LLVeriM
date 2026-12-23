; argc-drop avoid.ops mutation: a select returns %argv (outside F6: argv is used), so a register
; that is not argv's level holds a pointer into an argv block after the op step.
define i32 @main(i32 %argc, ptr %argv) {
  %c = icmp sgt i32 %argc, 0
  %p = select i1 %c, ptr %argv, ptr null
  ret i32 0
}
