; argc-drop vtap probe (AccOffP rule-6 control): a load through `ptr poison` at a reached head. InF6;
; the access operand evaluates to `.ptr .poison`, so `AccOff` fails and `AccOffP` (8a2ed6ca1) holds.
; The access is UB on both sides and reads no block.
define i32 @main(i32 %argc, ptr %argv) {
  %v = load i32, ptr poison, align 4
  ret i32 %v
}
