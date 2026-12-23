; argc-drop vtap probe (AccOffP rule-6 control): a store of argc through `ptr undef` at a reached
; head. InF6; the address evaluates to `.ptr .poison` in LLVM2Lean, so `AccOff` fails and `AccOffP`
; (8a2ed6ca1) holds. The access is UB on both sides and writes no block.
define i32 @main(i32 %argc, ptr %argv) {
  store i32 %argc, ptr undef, align 4
  ret i32 0
}
