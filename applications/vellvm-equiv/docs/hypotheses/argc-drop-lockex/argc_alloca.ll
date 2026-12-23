; argc-drop F5 at rule 6: an argc @main whose run
; places a new block (alloca) after argvSetupL. StrLow holds at every reached configuration when the
; alloca's answer is low (oracleOf6's shape) and fails after the alloca when it is above argvLow.
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32
  store i32 %argc, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
