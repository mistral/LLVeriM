; argc-drop lockex: an argc @main that writes off the argv
; blocks (store to @g) and reads it back. StepStrSim's reached instance and the lock facts.
@g = global i32 0

define i32 @main(i32 %argc, ptr %argv) {
  store i32 %argc, ptr @g
  %v = load i32, ptr @g
  ret i32 %v
}
