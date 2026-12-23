; argc-drop avoid.call rule 6: an argc @main that calls a
; defined function with %argc (callCase's callee arm), then a tail call, and reads @g back.
@g = global i32 0

define i32 @main(i32 %argc, ptr %argv) {
  call void @set(i32 %argc)
  %v = tail call i32 @get()
  ret i32 %v
}

define void @set(i32 %x) {
  store i32 %x, ptr @g
  ret void
}

define i32 @get() {
  %v = load i32, ptr @g
  ret i32 %v
}
