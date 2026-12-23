; argc-drop accinst: argc_store.ll with `align 4` on its
; store and load (D-0003). The reached strAcc_inst_of_mid instance's program.
@g = global i32 0

define i32 @main(i32 %argc, ptr %argv) {
  store i32 %argc, ptr @g, align 4
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
