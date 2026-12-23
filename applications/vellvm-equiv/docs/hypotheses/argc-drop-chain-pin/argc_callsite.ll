; rule 6 (CallF6's .fn arm needs c.site = {}): an
; argc @main whose call of the defined @get carries a call-site attribute (`nounwind`), so the
; pending call's site is not empty. Outside F6 (F6's calls have no attributes).
define i32 @main(i32 %argc, ptr %argv) {
  %v = call i32 @get() #0
  ret i32 %v
}

define i32 @get() {
  ret i32 0
}

attributes #0 = { nounwind }
