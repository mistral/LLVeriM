; Reach4 rule-6 instance of InboundsInObject4: gep_oob_inbounds.ll with an in-object index (4 bytes into an 8-byte alloca).
define i32 @main() {
  %p = alloca [2 x i32], align 4
  %q = getelementptr inbounds i32, ptr %p, i64 1
  ret i32 0
}
