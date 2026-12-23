; Reach4 rule-6 witness of InboundsInObject4 (D-0007 kind): an inbounds gep 20 bytes into an 8-byte alloca.
define i32 @main() {
  %p = alloca [2 x i32], align 4
  %q = getelementptr inbounds i32, ptr %p, i64 5
  ret i32 0
}
