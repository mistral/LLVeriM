; Pointers computed from two label addresses, compared: UB (ledger row R38, step 1; LangRef
; c46feed:5620-5627). llubi: ret 2; opt -O2: ret 1.
define i32 @main() {
entry:
  %p = getelementptr i8, ptr blockaddress(@main, %d1), i64 1
  %q = getelementptr i8, ptr blockaddress(@main, %d2), i64 1
  %c = icmp eq ptr %p, %q
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
d1:
  ret i32 3
d2:
  ret i32 4
}
