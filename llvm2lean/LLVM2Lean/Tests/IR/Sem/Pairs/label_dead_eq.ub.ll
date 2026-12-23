; Two unreachable label addresses compared (LangRef `blockaddress`: UB; opt -O2 folds main to
; `ret i32 1`). llubi --deterministic: ret 2.
define i32 @main() {
entry:
  %c = icmp eq ptr blockaddress(@main, %d1), blockaddress(@main, %d2)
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
