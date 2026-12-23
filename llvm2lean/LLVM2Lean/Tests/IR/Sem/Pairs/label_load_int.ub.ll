; A label address's bytes read back as an integer: poison (its bits may not be inspected), so the
; branch on them is UB. llubi: ret 1 or 2, by the label's address.
@tbl = global ptr blockaddress(@main, %d)
define i32 @main() {
entry:
  %i = load i64, ptr @tbl
  %b = and i64 %i, 1
  %c = icmp eq i64 %b, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
d:
  ret i32 3
}
