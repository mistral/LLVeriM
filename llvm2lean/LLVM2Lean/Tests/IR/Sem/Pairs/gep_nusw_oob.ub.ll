; `getelementptr inbounds` 8 elements past a [4 x i16]: out of bounds, poison, and the branch on the
; comparison is UB. The control's `getelementptr nusw` only forbids the address computation to
; wrap, which it does not: defined, 16 bytes past the array.
define i32 @main() {
  %a = alloca [4 x i16], align 2
  %r = getelementptr inbounds i16, ptr %a, i64 8
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %r to i64
  %d = sub i64 %j, %i
  %c = icmp eq i64 %d, 16
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
