; rule 6, StoreInRange's BadPtrIntRange arm, control: ptrint_wrap.ll without the two geps.
; %x's address is in [0, 2^64), so the i128's high half is 0 on both sides.
define i32 @main() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  %i = ptrtoint ptr %x to i128
  %h = lshr i128 %i, 64
  %r = trunc i128 %h to i32
  ret i32 %r
}
