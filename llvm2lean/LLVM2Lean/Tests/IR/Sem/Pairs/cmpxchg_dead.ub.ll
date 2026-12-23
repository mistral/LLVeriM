; A `cmpxchg` on a stack object outside its lifetime: the value read is poison (LangRef c46feed:
; 3830-3832), and LangRef gives no result for its comparison with `6` (`unsupported`, never a failed
; `cmpxchg`). The control's object is alive: the comparison fails, and the `cmpxchg` is a load.
declare void @llvm.lifetime.end.p0(ptr)

define i32 @main() {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}
