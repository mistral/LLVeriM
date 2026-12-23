; A `tail` call of `llvm.memcpy` whose source is the caller's `alloca`.
; CLANG: yes
; LangRef c46feed:14193: the callee does not access the caller's allocas.
; Ours: UB (`Mem.tailAllocaMsg`).
; PASSES: dse
@g = global i32 0
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a
  tail call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr %a, i64 4, i1 false)
  store i32 0, ptr %a
  %v = load i32, ptr @g
  ret i32 %v
}
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
