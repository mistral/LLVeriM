; As `c73` through `llvm.ptrmask` itself: InferAlignment gives the store and the load `align 16`
; (`c75-ptrmask-align.infer-alignment.ll`) and `-O2` also puts `align 16` on the call's result,
; beyond the `alloca`'s 4: the alignment holds in every run, at an offset into the block that
; depends on its placement. llubi 23.1.6 has no `llvm.ptrmask` (it stops at the call).
; CLANG: no
; LangRef c46feed:27947-27953. Ours (0.2.0): `unsupported` (`Mem.maskAlignedAccess`, an access the
; mask anchor aligns beyond its block); now defined (R52).
; PASSES: infer-alignment
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
@keep = global ptr null
define void @sink(ptr %x) noinline {
  store ptr %x, ptr @keep
  ret void
}
define i32 @main() {
  %a = alloca [64 x i8], align 4
  %p = getelementptr i8, ptr %a, i64 20
  %q = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 -16)
  call void @sink(ptr %a)
  store i32 7, ptr %q, align 1
  call void @sink(ptr %a)
  %v = load i32, ptr %q, align 1
  ret i32 %v
}
