; Hand-written negative case (scripts/neg): a definition of an `llvm.*` function. Reduced from
; Verifier/2006-12-12-IntrinsicDefine.ll with a `main` that calls it: the intrinsic would return 7,
; the (invalid) no-op definition 1.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: llvm intrinsics cannot be defined!

define void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1) {
  ret void
}

define i32 @main() {
  %a = alloca i32
  %b = alloca i32
  store i32 7, ptr %b
  store i32 1, ptr %a
  call void @llvm.memcpy.p0.p0.i64(ptr %a, ptr %b, i64 4, i1 false)
  %r = load i32, ptr %a
  ret i32 %r
}
