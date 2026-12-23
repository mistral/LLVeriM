; Hand-written negative case (scripts/neg): getelementptr indexing into a vector whose element type
; is not byte-addressable (`<2 x i1>`). Reduced from Verifier/gep-vector-non-byte-element.ll with a
; `main` returning the byte offset of lane 1.
; RUN: not llvm-as -disable-output %s 2>&1 | FileCheck %s
; CHECK: GEP into vector with non-byte-addressable element type

define i32 @main() {
  %p = alloca <2 x i1>
  %g = getelementptr <2 x i1>, ptr %p, i64 0, i64 1
  %d = ptrtoint ptr %g to i64
  %e = ptrtoint ptr %p to i64
  %s = sub i64 %d, %e
  %r = trunc i64 %s to i32
  ret i32 %r
}
