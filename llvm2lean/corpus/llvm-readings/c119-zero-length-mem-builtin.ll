; A zero-length `memcpy`, `memmove` and `memset` call, under a declaration whose `memory(...)` forbids
; the writes the call would make at a positive length: `memory(argmem: read)`, `memory(none)`. No byte is
; accessed, so no write is made. InstCombine's library-call simplifier turns each call into the
; `llvm.memcpy`, `llvm.memmove` or `llvm.memset` intrinsic, which takes no memory attribute from the
; declaration, and the zero-length intrinsic is deleted (`c119-zero-length-mem-builtin.instcombine.ll`):
; the call is not judged on a row it does not use. No `main`: an `opt` case, one entry per call shape.
; CLANG: no
; LangRef c46feed:2286-2288: `argmem: write` and `none` forbid a write to the location; a
; call that accesses no byte writes none. Ours: defined (`Fn.effectsOn`: a zero length accesses no
; argument memory).
; PASSES: instcombine
; ENTRIES: cp mv st
declare ptr @memcpy(ptr, ptr, i64) memory(argmem: read)
declare ptr @memmove(ptr, ptr, i64) memory(none)
declare ptr @memset(ptr, i32, i64) memory(argmem: read)
@g = global [4 x i8] zeroinitializer
define i32 @cp() {
  %a = alloca [4 x i8]
  %r = call ptr @memcpy(ptr %a, ptr @g, i64 0)
  ret i32 0
}
define i32 @mv() {
  %a = alloca [4 x i8]
  %r = call ptr @memmove(ptr %a, ptr @g, i64 0)
  ret i32 0
}
define i32 @st() {
  %a = alloca [4 x i8]
  %r = call ptr @memset(ptr %a, i32 0, i64 0)
  ret i32 0
}
