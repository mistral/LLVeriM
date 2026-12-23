; The align-up idiom `p + (-p & 15)` through `getelementptr`, in an `alloca` aligned to 4, then a
; store and a load through the result: as `c73`, InferAlignment and `-O2` give the accesses
; `align 4` (`c74-align-up-gep.infer-alignment.ll`).
; CLANG: no
; LangRef c46feed:27947-27953 (the expansion `c73` follows). Ours: defined, as `c73`.
; PASSES: infer-alignment
define i32 @main() {
  %a = alloca [64 x i8], align 4
  %p = getelementptr i8, ptr %a, i64 20
  %i = ptrtoint ptr %p to i64
  %n = sub i64 0, %i
  %off = and i64 %n, 15
  %q = getelementptr i8, ptr %p, i64 %off
  call void @sink(ptr %a)
  store i32 7, ptr %q, align 1
  call void @sink(ptr %a)
  %v = load i32, ptr %q, align 1
  ret i32 %v
}
@keep = global ptr null
define void @sink(ptr %x) noinline {
  store ptr %x, ptr @keep
  ret void
}
