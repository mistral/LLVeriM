; `realloc` of a pointer at address 0 that carries a live block, by the two routes of `c66`.
; InstCombine folds `%z2` to `null` and SimplifyLibCalls turns `realloc(%z2, 8)` into `malloc(8)`
; (`c67-realloc-addr0.instcombine.ll`); at `-O2` InstCombine also turns `free(realloc(%z, 8))` into
; `free(%z)` (`c67-realloc-addr0.O2.ll`). No pass reads `realloc(%z, 8)` as invalidating the block
; `%z` carries. llubi has no `realloc`: the input stops at the call, and llubi crashes on the
; `instcombine` output (the same call with `dereferenceable_or_null(8)`); it runs the `-O2` output,
; where only `free(%z)` is left, as `free` of null.
; CLANG: yes
; LangRef c46feed:1810-1815: a realloc-like call invalidates its `allocptr` pointer on success; no
; LLVM code decides this call, and llubi has no `realloc`. C17 7.22.3.5p3: `realloc` of a null
; pointer behaves as `malloc`; 6.5.9p6: a pointer comparing equal to a null pointer is a null
; pointer [recalled]. Ours: null, so `malloc(8)` (`deallocArg`).
; PASSES: instcombine
declare ptr @malloc(i64)
declare ptr @realloc(ptr allocptr, i64) allockind("realloc") allocsize(1) "alloc-family"="malloc"
declare void @free(ptr)
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store i32 7, ptr %m
  %a = ptrtoint ptr %m to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %n
  %r = call ptr @realloc(ptr %z, i64 8)
  %d = sub i64 %a, %a
  %z2 = inttoptr i64 %d to ptr
  %r2 = call ptr @realloc(ptr %z2, i64 8)
  %v = load i32, ptr %m
  call void @free(ptr %r2)
  call void @free(ptr %r)
  call void @free(ptr %m)
  ret i32 %v
}
