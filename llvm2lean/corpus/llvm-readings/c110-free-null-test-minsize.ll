; The reading "a pointer equal to null in free": `@release` frees its argument unless it is null,
; and is `minsize`; `main` passes it a pointer that carries the `malloc` block's provenance at the
; address 0, which `icmp` finds equal to null (LangRef c46feed:13858). Under `minsize` InstCombine
; moves the call to `free` above its null test once `free` is known as a deallocation
; (`tryToMoveFreeBeforeNullTest`; InferFunctionAttrs gives the bare declaration `allockind("free")`:
; `c110-free-null-test-minsize.inferattrs,instcombine.ll`, and `-O2` deletes the test), so the
; compiled program calls `free` on that pointer. `instcombine` alone does not: without `allockind`
; it does not know the call as a `free`. Ours: `free` of a pointer at the address 0 frees nothing
; (`Libc.deallocArg`), the block is freed once; exit 0.
; CLANG: no
; PASSES: inferattrs,instcombine
target triple = "x86_64-unknown-linux-gnu"

declare ptr @malloc(i64)
declare void @free(ptr)

define void @release(ptr %p) minsize noinline {
entry:
  %isnull = icmp eq ptr %p, null
  br i1 %isnull, label %done, label %do

do:
  call void @free(ptr %p)
  br label %done

done:
  ret void
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %a = ptrtoint ptr %m to i64
  %neg = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %neg
  call void @release(ptr %z)
  call void @free(ptr %m)
  ret i32 0
}
