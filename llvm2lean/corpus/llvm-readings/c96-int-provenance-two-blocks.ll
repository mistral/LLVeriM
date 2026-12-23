; A cast's pointer used in two blocks, one entry function each (`main` returns 0): `@A` and `@B`
; both exposed, `%p` is `inttoptr` of `@A`'s address and `%q` a `getelementptr` (not `inbounds`)
; from it by `@B - @A`; `a_first` loads through `%p` first, `b_first` through `%q` first. llubi
; binds the cast to the block its first access reaches (`Context.cpp:1080-1094`) and reports
; nullary provenance at the access to the other, in either order. `-O2` folds
; `inttoptr (ptrtoint @A)` to `@A`, so `%q` becomes `@A` plus `@B - @A`, past `@A`'s end (llubi:
; out of bounds on `c96-int-provenance-two-blocks.O2.ll`).
; ENTRIES: a_first b_first
; CLANG: no
; LangRef c46feed ("Pointer Aliasing Rules", "based on"): data flow bases both pointers on `@A`.
; Ours: `unsupported` at the access in `@B`, a block that does not hold the cast's address (R36).
@A = global i32 5
@B = global i32 7
@sink = global i64 0
define i32 @a_first() {
  %ai = ptrtoint ptr @A to i64
  %bi = ptrtoint ptr @B to i64
  store i64 %ai, ptr @sink
  store i64 %bi, ptr @sink
  %p = inttoptr i64 %ai to ptr
  %x = load i32, ptr %p, align 4
  %d = sub i64 %bi, %ai
  %q = getelementptr i8, ptr %p, i64 %d
  %y = load i32, ptr %q, align 4
  %r = add i32 %x, %y
  ret i32 %r
}
define i32 @b_first() {
  %ai = ptrtoint ptr @A to i64
  %bi = ptrtoint ptr @B to i64
  store i64 %ai, ptr @sink
  store i64 %bi, ptr @sink
  %p = inttoptr i64 %ai to ptr
  %d = sub i64 %bi, %ai
  %q = getelementptr i8, ptr %p, i64 %d
  %y = load i32, ptr %q, align 4
  %x = load i32, ptr %p, align 4
  %r = add i32 %x, %y
  ret i32 %r
}
define i32 @main() {
  ret i32 0
}
