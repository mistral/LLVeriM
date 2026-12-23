; `getelementptr nusw` and `getelementptr nuw` past the end of a global, by a constant and by an
; offset loaded at run time, then back inside it: the loads read `@g`'s second and third elements,
; exit 23. llubi makes such a result poison only when the address computation wraps
; (`Context.cpp:805-819`) and checks the object's bounds under `inbounds` alone (`:825-830`); no pass
; reads the results as poison (`c87-gep-nusw-past.instcombine.ll`, `-O2` folds to 23).
; CLANG: no
; LangRef c46feed ("'getelementptr' Instruction"): with `nusw` or `nuw` alone the result "may be
; outside the object". Ours (0.2.0): defined unless the computation wraps, on this run's address;
; the reading this case supports: the same (llubi's).
; PASSES: instcombine
@g = global [4 x i32] [i32 1, i32 2, i32 3, i32 4]
@off = global i64 64
define i32 @main() {
  %p = getelementptr nusw i8, ptr @g, i64 64
  %q = getelementptr nusw i8, ptr %p, i64 -60
  %v = load i32, ptr %q, align 4
  %o = load i64, ptr @off, align 8
  %p2 = getelementptr nuw i8, ptr @g, i64 %o
  %o2 = sub i64 8, %o
  %q2 = getelementptr i8, ptr %p2, i64 %o2
  %w = load i32, ptr %q2, align 4
  %v10 = mul i32 %v, 10
  %r = add i32 %v10, %w
  ret i32 %r
}
