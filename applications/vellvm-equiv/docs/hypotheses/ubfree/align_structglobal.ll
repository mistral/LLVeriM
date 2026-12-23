; AlignedRun does not follow from UB-freedom (D-0053, a struct global of at most 128 bits).
; Vellvm logs the {i32, i32} global at declAlign 4 (its fields' largest preferred alignment), so the
; `load i64, align 8` is RunHypF3.BadAlign; LLVM2Lean places it at Ty.globalAlign = prefAlign 8 (a struct,
; DataLayout.lean:150-153; Global.blockAlign, Run.lean:55-58), so the same load is aligned and defined.
@s = global {i32, i32} {i32 1, i32 2}

define i32 @main() {
  %v = load i64, ptr @s, align 8
  %r = trunc i64 %v to i32
  ret i32 %r
}
