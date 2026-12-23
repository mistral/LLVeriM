; An integer made from `@A`'s address plus an offset loaded from memory (`@d`, 20) lands in `@B`,
; whose address `main` exposed (`ptrtoint`, stored to `@sink`); `main` stores 2 through the
; `inttoptr` of it and reads `@B`. By data flow the pointer is based on `@A` alone, so the store
; leaves its object (UB); by exposure (llubi: `Interpreter.cpp:2665-2684`, `Context.cpp:1036-1120`)
; it carries `@B`'s provenance and the run exits 2. llubi places blocks one byte apart
; (`Context.cpp:1001-1003`), so `@B` starts 20 bytes after `@A` here and one-past addresses never
; meet another block's start.
; CLANG: no
; LangRef c46feed ("Pointer Aliasing Rules", "based on"): the two interpretations name different
; blocks. Ours (0.2.0): `unsupported` (the slice resolves `@B` by address, the data flow `@A`);
; the reading this case supports: whichever the passes follow (see the outputs).
; PASSES: instcombine gvn
@A = global [4 x i32] zeroinitializer
@B = global i32 0
@d = global i64 20
@sink = global i64 0
define i32 @main() {
  %bi = ptrtoint ptr @B to i64
  store i64 %bi, ptr @sink, align 8
  store i32 1, ptr @B, align 4
  %ai = ptrtoint ptr @A to i64
  %d = load i64, ptr @d, align 8
  %qi = add i64 %ai, %d
  %q = inttoptr i64 %qi to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr @B, align 4
  ret i32 %v
}
