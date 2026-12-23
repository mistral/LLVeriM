; `main` reads its `alloca`'s address with `ptrtoaddr`, which exposes nothing, turns the integer
; back into a pointer and stores 2 through it, then loads the `alloca`. By data flow the pointer
; is based on the `alloca` and the run exits 2; by exposure no block was exposed, so the store has
; no provenance: llubi reports UB ("nullary provenance"; `ptrtoaddr` exposes nothing,
; `Interpreter.cpp:2686-2693`). See the outputs for what GVN and InstCombine do.
; CLANG: no
; LangRef c46feed ("Pointer Aliasing Rules", "'ptrtoaddr' Instruction"). Ours (0.2.0):
; `unsupported` (the two interpretations differ); the reading this case supports: see the outputs.
; PASSES: instcombine gvn
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
