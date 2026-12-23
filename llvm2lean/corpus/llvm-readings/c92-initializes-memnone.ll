; `@h` is `memory(none)` and writes its `initializes((0, 4))` argument at its return; `@f` stores 5
; through the pointer, calls `@h` and loads: GVN forwards the 5 across the call, which reads the call
; as writing nothing, so `@f` returns 5 (`c92-initializes-memnone.gvn,dse.ll`). In `@g` the pointer
; is also passed as `@h2`'s `noalias` argument, and the load stays. No `main`: an `opt` case.
; CLANG: no
; LangRef c46feed:1885-1886: `initializes` makes the bytes poison at the return, a write through
; the argument. Ours: in `@f`, `@h`'s own `memory(none)` forbids that write, which LLVM's passes read
; two ways (R61): `unsupported`; in `@g`, `@h2`'s other parameter's `noalias` does not judge it
; (R62): defined.
; PASSES: gvn,dse
declare void @h(ptr initializes((0, 4))) memory(none)
declare void @h2(ptr noalias, ptr initializes((0, 4)))
define i32 @f(ptr %p) {
  store i32 5, ptr %p
  call void @h(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @g(ptr %p) {
  store i32 5, ptr %p
  call void @h2(ptr %p, ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}
