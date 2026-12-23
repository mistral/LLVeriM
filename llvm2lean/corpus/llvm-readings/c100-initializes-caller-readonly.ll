; `@f` writes nothing through its `initializes((0, 4))` argument, so its return makes the bytes
; poison; `@g` passes its own argument to `@f`, then loads through it. FunctionAttrs reads the exit
; write as no write of either function: `@f` becomes `readnone` and `memory(none)`, `@g` `readonly`
; and `memory(argmem: read)` (`c100-initializes-caller-readonly.function-attrs.ll`).
; CLANG: no
; LangRef c46feed:1885-1886: the poison is a write through the argument; `readonly`
; (c46feed:1825-1831) and `memory` (c46feed:2309-2361) do not say whether it is the caller's access.
; Ours: without the inferred attributes, the write happens and the bytes are poison, which `@g`
; does not use: defined. With them, a limit forbids the write, which LLVM's passes read two ways
; (FunctionAttrs' `initializes` inference counts the call as writing): `unsupported` (R61,
; `StG.exitAt`).
; PASSES: function-attrs
define void @f(ptr initializes((0, 4)) %p) noinline {
  ret void
}
define i32 @g(ptr %p) noinline {
  call void @f(ptr %p)
  %v = load i32, ptr %p
  ret i32 0
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  %r = call i32 @g(ptr %a)
  ret i32 %r
}
