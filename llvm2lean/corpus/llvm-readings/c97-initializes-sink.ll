; `@f` is `memory(none)` with an `initializes((0, 4))` argument and writes nothing; LangRef's exit
; write ("write an undef value", c46feed:1885-1886) does not say whether `memory(none)` forbids it.
; `@g` loads through the pointer, calls `@f` on it and uses the load on one branch only: InstCombine
; sinks the load into that branch, below the call (`c97-initializes-sink.instcombine.ll`), reading
; the call as writing nothing, as FunctionAttrs' memory inference does when it makes such a function
; `memory(none)` (`c100`, R61); DSE deletes a store before such a call and FunctionAttrs'
; `initializes` inference counts it as writing the range, both reading the write as made. `-O2`
; makes `@f` `willreturn` and drops the call. Natively the undef write is never made: llubi, which
; does not model `initializes`, exits 7 on the input and on both outputs.
; CLANG: no
; Ours: where a limit forbids writing the argument, LLVM's passes read the exit write two ways:
; `unsupported` (R61, `StG.exitAt`).
; PASSES: instcombine
define void @f(ptr initializes((0, 4)) %p) noinline memory(none) {
  ret void
}
define i32 @g(ptr %p, i1 %c) noinline {
entry:
  %v = load i32, ptr %p
  call void @f(ptr %p)
  br i1 %c, label %t, label %e
t:
  ret i32 %v
e:
  ret i32 0
}
define i32 @main() {
  %a = alloca i32
  store i32 7, ptr %a
  %r = call i32 @g(ptr %a, i1 true)
  ret i32 %r
}
