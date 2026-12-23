; An `initializes` exit write under a limit that forbids writing the argument, which LLVM's passes
; read two ways; one entry function each (`main` returns 0), each callee writing nothing.
; `dse_argread`: `@fa` is `memory(argmem: read, inaccessiblemem: write)`; `dse_readonly`: `@fr`'s
; parameter is `readonly`. DSE reads either call as writing the range and deletes the caller's store
; of 7 before it (`c105-initializes-limit-two-ways.dse.ll`: llubi 7 -> 0), while `-O2` forwards the
; 7 across `@fa` (`ret i32 7`). `fa_init`: `@fi` is `memory(none)`, `@g` calls it, then stores to
; the next four bytes; FunctionAttrs counts `@fi`'s range as written and gives `@g`
; `initializes((0, 8))` (`c105-initializes-limit-two-ways.function-attrs.ll`).
; ENTRIES: dse_argread dse_readonly fa_init
; CLANG: no
; LangRef c46feed:1885-1886 with :1825-1831, :2309-2361: silent on whether the exit write is the
; limited activation's access. Ours: `unsupported` from each entry (R61, `StG.exitAt`).
; PASSES: dse function-attrs
define void @fa(ptr initializes((0, 4)) %p) noinline memory(argmem: read, inaccessiblemem: write) {
  ret void
}
define void @fr(ptr readonly initializes((0, 4)) %p) noinline memory(argmem: readwrite) {
  ret void
}
define void @fi(ptr initializes((0, 4)) %p) noinline memory(none) {
  ret void
}
define void @g(ptr %p) noinline {
  call void @fi(ptr %p)
  %q = getelementptr i8, ptr %p, i64 4
  store i32 1, ptr %q
  ret void
}
define i32 @dse_argread() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @fa(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @dse_readonly() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @fr(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @fa_init() {
  %a = alloca [2 x i32]
  store i32 7, ptr %a
  call void @g(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @main() {
  ret i32 0
}
