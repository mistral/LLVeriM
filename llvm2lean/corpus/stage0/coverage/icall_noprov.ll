; unsupported: indirect call through a provenance-less nonzero address, which may be based on a
; function (Callee.resolve).
define i32 @main() {
  %p = inttoptr i64 4096 to ptr
  %r = call i32 %p()
  ret i32 %r
}
