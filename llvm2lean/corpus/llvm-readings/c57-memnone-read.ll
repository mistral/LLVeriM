; A read by a function whose `memory(...)` gives the read's location the right `none`: EarlyCSE
; merges the two calls across the store between them.
; CLANG: yes
; LangRef c46feed:2341-2342: `none` means no reads or writes of that location observed outside
; the function; no consequence is stated for a read. Ours: UB (`StG.noneRead`).
; PASSES: early-cse
@g = global i32 0
define i32 @rd() noinline memory(none) {
  %v = load i32, ptr @g
  ret i32 %v
}
define i32 @main() {
  store i32 5, ptr @g
  %a = call i32 @rd()
  store i32 7, ptr @g
  %b = call i32 @rd()
  %s = sub i32 %b, %a
  ret i32 %s
}
