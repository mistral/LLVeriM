; rule 6, NoWildAccess mutation (pointer bytes round-tripped as an integer, dereferenced): %a is
; stored as a ptr, its 8 bytes are read back as an i64 and stored again, then read as a ptr (no
; provenance: Vellvm's nil_prov) and stored through.
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = alloca ptr, align 8
  store ptr %a, ptr %s, align 8
  %b = load i64, ptr %s, align 8
  store i64 %b, ptr %s, align 8
  %p = load ptr, ptr %s, align 8
  store i32 3, ptr %p, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
