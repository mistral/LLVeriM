; rule 6, NoWildAccess mutation (pointer pun, dereferenced): the address of %a is stored as
; an i64, read back as a ptr (no provenance: Vellvm's nil_prov) and loaded through.
define i32 @main() {
entry:
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %s = alloca i64, align 8
  %ia = ptrtoint ptr %a to i64
  store i64 %ia, ptr %s, align 8
  %p = load ptr, ptr %s, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
