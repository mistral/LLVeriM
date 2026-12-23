; ModuleID = 'c91-int-provenance-addr.ll'
source_filename = "c91-int-provenance-addr.ll"

define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  ret i32 1
}
