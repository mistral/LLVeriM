; `operator delete` (`_ZdlPv`) of a pointer at address 0 that carries a live block: `%z`, the block
; moved there by a `getelementptr` without `inbounds`, and `%z2`, an `inttoptr` of 0 after the
; block's address was exposed. InstCombine folds `%z2` to `null` and erases its call, as it erases
; any `free`-like call of a constant null; it keeps the call on `%z`
; (`c66-delete-addr0.instcombine.ll`). DSE ends a block at a free-like call only when the freed
; pointer must-alias the block's start (`c66-delete-addr0.dse.ll` keeps the store). No pass reads
; either call as freeing the block; llubi reads both as `delete` of null (no effect).
; CLANG: no
; LangRef c46feed:1810-1815 (`allocptr`) and the C++ rule for `delete` of a null pointer
; [recalled] leave open whether an address-0 pointer that carries a block is null. Ours: null, no
; effect (`deallocArg`).
; PASSES: instcombine dse
declare ptr @_Znwm(i64)
declare void @_ZdlPv(ptr)
define i32 @main() {
  %m = call ptr @_Znwm(i64 4)
  store i32 7, ptr %m
  %a = ptrtoint ptr %m to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %n
  call void @_ZdlPv(ptr %z)
  %d = sub i64 %a, %a
  %z2 = inttoptr i64 %d to ptr
  call void @_ZdlPv(ptr %z2)
  %v = load i32, ptr %m
  call void @_ZdlPv(ptr %m)
  ret i32 %v
}
