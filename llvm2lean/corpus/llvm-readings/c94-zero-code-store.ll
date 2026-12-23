; Zero-byte stores to code addresses, one entry function each (llubi runs each with
; `--entry-function`; `main` returns 0): a `{}` store and a `[0 x i32]` store, `align 1`, to a
; function (`fn_*`) and to a label address (`lbl_*`); each entry returns 3. llubi makes a function
; or a block address an object of size 0 that is not constant (only a `constant` global is:
; `tools/llubi/lib/Context.cpp:29-34`, `:45`, `:68`), so its write check passes
; (`ExecutorBase.cpp:80-84`) and each entry exits 3; a store to a constant global is UB
; (`c70-zero-size-kinds.ll`, entry `ro_store`). SimplifyCFG keeps every store
; (`c94-zero-code-store.simplifycfg.ll`); no pass folds their path.
; ENTRIES: fn_store fn_arr lbl_store lbl_arr
; CLANG: no
; LangRef c46feed: a zero-size access names no byte; whether a store of none to a function or a
; label address is UB is not stated. Ours (0.2.0): `unsupported` (`Mem.check`); the reading this
; case supports: llubi's, defined.
; PASSES: simplifycfg
define void @f() {
  ret void
}
define i32 @target(i1 %c) {
entry:
  br i1 %c, label %l, label %m
l:
  ret i32 1
m:
  ret i32 2
}
define i32 @fn_store() {
  store {} zeroinitializer, ptr @f, align 1
  ret i32 3
}
define i32 @fn_arr() {
  store [0 x i32] zeroinitializer, ptr @f, align 1
  ret i32 3
}
define i32 @lbl_store() {
  store {} zeroinitializer, ptr blockaddress(@target, %l), align 1
  ret i32 3
}
define i32 @lbl_arr() {
  store [0 x i32] zeroinitializer, ptr blockaddress(@target, %l), align 1
  ret i32 3
}
define i32 @main() {
  ret i32 0
}
