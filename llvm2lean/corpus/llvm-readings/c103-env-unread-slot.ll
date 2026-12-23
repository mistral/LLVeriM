; An environment step gets a pointer stored in a block only if it may read the block, one entry
; function each (`main` returns 0): `@fN` stores its argument `%p` in its own slot and hands the
; slot to `@extN`. `w1`: the parameter is `writeonly` (under `memory(write, argmem: readwrite)`);
; `w2`: `readnone`; `w3`: the declaration is `memory(readwrite, argmem: none)`. DSE deletes the
; store of `%p` in `@f1`, `@f2` and `@f3` (`c103-env-unread-slot.dse.ll`): none of these callees
; may read the slot. The controls keep it: `w1c` drops `writeonly`, `w2c` drops `readnone`. llubi
; stops at each external call.
; ENTRIES: w1 w1c w2 w2c w3
; CLANG: no
; LangRef c46feed:1820-1823 (`readnone`), :1833-1841 (`writeonly`), :2339-2340 (`write`). Ours,
; for an environment whose `@extN` writes into the caller's `alloca` through `%p`: `unsupported`
; from `w1`, `w2`, `w3` (`@extN` never got `%p`), UB from `w1c`, `w2c` (a store through `@fN`'s
; `readonly` parameter); R67.
; PASSES: dse
declare void @ext1(ptr writeonly) memory(write, argmem: readwrite)
declare void @ext1c(ptr) memory(write, argmem: readwrite)
declare void @ext2(ptr readnone)
declare void @ext2c(ptr)
declare void @ext3(ptr) memory(readwrite, argmem: none)
define void @f1(ptr readonly %p) {
  %slot = alloca ptr
  store ptr %p, ptr %slot
  call void @ext1(ptr %slot)
  ret void
}
define void @f1c(ptr readonly %p) {
  %slot = alloca ptr
  store ptr %p, ptr %slot
  call void @ext1c(ptr %slot)
  ret void
}
define void @f2(ptr readonly %p) {
  %slot = alloca ptr
  store ptr %p, ptr %slot
  call void @ext2(ptr %slot)
  ret void
}
define void @f2c(ptr readonly %p) {
  %slot = alloca ptr
  store ptr %p, ptr %slot
  call void @ext2c(ptr %slot)
  ret void
}
define void @f3(ptr readonly %p) {
  %slot = alloca ptr
  store ptr %p, ptr %slot
  call void @ext3(ptr %slot)
  ret void
}
define i32 @w1() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f1(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @w1c() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f1c(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @w2() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f2(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @w2c() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f2c(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @w3() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f3(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @main() {
  ret i32 0
}
