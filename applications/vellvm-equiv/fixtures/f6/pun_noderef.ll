; rule 6, NoWildAccess instance (pointer pun, not dereferenced): pun_self.ll's pun, only
; compared with %a. NoPtrMix's arm 2 (BadIntPtrLoad) excludes it conservatively
; at the load ptr over integer bytes; both sides return 1.
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = alloca i64, align 8
  %ia = ptrtoint ptr %a to i64
  store i64 %ia, ptr %s, align 8
  %p = load ptr, ptr %s, align 8
  %c = icmp eq ptr %p, %a
  %r = zext i1 %c to i32
  ret i32 %r
}
