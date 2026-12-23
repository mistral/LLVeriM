; NoPtrMix, arm-2 mutation where the sides agree (integer bytes; was arm 1's instance):
; the slot holds ptrtoint %x as an i64, so the ptr load reads no pointer byte, BadIntPtrLoad
; (conservative); ptrtoint only, both sides return 1.
define i32 @main() {
  %x = alloca i32, align 4
  %s = alloca i64, align 8
  %i = ptrtoint ptr %x to i64
  store i64 %i, ptr %s, align 8
  %q = load ptr, ptr %s, align 8
  %a = ptrtoint ptr %q to i64
  %e = icmp eq i64 %a, %i
  %r = zext i1 %e to i32
  ret i32 %r
}
