; Rule-6 instance for F6MemTyping: F4's global_const.ll with @k marked
; unnamed_addr, so UnnamedAid is not empty. @main loads an i16 from @k (a non-ptr load of @k's
; integer bytes); no byte of memory is a pointer byte into @k, so BadUnnamedObs's load arm never
; holds. The .v.ast is `vast.py`'s dump of this file.
@k = unnamed_addr constant [4 x i16] [i16 3, i16 5, i16 7, i16 11]

define i32 @main() {
  %q = getelementptr inbounds [4 x i16], ptr @k, i64 0, i64 3
  %x = load i16, ptr %q, align 2
  %r = sext i16 %x to i32
  ret i32 %r
}
