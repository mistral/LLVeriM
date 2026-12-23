; A phi's two entries for one predecessor (both edges of a branch go to the
; same block) are spelled differently but are one value to LLVM, which uniques constants: `i8 255`
; and `i8 -1`, `i1 true` and `i1 1`, `ptr null` and `zeroinitializer`, an all-zero struct literal
; and `zeroinitializer`, `double 1.0` and its pattern `0x3FF0000000000000`. llvm-as accepts the
; module. main returns
; 255 + 1 + 1 + 0 + 1023 - 1238 = 42.

define i32 @main() {
entry:
  %c = icmp eq i32 0, 0
  br i1 %c, label %j, label %j

j:
  %a = phi i8 [ 255, %entry ], [ -1, %entry ]
  %b = phi i1 [ true, %entry ], [ 1, %entry ]
  %p = phi ptr [ null, %entry ], [ zeroinitializer, %entry ]
  %s = phi { i32, i32 } [ zeroinitializer, %entry ], [ { i32 0, i32 0 }, %entry ]
  %d = phi double [ 1.0, %entry ], [ 0x3FF0000000000000, %entry ]
  %a32 = zext i8 %a to i32
  %b32 = zext i1 %b to i32
  %pn = icmp eq ptr %p, null
  %pn32 = zext i1 %pn to i32
  %s0 = extractvalue { i32, i32 } %s, 0
  %db = bitcast double %d to i64
  %dexp = lshr i64 %db, 52
  %dexp32 = trunc i64 %dexp to i32
  %t0 = add i32 %a32, %b32
  %t1 = add i32 %t0, %pn32
  %t2 = add i32 %t1, %s0
  %t3 = add i32 %t2, %dexp32
  %r = sub i32 %t3, 1238
  ret i32 %r
}
