; D-0033: uitofp/sitofp from an integer wider than the destination's 32 (float) or 64 (double) bits.
; LangRef c46feed:13424-13427 / :13471-13474: the value is converted, rounded to nearest-even if not exact.
; Each check sets one bit when the conversion gives the correctly rounded value:
;   bit 0: uitofp i33 4294967297 to float   = 2^32  (bits 0x4F800000)
;   bit 1: sitofp i64 -4294967297 to float  = -2^32 (bits 0xCF800000)
;   bit 2: uitofp i65 18446744073709551617 to double = 2^64  (bits 0x43F0000000000000)
;   bit 3: sitofp i65 -18446744073709551615 to double = -2^64 (bits 0xC3F0000000000000)
; Correct rounding returns 15.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = uitofp i33 4294967297 to float
  %ab = bitcast float %a to i32
  %ac = icmp eq i32 %ab, 1333788672
  %a1 = zext i1 %ac to i32
  %b = sitofp i64 -4294967297 to float
  %bb = bitcast float %b to i32
  %bc = icmp eq i32 %bb, -813694976
  %b1 = zext i1 %bc to i32
  %b2 = shl i32 %b1, 1
  %c = uitofp i65 18446744073709551617 to double
  %cb = bitcast double %c to i64
  %cc = icmp eq i64 %cb, 4895412794951729152
  %c1 = zext i1 %cc to i32
  %c2 = shl i32 %c1, 2
  %d = sitofp i65 -18446744073709551615 to double
  %db = bitcast double %d to i64
  %dc = icmp eq i64 %db, -4327959241903046656
  %d1 = zext i1 %dc to i32
  %d2 = shl i32 %d1, 3
  %r1 = or i32 %a1, %b2
  %r2 = or i32 %r1, %c2
  %r = or i32 %r2, %d2
  ret i32 %r
}
