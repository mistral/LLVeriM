; ---- sgdk-pr-295: fix16Round(v) on a 10.6 fixed-point i16 ----
; want = specified result: round half down on the six fraction bits,
;   frac(v) <= 32 ? v & 0xFFC0 : (v + 64) & 0xFFC0.
; main returns the number of inputs whose result differs from want (0 = all correct).
; #1, #2, #3 are bug inputs (frac <= 32, but the buggy test reads (s16)(v << 6) > 32);
; #4..#8 are inputs where both versions agree.
define i32 @main() {
  %r1 = call signext i16 @fix16Round(i16 signext 1)      ; 1/64  -> 0
  %g1 = sext i16 %r1 to i32
  %c1 = call i32 @chk(i32 1, i32 %g1, i32 0)
  %r2 = call signext i16 @fix16Round(i16 signext 32)     ; 0.5   -> 0
  %g2 = sext i16 %r2 to i32
  %c2 = call i32 @chk(i32 2, i32 %g2, i32 0)
  %r3 = call signext i16 @fix16Round(i16 signext 80)     ; 1.25  -> 1.0 (64)
  %g3 = sext i16 %r3 to i32
  %c3 = call i32 @chk(i32 3, i32 %g3, i32 64)
  %r4 = call signext i16 @fix16Round(i16 signext 0)      ; 0     -> 0
  %g4 = sext i16 %r4 to i32
  %c4 = call i32 @chk(i32 4, i32 %g4, i32 0)
  %r5 = call signext i16 @fix16Round(i16 signext 33)     ; 33/64 -> 1.0 (64)
  %g5 = sext i16 %r5 to i32
  %c5 = call i32 @chk(i32 5, i32 %g5, i32 64)
  %r6 = call signext i16 @fix16Round(i16 signext 63)     ; 63/64 -> 1.0 (64)
  %g6 = sext i16 %r6 to i32
  %c6 = call i32 @chk(i32 6, i32 %g6, i32 64)
  %r7 = call signext i16 @fix16Round(i16 signext 512)    ; 8.0   -> 8.0 (512)
  %g7 = sext i16 %r7 to i32
  %c7 = call i32 @chk(i32 7, i32 %g7, i32 512)
  %r8 = call signext i16 @fix16Round(i16 signext -64)    ; -1.0  -> -1.0
  %g8 = sext i16 %r8 to i32
  %c8 = call i32 @chk(i32 8, i32 %g8, i32 -64)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  %s7 = add i32 %s6, %c7
  %s8 = add i32 %s7, %c8
  ret i32 %s8
}
