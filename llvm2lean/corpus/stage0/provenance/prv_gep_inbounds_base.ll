; Provenance through integers: gep inbounds backwards from the base of the sole contributing block
; %b, where an exposed %a ends: poison by data flow (based on %b only), %a's bytes by
; exposure. Ours: unsupported where %a abuts %b (as in the default layout); ret 0 otherwise.
; llubi: ret 0 (llubi leaves a gap after every block).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = alloca [16 x i8], align 16
  %b = alloca [16 x i8], align 16
  %a12 = getelementptr inbounds i8, ptr %a, i64 12
  store i32 29, ptr %a12, align 4
  %xa = ptrtoint ptr %a to i64
  %xb = ptrtoint ptr %b to i64
  %end = add i64 %xa, 16
  %adj = icmp eq i64 %xb, %end
  br i1 %adj, label %test, label %skip
test:
  %r = inttoptr i64 %xb to ptr
  %g = getelementptr inbounds i8, ptr %r, i64 -4
  %v = load i32, ptr %g, align 4
  ret i32 %v
skip:
  ret i32 0
}
