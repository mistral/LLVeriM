; Provenance through integers: gep inbounds forwards from the end of the sole contributing block
; %a, where an exposed %b starts: poison by data flow (based on %a only), %b's bytes by
; exposure. Ours: unsupported where %b abuts %a (as in the default layout), since the readings
; differ and the check reads %a alone; ret 0 otherwise. llubi: ret 0 (llubi leaves a gap
; after every block, so it never takes the test branch).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
entry:
  %a = alloca [16 x i8], align 16
  %b = alloca [16 x i8], align 16
  %b4 = getelementptr inbounds i8, ptr %b, i64 4
  store i32 31, ptr %b4, align 4
  %xa = ptrtoint ptr %a to i64
  %xb = ptrtoint ptr %b to i64
  %y = add i64 %xa, 16
  %adj = icmp eq i64 %xb, %y
  br i1 %adj, label %test, label %skip
test:
  %r = inttoptr i64 %y to ptr
  %g = getelementptr inbounds i8, ptr %r, i64 4
  %v = load i32, ptr %g, align 4
  ret i32 %v
skip:
  ret i32 0
}
