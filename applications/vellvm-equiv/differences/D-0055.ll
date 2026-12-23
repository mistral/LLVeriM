; D-0055 (V-deviation): an access through inttoptr of an address that ptrtoaddr read, with no
; block exposed. Reduced from corpus/llvm-readings/c91-int-provenance-addr.ll (the same body;
; optnone noinline added so that the control below differs in one instruction only).
; Vellvm: ret i32 2 (inttoptr gives wildcard provenance). LLVM2Lean v0.3.1 and llubi: UB,
; nullary provenance (ptrtoaddr exposes nothing; R36).
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() noinline optnone {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
