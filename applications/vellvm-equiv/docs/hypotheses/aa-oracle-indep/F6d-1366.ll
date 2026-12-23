;

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare ptr @malloc(i64)

@g1 = global i64 9223372036854775807

define i32 @main() {
entry:
  %v1 = add i1 false, false
  %v2 = add i32 -15, 46703905
  %v3 = add i2 -2, -2
  %o4 = zext i2 %v3 to i32
  %a5 = ptrtoint ptr @g1 to i64
  %a6 = add i64 %a5, 8
  %a7 = sub i64 %a6, 8
  %a8 = inttoptr i64 %a7 to ptr
  %a9 = icmp eq ptr %a8, @g1
  %p10 = alloca [8 x i8], align 16
  store <2 x i32> <i32 31, i32 13>, ptr %p10, align 8
  %v11 = load i64, ptr %p10, align 8
  %p12 = alloca i32, align 16
  store i32 %v2, ptr %p12, align 4
  %q13 = getelementptr inbounds i8, ptr %p12, i64 0
  store i16 2, ptr %q13, align 2
  %q14 = getelementptr inbounds i8, ptr %p12, i64 0
  store i16 -2, ptr %q14, align 2
  %v15 = load i32, ptr %p12, align 4
  %v16 = sext i32 %v15 to i33
  %h17 = call ptr @malloc(i64 8)
  store i64 -16, ptr %h17, align 1
  %p18 = alloca i64, align 16
  store i64 -13, ptr %p18, align 1
  %a19 = icmp uge ptr %h17, %p18
  %p20 = alloca i32, align 16
  store i32 %v2, ptr %p20, align 4
  %v21 = load i32, ptr %p20, align 4
  %p22 = alloca i32, align 16
  store i32 %v2, ptr %p22, align 4
  %q23 = getelementptr inbounds i8, ptr %p22, i64 0
  store i16 32766, ptr %q23, align 2
  %q24 = getelementptr inbounds i8, ptr %p22, i64 0
  store i16 14326, ptr %q24, align 2
  %v25 = load i32, ptr %p22, align 4
  br label %Lloop1
Lloop1:
  %i26 = phi i8 [ 0, %entry ], [ %i33, %Lloop1 ]
  %acc27 = phi i1 [ %v1, %entry ], [ %v32, %Lloop1 ]
  %v28 = mul nsw i33 %v16, 8
  %v29 = add i1 %a19, true
  %v30 = or disjoint i27 67108863, 10632878
  %v31 = and i1 %acc27, false
  %v32 = lshr exact i1 %v29, %v31
  %i33 = add i8 %i26, 1
  %c34 = icmp eq i8 %i33, 6
  br i1 %c34, label %Lexit2, label %Lloop1
Lexit2:
  %v35 = phi i1 [ %v32, %Lloop1 ]
  %o36 = zext i1 %v35 to i32
  %o37 = mul i32 %o4, 31
  %o38 = xor i32 %o37, %o36
  %v39 = trunc i33 %v16 to i32
  %o40 = xor i32 %o38, %v39
  ret i32 %o40
}
