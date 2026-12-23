; mutation of fn_call_agg.ll: one constant edited in @h0, i16 2781 -> i16 2780 (LLVM2Lean side only)

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare void @free(ptr)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)

declare ptr @malloc(i64)

@g1 = constant [7 x i8] c"\49\73\76\44\2F\44\2E"

define {i16} @h0(i4 %a0) {
entry:
  %v1 = zext i4 %a0 to i77
  %v2 = insertvalue {i16} { i16 -2 }, i16 2780, 0
  ret {i16} %v2
}

define {i16, i32} @h1(i12 %a0) {
entry:
  %p1 = alloca [1 x i8], align 16
  store i8 -127, ptr %p1, align 1
  %v2 = load i8, ptr %p1, align 1
  %v3 = call {i16} @h0(i4 -3)
  %v4 = and i8 %v2, %v2
  %v5 = insertvalue {i16, i32} { i16 -2721, i32 2 }, i16 -32768, 0
  %v6 = insertvalue {i16, i32} %v5, i32 -6, 1
  %v7 = extractvalue {i16, i32} %v6, 0
  ret {i16, i32} %v6
}

define i46 @h2(i32 %a0, i32 %a1) {
entry:
  br i1 false, label %Lt1, label %Lf2
Lt1:
  %p1 = alloca i32, align 16
  store i32 523799892, ptr %p1, align 4
  %q2 = getelementptr inbounds i8, ptr %p1, i64 3
  store i8 1, ptr %q2, align 1
  %v3 = load i32, ptr %p1, align 4
  %v4 = insertvalue [3 x i8] [i8 -60, i8 8, i8 -9], i8 -4, 1
  %v5 = insertvalue [3 x i8] %v4, i8 3, 1
  %v6 = insertvalue [3 x i8] %v5, i8 127, 2
  %v7 = extractvalue [3 x i8] %v6, 1
  br label %Lm3
Lf2:
  %p8 = alloca i8, align 16
  %v9 = load i8, ptr %p8, align 1
  %v10 = select i1 true, i8 %v9, i8 %v9
  %v11 = icmp eq i32 %a1, 2147483646
  %v12 = insertvalue [3 x i8] [i8 8, i8 -4, i8 -1], i8 11, 0
  br label %Lm3
Lm3:
  %v13 = phi [3 x i8] [ %v6, %Lt1 ], [ %v12, %Lf2 ]
  %v14 = add nuw nsw i46 35184372088830, 13
  ret i46 %v14
}

define i32 @main() {
entry:
  %v1 = add i14 -6, -5651
  %v2 = add i17 17, -30850
  switch i17 %v2, label %Ld1 [ i17 -57587, label %Lc3 i17 -17062, label %Lc4 i17 -15, label %Lc5 i17 16, label %Lc6 i17 17081, label %Lc7 ]
Ld1:
  %v3 = select i1 true, i17 25753, i17 %v2
  %v4 = icmp sle i17 %v2, %v2
  %v5 = shufflevector <8 x i1> <i1 true, i1 true, i1 true, i1 false, i1 false, i1 false, i1 true, i1 false>, <8 x i1> <i1 true, i1 true, i1 false, i1 false, i1 false, i1 false, i1 false, i1 false>, <2 x i32> <i32 12, i32 2>
  br label %Lm2
Lc3:
  %p6 = alloca i64, align 16
  store i64 8, ptr %p6, align 8
  %q7 = getelementptr inbounds i8, ptr %p6, i64 4
  store i8 0, ptr %q7, align 1
  %q8 = getelementptr inbounds i8, ptr %p6, i64 3
  store i32 -866130052, ptr %q8, align 1
  %v9 = load i64, ptr %p6, align 8
  %v10 = call {i16} @h0(i4 1)
  %v11 = shufflevector <3 x i1> zeroinitializer, <3 x i1> poison, <2 x i32> <i32 5, i32 3>
  br label %Lm2
Lc4:
  %v12 = trunc i65 1 to i2
  %h13 = call ptr @malloc(i64 6)
  %q14 = getelementptr inbounds i16, ptr %h13, i64 0
  store i16 32766, ptr %q14, align 1
  %q15 = getelementptr inbounds i16, ptr %h13, i64 1
  store i16 7, ptr %q15, align 1
  %q16 = getelementptr inbounds i16, ptr %h13, i64 2
  store i16 12120, ptr %q16, align 1
  %v17 = load i8, ptr %h13, align 1
  call void @free(ptr %h13)
  %v18 = sext i127 11 to i128
  %v19 = select i1 false, <2 x i1> <i1 false, i1 true>, <2 x i1> <i1 false, i1 true>
  br label %Lm2
Lc5:
  %v20 = insertelement <2 x i1> <i1 false, i1 true>, i1 true, i32 0
  br label %Lm2
Lc6:
  %v21 = icmp ult <2 x i1> <i1 true, i1 true>, zeroinitializer
  br label %Lm2
Lc7:
  %v22 = and <2 x i1> <i1 false, i1 true>, <i1 false, i1 false>
  %v23 = lshr exact <2 x i1> <i1 false, i1 true>, %v22
  br label %Lm2
Lm2:
  %v24 = phi <2 x i1> [ %v5, %Ld1 ], [ %v11, %Lc3 ], [ %v19, %Lc4 ], [ %v20, %Lc5 ], [ %v21, %Lc6 ], [ %v23, %Lc7 ]
  %v25 = lshr i14 %v1, 6
  %v26 = select i1 false, i64 -1, i64 8414515380701369531
  %h27 = call ptr @malloc(i64 7)
  call void @llvm.memcpy.p0.p0.i64(ptr %h27, ptr @g1, i64 7, i1 false)
  %q28 = getelementptr inbounds i8, ptr %h27, i64 6
  call void @llvm.memmove.p0.p0.i64(ptr %h27, ptr %q28, i64 1, i1 false)
  %q29 = getelementptr inbounds i8, ptr %h27, i64 5
  %v30 = load i16, ptr %q29, align 1
  call void @free(ptr %h27)
  %p31 = alloca [8 x i8], align 16
  store i64 %v26, ptr %p31, align 8
  %v32 = load i64, ptr %p31, align 8
  %p33 = alloca i8, align 16
  %v34 = load i8, ptr %p33, align 1
  %o35 = zext i16 %v30 to i32
  %o36 = trunc i64 %v32 to i32
  %o37 = lshr i64 %v32, 32
  %o38 = trunc i64 %o37 to i32
  %o39 = xor i32 %o36, %o38
  %o40 = mul i32 %o35, 31
  %o41 = xor i32 %o40, %o39
  %o42 = zext i8 %v34 to i32
  %o43 = mul i32 %o41, 31
  %o44 = xor i32 %o43, %o42
  %v45 = sext i14 %v1 to i32
  %v46 = call {i16} @h0(i4 -4)
  %v47 = extractvalue {i16} %v46, 0
  %o48 = zext i16 %v47 to i32
  %o49 = mul i32 %o44, 31
  %o50 = xor i32 %o49, %o48
  %v51 = call {i16, i32} @h1(i12 13)
  %v52 = extractvalue {i16, i32} %v51, 0
  %o53 = zext i16 %v52 to i32
  %o54 = mul i32 %o50, 31
  %o55 = xor i32 %o54, %o53
  %v56 = extractvalue {i16, i32} %v51, 1
  %o57 = mul i32 %o55, 31
  %o58 = xor i32 %o57, %v56
  %v59 = call i46 @h2(i32 -612185334, i32 1733902830)
  %o60 = trunc i46 %v59 to i32
  %o61 = lshr i46 %v59, 32
  %o62 = trunc i46 %o61 to i32
  %o63 = xor i32 %o60, %o62
  %o64 = mul i32 %o58, 31
  %o65 = xor i32 %o64, %o63
  %o66 = xor i32 %o65, %v45
  ret i32 %o66
}
