; rule-6 program: @h0(i64) returns {i64}, callee with alloca/malloc/memcpy/free

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare void @free(ptr)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

declare ptr @malloc(i64)

@g1 = constant [8 x i8] c"'Y!$~G4\00"

@g2 = constant [14 x i8] c"\72\2F\50\62\37\4A\46\34\69\5B\7B\41\20\2B"

@g3 = global i64 -2

define {i64} @h0(i64 %a0) {
entry:
  %p1 = alloca <1 x i64>, align 128
  store <1 x i64> <i64 13>, ptr %p1, align 8
  %v2 = load <1 x i64>, ptr %p1, align 8
  %v3 = mul i64 %a0, %a0
  %p4 = alloca i8, align 16
  store i8 14, ptr %p4, align 1
  %v5 = load i8, ptr %p4, align 1
  %h6 = call ptr @malloc(i64 8)
  call void @llvm.memcpy.p0.p0.i64(ptr %h6, ptr @g1, i64 8, i1 false)
  %q7 = getelementptr inbounds i8, ptr %h6, i64 2
  store i8 44, ptr %q7, align 1
  %q8 = getelementptr inbounds i8, ptr %h6, i64 6
  %v9 = load i8, ptr %q8, align 1
  call void @free(ptr %h6)
  %v10 = icmp samesign sle i8 3, 9
  %v11 = or i1 %v10, 1
  %v12 = urem i1 %v10, %v11
  %v13 = insertvalue {i64} { i64 6034780217685171689 }, i64 -15, 0
  ret {i64} %v13
}

define i32 @main() {
entry:
  %v1 = add i92 -10, 7
  %v2 = add i7 6, 3
  %v3 = add i63 62, -1
  switch i63 %v3, label %Ld1 [ i63 -4595465001600395312, label %Lc3 i63 2, label %Lc4 i63 8, label %Lc5 i63 4611686018427387902, label %Lc6 ]
Ld1:
  switch i92 %v1, label %Ld7 [ i92 -15, label %Lc9 i92 10, label %Lc10 ]
Ld7:
  %v4 = select i1 false, i7 %v2, i7 -48
  %v5 = icmp sgt i24 13, 8388607
  %v6 = sext i7 %v2 to i26
  %v7 = urem i92 1947910706534019500009903797, 92
  %v8 = shl i92 %v1, %v7
  br label %Lm8
Lc9:
  %v9 = or i17 0, 1
  %v10 = urem i17 2, %v9
  %v11 = call {i64} @h0(i64 7)
  %v12 = xor i33 -12, -4294967296
  %v13 = select i1 true, i63 %v3, i63 %v3
  %v14 = sext i63 %v13 to i92
  br label %Lm8
Lc10:
  %v15 = mul nuw nsw i63 %v3, %v3
  %p16 = alloca i32, align 16
  store i32 8, ptr %p16, align 4
  %v17 = load i32, ptr %p16, align 4
  %h18 = call ptr @malloc(i64 14)
  call void @llvm.memcpy.p0.p0.i64(ptr %h18, ptr @g2, i64 14, i1 false)
  %q19 = getelementptr inbounds i8, ptr %h18, i64 9
  %v20 = load i32, ptr %q19, align 1
  call void @free(ptr %h18)
  %v21 = trunc i63 %v15 to i15
  %v22 = select i1 true, i63 %v15, i63 %v3
  %v23 = or i92 %v1, %v1
  br label %Lm8
Lm8:
  %v24 = phi i92 [ %v8, %Ld7 ], [ %v14, %Lc9 ], [ %v23, %Lc10 ]
  %v25 = urem i92 3, 92
  %v26 = shl nuw nsw i92 %v1, %v25
  br label %Lm2
Lc3:
  %v27 = select i1 true, i128 16, i128 13923524216217721259204647208608782677
  %p28 = alloca i64, align 16
  store i64 -3284545317923092883, ptr %p28, align 8
  %v29 = load i64, ptr %p28, align 8
  %v30 = or i63 %v3, 1
  %v31 = srem i63 %v3, %v30
  %v32 = icmp uge i92 %v1, 1
  %v33 = zext i1 %v32 to i92
  br label %Lm2
Lc4:
  %v34 = xor i92 %v1, %v1
  br label %Lm2
Lc5:
  %p35 = alloca i64, align 16
  store i64 8, ptr %p35, align 8
  %q36 = getelementptr inbounds i8, ptr %p35, i64 1
  store i16 8, ptr %q36, align 1
  %q37 = getelementptr inbounds i8, ptr %p35, i64 4
  store i16 8, ptr %q37, align 2
  %v38 = load i64, ptr %p35, align 8
  %v39 = icmp ule i63 %v3, 3440877083446572228
  %v40 = sext i1 %v39 to i92
  br label %Lm2
Lc6:
  %v41 = trunc i92 %v1 to i17
  %v42 = sext i17 %v41 to i92
  br label %Lm2
Lm2:
  %v43 = phi i92 [ %v26, %Lm8 ], [ %v33, %Lc3 ], [ %v34, %Lc4 ], [ %v40, %Lc5 ], [ %v42, %Lc6 ]
  %v44 = call {i64} @h0(i64 -9223372036854775808)
  br label %Lloop11
Lloop11:
  %i45 = phi i8 [ 0, %Lm2 ], [ %i53, %Lloop11 ]
  %acc46 = phi i63 [ %v3, %Lm2 ], [ %v52, %Lloop11 ]
  %v47 = call {i64} @h0(i64 6462126334994811256)
  %p48 = alloca i64, align 16
  store i64 -9223372036854775808, ptr %p48, align 8
  %q49 = getelementptr inbounds i8, ptr %p48, i64 0
  store i32 0, ptr %q49, align 4
  %v50 = load i64, ptr %p48, align 8
  %v51 = icmp ule i53 7, -523293041257408
  %v52 = zext i1 %v51 to i63
  %i53 = add i8 %i45, 1
  %c54 = icmp eq i8 %i53, 5
  br i1 %c54, label %Lexit12, label %Lloop11
Lexit12:
  %v55 = phi i63 [ %v52, %Lloop11 ]
  %p56 = alloca [8 x i8], align 16
  store <4 x i16> <i16 0, i16 -2, i16 12764, i16 -11398>, ptr %p56, align 8
  %v57 = load i64, ptr %p56, align 8
  %v58 = load i64, ptr @g3, align 8
  store i64 %v57, ptr @g3, align 8
  %v59 = load i64, ptr @g3, align 8
  %v60 = sext i7 %v2 to i63
  %v61 = call {i64} @h0(i64 %v57)
  %v62 = zext i118 0 to i128
  %p63 = alloca i32, align 16
  store i32 1, ptr %p63, align 4
  %q64 = getelementptr inbounds i8, ptr %p63, i64 3
  store i8 8, ptr %q64, align 1
  %q65 = getelementptr i8, ptr %p63, i64 2
  %v66 = load i8, ptr %q65, align 1
  %o67 = trunc i128 %v62 to i32
  %o68 = lshr i128 %v62, 32
  %o69 = trunc i128 %o68 to i32
  %o70 = xor i32 %o67, %o69
  %o71 = lshr i128 %v62, 64
  %o72 = trunc i128 %o71 to i32
  %o73 = xor i32 %o70, %o72
  %o74 = lshr i128 %v62, 96
  %o75 = trunc i128 %o74 to i32
  %o76 = xor i32 %o73, %o75
  %o77 = zext i8 %v66 to i32
  %o78 = mul i32 %o76, 31
  %o79 = xor i32 %o78, %o77
  %v80 = trunc i63 %v3 to i32
  %v81 = call {i64} @h0(i64 63)
  %v82 = extractvalue {i64} %v81, 0
  %o83 = trunc i64 %v82 to i32
  %o84 = lshr i64 %v82, 32
  %o85 = trunc i64 %o84 to i32
  %o86 = xor i32 %o83, %o85
  %o87 = mul i32 %o79, 31
  %o88 = xor i32 %o87, %o86
  %o89 = xor i32 %o88, %v80
  ret i32 %o89
}
