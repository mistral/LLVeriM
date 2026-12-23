; verbatim rule-6 program: @h1([4 x i16]) returns [4 x i16]

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare void @free(ptr)

declare ptr @malloc(i64)

define {i16, i8} @h0(<2 x i32> %a0) {
entry:
  %p1 = alloca [16 x i8], align 16
  store [4 x i32] [i32 31, i32 -9, i32 1694432227, i32 1777604035], ptr %p1, align 4
  %v2 = load [4 x i32], ptr %p1, align 4
  %p3 = alloca [8 x i8], align 16
  store <4 x i16> <i16 15, i16 18856, i16 1, i16 10279>, ptr %p3, align 8
  %v4 = load <8 x i8>, ptr %p3, align 8
  %v5 = select i1 true, i17 0, i17 -7
  %v6 = icmp sle i17 %v5, -8
  %v7 = insertvalue {i16, i8} zeroinitializer, i16 5, 0
  %v8 = extractvalue {i16, i8} %v7, 0
  ret {i16, i8} %v7
}

define [4 x i16] @h1([4 x i16] %a0) {
entry:
  %v1 = icmp samesign ne i1 true, true
  br i1 %v1, label %Lt1, label %Lf2
Lt1:
  %v2 = icmp ult i68 3, 2
  %v3 = zext i1 %v2 to i68
  br label %Lm3
Lf2:
  %v4 = select i1 false, i24 -264395, i24 -7548317
  %v5 = call {i16, i8} @h0(<2 x i32> <i32 8, i32 2147483646>)
  %v6 = call {i16, i8} @h0(<2 x i32> <i32 -12, i32 -950925906>)
  %v7 = call {i16, i8} @h0(<2 x i32> <i32 2, i32 -2147483648>)
  %v8 = urem i64 6, 64
  %v9 = ashr i64 64, %v8
  %v10 = zext i64 %v9 to i68
  br label %Lm3
Lm3:
  %v11 = phi i68 [ %v3, %Lt1 ], [ %v10, %Lf2 ]
  %p12 = alloca <4 x i8>, align 128
  store <4 x i8> <i8 8, i8 7, i8 1, i8 1>, ptr %p12, align 4
  %v13 = load <4 x i8>, ptr %p12, align 4
  %v14 = insertvalue [4 x i16] %a0, i16 -32768, 3
  %v15 = insertvalue [4 x i16] %v14, i16 8, 3
  %v16 = insertvalue [4 x i16] %v15, i16 16, 2
  %v17 = extractvalue [4 x i16] %v16, 2
  ret [4 x i16] %v16
}

define i32 @main() {
entry:
  %v1 = add i65 18446744073709551615, 1
  switch i65 %v1, label %Ld1 [ i65 -12915864808399815488, label %Lc3 i65 -7, label %Lc4 i65 -2, label %Lc5 i65 -1, label %Lc6 i65 3, label %Lc7 ]
Ld1:
  %v2 = insertelement <2 x i64> <i64 -5, i64 9223372036854775806>, i64 -8092363200897165876, i64 0
  br label %Lm2
Lc3:
  %v3 = xor <2 x i64> <i64 9, i64 -4546292657152695772>, zeroinitializer
  br label %Lm2
Lc4:
  %p4 = alloca i32, align 16
  store i32 16, ptr %p4, align 4
  %q5 = getelementptr inbounds i8, ptr %p4, i64 1
  store i16 24828, ptr %q5, align 1
  %q6 = getelementptr inbounds i8, ptr %p4, i64 2
  store i8 -127, ptr %q6, align 1
  %v7 = load i32, ptr %p4, align 4
  %v8 = icmp slt i65 4, %v1
  br i1 %v8, label %Lt8, label %Lf9
Lt8:
  %v9 = and i65 %v1, %v1
  %p10 = alloca [8 x i8], align 16
  store <8 x i8> <i8 14, i8 0, i8 3, i8 -15, i8 -2, i8 -48, i8 4, i8 -10>, ptr %p10, align 8
  %v11 = load i64, ptr %p10, align 8
  %p12 = alloca [4 x i8], align 16
  store i8 8, ptr %p12, align 1
  %v13 = load <1 x i32>, ptr %p12, align 4
  %v14 = sub i64 %v11, %v11
  %v15 = trunc i64 %v14 to i32
  br label %Lm10
Lf9:
  %v16 = or i65 %v1, 1
  %v17 = urem i65 %v1, %v16
  %p18 = alloca <1 x i32>, align 128
  store <1 x i32> zeroinitializer, ptr %p18, align 4
  %v19 = load <1 x i32>, ptr %p18, align 4
  %p20 = alloca i16, align 16
  store i16 4, ptr %p20, align 2
  %q21 = getelementptr inbounds i8, ptr %p20, i64 0
  store i16 3, ptr %q21, align 2
  %v22 = load i16, ptr %p20, align 2
  %v23 = icmp samesign slt i2 -1, 0
  %v24 = sub i1 %v23, false
  %v25 = trunc nuw i32 %v7 to i16
  %v26 = sext i16 %v25 to i32
  br label %Lm10
Lm10:
  %v27 = phi i32 [ %v15, %Lt8 ], [ %v26, %Lf9 ]
  %v28 = insertelement <2 x i64> <i64 -9223372036854775807, i64 -7268202496369315569>, i64 -6, i8 1
  br label %Lm2
Lc5:
  %v29 = call {i16, i8} @h0(<2 x i32> <i32 -14, i32 -15>)
  %v30 = mul <2 x i64> <i64 63, i64 -1231228947318606070>, <i64 64, i64 -9223372036854775807>
  br label %Lm2
Lc6:
  %v31 = zext i65 %v1 to i127
  %h32 = call ptr @malloc(i64 8)
  call void @free(ptr %h32)
  %v33 = load i8, ptr %h32, align 1
  %v34 = urem <2 x i64> <i64 2, i64 -8>, <i64 64, i64 64>
  %v35 = ashr <2 x i64> <i64 1, i64 -16>, %v34
  br label %Lm2
Lc7:
  %p36 = alloca <1 x i32>, align 128
  store <1 x i32> <i32 2009305618>, ptr %p36, align 4
  %v37 = load <1 x i32>, ptr %p36, align 4
  %v38 = and i65 %v1, 2
  %v39 = shufflevector <2 x i64> <i64 3, i64 8035592383851278050>, <2 x i64> <i64 -1, i64 -1>, <2 x i32> <i32 2, i32 0>
  br label %Lm2
Lm2:
  %v40 = phi <2 x i64> [ %v2, %Ld1 ], [ %v3, %Lc3 ], [ %v28, %Lm10 ], [ %v30, %Lc5 ], [ %v35, %Lc6 ], [ %v39, %Lc7 ]
  %h41 = call ptr @malloc(i64 16)
  %q42 = getelementptr inbounds i32, ptr %h41, i64 0
  store i32 12, ptr %q42, align 1
  %q43 = getelementptr inbounds i32, ptr %h41, i64 1
  store i32 -2, ptr %q43, align 1
  %q44 = getelementptr inbounds i32, ptr %h41, i64 2
  store i32 -11, ptr %q44, align 1
  %q45 = getelementptr inbounds i32, ptr %h41, i64 3
  store i32 7, ptr %q45, align 1
  %v46 = load i32, ptr %h41, align 1
  %o47 = trunc i65 %v1 to i32
  %o48 = lshr i65 %v1, 32
  %o49 = trunc i65 %o48 to i32
  %o50 = xor i32 %o47, %o49
  %o51 = lshr i65 %v1, 64
  %o52 = trunc i65 %o51 to i32
  %o53 = xor i32 %o50, %o52
  %v54 = select i1 true, i65 %v1, i65 %v1
  br label %Lloop11
Lloop11:
  %i55 = phi i8 [ 0, %Lm2 ], [ %i72, %Lm15 ]
  %acc56 = phi i93 [ 92, %Lm2 ], [ %v71, %Lm15 ]
  %p57 = alloca i64, align 16
  store i64 9223372036854775807, ptr %p57, align 8
  %q58 = getelementptr inbounds i8, ptr %p57, i64 6
  store i16 16, ptr %q58, align 2
  %v59 = load i64, ptr %p57, align 8
  %p60 = alloca i8, align 16
  store i8 %i55, ptr %p60, align 1
  %v61 = load i8, ptr %p60, align 1
  %v62 = icmp sge i32 %v46, %v46
  br i1 %v62, label %Lt13, label %Lf14
Lt13:
  %v63 = call {i16, i8} @h0(<2 x i32> <i32 -2, i32 32>)
  %v64 = call [4 x i16] @h1([4 x i16] [i16 2, i16 -32767, i16 3, i16 32051])
  %v65 = xor i65 %v54, %v54
  %v66 = icmp ule i64 %v59, %v59
  %v67 = zext i1 %v66 to i64
  br label %Lm15
Lf14:
  %v68 = mul nsw i64 %v59, %v59
  br label %Lm15
Lm15:
  %v69 = phi i64 [ %v67, %Lt13 ], [ %v68, %Lf14 ]
  %v70 = icmp samesign slt i93 %acc56, %acc56
  %v71 = zext i1 %v70 to i93
  %i72 = add i8 %i55, 1
  %c73 = icmp eq i8 %i72, 1
  br i1 %c73, label %Lexit12, label %Lloop11
Lexit12:
  %v74 = phi i93 [ %v71, %Lm15 ]
  %v75 = urem i65 %v54, 65
  %v76 = lshr exact i65 12887152785719424392, %v75
  %v77 = select i1 true, i93 0, i93 %v74
  %p78 = alloca <1 x i32>, align 128
  store <1 x i32> <i32 -2147483647>, ptr %p78, align 4
  %v79 = load <1 x i32>, ptr %p78, align 4
  %o80 = trunc i93 %v77 to i32
  %o81 = lshr i93 %v77, 32
  %o82 = trunc i93 %o81 to i32
  %o83 = xor i32 %o80, %o82
  %o84 = lshr i93 %v77, 64
  %o85 = trunc i93 %o84 to i32
  %o86 = xor i32 %o83, %o85
  %o87 = mul i32 %o53, 31
  %o88 = xor i32 %o87, %o86
  %v89 = extractelement <1 x i32> %v79, i32 0
  %o90 = mul i32 %o88, 31
  %o91 = xor i32 %o90, %v89
  %v92 = trunc i93 %v74 to i32
  %v93 = call {i16, i8} @h0(<2 x i32> <i32 5, i32 1>)
  %v94 = extractvalue {i16, i8} %v93, 0
  %o95 = zext i16 %v94 to i32
  %o96 = mul i32 %o91, 31
  %o97 = xor i32 %o96, %o95
  %v98 = extractvalue {i16, i8} %v93, 1
  %o99 = zext i8 %v98 to i32
  %o100 = mul i32 %o97, 31
  %o101 = xor i32 %o100, %o99
  %v102 = call [4 x i16] @h1([4 x i16] [i16 -8, i16 -32768, i16 1, i16 -26505])
  %v103 = extractvalue [4 x i16] %v102, 0
  %o104 = zext i16 %v103 to i32
  %o105 = mul i32 %o101, 31
  %o106 = xor i32 %o105, %o104
  %v107 = extractvalue [4 x i16] %v102, 1
  %o108 = zext i16 %v107 to i32
  %o109 = mul i32 %o106, 31
  %o110 = xor i32 %o109, %o108
  %v111 = extractvalue [4 x i16] %v102, 2
  %o112 = zext i16 %v111 to i32
  %o113 = mul i32 %o110, 31
  %o114 = xor i32 %o113, %o112
  %v115 = extractvalue [4 x i16] %v102, 3
  %o116 = zext i16 %v115 to i32
  %o117 = mul i32 %o114, 31
  %o118 = xor i32 %o117, %o116
  %o119 = xor i32 %o118, %v92
  ret i32 %o119
}
