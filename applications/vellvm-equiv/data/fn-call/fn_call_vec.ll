; rule-6 program: @h0(i1, i116) returns <3 x i8>

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare void @free(ptr)

declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)

declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

declare ptr @malloc(i64)

@g1 = global [6 x i8] c"@$:kq\00"

@g2 = constant [5 x i8] c"\3A\7D\3E\71\75"

@g3 = constant i16 0

define <3 x i8> @h0(i1 %a0, i116 %a1) {
entry:
  %v1 = select i1 %a0, i1 %a0, i1 %a0
  %v2 = urem i64 -12, 64
  %v3 = shl i64 4452347444148977329, %v2
  %v4 = sub nsw i87 -1, 0
  %v5 = trunc <3 x i65> <i65 3, i65 0, i65 -1> to <3 x i8>
  ret <3 x i8> %v5
}

define i32 @main() {
entry:
  %v1 = add i16 8, 8
  %v2 = add i4 3, -1
  %v3 = add i34 -248795009, -13
  %h4 = call ptr @malloc(i64 6)
  call void @llvm.memcpy.p0.p0.i64(ptr %h4, ptr @g1, i64 6, i1 false)
  %q5 = getelementptr inbounds i8, ptr %h4, i64 2
  store i8 90, ptr %q5, align 1
  %q6 = getelementptr inbounds i8, ptr %h4, i64 2
  %v7 = load i8, ptr %q6, align 1
  call void @free(ptr %h4)
  %h8 = call ptr @malloc(i64 1)
  call void @free(ptr %h8)
  %o9 = trunc i34 %v3 to i32
  %o10 = lshr i34 %v3, 32
  %o11 = trunc i34 %o10 to i32
  %o12 = xor i32 %o9, %o11
  %p13 = alloca [1 x i8], align 16
  store i8 3, ptr %p13, align 1
  %v14 = load i8, ptr %p13, align 1
  %h15 = call ptr @malloc(i64 5)
  call void @llvm.memset.p0.i64(ptr %h15, i8 127, i64 3, i1 false)
  %q16 = getelementptr inbounds i8, ptr %h15, i64 3
  %q17 = getelementptr inbounds i8, ptr @g2, i64 3
  call void @llvm.memcpy.p0.p0.i64(ptr %q16, ptr %q17, i64 2, i1 false)
  %q18 = getelementptr inbounds i8, ptr %h15, i64 4
  %v19 = load i8, ptr %q18, align 1
  call void @free(ptr %h15)
  %v20 = zext i10 8 to i63
  %v21 = load i16, ptr @g3, align 2
  %p22 = alloca <3 x i16>, align 128
  store <3 x i16> <i16 -15, i16 -12076, i16 12024>, ptr %p22, align 8
  %v23 = load <3 x i16>, ptr %p22, align 8
  %v24 = extractelement <3 x i16> %v23, i32 0
  %o25 = zext i16 %v24 to i32
  %o26 = mul i32 %o12, 31
  %o27 = xor i32 %o26, %o25
  %v28 = extractelement <3 x i16> %v23, i32 1
  %o29 = zext i16 %v28 to i32
  %o30 = mul i32 %o27, 31
  %o31 = xor i32 %o30, %o29
  %v32 = extractelement <3 x i16> %v23, i32 2
  %o33 = zext i16 %v32 to i32
  %o34 = mul i32 %o31, 31
  %o35 = xor i32 %o34, %o33
  %v36 = sext i16 %v21 to i32
  %v37 = call <3 x i8> @h0(i1 true, i116 -1)
  %v38 = extractelement <3 x i8> %v37, i32 0
  %o39 = zext i8 %v38 to i32
  %o40 = mul i32 %o35, 31
  %o41 = xor i32 %o40, %o39
  %v42 = extractelement <3 x i8> %v37, i32 1
  %o43 = zext i8 %v42 to i32
  %o44 = mul i32 %o41, 31
  %o45 = xor i32 %o44, %o43
  %v46 = extractelement <3 x i8> %v37, i32 2
  %o47 = zext i8 %v46 to i32
  %o48 = mul i32 %o45, 31
  %o49 = xor i32 %o48, %o47
  %o50 = xor i32 %o49, %v36
  ret i32 %o50
}
