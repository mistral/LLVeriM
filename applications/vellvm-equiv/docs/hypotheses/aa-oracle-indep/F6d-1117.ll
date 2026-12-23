; a generated F6 program (seed 1117)

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare ptr @malloc(i64)

@g1 = global i32 -1415902055

define i32 @main() {
entry:
  %v1 = add i128 114548663317849486257025613470743905199, 127
  %v2 = trunc nuw nsw i128 16 to i64
  %p3 = alloca i16, align 16
  store i16 -2, ptr %p3, align 2
  %v4 = load i16, ptr %p3, align 2
  %o5 = trunc i128 %v1 to i32
  %o6 = lshr i128 %v1, 32
  %o7 = trunc i128 %o6 to i32
  %o8 = xor i32 %o5, %o7
  %o9 = lshr i128 %v1, 64
  %o10 = trunc i128 %o9 to i32
  %o11 = xor i32 %o8, %o10
  %o12 = lshr i128 %v1, 96
  %o13 = trunc i128 %o12 to i32
  %o14 = xor i32 %o11, %o13
  %p15 = alloca i64, align 16
  store i64 1, ptr %p15, align 1
  %h16 = call ptr @malloc(i64 8)
  store i64 -3, ptr %h16, align 1
  %a17 = ptrtoint ptr %p15 to i64
  %a18 = ptrtoint ptr %h16 to i64
  %a19 = sub i64 %a17, %a18
  %v20 = load i32, ptr @g1, align 4
  store i32 1719863949, ptr @g1, align 4
  %v21 = load i32, ptr @g1, align 4
  %v22 = or i64 %a19, 8
  %o23 = mul i32 %o14, 31
  %o24 = xor i32 %o23, %v21
  %o25 = trunc i64 %v22 to i32
  %o26 = lshr i64 %v22, 32
  %o27 = trunc i64 %o26 to i32
  %o28 = xor i32 %o25, %o27
  %o29 = mul i32 %o24, 31
  %o30 = xor i32 %o29, %o28
  %v31 = trunc i128 %v1 to i32
  %o32 = xor i32 %o30, %v31
  ret i32 %o32
}
