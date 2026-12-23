;

target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

declare i32 @putchar(i32)

define i32 @main() {
entry:
  %v1 = add i16 13234, 8
  br label %Lloop1
Lloop1:
  %i2 = phi i8 [ 0, %entry ], [ %i8, %Lloop1 ]
  %acc3 = phi i32 [ -2093421927, %entry ], [ %v7, %Lloop1 ]
  %v4 = add i32 %acc3, %acc3
  %v5 = select i1 false, i16 %v1, i16 %v1
  %v6 = or i32 -737316327, 1
  %v7 = urem i32 -11, %v6
  %i8 = add i8 %i2, 1
  %c9 = icmp eq i8 %i8, 4
  br i1 %c9, label %Lexit2, label %Lloop1
Lexit2:
  %v10 = phi i32 [ %v7, %Lloop1 ]
  br i1 true, label %Lt3, label %Lf4
Lt3:
  %v11 = trunc nuw i33 3721946493 to i16
  %v12 = zext i16 %v1 to i62
  %v13 = icmp uge i32 %v10, %v10
  %v14 = freeze i16 %v11
  %v15 = zext i16 %v14 to i32
  br label %Lm5
Lf4:
  %v16 = add nuw i16 %v1, %v1
  %v17 = freeze i16 %v16
  %v18 = sext i16 %v17 to i32
  br label %Lm5
Lm5:
  %v19 = phi i32 [ %v15, %Lt3 ], [ %v18, %Lf4 ]
  %v20 = or i16 %v1, 1
  %v21 = sdiv i16 %v1, %v20
  br i1 false, label %Lt6, label %Lf7
Lt6:
  %v22 = or i32 1911844924, 1
  %v23 = urem i32 %v19, %v22
  switch i32 %v19, label %Ld9 [ i32 -1401762117, label %Lc11 i32 -746161838, label %Lc12 i32 -441693951, label %Lc13 i32 1, label %Lc14 i32 1214247205, label %Lc15 ]
Ld9:
  %v24 = urem i32 %v23, 32
  %v25 = lshr i32 %v10, %v24
  br label %Lm10
Lc11:
  %v26 = or i16 %v1, -7
  %v27 = freeze i64 4
  %v28 = or i32 %v23, 1
  %v29 = sdiv exact i32 %v10, %v28
  br label %Lm10
Lc12:
  %v30 = zext nneg i32 2 to i65
  %v31 = sub i32 %v10, %v19
  br label %Lm10
Lc13:
  %v32 = trunc nsw i16 %v1 to i2
  %v33 = select i1 false, i32 2, i32 %v19
  %v34 = add nsw i32 %v19, %v19
  br label %Lm10
Lc14:
  %v35 = freeze i16 %v21
  %v36 = select i1 false, i9 3, i9 -28
  %v37 = and i9 %v36, %v36
  %v38 = icmp samesign sge i32 %v19, %v19
  %v39 = and i45 8, -17592186044415
  %v40 = and i32 %v23, 298471545
  br label %Lm10
Lc15:
  %v41 = and i32 %v23, 7
  br label %Lm10
Lm10:
  %v42 = phi i32 [ %v25, %Ld9 ], [ %v29, %Lc11 ], [ %v31, %Lc12 ], [ %v34, %Lc13 ], [ %v40, %Lc14 ], [ %v41, %Lc15 ]
  %v43 = lshr exact i32 2, %v42
  br label %Lm8
Lf7:
  %v44 = select i1 false, i9 0, i9 -1
  %v45 = udiv exact i32 %v19, -2147483648
  %v46 = or disjoint i16 %v21, %v21
  %v47 = trunc nsw i32 %v19 to i4
  %v48 = sext i4 %v47 to i32
  br label %Lm8
Lm8:
  %v49 = phi i32 [ %v43, %Lm10 ], [ %v48, %Lf7 ]
  %o50 = lshr i32 %v19, 28
  %o51 = and i32 %o50, 15
  %o52 = add i32 %o51, 65
  %o53 = call i32 @putchar(i32 %o52)
  %o54 = lshr i32 %v19, 24
  %o55 = and i32 %o54, 15
  %o56 = add i32 %o55, 65
  %o57 = call i32 @putchar(i32 %o56)
  %o58 = lshr i32 %v19, 20
  %o59 = and i32 %o58, 15
  %o60 = add i32 %o59, 65
  %o61 = call i32 @putchar(i32 %o60)
  %o62 = lshr i32 %v19, 16
  %o63 = and i32 %o62, 15
  %o64 = add i32 %o63, 65
  %o65 = call i32 @putchar(i32 %o64)
  %o66 = lshr i32 %v19, 12
  %o67 = and i32 %o66, 15
  %o68 = add i32 %o67, 65
  %o69 = call i32 @putchar(i32 %o68)
  %o70 = lshr i32 %v19, 8
  %o71 = and i32 %o70, 15
  %o72 = add i32 %o71, 65
  %o73 = call i32 @putchar(i32 %o72)
  %o74 = lshr i32 %v19, 4
  %o75 = and i32 %o74, 15
  %o76 = add i32 %o75, 65
  %o77 = call i32 @putchar(i32 %o76)
  %o78 = and i32 %v19, 15
  %o79 = add i32 %o78, 65
  %o80 = call i32 @putchar(i32 %o79)
  %o81 = call i32 @putchar(i32 10)
  %o82 = zext i16 %v21 to i32
  %o83 = lshr i32 %o82, 12
  %o84 = and i32 %o83, 15
  %o85 = add i32 %o84, 65
  %o86 = call i32 @putchar(i32 %o85)
  %o87 = lshr i32 %o82, 8
  %o88 = and i32 %o87, 15
  %o89 = add i32 %o88, 65
  %o90 = call i32 @putchar(i32 %o89)
  %o91 = lshr i32 %o82, 4
  %o92 = and i32 %o91, 15
  %o93 = add i32 %o92, 65
  %o94 = call i32 @putchar(i32 %o93)
  %o95 = and i32 %o82, 15
  %o96 = add i32 %o95, 65
  %o97 = call i32 @putchar(i32 %o96)
  %o98 = call i32 @putchar(i32 10)
  %o99 = lshr i32 %v49, 28
  %o100 = and i32 %o99, 15
  %o101 = add i32 %o100, 65
  %o102 = call i32 @putchar(i32 %o101)
  %o103 = lshr i32 %v49, 24
  %o104 = and i32 %o103, 15
  %o105 = add i32 %o104, 65
  %o106 = call i32 @putchar(i32 %o105)
  %o107 = lshr i32 %v49, 20
  %o108 = and i32 %o107, 15
  %o109 = add i32 %o108, 65
  %o110 = call i32 @putchar(i32 %o109)
  %o111 = lshr i32 %v49, 16
  %o112 = and i32 %o111, 15
  %o113 = add i32 %o112, 65
  %o114 = call i32 @putchar(i32 %o113)
  %o115 = lshr i32 %v49, 12
  %o116 = and i32 %o115, 15
  %o117 = add i32 %o116, 65
  %o118 = call i32 @putchar(i32 %o117)
  %o119 = lshr i32 %v49, 8
  %o120 = and i32 %o119, 15
  %o121 = add i32 %o120, 65
  %o122 = call i32 @putchar(i32 %o121)
  %o123 = lshr i32 %v49, 4
  %o124 = and i32 %o123, 15
  %o125 = add i32 %o124, 65
  %o126 = call i32 @putchar(i32 %o125)
  %o127 = and i32 %v49, 15
  %o128 = add i32 %o127, 65
  %o129 = call i32 @putchar(i32 %o128)
  %o130 = call i32 @putchar(i32 10)
  %v131 = sext i16 %v1 to i32
  ret i32 %v131
}
