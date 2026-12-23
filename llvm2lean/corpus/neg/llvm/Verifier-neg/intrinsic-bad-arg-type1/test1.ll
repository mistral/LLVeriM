; RUN: not opt -S -passes=verify -disable-output 2>&1 < %t/test1.ll | FileCheck %t/test1.ll

; CHECK: intrinsic return vector element type expected i8, but got i32
; CHECK-NEXT: declare <16 x i32> @llvm.aarch64.neon.pmull64(i64, i64)
declare <16 x i32> @llvm.aarch64.neon.pmull64(i64, i64)

; CHECK: intrinsic return struct element 1 type expected i1, but got i2
; CHECK-NEXT: declare { i32, i2 } @llvm.nvvm.elect.sync(i32)

; Expected return type is { i32, i1 }.
declare { i32, i2 } @llvm.nvvm.elect.sync(i32)


