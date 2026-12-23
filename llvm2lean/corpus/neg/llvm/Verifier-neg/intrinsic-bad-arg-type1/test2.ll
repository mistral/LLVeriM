; RUN: not opt -S -passes=verify -disable-output 2>&1 < %t/test2.ll | FileCheck %t/test2.ll

; CHECK: intrinsic return type expected vector with 16 elements, but got <vscale x 16 x i32>
; CHECK-NEXT: declare <vscale x 16 x i32> @llvm.aarch64.neon.pmull64(i64, i64)
declare <vscale x 16 x i32> @llvm.aarch64.neon.pmull64(i64, i64)

; CHECK: intrinsic return type expected literal non-packed struct with 2 elements, but got { i32, i1, i1 }
; CHECK-NEXT: declare { i32, i1, i1 } @llvm.nvvm.elect.sync(i32)

; Expected return type is { i32, i1 }.
declare { i32, i1, i1 } @llvm.nvvm.elect.sync(i32)
