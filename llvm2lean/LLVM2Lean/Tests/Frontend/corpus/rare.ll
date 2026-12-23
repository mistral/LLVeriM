; Constructs Clang's C/C++ output rarely produces, for the round trip: musttail, filter clauses,
; aliases and ifuncs, callbr and inline asm, freeze, GEP nusw/nuw, atomics, fast-math flags,
; vector operations, cmpxchg/atomicrmw/fence, va_arg, operand bundles, noinline numbering.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

%struct.V = type { i32, ptr }
%opaque = type opaque

@g = global i32 7, align 4
@arr = internal constant [3 x i16] [i16 1, i16 -2, i16 3]
@a = alias i32, ptr @g
@a2 = private alias i16, getelementptr inbounds ([3 x i16], ptr @arr, i64 0, i64 1)
@i = ifunc i32 (i32), ptr @resolver
@tl = thread_local(localexec) global i64 0
@vec = global <4 x i32> <i32 1, i32 2, i32 3, i32 4>
@pz = global { i8, ptr } { i8 0, ptr @g }, section ".data.rel"
@p2i = global i64 ptrtoint (ptr @g to i64)
@e = extern_weak global i32

declare i32 @__gxx_personality_v0(...)
declare void @may_throw(i32)
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)

define ptr @resolver() {
  ret ptr @target
}

define i32 @target(i32 %x) {
  %y = musttail call i32 @target2(i32 %x)
  ret i32 %y
}

define i32 @target2(i32 %x) {
  %f = freeze i32 %x
  ret i32 %f
}

define i32 @vararg(i32 %n, ...) {
  %ap = alloca ptr, align 8
  call void @llvm.va_start.p0(ptr %ap)
  %v = va_arg ptr %ap, i32
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %v
}

define i32 @eh(i32 %x) personality ptr @__gxx_personality_v0 {
entry:
  invoke void @may_throw(i32 %x)
          to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %l = landingpad { ptr, i32 }
          catch ptr null
          filter [1 x ptr] [ptr @g]
          filter [0 x ptr] zeroinitializer
  resume { ptr, i32 } %l
}

define float @fp(float %a, double %b, <4 x float> %v) {
  %c = fadd nnan ninf nsz float %a, 1.000000e+00
  %d = fptrunc double %b to float
  %e = fmul fast float %c, %d
  %f = fneg reassoc float %e
  %g = fcmp une float %f, 0x7FF8000000000000
  %h = select nnan i1 %g, float %f, float %a
  %w = extractelement <4 x float> %v, i64 2
  %x = insertelement <4 x float> %v, float %w, i32 0
  %s = shufflevector <4 x float> %x, <4 x float> poison, <4 x i32> <i32 3, i32 2, i32 1, i32 0>
  %r = call reassoc float @llvm.vector.reduce.fadd.v4f32(float %h, <4 x float> %s)
  ret float %r
}

declare float @llvm.vector.reduce.fadd.v4f32(float, <4 x float>)

define i32 @atomics(ptr %p) {
  %old = atomicrmw add ptr %p, i32 1 seq_cst, align 4
  %pair = cmpxchg weak volatile ptr %p, i32 %old, i32 0 syncscope("singlethread") acq_rel monotonic, align 4
  %ok = extractvalue { i32, i1 } %pair, 0
  fence release
  %l = load atomic i32, ptr %p acquire, align 4
  store atomic volatile i32 %l, ptr %p release, align 4
  ret i32 %ok
}

define ptr @geps(ptr %p, i64 %i) {
  %a = getelementptr nusw i8, ptr %p, i64 %i
  %b = getelementptr nusw nuw %struct.V, ptr %a, i64 1, i32 1
  %c = getelementptr inbounds <2 x i32>, ptr %b, i64 0, i64 1
  ret ptr %c
}

define i32 @asm_and_callbr(i32 %x) {
entry:
  %y = call i32 asm sideeffect "mov $1, $0", "=r,r,~{dirflag},~{fpsr},~{flags}"(i32 %x)
  callbr void asm "", "r,!i"(i32 %y)
          to label %fall [label %indirect]
fall:
  ret i32 %y
indirect:
  ret i32 0
}

define void @bundles(ptr %p) {
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i64 16), "nonnull"(ptr %p) ]
  ret void
}

declare void @llvm.assume(i1 noundef)

define i32 @numbered(i32, ptr) {
  %3 = load i32, ptr %1, align 4
  %4 = add i32 %0, %3
  br label %5

5:
  %6 = phi i32 [ %4, %2 ]
  switch i32 %6, label %8 [
    i32 0, label %7
    i32 -1, label %7
  ]

7:
  ret i32 0

8:
  ret i32 %6
}
