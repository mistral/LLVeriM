; tinygo_deferrec: a panic lands at its deferring function, which reads its defer record back.
; Written by hand in the shapes TinyGo's x86-64 back end emits for a function with a `defer` (as
; tinygo_defer.ll, whose header says how): the defer record is an alloca, its callback id written
; before the `setjmp`, and its address stored into the defer frame, whose address is stored into
; the running task; `_panic` reaches the frame through the task. The record is captured by that
; store, as LLVM counts every store of a pointer, so the landing keeps its bytes.
; Native build: clang FILE.ll tinygo_longjmp.s.
; TinyGo's code is under the BSD 3-Clause License; see llvm2lean/THIRD-PARTY.md.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; TinyGo's runtime.deferFrame: JumpSP, JumpPC, ExtraRegs, Previous, Panicking, PanicValue, defer list
%deferFrame = type { ptr, ptr, [0 x ptr], ptr, i8, { ptr, ptr }, ptr }

; The running task, cut down to its DeferFrame field (TinyGo reads it from tinygo_task_current()).
@task = global ptr null

declare i32 @printf(ptr noundef, ...)
declare ptr @llvm.stacksave.p0()
declare void @tinygo_longjmp(ptr)

@.fmt = private constant [26 x i8] c"run(%d) callback=%d p=%d\0A\00"

; runtime._panic, cut down: the task's defer frame marked panicking, then tinygo_longjmp.
define internal void @_panic() {
  %frame = load ptr, ptr @task, align 8
  %pk = getelementptr inbounds %deferFrame, ptr %frame, i32 0, i32 4
  store i8 1, ptr %pk, align 8
  call void @tinygo_longjmp(ptr %frame)
  unreachable
}

; A deferring function: defer frame registered with the task, defer record pushed, setjmp asm, a
; panic when %x is not 0, and the landing that reads the record back through the frame.
define internal i32 @run(i32 %x) {
entry:
  %rec = alloca { i64, ptr, ptr }, align 8
  %frame = alloca %deferFrame, align 8
  %list = getelementptr inbounds %deferFrame, ptr %frame, i32 0, i32 6
  %sp = call ptr @llvm.stacksave.p0()
  store ptr %sp, ptr %frame, align 8
  %pk = getelementptr inbounds %deferFrame, ptr %frame, i32 0, i32 4
  store i8 0, ptr %pk, align 8
  store ptr null, ptr %list, align 8
  store ptr %frame, ptr @task, align 8
  store i64 1, ptr %rec, align 8
  %next = getelementptr inbounds { i64, ptr, ptr }, ptr %rec, i32 0, i32 1
  store ptr null, ptr %next, align 8
  store ptr %rec, ptr %list, align 8
  %setjmp = call i64 asm "\0Aleaq 1f(%rip), %rax\0Amovq %rax, 8(%rbx)\0Axorq %rax, %rax\0A1:", "={rax},{rbx},~{rbx},~{rcx},~{rdx},~{rsi},~{rdi},~{rbp},~{r8},~{r9},~{r10},~{r11},~{r12},~{r13},~{r14},~{r15},~{xmm0},~{xmm1},~{xmm2},~{xmm3},~{xmm4},~{xmm5},~{xmm6},~{xmm7},~{xmm8},~{xmm9},~{xmm10},~{xmm11},~{xmm12},~{xmm13},~{xmm14},~{xmm15},~{xmm16},~{xmm17},~{xmm18},~{xmm19},~{xmm20},~{xmm21},~{xmm22},~{xmm23},~{xmm24},~{xmm25},~{xmm26},~{xmm27},~{xmm28},~{xmm29},~{xmm30},~{xmm31},~{fpsr},~{fpcr},~{flags},~{dirflag},~{memory}"(ptr %frame) #0
  %setjmp.result = icmp eq i64 %setjmp, 0
  br i1 %setjmp.result, label %body, label %lpad
body:
  %c = icmp ne i32 %x, 0
  br i1 %c, label %panic, label %done
panic:
  call void @_panic()
  unreachable
done:
  ret i32 0
lpad:
  %r = load ptr, ptr %list, align 8
  %cb = load i64, ptr %r, align 8
  %is1 = icmp eq i64 %cb, 1
  br i1 %is1, label %callback1, label %other
callback1:
  %p = load i8, ptr %pk, align 8
  %pz = zext i8 %p to i32
  call i32 (ptr, ...) @printf(ptr @.fmt, i32 %x, i32 1, i32 %pz)
  ret i32 1
other:
  ret i32 -1
}

@.f2 = private constant [12 x i8] c"run(%d)=%d\0A\00"
define i32 @main() {
  %a = call i32 @run(i32 0)
  call i32 (ptr, ...) @printf(ptr @.f2, i32 0, i32 %a)
  %b = call i32 @run(i32 1)
  call i32 (ptr, ...) @printf(ptr @.f2, i32 1, i32 %b)
  ret i32 0
}

attributes #0 = { returns_twice }
