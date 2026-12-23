; musl's __syscallN (arch/x86_64/syscall_arch.h) as Clang writes its constraints, with ~{memory}:
; the raw tier-1 calls write (to stdout, then to the closed descriptor 99), clock_gettime,
; getrandom, getpid and getppid, each result checked for what Linux guarantees, then
; exit_group with a bit set per failed check: 0 when every check holds.
; musl's code is under the MIT License; see llvm2lean/THIRD-PARTY.md.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@msg = private constant [6 x i8] c"hello\0A"
@ts = internal global [16 x i8] zeroinitializer, align 8
@rnd = internal global [8 x i8] zeroinitializer, align 8

define i32 @main() {
  %m = ptrtoint ptr @msg to i64
  %w = call i64 asm sideeffect "syscall", "={ax},{ax},{di},{si},{dx},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 1, i64 1, i64 %m, i64 6)
  %b = call i64 asm sideeffect "syscall", "={ax},{ax},{di},{si},{dx},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 1, i64 99, i64 %m, i64 6)
  %t = ptrtoint ptr @ts to i64
  %c = call i64 asm sideeffect "syscall", "={ax},{ax},{di},{si},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 228, i64 1, i64 %t)
  %n = ptrtoint ptr @rnd to i64
  %g = call i64 asm sideeffect "syscall", "={ax},{ax},{di},{si},{dx},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 318, i64 %n, i64 8, i64 0)
  %p = call i64 asm sideeffect "syscall", "={ax},{ax},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 39)
  %q = call i64 asm sideeffect "syscall", "={ax},{ax},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 110)
  %f0 = icmp ne i64 %w, 6
  %f1 = icmp ne i64 %b, -9
  %f2 = icmp ne i64 %c, 0
  %f3 = icmp ne i64 %g, 8
  %f4 = icmp sle i64 %p, 0
  %f5 = icmp slt i64 %q, 0
  %e0 = zext i1 %f0 to i64
  %e1 = select i1 %f1, i64 2, i64 0
  %e2 = select i1 %f2, i64 4, i64 0
  %e3 = select i1 %f3, i64 8, i64 0
  %e4 = select i1 %f4, i64 16, i64 0
  %e5 = select i1 %f5, i64 32, i64 0
  %s1 = or i64 %e0, %e1
  %s2 = or i64 %s1, %e2
  %s3 = or i64 %s2, %e3
  %s4 = or i64 %s3, %e4
  %s5 = or i64 %s4, %e5
  %x = call i64 asm sideeffect "syscall", "={ax},{ax},{di},~{rcx},~{r11},~{memory},~{dirflag},~{fpsr},~{flags}"(i64 231, i64 %s5)
  unreachable
}
