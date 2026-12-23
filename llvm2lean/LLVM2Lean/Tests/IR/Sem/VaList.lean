import LLVM2Lean.Tests.IR.Sem.EndToEnd

/-!
# Variadic definitions on x86-64 (`IR/Sem/VaList.lean`; docs: calls, "Variable arguments")

The register save and overflow areas a variadic definition reads its arguments from, through the
tag Clang's `va_arg` lowering walks (`%struct.__va_list_tag`), the three intrinsics, `llvm.ptrmask`,
and the UB of C17 7.16.1: end to end on hand-written IR in the shape of Clang 23's `-O0` output
(`corpus/stage2/ll/varargs.O0.ll`), then the layout itself (`vaLayout`, `vaImage`) and the record
a later `v*printf` reads (`vaRecordOf`).

**Expected results.** The sums are what the C programs quoted compute (llubi stops on
`llvm.va_start`, so the differential test is against native runs, docs: calls, "Variable
arguments"). The layout cases follow the System V psABI §3.5.7 and LLVM's `CC_X86_64_C` (docs:
calls, "Variable arguments").
-/

namespace LLVM2Lean.Tests.IR.Sem.VaList

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Sem.EndToEnd (runText result)

/-- Whether a run ended `unsupported`. -/
def unsupportedRun (r : Except String (Except Outcome Ret)) : Bool :=
  match r with
  | .ok (.error (.unsupported _)) => true
  | _ => false

/-- Whether a run ended in UB whose message mentions `frag`: the rule a test pins, not just some
UB. -/
def ubWith (r : Except String (Except Outcome Ret)) (frag : String) : Bool :=
  match r with
  | .ok (.error (.ub m)) => (m.splitOn frag).length > 1
  | _ => false

/-- The module header: x86-64, the tag type, the intrinsics. -/
def hdr : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
%struct.__va_list_tag = type { i32, i32, ptr, ptr }
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
declare void @llvm.va_copy.p0(ptr, ptr)
"

/-! ## Integers: the general-purpose registers, then the overflow area

```c
static int sum(int n, ...) {
  va_list ap; va_start(ap, n); int s = 0;
  for (int i = 0; i < n; ++i) s += va_arg(ap, int);
  va_end(ap); return s;
}
```
`n` takes `rdi`; the next five `int`s are in `rsi`…`r9` (save area offsets 8…40), the rest in the
overflow area, 8 bytes each. -/
def sumFn : String := "
define internal i32 @sum(i32 noundef %n, ...) {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  br label %cond
cond:
  %s = phi i32 [ 0, %entry ], [ %s2, %got ]
  %i = phi i32 [ 0, %entry ], [ %i2, %got ]
  %c = icmp slt i32 %i, %n
  br i1 %c, label %body, label %done
body:
  %gpp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 0
  %gp = load i32, ptr %gpp, align 16
  %fits = icmp ule i32 %gp, 40
  br i1 %fits, label %inreg, label %inmem
inreg:
  %rsap = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 3
  %rsa = load ptr, ptr %rsap, align 16
  %ra = getelementptr i8, ptr %rsa, i32 %gp
  %gp2 = add i32 %gp, 8
  store i32 %gp2, ptr %gpp, align 16
  br label %got
inmem:
  %ovp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 2
  %ov = load ptr, ptr %ovp, align 8
  %ov2 = getelementptr i8, ptr %ov, i32 8
  store ptr %ov2, ptr %ovp, align 8
  br label %got
got:
  %addr = phi ptr [ %ra, %inreg ], [ %ov, %inmem ]
  %x = load i32, ptr %addr, align 4
  %s2 = add nsw i32 %s, %x
  %i2 = add nsw i32 %i, 1
  br label %cond
done:
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %s
}
"

/-- `sum` called from `main` with the arguments `args` (after the count). -/
def sumMain (args : String) : String := hdr ++ sumFn ++ s!"
define i32 @main() \{
  %r = call i32 (i32, ...) @sum({args})
  ret i32 %r
}
"

-- Five in registers; seven, two of them in the overflow area.
#guard result (runText (sumMain "i32 5, i32 1, i32 2, i32 3, i32 4, i32 5") "main") == "15"
#guard result (runText (sumMain "i32 7, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7") "main") ==
  "28"
-- No extra argument: the loop reads none.
#guard result (runText (sumMain "i32 0") "main") == "0"
-- One `va_arg` past the arguments in the overflow area: a load past its end, UB.
#guard result (runText (sumMain "i32 7, i32 1, i32 2, i32 3, i32 4, i32 5, i32 6") "main") == "ub"
-- One past the arguments in the registers: the slot no argument filled is poison (V1).
#guard result (runText (sumMain "i32 2, i32 1") "main") == "other value"
-- An `i16` extra argument (bits above its value unspecified): its layout is refused at the entry,
-- and the first `va_start` answers `unsupported`.
#guard unsupportedRun (runText (sumMain "i32 1, i16 5") "main")
-- `sum` entered from the environment: no note of its extra arguments, `unsupported` at `va_start`.
#guard unsupportedRun (runText (sumMain "i32 0") "sum" [.int 32 (.val 0)])

/-! ## The matching rule (C17 7.16.1) -/

-- `va_end` missing at the exit (C17 7.16.1p1).
#guard result (runText ((sumMain "i32 1, i32 4").replace
  "  call void @llvm.va_end.p0(ptr %ap)\n  ret i32 %s" "  ret i32 %s") "main") == "ub"
-- `va_end` twice (7.16.1.3p2: no corresponding `va_start`).
#guard result (runText ((sumMain "i32 1, i32 4").replace
  "  call void @llvm.va_end.p0(ptr %ap)\n  ret i32 %s"
  "  call void @llvm.va_end.p0(ptr %ap)\n  call void @llvm.va_end.p0(ptr %ap)\n  ret i32 %s") "main")
  == "ub"
-- `va_start` twice without `va_end` (7.16.1.4p3): that rule's UB, not the exit's.
#guard ubWith (runText ((sumMain "i32 1, i32 4").replace
  "  call void @llvm.va_start.p0(ptr %ap)\n  br label %cond"
  "  call void @llvm.va_start.p0(ptr %ap)\n  call void @llvm.va_start.p0(ptr %ap)\n  br label %cond")
  "main") "7.16.1.4p3"
-- `va_start` again after `va_end`: defined.
#guard result (runText ((sumMain "i32 1, i32 4").replace
  "  call void @llvm.va_start.p0(ptr %ap)\n  br label %cond"
  "  call void @llvm.va_start.p0(ptr %ap)\n  call void @llvm.va_end.p0(ptr %ap)\n  \
    call void @llvm.va_start.p0(ptr %ap)\n  br label %cond") "main") == "4"

/-! ## Doubles: the SSE registers, then the overflow area

`sumd(10, 1.0, …, 10.0)`: eight `double`s in `xmm0`…`xmm7` (offsets 48…160, sixteen bytes each),
two in the overflow area: 55. -/
def sumdMain : String := hdr ++ "
define internal i32 @sumd(i32 noundef %n, ...) {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  br label %cond
cond:
  %s = phi double [ 0.000000e+00, %entry ], [ %s2, %got ]
  %i = phi i32 [ 0, %entry ], [ %i2, %got ]
  %c = icmp slt i32 %i, %n
  br i1 %c, label %body, label %done
body:
  %fpp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 1
  %fp = load i32, ptr %fpp, align 4
  %fits = icmp ule i32 %fp, 160
  br i1 %fits, label %inreg, label %inmem
inreg:
  %rsap = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 3
  %rsa = load ptr, ptr %rsap, align 16
  %ra = getelementptr i8, ptr %rsa, i32 %fp
  %fp2 = add i32 %fp, 16
  store i32 %fp2, ptr %fpp, align 4
  br label %got
inmem:
  %ovp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 2
  %ov = load ptr, ptr %ovp, align 8
  %ov2 = getelementptr i8, ptr %ov, i32 8
  store ptr %ov2, ptr %ovp, align 8
  br label %got
got:
  %addr = phi ptr [ %ra, %inreg ], [ %ov, %inmem ]
  %x = load double, ptr %addr, align 8
  %s2 = fadd double %s, %x
  %i2 = add nsw i32 %i, 1
  br label %cond
done:
  call void @llvm.va_end.p0(ptr %ap)
  %r = fptosi double %s to i32
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, ...) @sumd(i32 10, double 1.000000e+00, double 2.000000e+00,
    double 3.000000e+00, double 4.000000e+00, double 5.000000e+00, double 6.000000e+00,
    double 7.000000e+00, double 8.000000e+00, double 9.000000e+00, double 1.000000e+01)
  ret i32 %r
}
"

#guard result (runText sumdMain "main") == "55"

/-! ## `byval` arguments and `llvm.ptrmask`

```c
struct S { long a, b, c; };                  // 24 bytes: passed in memory
struct __attribute__((aligned(32))) AL { long d; };
static long agg(int n, ...) {
  va_list ap; va_start(ap, n);
  struct S s = va_arg(ap, struct S); struct AL l = va_arg(ap, struct AL);
  va_end(ap); return s.a + s.b + s.c + l.d;
}
int main(void) { struct S s = {1, 2, 3}; struct AL l = {9}; return agg(2, s, l); }
```
`S` lies at offset 0 of the overflow area, `AL` at 32 (its slot aligned to 32, above 16); Clang
rounds the overflow pointer up with `llvm.ptrmask` (`gep +31`, mask `-32`): 15. -/
def aggMain : String := hdr ++ "
%struct.S = type { i64, i64, i64 }
%struct.AL = type { i64, [24 x i8] }
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
define internal i64 @agg(i32 noundef %n, ...) {
entry:
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %ovp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 2
  %ov = load ptr, ptr %ovp, align 8
  %ov1 = getelementptr i8, ptr %ov, i32 24
  store ptr %ov1, ptr %ovp, align 8
  %a = load i64, ptr %ov, align 8
  %bp = getelementptr inbounds i8, ptr %ov, i64 8
  %b = load i64, ptr %bp, align 8
  %cp = getelementptr inbounds i8, ptr %ov, i64 16
  %c = load i64, ptr %cp, align 8
  %ov2 = load ptr, ptr %ovp, align 8
  %up = getelementptr inbounds i8, ptr %ov2, i32 31
  %al = call ptr @llvm.ptrmask.p0.i64(ptr %up, i64 -32)
  %ov3 = getelementptr i8, ptr %al, i32 32
  store ptr %ov3, ptr %ovp, align 8
  %d = load i64, ptr %al, align 32
  call void @llvm.va_end.p0(ptr %ap)
  %s1 = add i64 %a, %b
  %s2 = add i64 %s1, %c
  %s3 = add i64 %s2, %d
  ret i64 %s3
}
define i32 @main() {
  %s = alloca %struct.S, align 8
  store i64 1, ptr %s, align 8
  %s1 = getelementptr inbounds i8, ptr %s, i64 8
  store i64 2, ptr %s1, align 8
  %s2 = getelementptr inbounds i8, ptr %s, i64 16
  store i64 3, ptr %s2, align 8
  %l = alloca %struct.AL, align 32
  store i64 9, ptr %l, align 32
  %r = call i64 (i32, ...) @agg(i32 2, ptr byval(%struct.S) align 8 %s, ptr byval(%struct.AL) align 32 %l)
  %t = trunc i64 %r to i32
  ret i32 %t
}
"

#guard result (runText aggMain "main") == "15"

/-- `llvm.ptrmask` on a pointer without provenance masks its address; a poison mask gives poison. -/
def maskMain (mask : String) : String := hdr ++ s!"
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
define i32 @main() \{
  %p = inttoptr i64 4661 to ptr
  %q = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 {mask})
  %r = ptrtoint ptr %q to i64
  %t = trunc i64 %r to i32
  ret i32 %t
}
"

#guard result (runText (maskMain "-16") "main") == "4656"
#guard result (runText (maskMain "poison") "main") == "other value"
-- A pointer derived through an `inrange` index: its `ptrtoint`, the expansion's first step, is
-- poison, so the result is poison (`PPtr.toInt`).
#guard result (runText (hdr ++ "
declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
@a = internal global [32 x i8] zeroinitializer, align 16
define i32 @main() {
  %q = call ptr @llvm.ptrmask.p0.i64(ptr getelementptr inbounds inrange(-8, 8) (i8, ptr @a, i64 16), i64 -16)
  %r = ptrtoint ptr %q to i64
  %t = trunc i64 %r to i32
  ret i32 %t
}
") "main") == "other value"

/-! ## Copies of the tag, and the areas' lifetime

`first(t)` reads the next `int` through any tag `t`, as `va_arg` in a function that takes a
`va_list`. A `memcpy` copy of the tag is a `va_list` (`LangRef c46feed:14854-14856`) while the
areas live; after the variadic function returned they are freed. -/
def copyFns : String := hdr ++ "
@g = internal global [1 x %struct.__va_list_tag] zeroinitializer, align 16
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define internal i32 @first(ptr %t) {
  %gpp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %t, i32 0, i32 0
  %gp = load i32, ptr %gpp, align 16
  %rsap = getelementptr inbounds nuw %struct.__va_list_tag, ptr %t, i32 0, i32 3
  %rsa = load ptr, ptr %rsap, align 16
  %a = getelementptr i8, ptr %rsa, i32 %gp
  %x = load i32, ptr %a, align 4
  ret i32 %x
}
define internal i32 @keep(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  call void @llvm.memcpy.p0.p0.i64(ptr align 16 @g, ptr align 16 %ap, i64 24, i1 false)
  call void @llvm.va_end.p0(ptr %ap)
  %r = call i32 @first(ptr @g)
  ret i32 %r
}
define internal i32 @cp(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  %aq = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  call void @llvm.va_copy.p0(ptr %aq, ptr %ap)
  %r = call i32 @first(ptr %aq)
  call void @llvm.va_end.p0(ptr %aq)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}
define internal void @endit(ptr %t) {
  call void @llvm.va_end.p0(ptr %t)
  ret void
}
define internal i32 @endcallee(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  call void @endit(ptr %ap)
  ret i32 0
}
define internal i32 @nv(ptr %ap) {
  %aq = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_copy.p0(ptr %aq, ptr %ap)
  %r = call i32 @first(ptr %aq)
  call void @llvm.va_end.p0(ptr %aq)
  ret i32 %r
}
define internal i32 @outer(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %r = call i32 @nv(ptr %ap)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}
"

/-- `copyFns` with `main` returning `callee(1, 42)`. -/
def copyMain (callee : String) : String := copyFns ++ s!"
define i32 @main() \{
  %r = call i32 (i32, ...) @{callee}(i32 1, i32 42)
  ret i32 %r
}
"

-- Read through a `memcpy` copy, and through a `va_copy` ended in the same function: 42.
#guard result (runText (copyMain "keep") "main") == "42"
#guard result (runText (copyMain "cp") "main") == "42"
-- The copy read after `keep` returned (LangRef c46feed:14726-14727): its save area, a block of
-- `keep`'s frame, is dead (a stack end is not a free), so `first`'s plain loads read poison.
#guard (match runText (copyFns ++ "
define i32 @main() {
  %r = call i32 (i32, ...) @keep(i32 1, i32 42)
  %y = call i32 @first(ptr @g)
  ret i32 %y
}
") "main" with
  | .ok (.ok (.ret (.int 32 .poison))) => true
  | _ => false)
-- A `va_copy` not ended before the exit; a `va_copy` onto a started tag.
#guard result (runText ((copyMain "cp").replace
  "  call void @llvm.va_end.p0(ptr %aq)\n  call void @llvm.va_end.p0(ptr %ap)"
  "  call void @llvm.va_end.p0(ptr %ap)") "main") == "ub"
#guard ubWith (runText ((copyMain "cp").replace "@llvm.va_copy.p0(ptr %aq, ptr %ap)"
  "@llvm.va_copy.p0(ptr %ap, ptr %ap)") "main") "7.16.1.2p2"
-- `va_end` in another function than the `va_start` (C17 7.16.1p1): `endit`'s own check.
#guard ubWith (runText (copyMain "endcallee") "main") "did not start or copy"
-- `va_end` on a `memcpy` copy, which no `va_start` or `va_copy` made live.
#guard ubWith (runText ((copyMain "keep").replace
  "  call void @llvm.va_end.p0(ptr %ap)\n  %r = call i32 @first(ptr @g)"
  "  call void @llvm.va_end.p0(ptr @g)\n  %r = call i32 @first(ptr @g)") "main")
  "did not start or copy"
/-- The run ended with `e`. -/
def endsWith (r : Except String (Except Outcome Ret)) (e : Outcome) : Bool :=
  match r with
  | .ok (.error e') => decide (e' = e)
  | _ => false

-- The tag after `va_end`: its 24 bytes are unspecified (`Byte.unspec`), so reading a field is
-- `unsupported` (`Mem.loadU`), whatever the reader does with it (`gp_offset & 0`); a `va_arg`
-- through it reads `gp_offset` first, `unsupported` too.
#guard endsWith (runText (copyFns ++ "
define internal i32 @ended(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  call void @llvm.va_end.p0(ptr %ap)
  %gp = load i32, ptr %ap, align 16
  %z = and i32 %gp, 0
  ret i32 %z
}
define i32 @main() {
  %r = call i32 (i32, ...) @ended(i32 1, i32 42)
  ret i32 %r
}
") "main") Mem.unspecRead
#guard endsWith (runText ((copyMain "cp").replace
  "  %r = call i32 @first(ptr %aq)\n  call void @llvm.va_end.p0(ptr %aq)"
  "  call void @llvm.va_end.p0(ptr %aq)\n  %r = call i32 @first(ptr %aq)") "main") Mem.unspecRead
-- A `va_copy` of an ended tag carries its unspecified bytes: reading the copy is `unsupported`.
#guard endsWith (runText (((copyMain "cp").replace
  "  call void @llvm.va_start.p0(ptr %ap)\n  call void @llvm.va_copy.p0(ptr %aq, ptr %ap)"
  "  call void @llvm.va_start.p0(ptr %ap)\n  call void @llvm.va_end.p0(ptr %ap)\n  \
    call void @llvm.va_copy.p0(ptr %aq, ptr %ap)").replace
  "  call void @llvm.va_end.p0(ptr %aq)\n  call void @llvm.va_end.p0(ptr %ap)"
  "  call void @llvm.va_end.p0(ptr %aq)") "main") Mem.unspecRead
-- A `tail` call hides the caller's frame, the areas included (LangRef c46feed:14193-14200): a
-- load from them is `unsupported` (`Mem.hiddenRead`: LangRef states no consequence).
#guard match runText ((copyMain "keep").replace "  %r = call i32 @first(ptr @g)"
    "  %r = tail call i32 @first(ptr @g)") "main" with
  | .ok (.error (.unsupported m)) =>
    (m.splitOn "load from a caller's stack during a tail call").length > 1
  | _ => false
-- A `tail` `va_start` on a tag in the caller's frame is UB, as a `tail` `va_end` or `va_copy`;
-- on a tag outside it, defined.
#guard result (runText ((sumMain "i32 1, i32 4").replace "  call void @llvm.va_start.p0(ptr %ap)"
  "  tail call void @llvm.va_start.p0(ptr %ap)") "main") == "ub"
#guard result (runText (copyFns ++ "
define internal i32 @gstart(i32 noundef %n, ...) {
  tail call void @llvm.va_start.p0(ptr @g)
  %r = call i32 @first(ptr @g)
  call void @llvm.va_end.p0(ptr @g)
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, ...) @gstart(i32 1, i32 42)
  ret i32 %r
}
") "main") == "42"
-- Unwinding past a variadic definition with a tag live: UB at its exit (C17 7.16.1p1).
#guard ubWith (runText (hdr ++ "
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
define internal void @thrower() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  call void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null)
  unreachable
}
define internal i32 @vthrow(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  call void @thrower()
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 0
}
define i32 @main() {
  %r = call i32 (i32, ...) @vthrow(i32 1, i32 2)
  ret i32 %r
}
") "main") "before the function's exit"
-- `va_copy` in a function that is not variadic: its exit is not checked, `unsupported`.
#guard unsupportedRun (runText (copyMain "outer") "main")

/-! ## Decided UB before `unsupported` (the check order)

Each `unsupported` answer comes after the same step's UB checks: a `va_start` on a null tag in a
variadic definition whose layout was refused, or that was entered from the environment; a
`va_start` on a read-only tag after a `llvm.stacksave`; a `va_copy` onto a null tag in a function
that is not variadic. -/
def orderFns : String := copyFns ++ "
@ro = internal constant [1 x %struct.__va_list_tag] zeroinitializer, align 16
declare ptr @llvm.stacksave.p0()
define internal i32 @nullstart(i32 noundef %n, ...) {
  call void @llvm.va_start.p0(ptr null)
  ret i32 0
}
define internal i32 @rostart(i32 noundef %n, ...) {
  %tok = call ptr @llvm.stacksave.p0()
  call void @llvm.va_start.p0(ptr @ro)
  ret i32 0
}
define internal i32 @nvnull(ptr %ap) {
  call void @llvm.va_copy.p0(ptr null, ptr %ap)
  ret i32 0
}
define internal i32 @outernull(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %r = call i32 @nvnull(ptr %ap)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}
"

#guard result (runText (orderFns ++ "
define i32 @main() {
  %r = call i32 (i32, ...) @nullstart(i32 1, i16 5)
  ret i32 %r
}
") "main") == "ub"
#guard result (runText orderFns "nullstart" [.int 32 (.val 0)]) == "ub"
#guard result (runText (orderFns ++ "
define i32 @main() {
  %r = call i32 (i32, ...) @rostart(i32 1, i32 2)
  ret i32 %r
}
") "main") == "ub"
#guard result (runText (orderFns ++ "
define i32 @main() {
  %r = call i32 (i32, ...) @outernull(i32 1, i32 2)
  ret i32 %r
}
") "main") == "ub"

/-! ## `llvm.stackrestore` and the areas

The first `va_start` makes the areas in the frame. Made before a `llvm.stacksave`, they are older
than its token, and the token's `stackrestore` leaves them: a `va_arg` after the scope of a
variable-length array reads them. Made under a live token, the `stackrestore` would free them while
the hardware keeps them: `unsupported` (docs: calls, "Variable arguments"). A token stays restorable
after its `stackrestore`, so a first `va_start` after a closed scope is `unsupported` too. -/
def vlaMain (inScope : Bool) (closed : Bool := false) : String := copyFns ++ s!"
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
define internal i32 @vla(i32 noundef %n, ...) \{
  %ap = alloca [1 x %struct.__va_list_tag], align 16
{if inScope || closed then "" else "  call void @llvm.va_start.p0(ptr %ap)\n"}  %tok = call ptr @llvm.stacksave.p0()
  %buf = alloca i32, i32 %n, align 4
{if inScope then "  call void @llvm.va_start.p0(ptr %ap)\n" else ""}  call void @llvm.stackrestore.p0(ptr %tok)
{if closed then "  call void @llvm.va_start.p0(ptr %ap)\n" else ""}  %r = call i32 @first(ptr %ap)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}
define i32 @main() \{
  %r = call i32 (i32, ...) @vla(i32 2, i32 77)
  ret i32 %r
}
"

#guard result (runText (vlaMain false) "main") == "77"
#guard unsupportedRun (runText (vlaMain true) "main")
#guard unsupportedRun (runText (vlaMain false (closed := true)) "main")

/-! ## The layout -/

/-- A layout's slots as `(in the save area, offset)`, with the overflow area's size and
alignment. -/
def lay (ins : List (Ty × Option (Nat × Nat))) (gp sse : Nat) :
    Option (List (Bool × Nat) × Nat × Nat) :=
  (vaLayout 0 ins gp sse 0 16).map fun (sl, n, a) => (sl.map fun s => (s.area == .save, s.off), n, a)

/-- `n` arguments of type `t`. -/
def many (n : Nat) (t : Ty) : List (Ty × Option (Nat × Nat)) := List.replicate n (t, none)

-- `sum(7, 1..7)`: `rsi`…`r9`, then two 8-byte slots.
#guard lay (many 7 (.int 32)) 1 0 ==
  some ([(true, 8), (true, 16), (true, 24), (true, 32), (true, 40), (false, 0), (false, 8)], 16, 16)
-- `sumd(10, …)`: `xmm0`…`xmm7`, then two 8-byte slots.
#guard lay (many 10 (.fp .double)) 1 0 ==
  some ((List.range 8).map (fun k => (true, 48 + 16 * k)) ++ [(false, 0), (false, 8)], 16, 16)
-- An `i128` with one register left goes in memory, 16-aligned, and leaves the register to the
-- next `int`.
#guard lay [(.int 128, none), (.int 32, none)] 5 0 == some ([(false, 0), (true, 40)], 16, 16)
#guard lay [(.int 32, none), (.int 128, none)] 6 0 == some ([(false, 0), (false, 16)], 32, 16)
-- `fp128` with the SSE registers taken: a 16-aligned slot.
#guard lay [(.fp .double, none), (.fp .fp128, none)] 0 8 == some ([(false, 0), (false, 16)], 32, 16)
-- `byval`: `S` (24 bytes, align 8) at 0, `AL` (32 bytes, align 32) at 32.
#guard lay [(.ptr, some (24, 8)), (.ptr, some (32, 32))] 1 0 == some ([(false, 0), (false, 32)], 64, 32)
-- A zero-size `byval` takes 8 bytes (`CCPassByVal<8, 8>`): the next argument at 8.
#guard lay [(.ptr, some (0, 8)), (.int 32, none)] 6 0 == some ([(false, 0), (false, 8)], 16, 16)
-- Not laid out: `i16`, `half`, `x86_fp80`, a vector.
#guard lay [(.int 16, none)] 0 0 == none
#guard lay [(.fp .half, none)] 0 0 == none
#guard lay [(.fp .x86_fp80, none)] 0 0 == none
#guard lay [(.vec 2 (.int 32), none)] 0 0 == none
-- The fixed parameters: an `sret` pointer and an `int` take two registers; a `double` one SSE
-- register; a `byval` and an `x86_fp80` none; an `i128` that does not fit none.
#guard vaFixedRegs [(.ptr, { sret := some (.int 64) }), (.int 32, {})] (0, 0) == some (2, 0)
#guard vaFixedRegs [(.fp .double, {}), (.ptr, { byval := some (.int 64) }), (.fp .x86_fp80, {})]
  (0, 0) == some (0, 1)
#guard vaFixedRegs [(.int 128, {})] (5, 0) == some (5, 0)
#guard vaFixedRegs [(.vec 4 (.int 32), {})] (0, 0) == none
-- A `nest`, `swiftself` or `swiftasync` parameter is passed in `R10`, `R13` or `R14`: not laid out.
#guard vaFixedRegs [(.ptr, { abi := { nest := true } })] (0, 0) == none
#guard vaFixedRegs [(.ptr, { abi := { swiftself := true } })] (0, 0) == none

/-! ## The bytes, and the recorded types -/

/-- The slots of `sum(2, 7, 1.5)`: `7` in `rsi`, `1.5` in `xmm0`. -/
def twoSlots : List VaSlot :=
  ((vaLayout 0 [(.int 32, none), (.fp .double, none)] 1 0 0 16).map (·.1)).getD []

-- The recorded types, in argument order.
#guard twoSlots.map (·.ty) == [.int 32, .fp .double]
-- The save area: poison but for the slots' encodings (V1).
#guard (vaImage .save 176 twoSlots [.int 32 (.val 7), .int 64 (.val 0x3FF8000000000000)] [none, none]) ==
  Byte.poisons 8 ++ encode (.int 32) (.int 32 (.val 7)) ++ Byte.poisons 36 ++
    encode (.fp .double) (.int 64 (.val 0x3FF8000000000000)) ++ Byte.poisons 120

/-- A state whose second activation holds the record `r`: a variadic definition's, below the
activation of a built-in it called (the innermost). -/
def withRec (r : VaRec) : St := { mem := Mem.empty, acts := [{}, { va := some r }] }

/-- A record whose save area is block 5. -/
def rec5 : VaRec :=
  { gp := 16, fp := 48, save := ⟨5, 0, []⟩, over := ⟨6, 0, []⟩, slots := twoSlots }

-- A built-in finds the types from the tag's `reg_save_area` block, through every activation.
#guard (vaRecordOf (withRec rec5) 5).map (·.slots.map (·.ty)) == some [.int 32, .fp .double]
#guard (vaRecordOf (withRec rec5) 6).isNone
-- A `va_copy` of a tag carries the same `reg_save_area` block, by which a built-in finds the record.
#guard result (runText (copyFns ++ "
define internal i32 @same(i32 noundef %n, ...) {
  %ap = alloca [1 x %struct.__va_list_tag], align 16
  %aq = alloca [1 x %struct.__va_list_tag], align 16
  call void @llvm.va_start.p0(ptr %ap)
  call void @llvm.va_copy.p0(ptr %aq, ptr %ap)
  %pp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %ap, i32 0, i32 3
  %qp = getelementptr inbounds nuw %struct.__va_list_tag, ptr %aq, i32 0, i32 3
  %p = load ptr, ptr %pp, align 16
  %q = load ptr, ptr %qp, align 16
  %e = icmp eq ptr %p, %q
  %r = zext i1 %e to i32
  call void @llvm.va_end.p0(ptr %aq)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, ...) @same(i32 1, i32 2)
  ret i32 %r
}
") "main") == "1"

end LLVM2Lean.Tests.IR.Sem.VaList
