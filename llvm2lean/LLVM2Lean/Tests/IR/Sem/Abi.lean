import LLVM2Lean.Tests.IR.Sem.EndToEnd
import LLVM2Lean.IR.Sem.Harness

/-!
# Structs by value: `sret`, `byval`, `writable`, `dead_on_unwind`, `dead_on_return`

The ABI parameter attributes Clang emits for C++ that passes or returns a class by value
(`Sem/Frame.lean`: `checkAbi`, `abiCheck`, `poisonArg`; `Sem/Step.lean`: `checkReturnedArgs`, `unwindArgs`,
`hideFrame`), end to end, then the UB each one adds.

**Programs.** C++ compiled with `clang++ --target=x86_64-unknown-linux-gnu -std=c++17
-nostdinc++ -fno-rtti -S -emit-llvm` (Homebrew clang 23.1.3): at `-O0 -Xclang
-disable-O0-optnone` followed by `opt -passes=mem2reg`, at `-O1` and at `-O2`, inlined without
comments, metadata and string attributes. The expected result is the exit status of the same
program compiled natively (`clang++ -O0`, macOS arm64). At `-O1`/`-O2` the callees of the first
program are `optnone`, so that they test the ABI attributes alone: otherwise attribute inference
adds `captures(none)`, `nofree`, `readonly`/`writeonly` and `initializes`, which the based-on checks
handle (`BasedOn.lean`, and the `LLVM2Lean/Tests/IR/Sem/calls/` programs below).
-/

namespace LLVM2Lean.Tests.IR.Sem.Abi

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.IR.Harness
open LLVM2Lean.Tests.IR.Sem.EndToEnd (runText result)

/-- The oracle whose environment answers are `l`, then `0` (as `LLVM2Lean/Tests/IR/Sem/Env.lean`). -/
def envOrc (l : List Nat) : Orc := { Orc.zero with env := fun i => l.getD i 0 }

/-- `runText` at oracle `o`. -/
def runTextAt (o : Orc) (src fname : String) (args : List Val := []) :
    Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match IR.runAt {} m f args o with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The environment answer that writes the data byte `v`. -/
def wr (v : Nat) : Nat := 2 * v + 1

/-! ## Returning and passing a 32-byte struct: `sret` and `byval`

```cpp
struct Big { long a, b, c, d; };

__attribute__((noinline)) Big mk(long s) {
  Big r; r.a = s; r.b = s * 2; r.c = s * 3; r.d = s * 4; return r;
}
__attribute__((noinline)) long sum(Big b) {
  b.a += 10;
  return b.a + b.b + b.c + b.d;
}
__attribute__((noinline)) Big twice(Big b) {
  Big r = b; r.a *= 2; r.d *= 2; return r;
}

int main() {
  Big x = mk(3);
  long s1 = sum(x);
  Big y = twice(x);
  long s2 = sum(y);
  return (int)(s1 + s2 + x.a);
}
```
`mk` and `twice` return through `sret(%struct.Big)`; `sum` and `twice` take `byval(%struct.Big)`
and `sum` writes its copy, which leaves `x` unchanged. Native: 98 (`-O1`/`-O2` with the callees
`optnone`). -/
def bigO0 : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.Big = type { i64, i64, i64, i64 }
define dso_local void @_Z2mkl(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %0, i64 noundef %1) #0 {
  %3 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  store i64 %1, ptr %3, align 8
  %4 = mul nsw i64 %1, 2
  %5 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 1
  store i64 %4, ptr %5, align 8
  %6 = mul nsw i64 %1, 3
  %7 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 2
  store i64 %6, ptr %7, align 8
  %8 = mul nsw i64 %1, 4
  %9 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  store i64 %8, ptr %9, align 8
  ret void
}
define dso_local noundef i64 @_Z3sum3Big(ptr noundef byval(%struct.Big) align 8 %0) #0 {
  %2 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %3 = load i64, ptr %2, align 8
  %4 = add nsw i64 %3, 10
  store i64 %4, ptr %2, align 8
  %5 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %6 = load i64, ptr %5, align 8
  %7 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 1
  %8 = load i64, ptr %7, align 8
  %9 = add nsw i64 %6, %8
  %10 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 2
  %11 = load i64, ptr %10, align 8
  %12 = add nsw i64 %9, %11
  %13 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  %14 = load i64, ptr %13, align 8
  %15 = add nsw i64 %12, %14
  ret i64 %15
}
define dso_local void @_Z5twice3Big(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %0, ptr noundef byval(%struct.Big) align 8 %1) #0 {
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %0, ptr align 8 %1, i64 32, i1 false)
  %3 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %4 = load i64, ptr %3, align 8
  %5 = mul nsw i64 %4, 2
  store i64 %5, ptr %3, align 8
  %6 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  %7 = load i64, ptr %6, align 8
  %8 = mul nsw i64 %7, 2
  store i64 %8, ptr %6, align 8
  ret void
}
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1
define dso_local noundef i32 @main() #2 {
  %1 = alloca %struct.Big, align 8
  %2 = alloca %struct.Big, align 8
  %3 = alloca %struct.Big, align 8
  %4 = alloca %struct.Big, align 8
  %5 = alloca %struct.Big, align 8
  call void @_Z2mkl(ptr dead_on_unwind writable sret(%struct.Big) align 8 %1, i64 noundef 3)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %2, ptr align 8 %1, i64 32, i1 false)
  %6 = call noundef i64 @_Z3sum3Big(ptr noundef byval(%struct.Big) align 8 %2)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %4, ptr align 8 %1, i64 32, i1 false)
  call void @_Z5twice3Big(ptr dead_on_unwind writable sret(%struct.Big) align 8 %3, ptr noundef byval(%struct.Big) align 8 %4)
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %5, ptr align 8 %3, i64 32, i1 false)
  %7 = call noundef i64 @_Z3sum3Big(ptr noundef byval(%struct.Big) align 8 %5)
  %8 = add nsw i64 %6, %7
  %9 = getelementptr inbounds nuw %struct.Big, ptr %1, i32 0, i32 0
  %10 = load i64, ptr %9, align 8
  %11 = add nsw i64 %8, %10
  %12 = trunc i64 %11 to i32
  ret i32 %12
}
attributes #0 = { mustprogress noinline nounwind uwtable }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress noinline norecurse nounwind uwtable }
"
def bigO1 : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.Big = type { i64, i64, i64, i64 }
define dso_local void @_Z2mkl(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %0, i64 noundef %1) local_unnamed_addr #0 {
  %3 = alloca i64, align 8
  store i64 %1, ptr %3, align 8
  %4 = load i64, ptr %3, align 8
  %5 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  store i64 %4, ptr %5, align 8
  %6 = load i64, ptr %3, align 8
  %7 = mul nsw i64 %6, 2
  %8 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 1
  store i64 %7, ptr %8, align 8
  %9 = load i64, ptr %3, align 8
  %10 = mul nsw i64 %9, 3
  %11 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 2
  store i64 %10, ptr %11, align 8
  %12 = load i64, ptr %3, align 8
  %13 = mul nsw i64 %12, 4
  %14 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  store i64 %13, ptr %14, align 8
  ret void
}
define dso_local noundef i64 @_Z3sum3Big(ptr noundef byval(%struct.Big) align 8 %0) local_unnamed_addr #0 {
  %2 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %3 = load i64, ptr %2, align 8
  %4 = add nsw i64 %3, 10
  store i64 %4, ptr %2, align 8
  %5 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %6 = load i64, ptr %5, align 8
  %7 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 1
  %8 = load i64, ptr %7, align 8
  %9 = add nsw i64 %6, %8
  %10 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 2
  %11 = load i64, ptr %10, align 8
  %12 = add nsw i64 %9, %11
  %13 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  %14 = load i64, ptr %13, align 8
  %15 = add nsw i64 %12, %14
  ret i64 %15
}
define dso_local void @_Z5twice3Big(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %0, ptr noundef byval(%struct.Big) align 8 %1) local_unnamed_addr #0 {
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %0, ptr align 8 %1, i64 32, i1 false)
  %3 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %4 = load i64, ptr %3, align 8
  %5 = mul nsw i64 %4, 2
  store i64 %5, ptr %3, align 8
  %6 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  %7 = load i64, ptr %6, align 8
  %8 = mul nsw i64 %7, 2
  store i64 %8, ptr %6, align 8
  ret void
}
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1
define dso_local noundef i32 @main() local_unnamed_addr #2 {
  %1 = alloca %struct.Big, align 8
  %2 = alloca %struct.Big, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %1) #3
  call void @_Z2mkl(ptr dead_on_unwind nonnull writable sret(%struct.Big) align 8 %1, i64 noundef 3)
  %3 = call noundef i64 @_Z3sum3Big(ptr noundef nonnull byval(%struct.Big) align 8 %1)
  call void @llvm.lifetime.start.p0(ptr nonnull %2) #3
  call void @_Z5twice3Big(ptr dead_on_unwind nonnull writable sret(%struct.Big) align 8 %2, ptr noundef nonnull byval(%struct.Big) align 8 %1)
  %4 = call noundef i64 @_Z3sum3Big(ptr noundef nonnull byval(%struct.Big) align 8 %2)
  %5 = add nsw i64 %4, %3
  %6 = load i64, ptr %1, align 8
  %7 = add nsw i64 %5, %6
  %8 = trunc i64 %7 to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %2) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %1) #3
  ret i32 %8
}
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1
attributes #0 = { mustprogress noinline nounwind optnone uwtable }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress norecurse nounwind uwtable }
attributes #3 = { nounwind }
"
def bigO2 : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.Big = type { i64, i64, i64, i64 }
define dso_local void @_Z2mkl(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %0, i64 noundef %1) local_unnamed_addr #0 {
  %3 = alloca i64, align 8
  store i64 %1, ptr %3, align 8
  %4 = load i64, ptr %3, align 8
  %5 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  store i64 %4, ptr %5, align 8
  %6 = load i64, ptr %3, align 8
  %7 = mul nsw i64 %6, 2
  %8 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 1
  store i64 %7, ptr %8, align 8
  %9 = load i64, ptr %3, align 8
  %10 = mul nsw i64 %9, 3
  %11 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 2
  store i64 %10, ptr %11, align 8
  %12 = load i64, ptr %3, align 8
  %13 = mul nsw i64 %12, 4
  %14 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  store i64 %13, ptr %14, align 8
  ret void
}
define dso_local noundef i64 @_Z3sum3Big(ptr noundef byval(%struct.Big) align 8 %0) local_unnamed_addr #0 {
  %2 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %3 = load i64, ptr %2, align 8
  %4 = add nsw i64 %3, 10
  store i64 %4, ptr %2, align 8
  %5 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %6 = load i64, ptr %5, align 8
  %7 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 1
  %8 = load i64, ptr %7, align 8
  %9 = add nsw i64 %6, %8
  %10 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 2
  %11 = load i64, ptr %10, align 8
  %12 = add nsw i64 %9, %11
  %13 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  %14 = load i64, ptr %13, align 8
  %15 = add nsw i64 %12, %14
  ret i64 %15
}
define dso_local void @_Z5twice3Big(ptr dead_on_unwind noalias writable sret(%struct.Big) align 8 %0, ptr noundef byval(%struct.Big) align 8 %1) local_unnamed_addr #0 {
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %0, ptr align 8 %1, i64 32, i1 false)
  %3 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 0
  %4 = load i64, ptr %3, align 8
  %5 = mul nsw i64 %4, 2
  store i64 %5, ptr %3, align 8
  %6 = getelementptr inbounds nuw %struct.Big, ptr %0, i32 0, i32 3
  %7 = load i64, ptr %6, align 8
  %8 = mul nsw i64 %7, 2
  store i64 %8, ptr %6, align 8
  ret void
}
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #1
define dso_local noundef i32 @main() local_unnamed_addr #2 {
  %1 = alloca %struct.Big, align 8
  %2 = alloca %struct.Big, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %1) #3
  call void @_Z2mkl(ptr dead_on_unwind nonnull writable sret(%struct.Big) align 8 %1, i64 noundef 3)
  %3 = call noundef i64 @_Z3sum3Big(ptr noundef nonnull byval(%struct.Big) align 8 %1)
  call void @llvm.lifetime.start.p0(ptr nonnull %2) #3
  call void @_Z5twice3Big(ptr dead_on_unwind nonnull writable sret(%struct.Big) align 8 %2, ptr noundef nonnull byval(%struct.Big) align 8 %1)
  %4 = call noundef i64 @_Z3sum3Big(ptr noundef nonnull byval(%struct.Big) align 8 %2)
  %5 = add nsw i64 %4, %3
  %6 = load i64, ptr %1, align 8
  %7 = add nsw i64 %5, %6
  %8 = trunc i64 %7 to i32
  call void @llvm.lifetime.end.p0(ptr nonnull %2) #3
  call void @llvm.lifetime.end.p0(ptr nonnull %1) #3
  ret i32 %8
}
declare void @llvm.lifetime.start.p0(ptr captures(none)) #1
declare void @llvm.lifetime.end.p0(ptr captures(none)) #1
attributes #0 = { mustprogress noinline nounwind optnone uwtable }
attributes #1 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { mustprogress norecurse nounwind uwtable }
attributes #3 = { nounwind }
"
#guard result (runText bigO0 "main") == "98"
#guard result (runText bigO1 "main") == "98"
#guard result (runText bigO2 "main") == "98"

/-! ## Destructors and indirect arguments: `dead_on_return(N)`, `sret` with `invoke`

```cpp
static int live = 0;
static int bad = 0;

struct Tracked {
  int v;
  Tracked(int x) : v(x) { live++; }
  Tracked(const Tracked &o) : v(o.v) { live++; }
  ~Tracked() { if (v < 0) bad++; live--; }
};

struct Pair { Tracked a, b; };

__attribute__((noinline, optnone)) Tracked make(int v) { return Tracked(v); }
__attribute__((noinline, optnone)) int get(Tracked t) { t.v += 100; return t.v; }

int main() {
  int r = 0;
  {
    Pair p{make(1), make(2)};
    r += p.a.v + p.b.v;
  }
  {
    Tracked arr[3] = {make(3), make(4), make(5)};
    r += get(arr[1]) + arr[1].v;
  }
  return r + 10 * live + 50 * bad;
}
```
Clang marks a destructor's `this` `dead_on_return(sizeof(T))`, at the definition and the call
sites, and passes `Tracked` (non-trivially copyable) by pointer to a caller-made temporary.
`~Pair` destroys `b` then `a`, the array is destroyed from the end: poisoning from the pointer
to the end of its block (`poisonArg`) never reaches an object not yet destroyed, which the
destructors read (`v < 0`, a branch on poison otherwise). Native: 111. -/
def dtorO0 : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.Tracked = type { i32 }
%struct.Pair = type { %struct.Tracked, %struct.Tracked }
$_ZN7TrackedC2Ei = comdat any
$_ZN7TrackedD2Ev = comdat any
$_ZN4PairD2Ev = comdat any
$_ZN7TrackedC2ERKS_ = comdat any
@_ZL4live = internal global i32 0, align 4
@_ZL3bad = internal global i32 0, align 4
define dso_local void @_Z4makei(ptr dead_on_unwind noalias writable sret(%struct.Tracked) align 4 %0, i32 noundef %1) #0 {
  %3 = alloca ptr, align 8
  %4 = alloca i32, align 4
  store ptr %0, ptr %3, align 8
  store i32 %1, ptr %4, align 4
  %5 = load i32, ptr %4, align 4
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %5)
  ret void
}
define linkonce_odr dso_local void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %1) unnamed_addr #1 comdat align 2 {
  %3 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  store i32 %1, ptr %3, align 4
  %4 = load i32, ptr @_ZL4live, align 4
  %5 = add nsw i32 %4, 1
  store i32 %5, ptr @_ZL4live, align 4
  ret void
}
define dso_local noundef i32 @_Z3get7Tracked(ptr noundef align 4 %0) #2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %4 = load i32, ptr %3, align 4
  %5 = add nsw i32 %4, 100
  store i32 %5, ptr %3, align 4
  %6 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %7 = load i32, ptr %6, align 4
  ret i32 %7
}
define dso_local noundef i32 @main() #3 personality ptr @__gxx_personality_v0 {
  %1 = alloca %struct.Pair, align 4
  %2 = alloca [3 x %struct.Tracked], align 4
  %3 = alloca %struct.Tracked, align 4
  %4 = getelementptr inbounds nuw %struct.Pair, ptr %1, i32 0, i32 0
  call void @_Z4makei(ptr dead_on_unwind writable sret(%struct.Tracked) align 4 %4, i32 noundef 1)
  %5 = getelementptr inbounds nuw %struct.Pair, ptr %1, i32 0, i32 1
  invoke void @_Z4makei(ptr dead_on_unwind writable sret(%struct.Tracked) align 4 %5, i32 noundef 2)
          to label %6 unwind label %41
6:
  %7 = getelementptr inbounds nuw %struct.Pair, ptr %1, i32 0, i32 0
  %8 = getelementptr inbounds nuw %struct.Tracked, ptr %7, i32 0, i32 0
  %9 = load i32, ptr %8, align 4
  %10 = getelementptr inbounds nuw %struct.Pair, ptr %1, i32 0, i32 1
  %11 = getelementptr inbounds nuw %struct.Tracked, ptr %10, i32 0, i32 0
  %12 = load i32, ptr %11, align 4
  %13 = add nsw i32 %9, %12
  %14 = add nsw i32 0, %13
  call void @_ZN4PairD2Ev(ptr noundef nonnull align 4 dead_on_return(8) dereferenceable(8) %1) #4
  invoke void @_Z4makei(ptr dead_on_unwind writable sret(%struct.Tracked) align 4 %2, i32 noundef 3)
          to label %15 unwind label %45
15:
  %16 = getelementptr inbounds %struct.Tracked, ptr %2, i64 1
  invoke void @_Z4makei(ptr dead_on_unwind writable sret(%struct.Tracked) align 4 %16, i32 noundef 4)
          to label %17 unwind label %45
17:
  %18 = getelementptr inbounds %struct.Tracked, ptr %2, i64 2
  invoke void @_Z4makei(ptr dead_on_unwind writable sret(%struct.Tracked) align 4 %18, i32 noundef 5)
          to label %19 unwind label %45
19:
  %20 = getelementptr inbounds [3 x %struct.Tracked], ptr %2, i64 0, i64 1
  invoke void @_ZN7TrackedC2ERKS_(ptr noundef nonnull align 4 dereferenceable(4) %3, ptr noundef nonnull align 4 dereferenceable(4) %20)
          to label %21 unwind label %55
21:
  %22 = call noundef i32 @_Z3get7Tracked(ptr noundef align 4 %3)
  %23 = getelementptr inbounds [3 x %struct.Tracked], ptr %2, i64 0, i64 1
  %24 = getelementptr inbounds nuw %struct.Tracked, ptr %23, i32 0, i32 0
  %25 = load i32, ptr %24, align 4
  %26 = add nsw i32 %22, %25
  %27 = add nsw i32 %14, %26
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %3) #4
  %28 = getelementptr inbounds [3 x %struct.Tracked], ptr %2, i32 0, i32 0
  %29 = getelementptr inbounds %struct.Tracked, ptr %28, i64 3
  br label %30
30:
  %31 = phi ptr [ %29, %21 ], [ %32, %30 ]
  %32 = getelementptr inbounds %struct.Tracked, ptr %31, i64 -1
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %32) #4
  %33 = icmp eq ptr %32, %28
  br i1 %33, label %34, label %30
34:
  %35 = load i32, ptr @_ZL4live, align 4
  %36 = mul nsw i32 10, %35
  %37 = add nsw i32 %27, %36
  %38 = load i32, ptr @_ZL3bad, align 4
  %39 = mul nsw i32 50, %38
  %40 = add nsw i32 %37, %39
  ret i32 %40
41:
  %42 = landingpad { ptr, i32 }
          cleanup
  %43 = extractvalue { ptr, i32 } %42, 0
  %44 = extractvalue { ptr, i32 } %42, 1
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %4) #4
  br label %66
45:
  %.0 = phi ptr [ %18, %17 ], [ %16, %15 ], [ %2, %6 ]
  %46 = landingpad { ptr, i32 }
          cleanup
  %47 = extractvalue { ptr, i32 } %46, 0
  %48 = extractvalue { ptr, i32 } %46, 1
  %49 = icmp eq ptr %2, %.0
  br i1 %49, label %54, label %50
50:
  %51 = phi ptr [ %.0, %45 ], [ %52, %50 ]
  %52 = getelementptr inbounds %struct.Tracked, ptr %51, i64 -1
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %52) #4
  %53 = icmp eq ptr %52, %2
  br i1 %53, label %54, label %50
54:
  br label %66
55:
  %56 = landingpad { ptr, i32 }
          cleanup
  %57 = extractvalue { ptr, i32 } %56, 0
  %58 = extractvalue { ptr, i32 } %56, 1
  %59 = getelementptr inbounds [3 x %struct.Tracked], ptr %2, i32 0, i32 0
  %60 = getelementptr inbounds %struct.Tracked, ptr %59, i64 3
  br label %61
61:
  %62 = phi ptr [ %60, %55 ], [ %63, %61 ]
  %63 = getelementptr inbounds %struct.Tracked, ptr %62, i64 -1
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %63) #4
  %64 = icmp eq ptr %63, %59
  br i1 %64, label %65, label %61
65:
  br label %66
66:
  %.02 = phi i32 [ %58, %65 ], [ %48, %54 ], [ %44, %41 ]
  %.01 = phi ptr [ %57, %65 ], [ %47, %54 ], [ %43, %41 ]
  %67 = insertvalue { ptr, i32 } poison, ptr %.01, 0
  %68 = insertvalue { ptr, i32 } %67, i32 %.02, 1
  resume { ptr, i32 } %68
}
declare i32 @__gxx_personality_v0(...)
define linkonce_odr dso_local void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %0) unnamed_addr #1 comdat align 2 {
  %2 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %3 = load i32, ptr %2, align 4
  %4 = icmp slt i32 %3, 0
  br i1 %4, label %5, label %8
5:
  %6 = load i32, ptr @_ZL3bad, align 4
  %7 = add nsw i32 %6, 1
  store i32 %7, ptr @_ZL3bad, align 4
  br label %8
8:
  %9 = load i32, ptr @_ZL4live, align 4
  %10 = add nsw i32 %9, -1
  store i32 %10, ptr @_ZL4live, align 4
  ret void
}
define linkonce_odr dso_local void @_ZN4PairD2Ev(ptr noundef nonnull align 4 dead_on_return(8) dereferenceable(8) %0) unnamed_addr #1 comdat align 2 {
  %2 = getelementptr inbounds nuw %struct.Pair, ptr %0, i32 0, i32 1
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %2) #4
  %3 = getelementptr inbounds nuw %struct.Pair, ptr %0, i32 0, i32 0
  call void @_ZN7TrackedD2Ev(ptr noundef nonnull align 4 dead_on_return(4) dereferenceable(4) %3) #4
  ret void
}
define linkonce_odr dso_local void @_ZN7TrackedC2ERKS_(ptr noundef nonnull align 4 dereferenceable(4) %0, ptr noundef nonnull align 4 dereferenceable(4) %1) unnamed_addr #1 comdat align 2 {
  %3 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %4 = getelementptr inbounds nuw %struct.Tracked, ptr %1, i32 0, i32 0
  %5 = load i32, ptr %4, align 4
  store i32 %5, ptr %3, align 4
  %6 = load i32, ptr @_ZL4live, align 4
  %7 = add nsw i32 %6, 1
  store i32 %7, ptr @_ZL4live, align 4
  ret void
}
attributes #0 = { mustprogress noinline optnone uwtable }
attributes #1 = { mustprogress noinline nounwind uwtable }
attributes #2 = { mustprogress noinline nounwind optnone uwtable }
attributes #3 = { mustprogress noinline norecurse uwtable }
attributes #4 = { nounwind }
"
def dtorO1 : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.Tracked = type { i32 }
%struct.Pair = type { %struct.Tracked, %struct.Tracked }
$_ZN7TrackedC2Ei = comdat any
@_ZL4live = internal unnamed_addr global i32 0, align 4
@_ZL3bad = internal unnamed_addr global i32 0, align 4
define dso_local void @_Z4makei(ptr dead_on_unwind noalias writable sret(%struct.Tracked) align 4 %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = alloca ptr, align 8
  %4 = alloca i32, align 4
  store ptr %0, ptr %3, align 8
  store i32 %1, ptr %4, align 4
  %5 = load i32, ptr %4, align 4
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %5)
  ret void
}
define linkonce_odr dso_local void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %1) unnamed_addr #1 comdat align 2 {
  store i32 %1, ptr %0, align 4
  %3 = load i32, ptr @_ZL4live, align 4
  %4 = add nsw i32 %3, 1
  store i32 %4, ptr @_ZL4live, align 4
  ret void
}
define dso_local noundef i32 @_Z3get7Tracked(ptr noundef align 4 %0) local_unnamed_addr #2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %4 = load i32, ptr %3, align 4
  %5 = add nsw i32 %4, 100
  store i32 %5, ptr %3, align 4
  %6 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %7 = load i32, ptr %6, align 4
  ret i32 %7
}
define dso_local noundef i32 @main() local_unnamed_addr #3 personality ptr @__gxx_personality_v0 {
  %1 = alloca %struct.Pair, align 4
  %2 = alloca [3 x %struct.Tracked], align 4
  %3 = alloca %struct.Tracked, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %1) #5
  call void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %1, i32 noundef 1)
  %4 = getelementptr inbounds nuw i8, ptr %1, i64 4
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %4, i32 noundef 2)
          to label %5 unwind label %62
5:
  %6 = load i32, ptr %1, align 4
  %7 = load i32, ptr %4, align 4
  %8 = icmp slt i32 %7, 0
  br i1 %8, label %9, label %12
9:
  %10 = load i32, ptr @_ZL3bad, align 4
  %11 = add nsw i32 %10, 1
  store i32 %11, ptr @_ZL3bad, align 4
  br label %12
12:
  %13 = load i32, ptr @_ZL4live, align 4
  %14 = add nsw i32 %13, -1
  store i32 %14, ptr @_ZL4live, align 4
  %15 = icmp slt i32 %6, 0
  br i1 %15, label %16, label %19
16:
  %17 = load i32, ptr @_ZL3bad, align 4
  %18 = add nsw i32 %17, 1
  store i32 %18, ptr @_ZL3bad, align 4
  br label %19
19:
  %20 = add nsw i32 %13, -2
  store i32 %20, ptr @_ZL4live, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %1) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %2) #5
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %2, i32 noundef 3)
          to label %21 unwind label %72
21:
  %22 = getelementptr inbounds nuw i8, ptr %2, i64 4
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %22, i32 noundef 4)
          to label %23 unwind label %72
23:
  %24 = getelementptr inbounds nuw i8, ptr %2, i64 8
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %24, i32 noundef 5)
          to label %25 unwind label %72
25:
  %26 = load i32, ptr %22, align 4
  store i32 %26, ptr %3, align 4
  %27 = load i32, ptr @_ZL4live, align 4
  %28 = add nsw i32 %27, 1
  store i32 %28, ptr @_ZL4live, align 4
  %29 = call noundef i32 @_Z3get7Tracked(ptr noundef nonnull align 4 %3)
  %30 = load i32, ptr %22, align 4
  %31 = load i32, ptr %3, align 4
  %32 = icmp slt i32 %31, 0
  br i1 %32, label %33, label %36
33:
  %34 = load i32, ptr @_ZL3bad, align 4
  %35 = add nsw i32 %34, 1
  store i32 %35, ptr @_ZL3bad, align 4
  br label %36
36:
  %37 = load i32, ptr @_ZL4live, align 4
  %38 = add nsw i32 %37, -1
  store i32 %38, ptr @_ZL4live, align 4
  %39 = getelementptr inbounds nuw i8, ptr %2, i64 12
  %40 = load i32, ptr @_ZL3bad, align 4
  br label %41
41:
  %42 = phi i32 [ %40, %36 ], [ %50, %49 ]
  %43 = phi ptr [ %39, %36 ], [ %44, %49 ]
  %44 = getelementptr inbounds i8, ptr %43, i64 -4
  %45 = load i32, ptr %44, align 4
  %46 = icmp slt i32 %45, 0
  br i1 %46, label %47, label %49
47:
  %48 = add nsw i32 %42, 1
  store i32 %48, ptr @_ZL3bad, align 4
  br label %49
49:
  %50 = phi i32 [ %42, %41 ], [ %48, %47 ]
  %51 = icmp eq ptr %44, %2
  br i1 %51, label %52, label %41
52:
  %53 = add i32 %37, -4
  store i32 %53, ptr @_ZL4live, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %2) #5
  %54 = mul nsw i32 %53, 10
  %55 = load i32, ptr @_ZL3bad, align 4
  %56 = mul nsw i32 %55, 50
  %57 = add i32 %7, %6
  %58 = add i32 %57, %29
  %59 = add i32 %58, %30
  %60 = add nsw i32 %59, %54
  %61 = add nsw i32 %60, %56
  ret i32 %61
62:
  %63 = landingpad { ptr, i32 }
          cleanup
  %64 = load i32, ptr %1, align 4
  %65 = icmp slt i32 %64, 0
  br i1 %65, label %66, label %69
66:
  %67 = load i32, ptr @_ZL3bad, align 4
  %68 = add nsw i32 %67, 1
  store i32 %68, ptr @_ZL3bad, align 4
  br label %69
69:
  %70 = load i32, ptr @_ZL4live, align 4
  %71 = add nsw i32 %70, -1
  store i32 %71, ptr @_ZL4live, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %1) #5
  br label %94
72:
  %73 = phi ptr [ %24, %23 ], [ %22, %21 ], [ %2, %19 ]
  %74 = landingpad { ptr, i32 }
          cleanup
  %75 = icmp eq ptr %2, %73
  br i1 %75, label %93, label %76
76:
  %77 = load i32, ptr @_ZL3bad, align 4
  %78 = load i32, ptr @_ZL4live, align 4
  br label %79
79:
  %80 = phi i32 [ %90, %88 ], [ %78, %76 ]
  %81 = phi i32 [ %89, %88 ], [ %77, %76 ]
  %82 = phi ptr [ %83, %88 ], [ %73, %76 ]
  %83 = getelementptr inbounds i8, ptr %82, i64 -4
  %84 = load i32, ptr %83, align 4
  %85 = icmp slt i32 %84, 0
  br i1 %85, label %86, label %88
86:
  %87 = add nsw i32 %81, 1
  store i32 %87, ptr @_ZL3bad, align 4
  br label %88
88:
  %89 = phi i32 [ %81, %79 ], [ %87, %86 ]
  %90 = add nsw i32 %80, -1
  %91 = icmp eq ptr %83, %2
  br i1 %91, label %92, label %79
92:
  store i32 %90, ptr @_ZL4live, align 4
  br label %93
93:
  call void @llvm.lifetime.end.p0(ptr nonnull %2) #5
  br label %94
94:
  %95 = phi { ptr, i32 } [ %74, %93 ], [ %63, %69 ]
  resume { ptr, i32 } %95
}
declare void @llvm.lifetime.start.p0(ptr captures(none)) #4
declare i32 @__gxx_personality_v0(...)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #4
attributes #0 = { mustprogress noinline optnone uwtable }
attributes #1 = { mustprogress nounwind uwtable }
attributes #2 = { mustprogress noinline nounwind optnone uwtable }
attributes #3 = { mustprogress norecurse uwtable }
attributes #4 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nounwind }
"
def dtorO2 : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.Tracked = type { i32 }
%struct.Pair = type { %struct.Tracked, %struct.Tracked }
$_ZN7TrackedC2Ei = comdat any
@_ZL4live = internal unnamed_addr global i32 0, align 4
@_ZL3bad = internal unnamed_addr global i32 0, align 4
define dso_local void @_Z4makei(ptr dead_on_unwind noalias writable sret(%struct.Tracked) align 4 %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = alloca ptr, align 8
  %4 = alloca i32, align 4
  store ptr %0, ptr %3, align 8
  store i32 %1, ptr %4, align 4
  %5 = load i32, ptr %4, align 4
  call void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %5)
  ret void
}
define linkonce_odr dso_local void @_ZN7TrackedC2Ei(ptr noundef nonnull align 4 dereferenceable(4) %0, i32 noundef %1) unnamed_addr #1 comdat align 2 {
  store i32 %1, ptr %0, align 4
  %3 = load i32, ptr @_ZL4live, align 4
  %4 = add nsw i32 %3, 1
  store i32 %4, ptr @_ZL4live, align 4
  ret void
}
define dso_local noundef i32 @_Z3get7Tracked(ptr noundef align 4 %0) local_unnamed_addr #2 {
  %2 = alloca ptr, align 8
  store ptr %0, ptr %2, align 8
  %3 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %4 = load i32, ptr %3, align 4
  %5 = add nsw i32 %4, 100
  store i32 %5, ptr %3, align 4
  %6 = getelementptr inbounds nuw %struct.Tracked, ptr %0, i32 0, i32 0
  %7 = load i32, ptr %6, align 4
  ret i32 %7
}
define dso_local noundef i32 @main() local_unnamed_addr #3 personality ptr @__gxx_personality_v0 {
  %1 = alloca %struct.Pair, align 4
  %2 = alloca [3 x %struct.Tracked], align 4
  %3 = alloca %struct.Tracked, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %1) #5
  call void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %1, i32 noundef 1)
  %4 = getelementptr inbounds nuw i8, ptr %1, i64 4
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %4, i32 noundef 2)
          to label %5 unwind label %65
5:
  %6 = load i32, ptr %1, align 4
  %7 = load i32, ptr %4, align 4
  %8 = icmp slt i32 %7, 0
  br i1 %8, label %9, label %12
9:
  %10 = load i32, ptr @_ZL3bad, align 4
  %11 = add nsw i32 %10, 1
  store i32 %11, ptr @_ZL3bad, align 4
  br label %12
12:
  %13 = load i32, ptr @_ZL4live, align 4
  %14 = icmp slt i32 %6, 0
  br i1 %14, label %15, label %18
15:
  %16 = load i32, ptr @_ZL3bad, align 4
  %17 = add nsw i32 %16, 1
  store i32 %17, ptr @_ZL3bad, align 4
  br label %18
18:
  %19 = add nsw i32 %13, -2
  store i32 %19, ptr @_ZL4live, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %1) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %2) #5
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %2, i32 noundef 3)
          to label %22 unwind label %20
20:
  %21 = landingpad { ptr, i32 }
          cleanup
  br label %94
22:
  %23 = getelementptr inbounds nuw i8, ptr %2, i64 4
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %23, i32 noundef 4)
          to label %24 unwind label %75
24:
  %25 = getelementptr inbounds nuw i8, ptr %2, i64 8
  invoke void @_Z4makei(ptr dead_on_unwind nonnull writable sret(%struct.Tracked) align 4 %25, i32 noundef 5)
          to label %26 unwind label %75
26:
  %27 = load i32, ptr %23, align 4
  store i32 %27, ptr %3, align 4
  %28 = load i32, ptr @_ZL4live, align 4
  %29 = add nsw i32 %28, 1
  store i32 %29, ptr @_ZL4live, align 4
  %30 = call noundef i32 @_Z3get7Tracked(ptr noundef nonnull align 4 %3)
  %31 = load i32, ptr %23, align 4
  %32 = load i32, ptr %3, align 4
  %33 = icmp slt i32 %32, 0
  %34 = load i32, ptr @_ZL3bad, align 4
  br i1 %33, label %35, label %37
35:
  %36 = add nsw i32 %34, 1
  store i32 %36, ptr @_ZL3bad, align 4
  br label %37
37:
  %38 = phi i32 [ %36, %35 ], [ %34, %26 ]
  %39 = load i32, ptr @_ZL4live, align 4
  %40 = add nsw i32 %39, -1
  store i32 %40, ptr @_ZL4live, align 4
  %41 = getelementptr inbounds nuw i8, ptr %2, i64 8
  %42 = load i32, ptr %41, align 4
  %43 = lshr i32 %42, 31
  %44 = add nsw i32 %38, %43
  %45 = lshr i32 %31, 31
  %46 = add nsw i32 %44, %45
  %47 = or i32 %42, %31
  %48 = icmp sgt i32 %47, -1
  br i1 %48, label %50, label %49
49:
  store i32 %46, ptr @_ZL3bad, align 4
  br label %50
50:
  %51 = load i32, ptr %2, align 4
  %52 = icmp slt i32 %51, 0
  br i1 %52, label %53, label %55
53:
  %54 = add nsw i32 %46, 1
  store i32 %54, ptr @_ZL3bad, align 4
  br label %55
55:
  %56 = phi i32 [ %54, %53 ], [ %46, %50 ]
  %57 = add i32 %39, -4
  store i32 %57, ptr @_ZL4live, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %2) #5
  %58 = mul nsw i32 %57, 10
  %59 = mul nsw i32 %56, 50
  %60 = add i32 %7, %6
  %61 = add i32 %60, %30
  %62 = add i32 %61, %31
  %63 = add nsw i32 %62, %58
  %64 = add nsw i32 %63, %59
  ret i32 %64
65:
  %66 = landingpad { ptr, i32 }
          cleanup
  %67 = load i32, ptr %1, align 4
  %68 = icmp slt i32 %67, 0
  br i1 %68, label %69, label %72
69:
  %70 = load i32, ptr @_ZL3bad, align 4
  %71 = add nsw i32 %70, 1
  store i32 %71, ptr @_ZL3bad, align 4
  br label %72
72:
  %73 = load i32, ptr @_ZL4live, align 4
  %74 = add nsw i32 %73, -1
  store i32 %74, ptr @_ZL4live, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %1) #5
  br label %96
75:
  %76 = phi ptr [ %25, %24 ], [ %23, %22 ]
  %77 = landingpad { ptr, i32 }
          cleanup
  %78 = load i32, ptr @_ZL3bad, align 4
  %79 = load i32, ptr @_ZL4live, align 4
  br label %80
80:
  %81 = phi i32 [ %79, %75 ], [ %91, %89 ]
  %82 = phi i32 [ %78, %75 ], [ %90, %89 ]
  %83 = phi ptr [ %76, %75 ], [ %84, %89 ]
  %84 = getelementptr inbounds i8, ptr %83, i64 -4
  %85 = load i32, ptr %84, align 4
  %86 = icmp slt i32 %85, 0
  br i1 %86, label %87, label %89
87:
  %88 = add nsw i32 %82, 1
  store i32 %88, ptr @_ZL3bad, align 4
  br label %89
89:
  %90 = phi i32 [ %82, %80 ], [ %88, %87 ]
  %91 = add nsw i32 %81, -1
  %92 = icmp eq ptr %84, %2
  br i1 %92, label %93, label %80
93:
  store i32 %91, ptr @_ZL4live, align 4
  br label %94
94:
  %95 = phi { ptr, i32 } [ %21, %20 ], [ %77, %93 ]
  call void @llvm.lifetime.end.p0(ptr nonnull %2) #5
  br label %96
96:
  %97 = phi { ptr, i32 } [ %95, %94 ], [ %66, %72 ]
  resume { ptr, i32 } %97
}
declare void @llvm.lifetime.start.p0(ptr captures(none)) #4
declare i32 @__gxx_personality_v0(...)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #4
attributes #0 = { mustprogress noinline optnone uwtable }
attributes #1 = { mustprogress nounwind uwtable }
attributes #2 = { mustprogress noinline nounwind optnone uwtable }
attributes #3 = { mustprogress norecurse uwtable }
attributes #4 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nounwind }
"
#guard result (runText dtorO0 "main") == "111"
#guard result (runText dtorO1 "main") == "111"
#guard result (runText dtorO2 "main") == "111"

/-! ## `sret(T)`: the first `allocSize T` bytes are writable and aligned, at the call -/

/-- An 8-byte slot passed as `sret` of a 16-byte struct: UB at the call, although the callee
only writes the first 8 bytes. -/
def sretSmall : String := "
%struct.S = type { i64, i64 }
define void @mk(ptr sret(%struct.S) align 8 %out) {
  store i64 1, ptr %out, align 8
  ret void
}
define i32 @main() {
  %p = alloca i64, align 8
  call void @mk(ptr sret(%struct.S) align 8 %p)
  ret i32 0
}
"
#guard result (runText sretSmall "main") == "ub"
#guard result (runText (sretSmall.replace "%p = alloca i64, align 8"
  "%p = alloca %struct.S, align 8") "main") == "0"

/-- A slot aligned to 1 passed as `sret` of a struct whose ABI alignment is 8 (no `align`
attribute: "properly aligned" is `T`'s alignment): UB, although the callee stores at `align 1`.
The module states x86-64's layout: without one, `T`'s alignment is the default layout's 4, and
the front end rejects the module (`Elab.checkDefaultLayout`). -/
def sretMisaligned : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
%struct.S = type { i64, i64 }
define void @mk(ptr sret(%struct.S) %out) {
  store i64 1, ptr %out, align 1
  ret void
}
define i32 @main() {
  %p = alloca [16 x i8], align 1
  call void @mk(ptr sret(%struct.S) %p)
  ret i32 0
}
"
#guard result (runText sretMisaligned "main") == "ub"
#guard result (runText (sretMisaligned.replace "align 1\n  call" "align 8\n  call") "main") == "0"

/-! ## `writable`: the dereferenceable bytes are loaded and stored back on entry -/

/-- A pointer to a constant passed to a `writable dereferenceable(8)` parameter of the callee
(the call site has no attribute): UB, although the callee only reads. A global is fine. -/
def writableConst : String := "
@c = constant i64 5
define i64 @f(ptr writable dereferenceable(8) %p) {
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
define i32 @main() {
  %v = call i64 @f(ptr @c)
  %r = trunc i64 %v to i32
  ret i32 %r
}
"
#guard result (runText writableConst "main") == "ub"
#guard result (runText (writableConst.replace "@c = constant" "@c = global") "main") == "5"

/-! ## `dead_on_return`, `dead_on_unwind`: the caller does not observe the memory -/

/-- Reading the argument's memory after a `dead_on_return` call: poison, so the branch is UB. -/
def deadReturnRead : String := "
define void @f(ptr dead_on_return %p) {
  store i32 3, ptr %p, align 4
  ret void
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f(ptr dead_on_return %a)
  %v = load i32, ptr %a, align 4
  %c = icmp eq i32 %v, 3
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
"
#guard result (runText deadReturnRead "main") == "ub"
#guard result (runText (deadReturnRead.replace "dead_on_return " "") "main") == "1"

/-- A load preceded by a store after the call reads the store. -/
def deadReturnStore : String := "
define void @f(ptr dead_on_return %p) {
  store i32 3, ptr %p, align 4
  ret void
}
define i32 @main() {
  %a = alloca i32, align 4
  call void @f(ptr dead_on_return %a)
  store i32 7, ptr %a, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
"
#guard result (runText deadReturnStore "main") == "7"

/-- `dead_on_return(4)` on the second field: the first field keeps its value. -/
def deadReturnSized : String := "
%P = type { i32, i32 }
define void @dtor(ptr dead_on_return(4) %p) {
  store i32 0, ptr %p, align 4
  ret void
}
define i32 @main() {
  %s = alloca %P, align 4
  store i32 5, ptr %s, align 4
  %q = getelementptr inbounds i8, ptr %s, i64 4
  store i32 6, ptr %q, align 4
  call void @dtor(ptr dead_on_return(4) %q)
  %v = load i32, ptr %s, align 4
  ret i32 %v
}
"
#guard result (runText deadReturnSized "main") == "5"

/-- `dead_on_unwind` on an `sret` slot the callee writes before throwing: after the landing pad
the slot is poison, so the branch on it is UB; without the attribute it holds the write. The
module states x86-64's layout, which the `sret(i64)` without `align` reads (`sretMisaligned`). -/
def deadUnwind : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
@_ZTIi = external constant ptr
define void @mk(ptr dead_on_unwind sret(i64) %out) {
  store i64 5, ptr %out, align 8
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  call void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null)
  unreachable
}
define i32 @main() personality ptr @__gxx_personality_v0 {
  %s = alloca i64, align 8
  store i64 0, ptr %s, align 8
  invoke void @mk(ptr dead_on_unwind sret(i64) %s)
          to label %ok unwind label %lp
ok:
  ret i32 1
lp:
  %l = landingpad { ptr, i32 }
          catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %c = call ptr @__cxa_begin_catch(ptr %x)
  call void @__cxa_end_catch()
  %v = load i64, ptr %s, align 8
  %b = icmp eq i64 %v, 5
  br i1 %b, label %t, label %f
t:
  ret i32 2
f:
  ret i32 3
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
"
#guard result (runText deadUnwind "main") == "ub"
#guard result (runText (deadUnwind.replace "dead_on_unwind " "") "main") == "2"

/-! ## `byval(T)`: the callee gets a fresh copy -/

/-- The callee writes 7 through its `byval` pointer: it reads 7 back, the caller's source keeps
1. -/
def byvalSource : String := "
define i32 @g(ptr byval(i32) align 4 %p) {
  store i32 7, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  %v = load i32, ptr %a, align 4
  %s = mul i32 %r, 10
  %t = add i32 %s, %v
  ret i32 %t
}
"
#guard result (runText byvalSource "main") == "71"

/-- The copy lives only during the call: a pointer to it returned and stored through is UB. -/
def byvalLifetime : String := "
define ptr @identity(ptr byval(i32) align 4 %p) {
  ret ptr %p
}
define i32 @main() {
  %var = alloca i32, align 4
  %p = call ptr @identity(ptr byval(i32) align 4 %var)
  store i32 0, ptr %p, align 4
  ret i32 0
}
"
#guard result (runText byvalLifetime "main") == "ub"

/-- `byval` at the call site but not on the callee's parameter: `unsupported` before the arguments
("otherwise the behavior may be undefined", `IR.abiMismatchReads`). -/
def byvalMismatch : String := "
define i32 @g(ptr %p) {
  ret i32 0
}
define i32 @main() {
  %a = alloca i32, align 4
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  ret i32 %r
}
"
#guard (result (runText byvalMismatch "main")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard ((result (runText byvalMismatch "main")).splitOn "ABI attributes differ").length > 1

/-- An external callee receives the copy: the environment may write it, never the source. -/
def byvalExternal : String := "
%struct.Big = type { [4 x i64] }
declare i64 @use_big(ptr byval(%struct.Big) align 8)
define i32 @main() {
  %b = alloca %struct.Big, align 8
  store i64 3, ptr %b, align 8
  %r = call i64 @use_big(ptr byval(%struct.Big) align 8 %b)
  %v = load i64, ptr %b, align 8
  %t = trunc i64 %v to i32
  ret i32 %t
}
"
#guard result (runText byvalExternal "main") == "3"
#guard result (runTextAt (envOrc [wr 7, 0, 0, 0, 0, 0, 0, 0, 0]) byvalExternal "main") == "3"

/-! ## `byval` and `tail` (LangRef `call`)

"As an exception, an alloca or byval argument may be passed to the callee as a byval argument,
which can be dereferenced inside the callee"; a `byval` argument passed as a plain pointer to a
tail callee that dereferences it is invalid. -/
def tailByval : String := "
define i64 @take_byval(ptr byval(i64) align 8 %p) {
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
define i64 @take_ptr(ptr %p) {
  %v = load i64, ptr %p, align 8
  ret i64 %v
}
define i64 @forward_byval(ptr byval(i64) align 8 %x) {
  %r = tail call i64 @take_byval(ptr byval(i64) align 8 %x)
  ret i64 %r
}
define i64 @invalid_byval(ptr byval(i64) align 8 %x) {
  %r = tail call i64 @take_ptr(ptr %x)
  ret i64 %r
}
define i64 @byval_alloca() {
  %l = alloca i64, align 8
  store i64 9, ptr %l, align 8
  %r = tail call i64 @take_byval(ptr byval(i64) align 8 %l)
  ret i64 %r
}
define i32 @fwd() {
  %a = alloca i64, align 8
  store i64 4, ptr %a, align 8
  %r = call i64 @forward_byval(ptr byval(i64) align 8 %a)
  %t = trunc i64 %r to i32
  ret i32 %t
}
define i32 @inv() {
  %a = alloca i64, align 8
  store i64 4, ptr %a, align 8
  %r = call i64 @invalid_byval(ptr byval(i64) align 8 %a)
  %t = trunc i64 %r to i32
  ret i32 %t
}
define i32 @alloc() {
  %r = call i64 @byval_alloca()
  %t = trunc i64 %r to i32
  ret i32 %t
}
"
-- `forward_byval`: its own `byval` argument, forwarded as `byval` to a tail callee.
#guard result (runText tailByval "fwd") == "4"
-- `byval_alloca`: an alloca of the caller passed as `byval` to a tail callee.
#guard result (runText tailByval "alloc") == "9"
-- `invalid_byval`: its `byval` argument passed as a plain pointer to a tail callee, which loads
-- through it: a load from a block the `tail` call hides, `unsupported` (`Mem.hiddenRead`).
#guard (runText tailByval "inv") matches .ok (.error (.unsupported _))

/-! ## Calls and their ABI attributes: the programs of `calls/`

Small programs on alignment, `byval` copies, `writable` store-backs and `dead_on_return` at calls,
kept in `calls/`, with their verdicts. -/

/-! ### The alignment rule: an `align 4` argument makes an `align 4` load safe

`Mem.alignedAt` is both what `align` claims (`ValMd.applyLeaf`: poison when false) and what an
access checks (`Mem.check`): a caller's `align 4` fact proves the callee's `align 4` load, whatever
the layout (`Mem.alignsAt_of_alignedAt`). -/

/-- The claim kept the pointer, so the access's alignment clause holds, for every layout. -/
example (m : Mem) (p : Ptr) (k : BlockMeta) (h0 : p.blk ≠ 0) (hk : m.meta? p.blk = some k)
    (ha : m.alignedAt (.val p) 4 = true) : k.alignsAt p.off 4 :=
  Mem.alignsAt_of_alignedAt h0 hk ha

/-- `@f` loads through its `align 4` parameter at `align 4`; `main` passes `@g + off`, `@g`
aligned to `galign` (in a section, so that LLVM keeps an `align` below the ABI alignment,
`IR.Global.blockAlign`). -/
def alignArg (galign off : Nat) : String := s!"
@g = global [4 x i32] [i32 5, i32 6, i32 7, i32 8], section \"s\", align {galign}
define i32 @f(ptr noundef align 4 %p) \{
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() \{
  %q = getelementptr i8, ptr @g, i64 {off}
  %r = call i32 @f(ptr align 4 %q)
  ret i32 %r
}"
#guard result (runText (alignArg 4 4) "main") == "6"
#guard result (runText (alignArg 16 8) "main") == "7"
-- Misaligned offset: the argument is poison, `noundef` makes the call UB.
#guard result (runText (alignArg 4 2) "main") == "ub"
-- A 2-aligned block is not 4-aligned for every layout, whatever address the oracle gives it.
#guard result (runText (alignArg 2 4) "main") == "ub"
#guard result (runTextAt { Orc.zero with int := fun _ => 1024 } (alignArg 2 4) "main") == "ub"

/-- `llvm.assume` with an `align` bundle checks the same rule, its offset included: `@g + 4`
minus `off` is `al`-aligned, `@g` aligned to `galign`. -/
def assumeAlign (galign al off : Nat) : String := s!"
@g = global [4 x i32] zeroinitializer, align {galign}
declare void @llvm.assume(i1)
define i32 @main() \{
  %q = getelementptr i8, ptr @g, i64 4
  call void @llvm.assume(i1 true) [ \"align\"(ptr %q, i64 {al}, i64 {off}) ]
  ret i32 1
}"
#guard result (runText (assumeAlign 4 4 0) "main") == "1"
#guard result (runText (assumeAlign 16 8 4) "main") == "1"
-- `@g + 4` is not 8-aligned; nor is `@g` when it is only 4-aligned, whatever the layout.
#guard result (runText (assumeAlign 16 8 0) "main") == "ub"
#guard result (runText (assumeAlign 4 8 4) "main") == "ub"

/-! ### The `byval` copy and the `writable` store-back are the caller's accesses (`checkEffect`) -/

/-- The run is `unsupported` because the caller's rights forbid a `byval` copy's read
(`byvalForbidden`). -/
def copyRefused (r : Except String (Except Outcome Ret)) : Bool :=
  match r with
  | .ok (.error (.unsupported why)) =>
    (why.splitOn "a byval copy of memory that the caller's memory(...) or a readnone").length > 1
  | _ => false

def byvalMem : String := include_str "calls/byval_mem.ll"
def byvalInit : String := include_str "calls/byval_init.ll"
def byvalCapt : String := include_str "calls/byval_capt.ll"
def writableRo : String := include_str "calls/writable_ro.ll"
def byvalReadnone : String := include_str "calls/byval_readnone.ll"
def byvalMemnone : String := include_str "calls/byval_memnone.ll"
def t9 : String := include_str "calls/t9.ll"
def t9b : String := include_str "calls/t9b.ll"
def t9c : String := include_str "calls/t9c.ll"
-- A copy that only the caller's `memory(...)` or a `readnone` root forbids reading is
-- `unsupported` (`byvalForbidden`, docs: attributes and operand bundles, "byval copies"): whose
-- rights judge the copy LangRef does not say. The rules that judge the read whoever makes it stay
-- UB: an ended `captures(none)` root (`byvalCapt`, `t9c`). `memory(none)` caller copying a global:
-- was 3.
#guard copyRefused (runText byvalMem "main")
-- `initializes`: the copy reads the unmarked bytes as poison: was 1.
#guard result (runText byvalInit "main") == "ub"
-- A `captures(none)` root after its call ended: was 5.
#guard result (runText byvalCapt "main") == "ub"
-- The store-back of `writable` through a `readonly` parameter: was 7.
#guard result (runText writableRo "main") == "ub"
#guard copyRefused (runText byvalReadnone "main")
#guard copyRefused (runText byvalMemnone "main")
#guard copyRefused (runText t9 "main")
#guard copyRefused (runText t9b "main")
#guard result (runText t9c "main") == "ub"
-- Must stay defined (Clang -O1, `writeonly sret` forwarded to a `writable sret` callee under
-- `memory(argmem: write)`): the store-back's load is poison there, not UB (`storeBackRead`).
def sretO1 : String := include_str "calls/sret.O1.ll"
#guard result (runText sretO1 "main") == "6"
/-- The same forwarding by hand: `@f` (`fattrs`) passes its `sret` pointer to `@g`, which writes the
first field only; `main` initialized the second to 5 and reads it back after the call. -/
def sretFwd (fattrs : String) : String := s!"
%struct.S = type \{ i32, i32 }
define void @g(ptr writable sret(%struct.S) align 4 %r) \{
  store i32 1, ptr %r, align 4
  ret void
}
define void @f(ptr {fattrs}) \{
  call void @g(ptr writable sret(%struct.S) align 4 dereferenceable(8) %r)
  ret void
}
define i32 @main() \{
  %s = alloca %struct.S, align 4
  %b = getelementptr inbounds i8, ptr %s, i64 4
  store i32 5, ptr %b, align 4
  call void @f(ptr writable sret(%struct.S) align 4 %s)
  %v = load i32, ptr %b, align 4
  ret i32 %v
}"
#guard result (runText (sretFwd "writable sret(%struct.S) align 4 %r") "main") == "5"
-- Under `writeonly` (or `memory(argmem: write)`), the store-back's load during `@f` reads poison
-- (LangRef `memory`: a read before the function's own write), which is stored back: the second
-- field is poison after the call, without UB at the call.
#guard result (runText (sretFwd "writable writeonly sret(%struct.S) align 4 %r") "main") ==
  "other value"
#guard result (runText (sretFwd "writable sret(%struct.S) align 4 %r) memory(argmem: write") "main")
  == "other value"
-- Under `readonly`, the store-back is a store through it: UB. (`writable` with `readonly` is
-- invalid IR, LLVM's verifier: "Attributes writable and readonly are incompatible!".)
#guard result (runText (sretFwd "readonly sret(%struct.S) align 4 %r") "main") == "ub"
#guard match runText (sretFwd "writable readonly sret(%struct.S) align 4 %r") "main" with
  | .error e => (e.splitOn "writable and readonly are incompatible").length > 1
  | .ok _ => false
/-! A copy the callee cannot read in this semantics: its `byval` parameter is `readnone` or
`writeonly`. The copy is then not an access of the caller (LLVM's
`CallBase::doesNotAccessMemory(OpNo)`), and its bytes are poison. `bv_ign2` is Clang -O1 output of
valid C: `@f` is `memory(none)` and copies `@G` for a callee whose parameter is `readnone`;
natively 15. -/
def bvIgn2 : String := include_str "calls/bv_ign2_main.ll"
#guard result (runText bvIgn2 "main") == "15"

/-- `@f` is `memory(none)` and passes `@g` by value to `@take`, whose parameter is `attr`. -/
def byvalUnread (attr : String) (body : String := "  ret i32 3") : String := s!"
@g = global i32 5
define i32 @take(ptr {attr} byval(i32) align 4 %c) \{
{body}
}
define i32 @f() memory(none) \{
  %r = call i32 @take(ptr byval(i32) align 4 @g)
  ret i32 %r
}
define i32 @main() \{
  %r = call i32 @f()
  ret i32 %r
}"
#guard result (runText (byvalUnread "readnone") "main") == "3"
#guard result (runText (byvalUnread "writeonly" "  store i32 7, ptr %c, align 4\n  ret i32 3") "main")
  == "3"
-- A callee that may read its copy: the copy is a read `memory(none)` forbids, if it is the
-- caller's: `unsupported` (`byvalForbidden`).
#guard copyRefused (runText (byvalUnread "") "main")
-- The rule's premise: the callee's own read of its copy is UB under `readnone` and poison under
-- `writeonly` (a read before the callee's own write, LangRef `memory`; the copy's pointer carries
-- the parameter's root), and defined without them.
def readCopy (attr : String) : String := s!"
define i32 @take(ptr {attr} byval(i32) align 4 %c) \{
  %v = load i32, ptr %c, align 4
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 9, ptr %a, align 4
  %r = call i32 @take(ptr byval(i32) align 4 %a)
  ret i32 %r
}"
#guard result (runText (readCopy "readnone") "main") == "ub"
#guard result (runText (readCopy "writeonly") "main") == "other value"
#guard result (runText (readCopy "") "main") == "9"
-- The source is still checked readable: a dangling one is UB.
#guard result (runText ((byvalUnread "readnone").replace "@take(ptr byval(i32) align 4 @g)"
  "@take(ptr byval(i32) align 4 null)") "main") == "ub"
-- A call-site `byval readnone` claim is not checked: `unsupported`.
#guard (result (runText ((readCopy "").replace "call i32 @take(ptr byval"
  "call i32 @take(ptr readnone byval") "main")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
-- A callee whose `memory(...)` gives no read right on argument memory cannot read its copy either
-- (`fa.ll`: `memory(none)`), and LLVM infers `memory(none)` for its caller: the copy under it is
-- `unsupported` (`byvalForbidden`). Under a caller's `memory(write)` (`fa3.ll`: LLVM infers it for
-- a caller of a callee that only writes its copy) the copy is a read before the caller's write:
-- poison, not UB (LangRef `memory`), so the run is defined, as natively.
def faMain : String := include_str "calls/fa_main.ll"
def fa3Main : String := include_str "calls/fa3_main.ll"
#guard copyRefused (runText faMain "main")
#guard result (runText fa3Main "main") == "0"

/-! ### `dead_on_return(N)` poisons `[p, p + N)` only -/

def dorBoth : String := include_str "calls/dor_both.ll"
def dorOne : String := include_str "calls/dor_one.ll"
-- `dead_on_unwind dead_on_return(4)`: the first field survives the return.
#guard result (runText dorBoth "main") == "5"
#guard result (runText dorOne "main") == "5"
/-- `dead_on_return(4)` on the first field of an 8-byte object: the second field, after `p + N` in
the same block, is left intact; without a count the whole block is dead. -/
def deadReturnInterior (attr : String) : String := s!"
define void @dtor(ptr {attr} %p) \{
  store i32 0, ptr %p, align 4
  ret void
}
define i32 @main() \{
  %o = alloca [2 x i32], align 4
  %b = getelementptr inbounds i8, ptr %o, i64 4
  store i32 9, ptr %b, align 4
  call void @dtor(ptr %o)
  %v = load i32, ptr %b, align 4
  %c = icmp eq i32 %v, 9
  br i1 %c, label %y, label %n
y:
  ret i32 9
n:
  ret i32 0
}"
#guard result (runText (deadReturnInterior "dead_on_return(4)") "main") == "9"
-- Without a count, still only the bytes `@dtor` wrote through the pointer die (LangRef
-- `c46feed:1929-1934`): the second field keeps its 9 (the whole-block poison of 0.2.0 made it UB).
#guard result (runText (deadReturnInterior "dead_on_return") "main") == "9"
-- An interior pointer: `[p, p + N)` from it, the bytes before stay too.
#guard result (runText ((deadReturnInterior "dead_on_return(4)").replace "call void @dtor(ptr %o)"
  "call void @dtor(ptr %b)") "main") == "ub"

/-! ### `byval` on a variadic argument (Clang x86-64, structs over 16 bytes) -/

def vaO1 : String := include_str "calls/va.O1.ll"
#guard result (runText vaO1 "main") == "0"

/-! ### A `tail` memory intrinsic hides the `byval` copies -/

def tailIntr : String := include_str "calls/tail_intr.ll"
def tailMemcpyByval : String := include_str "calls/tail_memcpy_byval.ll"
-- The copy is read under `tail`: `unsupported` (`Mem.hiddenRead`).
#guard (runText tailIntr "main") matches .ok (.error (.unsupported _))
#guard (runText tailMemcpyByval "main") matches .ok (.error (.unsupported _))
-- Without `tail`, the copy is readable.
#guard result (runText (tailIntr.replace "tail call" "call") "main") == "4"

/-! ### An exit handler taking `byval` -/

def atexitByval : String := include_str "calls/atexit_byval.ll"
#guard (result (runText atexitByval "main")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"

/-! ### `byval` without `align` (a target-specific alignment) -/

def byvalNoalign : String := include_str "calls/byval_noalign.ll"
#guard (result (runText byvalNoalign "main")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"

/-! ### A callback's `sret`/`writable` argument is the environment's obligation -/

def cbAbi (attr : String) : String := s!"
@g = global i32 7
@c = constant i32 3
declare void @run(ptr)
define void @put(ptr {attr} %p) \{
  store i32 11, ptr %p, align 4
  ret void
}
define i32 @main() \{
  call void @run(ptr @put)
  call void @run(ptr @c)
  %v = load i32, ptr @g
  ret i32 %v
}"
-- The environment's null for the callback's pointer: replaced by fresh writable memory, not UB.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 0, 0, 0]) (cbAbi "sret(i32) align 4") "main") ==
  "7"
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 0, 0, 0])
  (cbAbi "writable dereferenceable(4)") "main") == "7"
-- `@c` escaped (block 2): a pointer into it is read-only, so not passed to a `writable` parameter.
#guard result (runTextAt (envOrc [0, 0, 0, 0, 5, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  (cbAbi "writable dereferenceable(4)") "main") == "7"

/-! ### Copies after an unwind, `musttail` and `dead_on_return` on a declaration -/

def ubGp : String := include_str "calls/ub_gp.ll"
def ubGq : String := include_str "calls/ub_gq.ll"
def ubS : String := include_str "calls/ub_s.ll"
def musttailByval : String := include_str "calls/musttail_byval.ll"
def declDor : String := include_str "calls/decl_dor.ll"
-- A pointer to a copy used after a two-frame unwind into `main`'s pad: the copies are dead (a
-- copy's end is not a free), so the load reads poison, which `main` returns.
#guard (match runText ubGp "main" with | .ok (.ok (.ret (.int 32 .poison))) => true | _ => false)
#guard (match runText ubGq "main" with | .ok (.ok (.ret (.int 32 .poison))) => true | _ => false)
#guard result (runText ubS "main") == "5"
#guard result (runText musttailByval "main") == "8"
-- `dead_on_return` on a declaration: the environment frame poisons the memory.
#guard result (runText declDor "main") == "ub"

/-! ### The argument passes

A call's arguments are checked and read first, every argument (`checkCallArgs`), then the
store-backs' writes are checked (`checkStoreBacks`), then the copies and the store-backs are
written (`makeCopies`). -/

/-- Two `byval` copies of one source: two blocks, each with the source's bytes; the callee's write
to the first does not reach the second. -/
def twoByval (args : String) : String := s!"
define i32 @f(ptr byval(i32) align 4 %a, ptr byval(i32) align 4 %b) \{
  store i32 10, ptr %a, align 4
  %x = load i32, ptr %a, align 4
  %y = load i32, ptr %b, align 4
  %r = add i32 %x, %y
  ret i32 %r
}
define i32 @main() \{
  %p = alloca i32, align 4
  %q = alloca i32, align 4
  store i32 3, ptr %p, align 4
  store i32 4, ptr %q, align 4
  %r = call i32 @f({args})
  %s = load i32, ptr %p, align 4
  %t = add i32 %r, %s
  ret i32 %t
}"
#guard result (runText (twoByval "ptr byval(i32) align 4 %p, ptr byval(i32) align 4 %q") "main") ==
  "17"
#guard result (runText (twoByval "ptr byval(i32) align 4 %p, ptr byval(i32) align 4 %p") "main") ==
  "16"

/-- A `writable` store-back and a `byval` copy of the same bytes, in both argument orders (`order`
puts the `writable` argument first), through `@k`'s parameter `%p` with `@k`'s attributes `attrs`.
The copy holds what the source held before the call whatever the order, and the store-back leaves
memory as the read saw it. -/
def writableByval (order : Bool) (attrs : String) : String :=
  let sig := if order then "ptr writable dereferenceable(4) %w, ptr byval(i32) align 4 %b"
    else "ptr byval(i32) align 4 %b, ptr writable dereferenceable(4) %w"
  let args := if order then "ptr writable dereferenceable(4) %p, ptr byval(i32) align 4 %p"
    else "ptr byval(i32) align 4 %p, ptr writable dereferenceable(4) %p"
  s!"
define i32 @g({sig}) \{
  %v = load i32, ptr %b, align 4
  ret i32 %v
}
define i32 @k(ptr {attrs} %p) \{
  %v = call noundef i32 @g({args})
  ret i32 %v
}
define i32 @main() \{
  %x = alloca i32, align 4
  store i32 5, ptr %x, align 4
  %v = call i32 @k(ptr %x)
  %y = load i32, ptr %x, align 4
  %r = add i32 %v, %y
  ret i32 %r
}"
-- Nothing restricts the accesses: the copy holds 5, memory keeps 5, in both orders.
#guard result (runText (writableByval true "noundef") "main") == "10"
#guard result (runText (writableByval false "noundef") "main") == "10"
-- `@k`'s `writeonly` parameter, not yet written: the copy reads poison (`noundef` on its value is
-- UB) in both orders.
#guard result (runText (writableByval true "writeonly") "main") == "ub"
#guard result (runText (writableByval false "writeonly") "main") == "ub"
-- A `readonly` parameter: the store-back's write is UB in both orders, before any write.
#guard result (runText (writableByval true "readonly") "main") == "ub"
#guard result (runText (writableByval false "readonly") "main") == "ub"

/-- The oracle whose internal choices are all `1`. -/
def sbFirst : Orc := { Orc.zero with int := fun _ => 1 }

-- Through one pointer the store-back and the copy are masked alike, so the order changes nothing.
#guard result (runTextAt sbFirst (writableByval true "noundef") "main") == "10"
#guard result (runTextAt sbFirst (writableByval false "noundef") "main") == "10"
#guard result (runTextAt sbFirst (writableByval true "writeonly") "main") == "ub"
#guard result (runTextAt sbFirst (writableByval false "writeonly") "main") == "ub"

/-- A `writable` store-back and a `byval` copy of the same bytes through two parameters of `@k`
(`order` puts the `writable` argument first): the store-back reads through `@k`'s `writeonly %p`,
not yet written, so it stores the bytes back poison; the copy reads through `%q`, which nothing
restricts. LangRef orders neither before the other, and the copy would hold 5 made first, the
poison stored back made after: `unsupported` (`makeCopies`), in both argument orders and at every
oracle. -/
def writableByvalTwo (order : Bool) : String :=
  let sig := if order then "ptr writable dereferenceable(4) %w, ptr byval(i32) align 4 %b"
    else "ptr byval(i32) align 4 %b, ptr writable dereferenceable(4) %w"
  let args := if order then "ptr writable dereferenceable(4) %p, ptr byval(i32) align 4 %q"
    else "ptr byval(i32) align 4 %q, ptr writable dereferenceable(4) %p"
  s!"
define i32 @use(i32 noundef %x) \{
  ret i32 %x
}
define i32 @g({sig}) \{
  %v = load i32, ptr %b, align 4
  ret i32 %v
}
define i32 @k(ptr writeonly %p, ptr %q) \{
  %v = call noundef i32 @g({args})
  ret i32 %v
}
define i32 @main() \{
  %x = alloca i32, align 4
  store i32 5, ptr %x, align 4
  %v = call i32 @k(ptr %x, ptr %x)
  ret i32 %v
}"

/-- The run is `unsupported` with a message containing `needle`. -/
def unsupWith (needle : String) : Except String (Except Outcome Ret) → Bool
  | .ok (.error (.unsupported why)) => (why.splitOn needle).length > 1
  | _ => false

#guard unsupWith "overlaps" (runText (writableByvalTwo true) "main")
#guard unsupWith "overlaps" (runText (writableByvalTwo false) "main")
#guard unsupWith "overlaps" (runTextAt sbFirst (writableByvalTwo true) "main")
#guard unsupWith "overlaps" (runTextAt sbFirst (writableByvalTwo false) "main")

/-- A call-site `writable` on an intrinsic call: its store-back would write before the intrinsic
reads, `unsupported`. -/
def writableIntrinsic : String := "
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @main() {
  %x = alloca i32, align 4
  call void @llvm.memset.p0.i64(ptr writable dereferenceable(4) %x, i8 0, i64 4, i1 false)
  %v = load i32, ptr %x, align 4
  ret i32 %v
}"
#guard (result (runText writableIntrinsic "main")).startsWith
  "outcome LLVM2Lean.IR.Outcome.unsupported \"call-site writable or byval"
#guard result (runText (writableIntrinsic.replace "writable " "") "main") == "0"

/-! ## `initializes`: the read of an unmarked byte

A read through an `initializes` parameter of a byte not yet stored through it reads poison
(LangRef: "If the byte is loaded, return a poison value"); memory keeps the byte, so a later read
through another pointer sees what it holds. An atomic store of such a byte is UB ("If the byte is
stored with a volatile or atomic write, the behavior is undefined"), and so is an `atomicrmw`, which
always writes (`checkAtomicRmw`); a `cmpxchg` of one is `unsupported` (`checkRmw`: one that fails
only reads it); an atomic load reads poison, as a plain one does. A `memmove` through the parameter
keeps the bytes it wrote. -/
def initsRead : String := "
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @rdP(ptr initializes((0, 4)) %p, ptr %q) {
  store i32 7, ptr %q
  %v = load i32, ptr %p
  store i32 1, ptr %p
  ret i32 %v
}
define i32 @rdQ(ptr initializes((0, 4)) %p, ptr %q) {
  store i32 7, ptr %q
  %v = load i32, ptr %p
  %w = load i32, ptr %q
  store i32 1, ptr %p
  ret i32 %w
}
define i32 @rdQFirst(ptr initializes((0, 4)) %p, ptr %q) {
  store i32 7, ptr %q
  %w = load i32, ptr %q
  store i32 1, ptr %p
  ret i32 %w
}
define i32 @rmw(ptr initializes((0, 4)) %p) {
  %o = atomicrmw add ptr %p, i32 1 seq_cst
  store i32 1, ptr %p
  ret i32 0
}
define i32 @rmwMarked(ptr initializes((0, 4)) %p) {
  store i32 1, ptr %p
  %o = atomicrmw add ptr %p, i32 1 seq_cst
  ret i32 %o
}
define i32 @cas(ptr initializes((0, 4)) %p) {
  %r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst
  store i32 1, ptr %p
  ret i32 0
}
define i32 @casWeak(ptr initializes((0, 4)) %p) {
  %r = cmpxchg weak ptr %p, i32 0, i32 1 seq_cst seq_cst
  store i32 1, ptr %p
  ret i32 0
}
define i32 @casMarked(ptr initializes((0, 4)) %p) {
  store i32 1, ptr %p
  %r = cmpxchg ptr %p, i32 1, i32 5 seq_cst seq_cst
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @st(ptr initializes((0, 4)) %p) {
  store atomic i32 1, ptr %p seq_cst, align 4
  ret i32 0
}
define i32 @stMarked(ptr initializes((0, 4)) %p) {
  store i32 1, ptr %p
  store atomic i32 2, ptr %p seq_cst, align 4
  %v = load i32, ptr %p
  ret i32 %v
}
define i32 @stOther(ptr initializes((0, 4)) %p, ptr %q) {
  store atomic i32 3, ptr %q seq_cst, align 4
  %v = load i32, ptr %q
  store i32 1, ptr %p
  ret i32 %v
}
define i32 @ld(ptr initializes((0, 4)) %p) {
  %v = load atomic i32, ptr %p seq_cst, align 4
  store i32 1, ptr %p
  ret i32 %v
}
define i32 @ldFrozen(ptr initializes((0, 4)) %p) {
  %v = load atomic i32, ptr %p seq_cst, align 4
  %f = freeze i32 %v
  store i32 1, ptr %p
  ret i32 0
}
define i8 @mv(ptr initializes((0, 2)) %p) {
  %s = getelementptr i8, ptr %p, i64 1
  call void @llvm.memmove.p0.p0.i64(ptr %p, ptr %s, i64 3, i1 false)
  %b = getelementptr i8, ptr %p, i64 1
  %v = load i8, ptr %b
  ret i8 %v
}
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main(i32 %k) {
  %a = alloca i32, align 4
  %v = call i32 @rdP(ptr %a, ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @mainQ() {
  %a = alloca i32, align 4
  %v = call i32 @rdQ(ptr %a, ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @mainQFirst() {
  %a = alloca i32, align 4
  %v = call i32 @rdQFirst(ptr %a, ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @mainRmw() {
  %a = alloca i32, align 4
  %v = call i32 @rmw(ptr %a)
  ret i32 %v
}
define i32 @mainRmwMarked() {
  %a = alloca i32, align 4
  %v = call i32 @rmwMarked(ptr %a)
  ret i32 %v
}
define i32 @mainCas() {
  %a = alloca i32, align 4
  %v = call i32 @cas(ptr %a)
  ret i32 %v
}
define i32 @mainCasWeak() {
  %a = alloca i32, align 4
  %v = call i32 @casWeak(ptr %a)
  ret i32 %v
}
define i32 @mainCasMarked() {
  %a = alloca i32, align 4
  %v = call i32 @casMarked(ptr %a)
  ret i32 %v
}
define i32 @mainSt() {
  %a = alloca i32, align 4
  %v = call i32 @st(ptr %a)
  ret i32 %v
}
define i32 @mainStMarked() {
  %a = alloca i32, align 4
  %v = call i32 @stMarked(ptr %a)
  ret i32 %v
}
define i32 @mainStOther() {
  %a = alloca i32, align 4
  %v = call i32 @stOther(ptr %a, ptr %a)
  ret i32 %v
}
define i32 @mainLd() {
  %a = alloca i32, align 4
  %v = call i32 @ld(ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @mainLdFrozen() {
  %a = alloca i32, align 4
  %v = call i32 @ldFrozen(ptr %a)
  ret i32 %v
}
define i32 @mainMv() {
  %a = alloca i32, align 4
  store i32 67305985, ptr %a, align 4
  %v = call i8 @mv(ptr %a)
  %w = zext i8 %v to i32
  %r = call i32 @use(i32 %w)
  ret i32 %r
}"
-- The read through the parameter is poison.
#guard result (runText initsRead "main" [.int 32 (.val 0)]) == "ub"
-- After it, memory keeps the byte: the read through the other pointer sees the stored value
-- (LangRef: the load through the argument returns poison; nothing is written).
#guard result (runText initsRead "mainQ") == "7"
-- Before it, that read sees the stored value.
#guard result (runText initsRead "mainQFirst") == "7"
-- An `atomicrmw` of an unmarked byte is UB: it always writes back (`LangRef c46feed:12805-12807`),
-- an atomic write (`checkAtomicRmw`); of a marked one, defined.
#guard result (runText initsRead "mainRmw") == "ub"
#guard result (runText initsRead "mainRmwMarked") == "1"
-- A `cmpxchg` of an unmarked byte, strong or weak, is `unsupported`: one that fails is only an
-- atomic load of a poison byte (`:12712-12713`), and LangRef does not say how poison compares
-- (`checkRmw`); of a marked one, defined.
#guard (result (runText initsRead "mainCas")).startsWith "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard (result (runText initsRead "mainCasWeak")).startsWith
  "outcome LLVM2Lean.IR.Outcome.unsupported"
#guard result (runText initsRead "mainCasMarked") == "5"
-- An atomic store through the parameter is UB too; through another pointer it is defined.
#guard result (runText initsRead "mainSt") == "ub"
#guard result (runText initsRead "mainStMarked") == "2"
#guard result (runText initsRead "mainStOther") == "3"
-- An atomic load of an unmarked byte reads poison, as a plain one does: not UB itself.
#guard result (runText initsRead "mainLd") == "ub"
#guard result (runText initsRead "mainLdFrozen") == "0"
-- `memmove(p, p + 1, 3)` reads byte 1 unmarked (poison), and writes byte 1 with byte 2's value (3).
#guard result (runText initsRead "mainMv") == "3"

end LLVM2Lean.Tests.IR.Sem.Abi
