import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# End to end: the constructs formerly behind `Elab.Options.pending`

The empty `range(iN 0, 0)`, the `align` bundle of `llvm.assume` (`Intrinsic.assumeAlign`),
`norecurse` and `initializes`, elaborated, checked by `Module.wf` and run at the zero oracle: for
each, defined programs and programs with UB. All run with the default options now (`initializes`
is checked with "based on" roots; `LLVM2Lean/Tests/IR/Sem/BasedOn.lean` has the alias-store case); `runTextP`
checks that `Elab.Options.pending` changes nothing.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pending

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- Parse, elaborate (default options), check and run function `fname` of `src` with `args`. -/
def runText (src fname : String) (args : List Val := []) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt {} m f args with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- `runText` with `Elab.Options.pending` (which no construct needs any more). -/
def runTextP (src fname : String) (args : List Val := []) : Except String (Except Outcome Ret) := do
  let m ← elaborateWith { pending := true } (← parseModule src)
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt {} m f args with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The `i32` result of a run, or a description of how it ended. -/
def result (r : Except String (Except Outcome Ret)) : String :=
  match r with
  | .ok (.ok (.ret (.int 32 (.val x)))) => toString x.toInt
  | .ok (.ok (.ret .unit)) => "void"
  | .ok (.ok _) => "other value"
  | .ok (.error (.ub _)) => "ub"
  | .ok (.error (.unsupported _)) => "unsupported"
  | .ok (.error e) => s!"outcome {repr e}"
  | .error e => s!"error: {e}"

/-! ## `range(iN 0, 0)`: the empty set, so the argument is poison -/

def rangeEmpty : String := "
define i32 @g(i32 range(i32 0, 0) noundef %x) {
  ret i32 0
}
define i32 @h(i32 range(i32 0, 0) %x) {
  %f = freeze i32 %x
  %z = and i32 %f, 0
  ret i32 %z
}
define i32 @ub() {
  %r = call i32 @g(i32 7)
  ret i32 %r
}
define i32 @ok() {
  %r = call i32 @h(i32 7)
  ret i32 %r
}"

-- With `noundef`: UB at the call.
#guard result (runText rangeEmpty "ub") == "ub"
-- Without: the argument is poison, harmless once frozen.
#guard result (runText rangeEmpty "ok") == "0"

/-! ## `"align"` on `llvm.assume`: `%p - sext(%offset)` aligned -/

def assumeAlign : String := "
define i32 @known() {
  %p = inttoptr i64 64 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 16), \"align\"(ptr %p, i64 32, i8 32) ]
  ; not a power of two: the pointer must be all-zero.
  call void @llvm.assume(i1 true) [ \"align\"(ptr null, i32 0) ]
  ret i32 0
}
define i32 @nonPow2Off() {
  ; `%p` is not null, `%p - %offset` is: the readings of \"the pointer value\" differ.
  %p = inttoptr i64 64 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 17, i64 64) ]
  ret i32 0
}
define i32 @nonPow2NullOff() {
  call void @llvm.assume(i1 true) [ \"align\"(ptr null, i32 3, i64 8) ]
  ret i32 0
}
define i32 @nonPow2Both() {
  %p = inttoptr i64 16 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 3, i64 8) ]
  ret i32 0
}
define i32 @readingThenUb() {
  ; the first bundle's refusal waits for the second bundle's UB.
  %p = inttoptr i64 64 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 17, i64 64), \"nonnull\"(ptr null) ]
  ret i32 0
}
define i32 @alignOne() {
  call void @llvm.assume(i1 true) [ \"align\"(ptr poison, i64 1) ]
  ret i32 0
}
define i32 @poisonOffOne() {
  %a = alloca i64, align 16
  call void @llvm.assume(i1 true) [ \"align\"(ptr %a, i64 1, i64 poison) ]
  ret i32 0
}
define i32 @poisonOff() {
  %a = alloca i64, align 16
  call void @llvm.assume(i1 true) [ \"align\"(ptr %a, i64 8, i64 poison) ]
  ret i32 0
}
define i32 @block() {
  %a = alloca i64, align 16
  %b = getelementptr i8, ptr %a, i64 4
  call void @llvm.assume(i1 true) [ \"align\"(ptr %a, i32 16), \"align\"(ptr %b, i32 8, i32 4) ]
  ret i32 0
}
define i32 @sext() {
  %p = inttoptr i64 -8 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 512, i8 -8) ]
  ret i32 0
}
define i32 @misKnown() {
  %p = inttoptr i64 72 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 16) ]
  ret i32 0
}
define i32 @misBlock() {
  %a = alloca i64, align 16
  %b = getelementptr i8, ptr %a, i64 4
  call void @llvm.assume(i1 true) [ \"align\"(ptr %b, i32 16) ]
  ret i32 0
}
define i32 @nonPow2Block() {
  %a = alloca i64
  call void @llvm.assume(i1 true) [ \"align\"(ptr %a, i32 0) ]
  ret i32 0
}
define i32 @zext() {
  %p = inttoptr i64 -8 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr %p, i32 512, i64 248) ]
  ret i32 0
}
define i32 @poisonAlign() {
  call void @llvm.assume(i1 true) [ \"align\"(ptr null, i32 poison) ]
  ret i32 0
}
define i32 @layout() {
  %a = alloca i32, align 4
  call void @llvm.assume(i1 true) [ \"align\"(ptr %a, i32 2048) ]
  ret i32 0
}
define i32 @poisonPtr() {
  call void @llvm.assume(i1 true) [ \"align\"(ptr poison, i32 8) ]
  ret i32 0
}
define i32 @poisonFirst() {
  %p = inttoptr i64 72 to ptr
  call void @llvm.assume(i1 true) [ \"align\"(ptr poison, i32 8), \"align\"(ptr %p, i32 16) ]
  ret i32 0
}
define i32 @nonnullOk() {
  %a = alloca i32
  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr %a) ]
  ret i32 0
}
define i32 @nonnullNull() {
  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr null) ]
  ret i32 0
}
define i32 @nonnullZero() {
  %p = inttoptr i64 0 to ptr
  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr %p) ]
  ret i32 0
}
define i32 @nonnullPoison() {
  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr poison) ]
  ret i32 0
}
define i32 @nonnullAfterPoison() {
  call void @llvm.assume(i1 true) [ \"nonnull\"(ptr poison), \"nonnull\"(ptr null) ]
  ret i32 0
}"

-- Satisfied: a known address, an offset into a 16-aligned block, the sign-extended offset
-- (`0xFFFFFFFFFFFFFFF8 - (-8) = 0`); a non-power-of-two alignment on the null pointer.
#guard result (runText assumeAlign "known") == "0"
#guard result (runText assumeAlign "block") == "0"
#guard result (runText assumeAlign "sext") == "0"
-- Violated: misaligned known address, misaligned offset in a 16-aligned block, a non-power-of-two
-- alignment on a pointer into a block (non-zero under every layout), the offset `248` read as
-- `i64` instead of the sign-extended `i8 -8`.
#guard result (runText assumeAlign "misKnown") == "ub"
#guard result (runText assumeAlign "misBlock") == "ub"
#guard result (runText assumeAlign "nonPow2Block") == "ub"
#guard result (runText assumeAlign "zext") == "ub"
-- A poison operand is UB when some of its values violate the bundle (`LangRef c46feed:5549-5551`):
-- a poison pointer at alignment 8, a poison offset at alignment 8; defined when every value
-- satisfies it: a poison pointer at alignment 1, a poison offset at alignment 1, a poison
-- alignment on the null pointer.
#guard result (runText assumeAlign "poisonAlign") == "0"
#guard result (runText assumeAlign "poisonPtr") == "ub"
#guard result (runText assumeAlign "poisonFirst") == "ub"
#guard result (runText assumeAlign "alignOne") == "0"
#guard result (runText assumeAlign "poisonOffOne") == "0"
#guard result (runText assumeAlign "poisonOff") == "ub"
-- A non-power-of-two alignment: UB when `%p` and `%p - %offset` are both non-null, `unsupported`
-- when exactly one is null (the readings of "the pointer value" differ), after a later bundle's UB.
#guard result (runText assumeAlign "nonPow2Off") == "unsupported"
#guard result (runText assumeAlign "nonPow2NullOff") == "unsupported"
#guard result (runText assumeAlign "nonPow2Both") == "ub"
#guard result (runText assumeAlign "readingThenUb") == "ub"
-- `"nonnull"`: UB at address 0 and on poison.
#guard result (runText assumeAlign "nonnullOk") == "0"
#guard result (runText assumeAlign "nonnullNull") == "ub"
#guard result (runText assumeAlign "nonnullZero") == "ub"
#guard result (runText assumeAlign "nonnullPoison") == "ub"
#guard result (runText assumeAlign "nonnullAfterPoison") == "ub"
-- A 4-aligned block may or may not be 2048-aligned: the layout decides (docs: memory access and
-- addressing operations, "One alignment rule over every layout"). At the zero oracle (bump
-- allocation) it is not: UB.
#guard result (runText assumeAlign "layout") == "ub"

/-! ## `norecurse`: UB on a cycle of the call stack, defined on a cycle that no stack holds -/

def norecurse : String := "
define i32 @self(i32 %n) norecurse {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = call i32 @self(i32 %m)
  ret i32 %r
}
define i32 @even(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 1
s:
  %m = sub i32 %n, 1
  %r = call i32 @odd(i32 %m)
  ret i32 %r
}
define i32 @odd(i32 %n) norecurse {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = tail call i32 @even(i32 %m)
  ret i32 %r
}
define i32 @fact(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 1
s:
  %m = sub i32 %n, 1
  %r = call i32 @fact(i32 %m)
  %p = mul i32 %n, %r
  ret i32 %p
}
define i32 @leaf(i32 %n) norecurse {
  %r = add i32 %n, 1
  ret i32 %r
}
define i32 @top(i32 %n) norecurse {
  %a = call i32 @fact(i32 %n)
  %b = call i32 @leaf(i32 %a)
  %c = call i32 @leaf(i32 %b)
  ret i32 %c
}
define i32 @selfOnce() {
  %r = call i32 @self(i32 0)
  %s = call i32 @self(i32 0)
  ret i32 %r
}
define i32 @selfTwice() {
  %r = call i32 @self(i32 1)
  ret i32 %r
}
define i32 @mutual() {
  %r = call i32 @even(i32 4)
  ret i32 %r
}
define i32 @mutualShallow() {
  %r = call i32 @even(i32 1)
  ret i32 %r
}"

/-- `corpus/llvm-readings/c79-norecurse-nested-inferred.ll`: `main` calls `@f`, which calls the
`norecurse` `@c` through a pointer, and `@c` calls `@f` again. `@f` has no attribute; at `-O2`
FunctionAttrs infers `norecurse` for it (its only callers are `norecurse`), and GlobalOpt then makes
`@G` a local of `@f` (`opt -passes='lto<O2>'`), so the outer activation reads its own 1, not the
inner one's 2. -/
def nestedInferred : String := "
@G = internal global i32 0
define internal i32 @f(ptr %h, i32 %v) noinline {
entry:
  store i32 %v, ptr @G
  %nn = icmp ne ptr %h, null
  br i1 %nn, label %call, label %done
call:
  call void %h()
  br label %done
done:
  %r = load i32, ptr @G
  ret i32 %r
}
define void @c() noinline norecurse {
  %x = call i32 @f(ptr null, i32 2)
  ret void
}
define i32 @main() norecurse {
  %r = call i32 @f(ptr @c, i32 1)
  ret i32 %r
}"

/-- The cycle closed over time of `corpus/llvm-readings/c80-norecurse-over-time.ll`, with `@f`
calling `@g` only when asked, so that no stack re-enters `@g`: `@f` (`norecurse`) calls `@g`, which
calls nothing, and returns; later `main` calls `@g`, which calls `@f`. No stack holds two activations
of any function. GlobalOpt makes `@G` a local of `@f`, and each activation still reads its own store:
llubi exits `1 + 5 = 6` before and after `opt -passes=globalopt`. -/
def overTime : String := "
@G = internal global i32 0
@out = global i32 0
define internal i32 @f(i32 %v, i32 %k) noinline norecurse {
entry:
  store i32 %v, ptr @G
  %t = icmp ne i32 %k, 0
  br i1 %t, label %call, label %done
call:
  call void @g(i32 0)
  br label %done
done:
  %r = load i32, ptr @G
  ret i32 %r
}
define void @g(i32 %k) noinline {
entry:
  %t = icmp ne i32 %k, 0
  br i1 %t, label %call, label %done
call:
  %x = call i32 @f(i32 5, i32 0)
  store i32 %x, ptr @out
  br label %done
done:
  ret void
}
define i32 @main() {
  %a = call i32 @f(i32 1, i32 1)
  call void @g(i32 1)
  %b = load i32, ptr @out
  %s = add i32 %a, %b
  ret i32 %s
}"

/-- The run is UB because it closes a cycle through a `norecurse` function (`enterActive`; LLVM's
reading, docs: readings of LangRef, "norecurse cycles on the call stack"). -/
def norecRefused (r : Except String (Except Outcome Ret)) : Bool :=
  match r with
  | .ok (.error (.ub why)) => (why.splitOn "is on a cycle of the call graph").length > 1
  | _ => false

-- Direct recursion through a `norecurse` function: UB once it re-enters itself (LangRef states no
-- consequence; LLVM 23.1.6 localises its globals, docs: readings of LangRef, "norecurse cycles on
-- the call stack"); called twice in sequence (no cycle on the stack) it is fine.
#guard norecRefused (runText norecurse "selfTwice")
#guard result (runText norecurse "selfOnce") == "0"
-- Mutual recursion `even → odd → even` (`odd` is `norecurse`, through a tail call): UB, even though
-- `even`, the function re-entered, is not `norecurse` (FunctionAttrs makes an internal function
-- whose callers are all `norecurse` `norecurse` itself, `addNoRecurseAttrsTopDown`). One level deep
-- it is fine.
#guard norecRefused (runText norecurse "mutual")
#guard result (runText norecurse "mutualShallow") == "0"
-- Recursion that no `norecurse` function is on (`fact` under the `norecurse` `top`), and a
-- `norecurse` leaf called repeatedly: fine. `5! + 2 = 122`.
#guard result (runText norecurse "top" [.int 32 (.val 5)]) == "122"
-- Through a callback (`c79`): `@f` calls `@c` (`norecurse`), which calls `@f` again. From the
-- outermost `@f` up the stack holds `f → c`, and the cycle `f → c → f` contains `@c`: UB, though `@f`,
-- the function re-entered, is not `norecurse` (as `mutual`). LLVM acts on it: FunctionAttrs makes
-- `@f` `norecurse` and GlobalOpt localises `@G`, so `lto<O2>` changes the exit from 2 to 1.
#guard norecRefused (runText nestedInferred "main")
-- A cycle that no stack holds (`c80`): `@f` (`norecurse`) calls `@g` and returns, then `@g` calls
-- `@f`. Over time the dynamic call graph has the cycle `f → g → f`, where LangRef reads two ways
-- (c46feed:2520-2530: "does not participate in recursion" against a cycle of call edges).
-- GlobalOpt localises `@G`, but activations that never overlap cannot tell the local from the
-- global, and the Attributor reads `norecurse` only against activations live at once: no LLVM
-- 23.1.6 pass can act (llubi exits 6 after `-O2`, `globalopt`, `lto<O2>`, `default<O3>` and
-- `attributor,globalopt`). IPRA and AMDGPU's stack sizing read it as no static cycle, which is
-- stronger than either reading; this test does not follow it. llubi never names
-- `norecurse` (no answer): defined by the structural exception of step 3 (ledger R65; docs: readings
-- of LangRef, "norecurse cycles on the call stack"). Two activations at once on two threads close no
-- cycle, but a read that GlobalOpt's local would answer differently is `unsupported` (step 2,
-- ledger R09; docs: threads and GPU launches, "A global read across overlapping activations"):
-- `LLVM2Lean/Tests/IR/Sem/NorecurseThreads.lean`.
#guard result (runText overTime "main") == "6"

/-! ## `initializes`: a load through the argument of a byte not yet stored through it is poison;
bytes left unwritten at the return become poison -/

def initializes : String := "
define i32 @readFirst(ptr initializes((0, 4)) %p) {
  %v = load i32, ptr %p
  store i32 1, ptr %p
  ret i32 %v
}
define i32 @writeFirst(ptr initializes((0, 4)) %p) {
  store i32 1, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
define void @skip(ptr initializes((0, 4)) %p) {
  ret void
}
define i32 @use(i32 noundef %x) {
  ret i32 %x
}
define i32 @ub() {
  %a = alloca i32
  store i32 7, ptr %a
  %v = call i32 @readFirst(ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @ok() {
  %a = alloca i32
  store i32 7, ptr %a
  %v = call i32 @writeFirst(ptr %a)
  %r = call i32 @use(i32 %v)
  ret i32 %r
}
define i32 @after() {
  %a = alloca i64
  store i64 -1, ptr %a
  call void @skip(ptr %a)
  %q = getelementptr i8, ptr %a, i64 4
  %hi = load i32, ptr %q
  %lo = load i32, ptr %a
  %r = call i32 @use(i32 %hi)
  %f = freeze i32 %lo
  %z = and i32 %f, 0
  %s = add i32 %r, %z
  ret i32 %s
}
define i32 @afterUb() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @skip(ptr %a)
  %v = load i32, ptr %a
  %r = call i32 @use(i32 %v)
  ret i32 %r
}"

-- Read before the first write: poison, so its `noundef` use is UB.
#guard result (runText initializes "ub") == "ub"
#guard result (runTextP initializes "ub") == "ub"
-- Written first: defined.
#guard result (runText initializes "ok") == "1"
-- Left unwritten at the return: poison (LangRef: `undef`); bytes outside the range keep their
-- value (`-1` from the upper half of the `i64`).
#guard result (runText initializes "after") == "-1"
#guard result (runText initializes "afterUb") == "ub"

/-! ## `llvm.ptrmask`, `llvm.load.relative`, `llvm.returnaddress`, `llvm.prefetch`,
`llvm.is.constant` -/

def osIntr : String := "
@tab = private constant [2 x i32] [i32 8, i32 -4]
@u = private unnamed_addr constant i64 7
define i32 @mask() {
  %a = alloca i64, align 16
  store i64 5, ptr %a
  %q = getelementptr i8, ptr %a, i64 3
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %q, i64 -16)
  %v = load i64, ptr %m
  %r = trunc i64 %v to i32
  ret i32 %r
}
define i32 @maskUnnamed() {
  %m = call ptr @llvm.ptrmask.p0.i64(ptr @u, i64 -16)
  ret i32 0
}
define i32 @maskPoison() {
  %m = call ptr @llvm.ptrmask.p0.i64(ptr poison, i64 -16)
  %v = load i32, ptr %m
  ret i32 %v
}
define i32 @relBefore() {
  %p = call ptr @llvm.load.relative.i64(ptr @tab, i64 4)
  %d = ptrtoint ptr %p to i64
  %t = ptrtoint ptr @tab to i64
  %x = sub i64 %t, %d
  %r = trunc i64 %x to i32
  ret i32 %r
}
define i32 @relEnd() {
  %p = call ptr @llvm.load.relative.i64(ptr @tab, i64 0)
  ret i32 0
}
define i32 @relOob() {
  %p = call ptr @llvm.load.relative.i64(ptr @tab, i64 8)
  ret i32 0
}
define i32 @ret() {
  %p = call ptr @llvm.returnaddress(i32 0)
  ret i32 0
}
define i32 @retP0() {
  %p = call ptr @llvm.returnaddress.p0(i32 0)
  ret i32 0
}
define i32 @relMis() {
  %p = call ptr @llvm.load.relative.i64(ptr @tab, i64 2)
  ret i32 0
}
define i32 @relPoison() {
  %p = call ptr @llvm.load.relative.i64(ptr @tab, i64 poison)
  ret i32 0
}
define i32 @relNoprov() {
  %t = ptrtoint ptr @tab to i64
  %q = inttoptr i64 %t to ptr
  %p = call ptr @llvm.load.relative.i64(ptr %q, i64 0)
  ret i32 0
}
define i32 @maskPoisonMask() {
  %a = alloca i64, align 16
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %a, i64 poison)
  store i32 1, ptr %m
  ret i32 0
}
define i32 @maskNoprov() {
  %p = inttoptr i64 4100 to ptr
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 -16)
  %i = ptrtoint ptr %m to i64
  %r = trunc i64 %i to i32
  ret i32 %r
}
define i32 @maskInrange() {
  %m = call ptr @llvm.ptrmask.p0.i64(ptr getelementptr inbounds inrange(-4, 4) (i8, ptr @tab, i64 4), i64 -16)
  ret i32 0
}
define i32 @prefetchBare(ptr %p) {
  call void @llvm.prefetch(ptr %p, i32 0, i32 3, i32 1)
  ret i32 0
}
define i32 @prefetch(ptr %p) {
  call void @llvm.prefetch.p0(ptr poison, i32 0, i32 3, i32 1)
  ret i32 0
}
define i32 @isConst(i32 %x) {
  %a = call i1 @llvm.is.constant.i32(i32 7)
  %b = call i1 @llvm.is.constant.p0(ptr @tab)
  %c = call i1 @llvm.is.constant.i32(i32 %x)
  %a1 = zext i1 %a to i32
  %b1 = zext i1 %b to i32
  %r = shl i32 %a1, 1
  %s = or i32 %r, %b1
  ret i32 %s
}"

-- `ptrmask` clears the low bits and keeps the provenance: the load through it is defined.
#guard result (runText osIntr "mask") == "5"
-- The address of an `unnamed_addr` constant is not the program's: `unsupported`, as `ptrtoint`.
#guard result (runText osIntr "maskUnnamed") == "unsupported"
#guard result (runText osIntr "maskPoison") == "ub"
-- `load.relative`: `%p + sext(load i32 (%p + off))`. From a pointer with provenance the result is
-- the object the entry was computed from, which the semantics does not know: `unsupported`, at the
-- block's end and inside it alike (a load through an address without provenance is itself
-- `unsupported`). A misaligned entry is `unsupported` after the load's UB; a poison offset is UB (a
-- load through poison).
#guard result (runText osIntr "relEnd") == "unsupported"
#guard result (runText osIntr "relBefore") == "unsupported"
#guard result (runText osIntr "relNoprov") == "unsupported"
#guard result (runText osIntr "relPoison") == "ub"
#guard match runText osIntr "relMis" with
  | .ok (.error (.unsupported w)) => (w.splitOn "not 4-aligned").length > 1
  | _ => false
-- `ptrmask` of a poison mask is poison (the store through it is UB); of an address without
-- provenance, the masked address; of a pointer with an `inrange` window, poison: the expansion's
-- `ptrtoint` is poison there (`PPtr.toInt`), and the result is unused here.
#guard result (runText osIntr "maskPoisonMask") == "ub"
#guard result (runText osIntr "maskNoprov") == "4096"
#guard result (runText osIntr "maskInrange") == "0"
-- LLVM's own spelling `llvm.returnaddress.p0` (the intrinsic is overloaded on its result).
#guard result (runText osIntr "retP0") == "unsupported"
-- The bare `llvm.prefetch` is a no-op too; an operand that is not a literal is refused, as LLVM's
-- verifier refuses it.
#guard result (runText osIntr "prefetchBare" [.ptr .poison]) == "0"
#guard (elaborateText (osIntr.replace "call void @llvm.prefetch(ptr %p, i32 0, i32 3, i32 1)"
  "%k = ptrtoint ptr %p to i32\n  call void @llvm.prefetch(ptr %p, i32 %k, i32 3, i32 1)")) matches .error _
-- The load's UB: past the end of `@tab`.
#guard result (runText osIntr "relOob") == "ub"
-- `returnaddress` is the target's: `unsupported` when it runs.
#guard result (runText osIntr "ret") == "unsupported"
-- `prefetch` is dropped (no behaviour, even on a poison address).
#guard result (runText osIntr "prefetch" [.ptr .poison]) == "0"
-- `is.constant`: a literal folds to true, a global's address to false, a local to either (the zero
-- oracle's choice: false).
#guard result (runText osIntr "isConst" [.int 32 (.val 1)]) == "2"
#guard match elaborateText osIntr with
  | .ok m => (m.funcs.find? (·.name == "isConst")).any fun f => f.blocks[0]!.insts.any fun
      | .freeze (.int 1) (.const (.poison _)) => true
      | _ => false
  | .error _ => false
/-- `@isConst` with `%b` the call `call`: its number of `freeze i1 poison` (either answers), or
`none` if the module does not elaborate. -/
def eithers (call : String) : Option Nat :=
  match elaborateText (osIntr.replace "%b = call i1 @llvm.is.constant.p0(ptr @tab)"
      s!"%b = call i1 {call}") with
  | .ok m => (m.funcs.find? (·.name == "isConst")).map fun f =>
      (f.blocks[0]!.insts.filter fun
        | .freeze (.int 1) (.const (.poison _)) => true
        | _ => false).length
  | .error _ => none
-- A cast or `getelementptr` of a global, and an `add` of its address and a literal: false, as
-- LangRef says of a constant expression that refers to a global (`LangRef c46feed:27909-27912`);
-- only the local `%c` is either.
#guard eithers "@llvm.is.constant.i64(i64 ptrtoint (ptr @tab to i64))" == some 1
#guard eithers "@llvm.is.constant.p0(ptr getelementptr (i8, ptr @tab, i64 4))" == some 1
#guard eithers "@llvm.is.constant.i64(i64 add (i64 ptrtoint (ptr @tab to i64), i64 1))" == some 1
#guard result (runText (osIntr.replace "%b = call i1 @llvm.is.constant.p0(ptr @tab)"
  "%b = call i1 @llvm.is.constant.i64(i64 ptrtoint (ptr @tab to i64))") "isConst"
  [.int 32 (.val 1)]) == "2"
-- The difference of two addresses in `@tab`, which constant folding reduces to `i64 4`: either.
#guard eithers "@llvm.is.constant.i64(i64 sub (i64 ptrtoint (ptr getelementptr (i8, ptr @tab, \
  i64 4) to i64), i64 ptrtoint (ptr @tab to i64)))" == some 2

/-- `@isConst` with `%b` the call `call`: its numbers of `freeze i1` answers true, false and either
(`poison`), or the front end's message (`%a` is true and `%c` either in every case). -/
def answers (call : String) : Except String (Nat × Nat × Nat) := do
  let m ← elaborateText (osIntr.replace "%b = call i1 @llvm.is.constant.p0(ptr @tab)"
    s!"%b = call i1 {call}")
  let some f := m.funcs.find? (·.name == "isConst") | throw "no @isConst"
  let n (p : Inst → Bool) : Nat := (f.blocks[0]!.insts.filter p).length
  return (n (fun | .freeze (.int 1) (.const (.int 1 k)) => k == 1 | _ => false),
    n (fun | .freeze (.int 1) (.const (.int 1 k)) => k == 0 | _ => false),
    n (fun | .freeze (.int 1) (.const (.poison _)) => true | _ => false))

/-- `answers`, when the module elaborates. -/
def ans (call : String) : Option (Nat × Nat × Nat) := (answers call).toOption
-- A vector operation that names a global folds to the elements it selects (`manifestConst?`):
-- their answer, never either, where LangRef makes it false if it does not fold
-- (`LangRef c46feed:27909-27912`). `extractelement` of the null lane is true, of `@tab`'s false,
-- out of range or at an `undef` index (poison) true.
#guard ans "@llvm.is.constant.p0(ptr extractelement (<2 x ptr> <ptr @tab, ptr null>, i32 1))" ==
  some (2, 0, 1)
#guard ans "@llvm.is.constant.p0(ptr extractelement (<2 x ptr> <ptr @tab, ptr null>, i32 0))" ==
  some (1, 1, 1)
#guard ans "@llvm.is.constant.p0(ptr extractelement (<2 x ptr> <ptr @tab, ptr null>, i32 2))" ==
  some (2, 0, 1)
#guard ans "@llvm.is.constant.p0(ptr extractelement (<2 x ptr> <ptr @tab, ptr null>, \
  i32 undef))" == some (2, 0, 1)
-- `insertelement` and `shufflevector`: the answer of the vector they make.
#guard ans "@llvm.is.constant.v2p0(<2 x ptr> insertelement (<2 x ptr> <ptr @tab, ptr null>, \
  ptr null, i32 0))" == some (2, 0, 1)
#guard ans "@llvm.is.constant.v2p0(<2 x ptr> insertelement (<2 x ptr> poison, ptr @tab, \
  i32 1))" == some (1, 1, 1)
#guard ans "@llvm.is.constant.v2p0(<2 x ptr> shufflevector (<2 x ptr> <ptr @tab, ptr null>, \
  <2 x ptr> poison, <2 x i32> <i32 1, i32 1>))" == some (2, 0, 1)
#guard ans "@llvm.is.constant.v2p0(<2 x ptr> shufflevector (<2 x ptr> <ptr @tab, ptr null>, \
  <2 x ptr> poison, <2 x i32> <i32 0, i32 1>))" == some (1, 1, 1)
-- The element of a difference of two addresses in `@tab` (either, as the scalar above), through
-- an `extractelement`: its own answer.
#guard ans "@llvm.is.constant.i64(i64 extractelement (<2 x i64> <i64 sub (i64 ptrtoint \
  (ptr getelementptr (i8, ptr @tab, i64 4) to i64), i64 ptrtoint (ptr @tab to i64)), i64 0>, \
  i32 0))" == some (1, 0, 2)
-- An index the front end cannot evaluate: `unsupported`, not either.
#guard match answers "@llvm.is.constant.p0(ptr extractelement (<2 x ptr> <ptr @tab, ptr null>, \
    i32 ptrtoint (ptr @tab to i32)))" with
  | .error e => (e.splitOn "unsupported llvm.is.constant").length > 1
  | .ok _ => false

end LLVM2Lean.Tests.IR.Sem.Pending
