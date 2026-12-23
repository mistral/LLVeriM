import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# Provenance through integers, stage 1 (docs: pointers, "Resolving a pointer made from an integer")

An `inttoptr` whose integer comes, through integer arithmetic, from `ptrtoint`s resolves to the one
contributor whose block held the address at the cast (`provRes`); an access, a `free`, a memory
intrinsic or a call through it is then checked against that block (`PPtr.resolveR`), and
`getelementptr inbounds` applies its rule there when that block is the only one contributing
(`sole`, `inboundsNoprov`). Each case below comes with a control that flips when the rule it tests
is taken away: an integer that does not come from a `ptrtoint` the slice sees, another address, or
the reading the stage does not decide.

A use that exposure resolves into a stack or heap block is `unsupported` in a module with a
definition that is not `optnone`, LLVM's passes reading the casts as pure (ledger R36, cases `c104`,
`c108`); UB that exposure decides stays UB, except where it came from the resolved block's own
checks (`bounds`). Each defined case is also run with every definition `optnone` (`optnoneAll`),
which keeps exposure's answer.
-/

namespace LLVM2Lean.Tests.IR.Sem.Prov

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- **`src` with every definition `noinline optnone`**: no pass of LLVM's changes such a module,
so exposure's answer into a stack or heap block stands (`Addrs.allOptnone`,
`StG.exposureStands`); as written, with definitions the passes transform, the same use is
`unsupported`, since they read the casts as pure (docs: pointers, "Resolving a pointer made from an
integer"). Each defined answer below is checked on the `optnone` copy, beside the refusal. -/
def optnoneAll (src : String) : String := src.replace " {\n" " noinline optnone {\n"

/-- Parse, elaborate, check and run function `fname` of `src` at the zero oracle. -/
def runText (src fname : String) (args : List Val := []) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt {} m f args with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- The `i32` result of a run, or how it ended. -/
def result (r : Except String (Except Outcome Ret)) : String :=
  match r with
  | .ok (.ok (.ret (.int 32 (.val x)))) => toString x.toInt
  | .ok (.ok (.ret .unit)) => "void"
  | .ok (.ok _) => "other value"
  | .ok (.error (.ub _)) => "ub"
  | .ok (.error (.unsupported _)) => "unsupported"
  | .ok (.error e) => s!"outcome {repr e}"
  | .error e => s!"error: {e}"

/-- `result` of function `f` of `src`. -/
def run (src : String) (f : String := "f") : String := result (runText src f)

/-! ## The round trip; the integer through memory loses the contributor -/

def roundTrip : String := "
define i32 @f() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @g() {
  %p = alloca i32, align 4
  %s = alloca i64, align 8
  store i32 5, ptr %p, align 4
  %i = ptrtoint ptr %p to i64
  store i64 %i, ptr %s, align 8
  %j = load i64, ptr %s, align 8
  %q = inttoptr i64 %j to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @h() {
  %p = alloca i32, align 4
  %s = alloca ptr, align 8
  store i32 5, ptr %p, align 4
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  store ptr %q, ptr %s, align 8
  %r = load ptr, ptr %s, align 8
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
define i32 @k() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %i = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}"

#guard run roundTrip == "unsupported"
#guard run (optnoneAll roundTrip) == "5"
-- Through memory the slice stops, but the `ptrtoint` exposed the block: resolved by exposure (R36).
#guard run roundTrip "g" == "unsupported"
#guard run (optnoneAll roundTrip) "g" == "5"
-- A store of the pointer writes data bytes, which keep no stamp: the exposures before the reloaded
-- pointer's cast are unknown, so its use is `unsupported` (llubi keeps the wildcard through memory
-- and returns 5).
#guard run roundTrip "h" == "unsupported"
-- `ptrtoaddr` exposes nothing: no provenance, UB (R36, `c91`).
#guard run roundTrip "k" == "ub"

/-! ## Rounding: align-up (`std::align`, an `align 16` access on an `align 1` buffer) and pages -/

def rounding : String := "
define i32 @f() {
  %b = alloca [64 x i8], align 1
  %i = ptrtoint ptr %b to i64
  %j = add i64 %i, 15
  %k = and i64 %j, -16
  %q = inttoptr i64 %k to ptr
  store i32 7, ptr %q, align 16
  %v = load i32, ptr %q, align 16
  ret i32 %v
}
define i32 @g() {
  %b = alloca [64 x i8], align 1
  %i = ptrtoint ptr %b to i64
  %j = add i64 %i, 15
  %k = and i64 %j, -16
  %l = or i64 %k, 4
  %q = inttoptr i64 %l to ptr
  store i32 7, ptr %q, align 16
  ret i32 0
}
define i32 @h() {
  %b = alloca [8192 x i8], align 1
  %i = ptrtoint ptr %b to i64
  %j = add i64 %i, 4095
  %k = and i64 %j, -4096
  %q = inttoptr i64 %k to ptr
  store i32 9, ptr %q, align 4096
  %v = load i32, ptr %q, align 4
  ret i32 %v
}"

-- The alignment is the address's (an `align 16` access on an `align 1` block is defined).
#guard run rounding == "unsupported"
#guard run (optnoneAll rounding) == "7"
-- Control: the address is not 16-aligned, UB whatever the block.
#guard run rounding "g" == "ub"
#guard run rounding "h" == "unsupported"
#guard run (optnoneAll rounding) "h" == "9"

/-! ## A tagged pointer (low bits) -/

def tagged : String := "
define i32 @f() {
  %p = alloca i64, align 8
  store i32 3, ptr %p, align 8
  %i = ptrtoint ptr %p to i64
  %t = or i64 %i, 1
  %u = and i64 %t, -2
  %q = inttoptr i64 %u to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @g() {
  %p = alloca i64, align 8
  store i32 3, ptr %p, align 8
  %i = ptrtoint ptr %p to i64
  %t = or i64 %i, 1
  %q = inttoptr i64 %t to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}"

#guard run tagged == "unsupported"
#guard run (optnoneAll tagged) == "3"
-- Control: the tag left in, the address is misaligned.
#guard run tagged "g" == "ub"

/-! ## A call through `inttoptr (ptrtoint @f)` -/

def calls : String := "
define i32 @t() {
  ret i32 11
}
define i32 @f() {
  %i = ptrtoint ptr @t to i64
  %q = inttoptr i64 %i to ptr
  %v = call i32 %q()
  ret i32 %v
}
define i32 @g() {
  %i = ptrtoint ptr @t to i64
  %j = add i64 %i, 1
  %q = inttoptr i64 %j to ptr
  %v = call i32 %q()
  ret i32 %v
}"

#guard run calls == "11"
-- Control: another address, no function there.
#guard run calls "g" == "unsupported"

/-! ## Out of bounds from inside the block; a freed contributor -/

def bounds : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @f() {
  %p = alloca i32, align 4
  %i = ptrtoint ptr %p to i64
  %j = add i64 %i, 2
  %q = inttoptr i64 %j to ptr
  %v = load i32, ptr %q, align 1
  ret i32 %v
}
define i32 @g() {
  %p = alloca i32, align 4
  store i32 4, ptr %p, align 4
  %i = ptrtoint ptr %p to i64
  %j = add i64 %i, 0
  %q = inttoptr i64 %j to ptr
  %v = load i32, ptr %q, align 1
  ret i32 %v
}
define i32 @h() {
  %p = call ptr @malloc(i64 4)
  store i32 6, ptr %p, align 4
  %i = ptrtoint ptr %p to i64
  call void @free(ptr %p)
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @k() {
  %p = call ptr @malloc(i64 4)
  store i32 6, ptr %p, align 4
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  call void @free(ptr %q)
  ret i32 %v
}"

-- Starting inside the block and running past its end: UB.
#guard run bounds == "unsupported"
#guard run (optnoneAll bounds) == "ub"
#guard run bounds "g" == "unsupported"
#guard run (optnoneAll bounds) "g" == "4"
-- A freed contributor: no live block holds the address, UB (R36).
#guard run bounds "h" == "ub"
-- Control: alive, and freed through the resolved pointer.
#guard run bounds "k" == "unsupported"
#guard run (optnoneAll bounds) "k" == "6"

/-! ## Two contributing blocks; a `getelementptr` index from another pointer -/

def two : String := "
define i32 @f() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %b to i64
  %z = sub i64 %j, %j
  %k = add i64 %i, %z
  %q = inttoptr i64 %k to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @g() {
  %a = alloca [8 x i8], align 4
  %b = alloca i32, align 4
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %b to i64
  %z = sub i64 %j, %j
  %k = add i64 %i, %z
  %q = inttoptr i64 %k to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 4
  store i32 2, ptr %r, align 4
  ret i32 0
}
define i32 @h() {
  %a = alloca [8 x i8], align 4
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 4
  store i32 2, ptr %r, align 4
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
define i32 @k() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 8, ptr %b, align 4
  %i = ptrtoint ptr %a to i64
  %j = ptrtoint ptr %b to i64
  %d = sub i64 %j, %i
  %g = getelementptr i8, ptr %a, i64 %d
  %x = ptrtoint ptr %g to i64
  %q = inttoptr i64 %x to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @m() {
  %a = alloca i32, align 4
  store i32 8, ptr %a, align 4
  %g = getelementptr i8, ptr %a, i64 0
  %x = ptrtoint ptr %g to i64
  %q = inttoptr i64 %x to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}"

-- Two blocks contribute (`x - x` counts, the reading is syntactic); the address picks one.
#guard run two == "unsupported"
#guard run (optnoneAll two) == "1"
-- ... but `inbounds` needs the only one: `unsupported`.
#guard run two "g" == "unsupported"
-- Control: one block contributes, `inbounds` applies to it.
#guard run two "h" == "unsupported"
#guard run (optnoneAll two) "h" == "2"
-- A `getelementptr` index from another pointer: the address is `%b`'s, whose address `%j` exposed,
-- so exposure resolves the load to `%b` (ledger row R36), whatever the data flow names.
#guard run two "k" == "unsupported"
#guard run (optnoneAll two) "k" == "8"
#guard run two "m" == "unsupported"
#guard run (optnoneAll two) "m" == "8"

/-! ## Exposure and lifetimes (ledger row R36)

A stack object outside its lifetime is still allocated and holds its address (a load reads poison,
`LangRef c46feed:3830-3832`; llubi: `ret 0` on corpus `prv_lifetime_load`); a returned frame's
object does not (llubi: "Invalid memory access via a pointer with nullary provenance"). -/

def lifetimes : String := "
define i32 @dead() {
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 3, ptr %a, align 4
  %x = ptrtoint ptr %a to i64
  call void @llvm.lifetime.end.p0(ptr %a)
  %r = inttoptr i64 %x to ptr
  %v = load i32, ptr %r, align 4
  ret i32 0
}
define i64 @g() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %i = ptrtoint ptr %a to i64
  ret i64 %i
}
define i32 @popped() {
  %i = call i64 @g()
  %p = inttoptr i64 %i to ptr
  %v = load i32, ptr %p, align 4
  ret i32 1
}
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)"

#guard run lifetimes "dead" == "unsupported"
#guard run (optnoneAll lifetimes) "dead" == "0"
#guard run lifetimes "popped" == "ub"

/-! ## A rooted contributor -/

def rooted : String := "
define i32 @r(ptr noalias %p) {
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @s(ptr %p) {
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @f() {
  %a = alloca i32, align 4
  store i32 12, ptr %a, align 4
  %v = call i32 @r(ptr %a)
  ret i32 %v
}
define i32 @g() {
  %a = alloca i32, align 4
  store i32 12, ptr %a, align 4
  %v = call i32 @s(ptr %a)
  ret i32 %v
}"

-- Based on a `noalias` parameter: its rules would judge the access; `unsupported`.
#guard run rooted == "unsupported"
#guard run rooted "g" == "unsupported"
#guard run (optnoneAll rooted) "g" == "12"

/-! ## `getelementptr inbounds` on the block's boundary -/

def boundary : String := "
define i32 @f() {
  %a = alloca [8 x i8], align 4
  %i = ptrtoint ptr %a to i64
  %e = add i64 %i, 8
  %q = inttoptr i64 %e to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 4
  %x = ptrtoint ptr %r to i64
  ret i32 0
}
define i32 @g() {
  %a = alloca [8 x i8], align 4
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 -4
  %x = ptrtoint ptr %r to i64
  ret i32 0
}
define i32 @h() {
  %a = alloca [8 x i8], align 4
  store i32 13, ptr %a, align 4
  %i = ptrtoint ptr %a to i64
  %e = add i64 %i, 8
  %q = inttoptr i64 %e to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 -8
  %v = load i32, ptr %r, align 4
  ret i32 %v
}
define i32 @k() {
  %a = alloca [8 x i8], align 4
  %i = ptrtoint ptr %a to i64
  %m = add i64 %i, 4
  %q = inttoptr i64 %m to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 8
  %x = ptrtoint ptr %r to i64
  %t = trunc i64 %x to i32
  %z = sub i32 %t, %t
  ret i32 %z
}"

-- At the end, pointing away: an abutting block could host both; `unsupported`.
#guard run boundary == "unsupported"
-- At the base, pointing below it: the same.
#guard run boundary "g" == "unsupported"
-- At the end, back into the block: the rule applies.
#guard run boundary "h" == "unsupported"
#guard run (optnoneAll boundary) "h" == "13"
-- Strictly inside and out of bounds: poison (a `ptrtoint` of poison is poison, so `%z` is too).
#guard run boundary "k" == "other value"

/-! ## A constant expression `inttoptr (add (ptrtoint @g), k)` (`Const.eval`) -/

def constExpr : String := "
@g = global [2 x i32] [i32 1, i32 2], align 4
define i32 @f() {
  %v = load i32, ptr inttoptr (i64 add (i64 ptrtoint (ptr @g to i64), i64 4) to ptr), align 4
  ret i32 %v
}
define i32 @h() {
  %v = load i32, ptr inttoptr (i64 add (i64 ptrtoint (ptr @g to i64), i64 8) to ptr), align 4
  ret i32 %v
}"

-- The contributor `@g` comes from the constant tree: the load reads `@g[1]`.
#guard run constExpr == "2"
-- Control: 8 bytes in is `@g`'s end, outside `[base, base + size)`: `unsupported`.
#guard run constExpr "h" == "unsupported"

/-! ## Exposure where the readings name different blocks (ledger row R36)

LLVM's reading (`PPtr.resolveR`): a use resolves to the live block holding its address whose
address was exposed before the cast; a block of the module that holds it unexposed, or no longer live, makes it UB;
an address no block of the module holds stays `unsupported`. -/

/-- `c90`: an integer from `@A`'s address plus an offset loaded from memory (`@d`) lands in `@B`,
exposed by `ptrtoint` (`expose`) or not; `main` stores 2 through it and reads `@B`. llubi: exit 2;
no pass forwards across the store. -/
def c90 (expose : Bool) (d : Nat := 16) : String := s!"
@A = global [4 x i32] zeroinitializer
@B = global i32 0
@d = global i64 {d}
@sink = global i64 0
define i32 @main() \{
  %bi = {if expose then "ptrtoint" else "ptrtoaddr"} ptr @B to i64
  store i64 %bi, ptr @sink, align 8
  store i32 1, ptr @B, align 4
  %ai = ptrtoint ptr @A to i64
  %d = load i64, ptr @d, align 8
  %qi = add i64 %ai, %d
  %q = inttoptr i64 %qi to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr @B, align 4
  ret i32 %v
}"

-- The zero oracle puts `@B` right after `@A`'s 16 bytes.
#guard result (runText (c90 true) "main") == "2"
-- Control: `@B` never exposed: UB (no provenance).
#guard result (runText (c90 false) "main") == "ub"

/-- `c91`: a store through `inttoptr (ptrtoaddr %a)` (`cast`), then a load of the `alloca`. llubi
(`ptrtoaddr`): UB, nullary provenance; InstCombine and GVN forward the 1 across the store. -/
def c91 (cast : String) : String := s!"
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = {cast} ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}"

#guard result (runText (c91 "ptrtoaddr") "main") == "ub"
-- Control: `ptrtoint` exposes the `alloca`, and the store reaches it.
#guard result (runText (c91 "ptrtoint") "main") == "unsupported"
#guard result (runText (optnoneAll (c91 "ptrtoint")) "main") == "2"

/-- `c95`: a store through `inttoptr (ptrtoaddr %a)`, the `alloca` exposed by `ptrtoint` after the
cast (`late`) or before it. An exposure counts only if made before the cast (`PPtr.stampR`): llubi
reports nullary provenance on the late one (exit 1) and runs the early one to 2; GVN and `-O2` fold
the late one's load to 1 (LLVM 23.1.6). -/
def c95 (late : Bool) : String :=
  let expose := "  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
"
  s!"
@sink = global i64 0
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
{if late then "" else expose}  %q = inttoptr i64 %ai to ptr
{if late then expose else ""}  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}"

#guard result (runText (c95 true) "main") == "ub"
-- Control: exposed before the cast, the store reaches the `alloca`.
#guard result (runText (c95 false) "main") == "unsupported"
#guard result (runText (optnoneAll (c95 false)) "main") == "2"

/-- `c95` in a loop: the `alloca` is exposed after the first cast and before the second, whose
pointer the store goes through. llubi: exit 2; `-O2` returns 2. -/
def c95loop : String := "
@sink = global i64 0
define i32 @main() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ 1, %expose ]
  %q = inttoptr i64 %ai to ptr
  %first = icmp eq i32 %i, 0
  br i1 %first, label %expose, label %use
expose:
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  br label %loop
use:
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}"

#guard result (runText c95loop "main") == "unsupported"
#guard result (runText (optnoneAll c95loop) "main") == "2"

/-- `c96`: `@A` and `@B` both exposed; `%p` is `inttoptr` of `@A`'s address and `%q` a
non-`inbounds` `getelementptr` from it by `@B - @A`. llubi binds a cast to the block its first
access reaches and reports nullary provenance at the access to the other, whichever comes first
(`bFirst`); data flow bases both on `@A` alone (`LangRef c46feed:3862-3871`), so the access through
`%q` is UB there too. The binding is not followed here: the use in `@B`, which does not hold the
cast's address, is `unsupported`. -/
def c96 (bFirst : Bool) : String :=
  let x := "  %x = load i32, ptr %p, align 4
"
  let y := "  %y = load i32, ptr %q, align 4
"
  s!"
@A = global [2 x i32] [i32 5, i32 6]
@B = global i32 7
@sink = global i64 0
define i32 @main() \{
  %ai = ptrtoint ptr @A to i64
  %bi = ptrtoint ptr @B to i64
  store i64 %ai, ptr @sink, align 8
  store i64 %bi, ptr @sink, align 8
  %p = inttoptr i64 %ai to ptr
  %d = sub i64 %bi, %ai
  %q = getelementptr i8, ptr %p, i64 %d
{if bFirst then y ++ x else x ++ y}  %r = add i32 %x, %y
  ret i32 %r
}"

#guard result (runText (c96 false) "main") == "unsupported"
#guard result (runText (c96 true) "main") == "unsupported"
-- Control: a pointer derived from the cast inside `@A`, which holds the cast's address, resolves.
#guard result (runText "
@A = global [2 x i32] [i32 5, i32 6]
@sink = global i64 0
define i32 @main() {
  %ai = ptrtoint ptr @A to i64
  store i64 %ai, ptr @sink, align 8
  %p = inttoptr i64 %ai to ptr
  %q = getelementptr i8, ptr %p, i64 4
  %x = load i32, ptr %p, align 4
  %y = load i32, ptr %q, align 4
  %r = add i32 %x, %y
  ret i32 %r
}" "main") == "11"

/-- A freed block's address, exposed before the `free`: no live block holds it, UB. -/
def freedUse : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %i = ptrtoint ptr %p to i64
  call void @free(ptr %p)
  %q = inttoptr i64 %i to ptr
  store i32 2, ptr %q, align 4
  ret i32 0
}"

#guard result (runText freedUse "main") == "ub"
-- An address no block of the module holds stays `unsupported` (the environment's memory).
#guard result (runText "
define i32 @main() {
  %q = inttoptr i64 4096 to ptr
  store i32 2, ptr %q, align 4
  ret i32 0
}" "main") == "unsupported"

end LLVM2Lean.Tests.IR.Sem.Prov
