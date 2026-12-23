import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec

/-!
# Tests of a declared global's contents (`IR.initModule`)

A global without an initialiser holds the environment's bytes, one answer per byte, read once
when the module is initialised (`envBytes`) and then held in memory like any other byte (docs:
modules and global values, "Global variables"):

* two loads with no store between them agree, and branching on the value is defined;
* a pointer loaded from them has no provenance: an access through it is `unsupported`, UB at
  address 0, and comparing it with null is defined;
* a store, then a load, reads the store;
* at an external call that may write other memory, the block is havocked as any escaped block; a
  declared constant is read-only and keeps its bytes;
* the interpreter reads the contents from the mode's first answers, before the start state
  (`Tests/InterpCli/Oracle.lean`, "Declared globals").
-/

namespace LLVM2Lean.Tests.IR.Sem.Declared

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The module of `src`, checked. -/
def modOf (src : String) : Except String Module := do
  let .ok m := elaborateText src | throw "rejected"
  let .ok () := m.wf | throw "ill-formed"
  return m

/-- How a halted run ended: its result, or its outcome. -/
def verdict : Exec.Halt Event MCfg MEnd → String
  | .done _ (.ok (.ret (.int _ (.val x))), _) => s!"ret {x.toNat}"
  | .done _ (.error (.ub _), _) => "ub"
  | .done _ (.error (.unsupported _), _) => "unsupported"
  | .done _ _ => "other"
  | .outOfFuel .. => "out of fuel"
  | .stuck _ => "stuck"

/-- Run `main` of `src`, unlinked, at the oracle whose environment answers are `env`, then zero. -/
def runMain (src : String) (env : List Nat := []) (fuel : Nat := 100000) : String :=
  match modOf src with
  | .error e => e
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | none => "no main"
    | some f =>
      verdict (Exec.run {} m (Exec.callSetup m f []) (Orc.ofList [] env) (fun () _ _ => ())
        fuel ()).1

/-! ## Two loads agree -/

/-- Two loads of a declared `i32`, compared, then a branch on the comparison. -/
def twoReads : String := "
@counter = external global i32
define i32 @main() {
  %a = load i32, ptr @counter
  %b = load i32, ptr @counter
  %e = icmp eq i32 %a, %b
  br i1 %e, label %same, label %diff
same:
  ret i32 %a
diff:
  ret i32 1000
}
"

-- The zero oracle gives zero bytes; the answers are the bytes, little-endian. No load reads
-- poison, so the branch is defined.
#guard runMain twoReads == "ret 0"
#guard runMain twoReads [7] == "ret 7"
#guard runMain twoReads [1, 2, 0, 0] == "ret 513"
#guard runMain twoReads [258] == "ret 2"

/-! ## A pointer loaded from the contents -/

/-- An access through a pointer loaded from a declared `ptr`. -/
def ptrAccess : String := "
@p = external global ptr
define i32 @main() {
  %q = load ptr, ptr @p
  %v = load i32, ptr %q
  ret i32 %v
}
"

-- Null at the zero oracle: UB. The address `0x1000`: no provenance, `unsupported`.
#guard runMain ptrAccess == "ub"
#guard runMain ptrAccess [0, 16] == "unsupported"

/-- The same pointer compared with null. -/
def ptrCompare : String := "
@p = external global ptr
define i32 @main() {
  %q = load ptr, ptr @p
  %n = icmp eq ptr %q, null
  %r = zext i1 %n to i32
  ret i32 %r
}
"

#guard runMain ptrCompare == "ret 1"
#guard runMain ptrCompare [0, 16] == "ret 0"

/-! ## A store, then a load -/

/-- A store into a declared global, then a load. -/
def storeLoad : String := "
@counter = external global i32
define i32 @main() {
  store i32 42, ptr @counter
  %a = load i32, ptr @counter
  ret i32 %a
}
"

#guard runMain storeLoad [9] == "ret 42"

/-! ## An external call -/

/-- `@counter` and the constant `@k` read before and after a call of `@f`. -/
def aroundCall (attrs : String := "") : String := s!"
@counter = external global i32
@k = external constant i32
declare void @f() {attrs}
define i32 @main() \{
  %a = load i32, ptr @counter
  %c = load i32, ptr @k
  call void @f()
  %b = load i32, ptr @counter
  %d = load i32, ptr @k
  %e = icmp eq i32 %c, %d
  br i1 %e, label %same, label %diff
same:
  %h = mul i32 %b, 100
  %r = add i32 %h, %a
  ret i32 %r
diff:
  ret i32 9999
}
"

-- Answers 0-3 are `@counter`'s bytes, 4-7 `@k`'s. At the call `@counter`, named, has escaped:
-- answers 8-11 are its bytes (`k + 1` writes the data byte `k / 2`: 15 writes 7), then the action
-- `ret`. `@k` is read-only, never havocked.
def callAnswers : List Nat := [3, 0, 0, 0, 5, 0, 0, 0, 15, 0, 0, 0, 0]

#guard runMain (aroundCall) callAnswers == "ret 703"
-- Without the right to write, the same answers are read and take no effect.
#guard runMain (aroundCall "memory(none)") callAnswers == "ret 303"

end LLVM2Lean.Tests.IR.Sem.Declared
