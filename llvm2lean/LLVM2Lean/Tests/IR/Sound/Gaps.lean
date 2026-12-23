import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Sound.Main

/-!
# Tests for `LLVM2Lean.IR.Sound.Gaps`: each fact the checker implies is necessary

`Sound/Gaps.lean` derives three facts from `Module.wf` that the step lemmas read: attributes that
imply dereferenceable bytes only on pointers (`derefOnPtrs`), no `range` on an `immarg` argument
(`immArgsPlain`), structure indices of `getelementptr` that read the same signed and unsigned
(`gepSigned`). Each module below breaks exactly one of them. For each:

* the checker rejects it, with the message of the rule that implies the fact (`ParamAttrs.okFor`,
  `Call.shapeOk`'s `immarg` clause, `Ty.gepPathOk` over `Const.fieldIdx?`);
* elaborated without the checker, it breaks that fact and only that one, and its run ends in
  `illFormed`: without the rule, `Module.call_noIll` would be false.

A module without these constructs (`gcd`), and Clang's `-O1` output for `sret`, `byval`,
`dead_on_unwind`, `writable` and `dereferenceable` (`corpus/stage2/ll/struct_abi.O1.ll`), pass the
checker.
-/

namespace LLVM2Lean.Tests.IR.Sound.Gaps

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The checker's verdict on a source: `none` if it accepts the module, else its message. -/
def rejection (src : String) : Option String :=
  match elaborateText src with
  | .ok m => match m.wf with
    | .ok () => none
    | .error e => some e
  | .error e => some s!"elaboration: {e}"

/-- Every instruction of the module. -/
def insts (m : Module) : List Inst :=
  m.funcs.toList.flatMap fun fn => fn.blocks.toList.flatMap (·.insts)

/-- The three facts of `Sound/Gaps.lean` on a module elaborated without the checker:
`(derefOnPtrs, immArgsPlain, gepSigned)`, over its declarations, functions and instructions. -/
def facts (src : String) : Option (Bool × Bool × Bool) :=
  match elaborateText src with
  | .ok m => some
    (m.decls.all Decl.derefOnPtrs && m.funcs.all (·.toDecl.derefOnPtrs) &&
        (insts m).all Inst.derefOnPtrs,
      (insts m).all Inst.immArgsPlain,
      (insts m).all Inst.gepSigned)
  | .error _ => none

/-- The outcome of `@main`'s run on a module elaborated without the checker: the `illFormed`
message, or `"not illFormed"`. -/
def uncheckedRun (src : String) : String :=
  match elaborateText src with
  | .ok m =>
    match m.funcs.findIdx? (·.name == "main") with
    | some f =>
      match runAt {} m f [] with
      | .ret _ (.error (.illFormed w), _) => s!"illFormed: {w}"
      | _ => "not illFormed"
    | none => "no main"
  | .error e => s!"elaboration: {e}"

/-- `dereferenceable` on an `i32` parameter. -/
def deref : String := "
define i32 @f(i32 dereferenceable(4) %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 @f(i32 1)
  ret i32 %r
}
"

/-- A call-site `range` that makes an `immarg` argument poison. -/
def imm : String := "
declare i32 @llvm.abs.i32(i32, i1)
define i32 @main() {
  %r = call i32 @llvm.abs.i32(i32 -5, i1 range(i1 0, 1) true)
  ret i32 %r
}
"

/-- A structure index `i1 1`: field 1 for an unsigned reading, `-1` for the semantics. -/
def gep : String := "
define i32 @main() {
  %a = alloca {i8, i8}
  %p = getelementptr {i8, i8}, ptr %a, i64 0, i1 1
  ret i32 0
}
"

def gcd : String := "
define i32 @gcd(i32 noundef %0, i32 noundef %1) {
  %3 = icmp eq i32 %1, 0
  br i1 %3, label %8, label %4
4:
  %5 = srem i32 %0, %1
  %6 = call i32 @gcd(i32 noundef %1, i32 noundef %5)
  br label %8
8:
  %9 = phi i32 [ %6, %4 ], [ %0, %2 ]
  ret i32 %9
}
"

/-! ## The checker rejects each module, by the rule that implies the fact -/

#guard rejection deref == some "function 0 @f: parameter attributes do not fit the parameter type"
#guard rejection imm == some "function 0 @main: block 0: instruction 0: intrinsic \
  LLVM2Lean.IR.Intrinsic.abs: immediate argument is not a literal"
#guard rejection gep == some "function 0 @main: block 0: instruction 1: ill-formed getelementptr \
  indices (LLVM: invalid getelementptr indices)"

/-! ## Without the checker, each breaks its fact only, and its run is `illFormed` -/

#guard facts deref == some (false, true, true)
#guard facts imm == some (true, false, true)
#guard facts gep == some (true, true, false)

#guard uncheckedRun deref == "illFormed: argument 0: dereferenceable on a non-pointer"
#guard uncheckedRun imm == "illFormed: intrinsic: poison immediate argument"
#guard uncheckedRun gep == "illFormed: gep: negative structure field index"

/-! ## Modules the checker accepts -/

#guard rejection gcd == none
#guard facts gcd == some (true, true, true)

-- Clang `-O1` output with `sret`, `byval`, `dead_on_unwind`, `writable`, `dereferenceable`:
-- accepted, and its run is not `illFormed` (read when this file is elaborated, from the package
-- root).
#eval show IO Unit from do
  let file := "corpus/stage2/ll/struct_abi.O1.ll"
  let src ← IO.FS.readFile file
  if let some e := rejection src then throw (IO.userError s!"{file}: rejected: {e}")
  unless facts src == some (true, true, true) do throw (IO.userError s!"{file}: facts")
  unless uncheckedRun src == "not illFormed" do throw (IO.userError s!"{file}: illFormed")

end LLVM2Lean.Tests.IR.Sound.Gaps
