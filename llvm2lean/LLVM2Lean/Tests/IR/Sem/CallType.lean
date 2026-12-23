import LLVM2Lean.Tests.IR.Sem.EndToEnd
import LLVM2Lean.IR.Sem.Harness

/-!
# Calls at a type other than the callee's: the K&R shapes (`FnTy.knrCompatible`)

LangRef `call`: "If the signature of the call does not match the signature of the called function,
the behavior is target-specific. For a significant mismatch, this likely results in undefined
behavior." On the fixed target (x86-64 Linux, SysV psABI) the two shapes Clang emits for a call
through an unprototyped C declaration or function pointer behave as a call at the callee's type; the
elaborator keeps such a direct call direct, at the callee's type (`Frontend/Elab/Func.lean`,
`elabCall`), and the semantics runs such an indirect call at its callee's type (`IR.Call.knrOk`,
`IR.Callee.resolve`), unless the callee is a built-in library function. Every other mismatch, and
every mismatch into a built-in, is `unsupported` (target-specific), after the UB the call decides.
A direct mismatch becomes an indirect call, which reaches the same check.

**Programs.** The shapes are Clang's (Homebrew clang 23.1.5, `--target=x86_64-unknown-linux-gnu
-std=c17 -O0 -S -emit-llvm`): `int g(); g(1, 2)` gives `call i32 (i32, i32, ...) @g(i32 noundef 1,
i32 noundef 2)` against `declare i32 @g(...)`; a call through `void (*)()` gives `call void (...)
%p()`. Within one translation unit Clang retypes a call once it sees the prototyped definition, so
shape 1 (`call void (...) @f()` against `define void @f()`) comes from linking separately compiled
files: the Lean compiler's C output declares `void lean_initialize_runtime_module();` and calls it
(study repro `unprototyped_call.ll`, native exit 0).

The environment's answers (`LLVM2Lean/Tests/IR/Sem/Env.lean`): with no block the callee can reach, an external
call reads its action (`0`: return), then the returned integer's bits, then its poison answer.
-/

namespace LLVM2Lean.Tests.IR.Sem.CallType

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

/-- The run is UB, with a message containing `needle` (the rule that fired). -/
def ubWith (needle : String) : Except String (Except Outcome Ret) → Bool
  | .ok (.error (.ub why)) => (why.splitOn needle).length > 1
  | _ => false

/-- The run is `unsupported`, with a message containing `needle`. -/
def unsupWith (needle : String) : Except String (Except Outcome Ret) → Bool
  | .ok (.error (.unsupported why)) => (why.splitOn needle).length > 1
  | _ => false

/-- The environment returns the `i32` `v`: action `0` (return), its bits, not poison. -/
def returns (v : Nat) : Orc := envOrc [0, v, 0]

/-- The first instruction of block `l` of function `f` of `src`, elaborated (as
`LLVM2Lean/Tests/Frontend/Elab/Basic.lean`'s `block`). -/
def firstInst? (src : String) (f l : Nat) : Option Inst := do
  let m ← (elaborateText src).toOption
  let b ← m.funcs[f]?.bind (·.blocks[l]?)
  b.insts.head?

/-! ## The elaborator: a K&R call stays direct, at the callee's type

The guards of `LLVM2Lean/Tests/Frontend/Elab/Basic.lean` (`knrSrc`), as patched by this change. -/

/-- Shape 1 with two arguments, against a definition. -/
def knrSrc : String := "
define i32 @f(i32 %a, i32 %b) {
  %r = sub i32 %a, %b
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, i32, ...) @f(i32 1, i32 1)
  ret i32 %r
}"

#guard match firstInst? knrSrc 1 0 with
  | some (.call { callee := .defined 0, fty := { params := [.int 32, .int 32], varargs := false, .. },
                  .. }) => true
  | _ => false

#guard result (runText knrSrc "main") == "0"

-- An extra argument: an indirect call through the function's address, UB when run.
#guard match firstInst? (knrSrc.replace "@f(i32 1, i32 1)" "@f(i32 1, i32 1, i32 1)") 1 0 with
  | some (.call { callee := .indirect (.const (.func 0)), fty := { varargs := true, .. }, .. }) =>
    true
  | _ => false

-- Shape 2 keeps the declaration's variadic type, the extra arguments passed as its variadic ones.
#guard match firstInst? "
declare i32 @g(...)
define i32 @main() {
  %r = call i32 (i32, i32, ...) @g(i32 noundef 1, i32 noundef 2)
  ret i32 %r
}" 0 0 with
  | some (.call { callee := .external 0, fty := { params := [], varargs := true, .. }, args, .. }) =>
    args.length == 2
  | _ => false

-- Under `musttail` the call keeps its own type: LLVM's check compares it with the caller's, and
-- `void (...)` is not `void ()` (`Block.musttailOk`).
#guard match elaborateText "
define void @f() {
  ret void
}
define void @g() {
  musttail call void (...) @f()
  ret void
}" with
  | .ok m => !m.check
  | .error _ => true

-- Under another calling convention the call keeps its own type: `fastcc` "requires the prototype
-- of all callees to exactly match the prototype of the function definition" (LangRef `fastcc`). It
-- becomes an indirect call, whose non-C convention the elaborator rejects.
#guard match elaborateText "
define fastcc i32 @k(i32 %x) {
  ret i32 %x
}
define i32 @f() {
  %r = call fastcc i32 (i32, ...) @k(i32 1)
  ret i32 %r
}" with
  | .ok _ => false
  | .error e => (e.splitOn "calling convention cc 8 on a call at a type").length > 1

/-! ## Shape 1: a variadic call type, a non-variadic callee, as many arguments as parameters -/

/-- A call through a variadic call type to a function defined without parameters: native exit 0. -/
def unprototyped : String := "
define void @f() {
  ret void
}
define i32 @main() {
  call void (...) @f()
  ret i32 0
}"

#guard result (runText unprototyped "main") == "0"

/-- `int k(); k(7)` linked against `int k(int x) { return x; }`. -/
def knrDefArg : String := "
define i32 @k(i32 noundef %x) {
  ret i32 %x
}
define i32 @main() {
  %r = call i32 (i32, ...) @k(i32 noundef 7)
  ret i32 %r
}"

#guard result (runText knrDefArg "main") == "7"

/-- The callee may be a non-variadic declaration: the call reaches the environment. -/
def knrDeclArg : String := "
declare i32 @k(i32 noundef)
define i32 @main() {
  %r = call i32 (i32, ...) @k(i32 noundef 7)
  ret i32 %r
}"

#guard result (runTextAt (returns 42) knrDeclArg "main") == "42"

/-! ## Shape 2: an external variadic declaration, the extra arguments its variadic ones -/

/-- `int g(); g(1, 2)`, Clang's IR (`declare i32 @g(...)`): the call reaches the environment. -/
def knrVariadicDecl : String := "
declare i32 @g(...)
define i32 @main() {
  %r = call i32 (i32, i32, ...) @g(i32 noundef 1, i32 noundef 2)
  ret i32 %r
}"

#guard result (runTextAt (returns 42) knrVariadicDecl "main") == "42"

/-- A declared prefix `(i32, ...)`, called at `(i32, i64, ...)`. -/
def knrVariadicPrefix : String := "
declare i32 @q(i32, ...)
define i32 @main() {
  %r = call i32 (i32, i64, ...) @q(i32 1, i64 2)
  ret i32 %r
}"

#guard result (runTextAt (returns 42) knrVariadicPrefix "main") == "42"

/-- Whether `src` is rejected before it runs, with a message containing `needle`. -/
def rejectedWith (needle : String) (src : String) : Bool :=
  match runTextAt (returns 42) src "main" with
  | .error e => (e.splitOn needle).length > 1
  | _ => false

-- A call ill-formed at its own type is not rewritten, so the checker still rejects it: fewer
-- arguments than the call type's fixed parameters, and a fixed argument of another type.
#guard rejectedWith "call has 1 arguments, the callee takes 2"
  (knrVariadicPrefix.replace "@q(i32 1, i64 2)" "@q(i32 1)")
#guard rejectedWith "argument types differ from the callee's parameter types"
  (knrVariadicPrefix.replace "@q(i32 1, i64 2)" "@q(i32 1, i32 2)")

/-- `struct S h(); h();`, Clang's IR for a large struct returned through an unprototyped declaration:
the `sret` pointer becomes a variadic argument of `@h`'s type, still checked against its call-site
attributes. The environment keeps the 24 bytes of `%t` (answers `0`) and returns. -/
def knrSret : String := "
%struct.S = type { i64, i64, i64 }
declare void @h(...)
define i32 @main() {
  %t = alloca %struct.S, align 8
  call void (ptr, ...) @h(ptr dead_on_unwind writable sret(%struct.S) align 8 %t)
  ret i32 0
}"

#guard result (runText knrSret "main") == "0"

-- The call-site `sret(%struct.S)` is checked on the variadic argument: an 8-byte `%t` is not the 24
-- bytes it implies (`ParamAttrs.derefBytes`), UB. Without the check the run would return `0`.
#guard ubWith "violates sret"
  (runText (knrSret.replace "alloca %struct.S, align 8" "alloca i64, align 8") "main")

/-! ## Every other mismatch is `unsupported` -/

-- The return type differs.
#guard unsupWith "mismatched function type"
  (runText (unprototyped.replace "call void (...) @f()" "%u = call i32 (...) @f()") "main")

-- An extra argument in shape 1: not a K&R shape (C17 6.5.2.2p6 makes such a C call UB, but that
-- is C's rule, not the IR's; LangRef leaves the mismatch to the target).
#guard unsupWith "mismatched function type"
  (runText (unprototyped.replace "call void (...) @f()" "call void (...) @f(i32 1)") "main")

#guard unsupWith "mismatched function type"
  (runText (knrDefArg.replace "(i32, ...) @k(i32 noundef 7)" "(i32, ...) @k(i32 noundef 7, i32 8)")
    "main")

-- A parameter type differs.
#guard unsupWith "mismatched function type"
  (runText (knrDefArg.replace "(i32, ...) @k(i32 noundef 7)" "(i64, ...) @k(i64 noundef 7)") "main")

-- A declared parameter of a variadic declaration differs.
#guard unsupWith "mismatched function type"
  (runTextAt (returns 42)
    (knrVariadicPrefix.replace "(i32, i64, ...) @q(i32 1, i64 2)" "(i64, i64, ...) @q(i64 1, i64 2)")
    "main")

-- A non-variadic call of a variadic declaration: the psABI requires `%al` on a call that may reach
-- a variadic function, and a non-variadic call does not set it.
#guard unsupWith "mismatched function type"
  (runTextAt (returns 42)
    (knrVariadicDecl.replace "(i32, i32, ...) @g" "(i32, i32) @g") "main")

-- A non-variadic call at another type of a non-variadic callee (not a K&R shape).
#guard unsupWith "mismatched function type"
  (runText (knrDefArg.replace "call i32 (i32, ...) @k(i32 noundef 7)" "call i32 () @k()") "main")

/-! ## Shape 1 with a vector wider than 128 bits is `unsupported`

LLVM's x86-64 backend passes a vector wider than 128 bits in `%ymm`/`%zmm` only in a non-variadic
call (`CCIfNotVarArg`, `X86CallingConv.td:578-591` at `llvmorg-23.1.3`): a variadic call puts it on
the stack, where the non-variadic callee reads a register (under
`"target-features"="+avx"`, `llc` stores `%ymm0` to the stack before the call and `@f` stores
`%ymm0`, so lane 4 is not `5`). The psABI makes it undefined (`low-level-sys-info.tex:802-804` at
`e1ce0983`), and Clang does not emit it (`isNoProtoCallVariadic`). `FnTy.knrCompatible` excludes it
(`Ty.wideVecArg`). -/

/-- The case: `@f(<8 x i32>, ptr)` called at `(<8 x i32>, ptr, ...)`, `main` reading the
`i32` at byte 16. -/
def knrWideVec : String := "
define void @f(<8 x i32> %v, ptr %p) #0 {
  store <8 x i32> %v, ptr %p
  ret void
}
define i32 @main() #0 {
  %a = alloca <8 x i32>
  call void (<8 x i32>, ptr, ...) @f(<8 x i32> <i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 8>, ptr %a)
  %q = getelementptr inbounds i8, ptr %a, i64 16
  %r = load i32, ptr %q
  ret i32 %r
}
attributes #0 = { \"target-features\"=\"+avx\" }"

#guard unsupWith "mismatched function type" (runText knrWideVec "main")

-- At the callee's own type the program is defined: lane 4 is `5`.
#guard result (runText (knrWideVec.replace "call void (<8 x i32>, ptr, ...) @f" "call void @f")
  "main") == "5"

-- A 128-bit vector stays in `%xmm` either way: shape 1 holds, lane 2 is `3`.
#guard result (runText ((knrWideVec.replace "<8 x i32>" "<4 x i32>").replace
  "<i32 1, i32 2, i32 3, i32 4, i32 5, i32 6, i32 7, i32 8>" "<i32 1, i32 2, i32 3, i32 4>"
  |>.replace "i64 16" "i64 8") "main") == "3"

/-- A wide vector inside a struct argument: the struct is passed as its fields, the `<8 x float>`
one in `%ymm` by a non-variadic call. -/
def knrWideVecField : String := "
define i32 @g({ i32, <8 x float> } %s) {
  %x = extractvalue { i32, <8 x float> } %s, 0
  ret i32 %x
}
define i32 @main() {
  %r = call i32 ({ i32, <8 x float> }, ...) @g({ i32, <8 x float> } { i32 7, <8 x float> zeroinitializer })
  ret i32 %r
}"

#guard unsupWith "mismatched function type" (runText knrWideVecField "main")

#guard result (runText (knrWideVecField.replace "call i32 ({ i32, <8 x float> }, ...) @g"
  "call i32 @g") "main") == "7"

-- The register type of a vector: lanes widened to at least 8 bits and a power of two, counted
-- with structs and arrays (`Ty.wideVecArg`).
#guard (Ty.vec 8 (.int 32)).wideVecArg && (Ty.vec 5 (.int 32)).wideVecArg
  && (Ty.vec 32 (.int 1)).wideVecArg && (Ty.vec 4 (.ptr)).wideVecArg
  && (Ty.vec 16 (.fp .float)).wideVecArg
  && (Ty.struct false [.int 32, .arr 2 (.vec 4 (.int 64))]).wideVecArg
  && (Ty.arr 1 (.struct true [.vec 8 (.fp .float)])).wideVecArg
#guard !(Ty.vec 4 (.int 32)).wideVecArg && !(Ty.vec 3 (.int 32)).wideVecArg
  && !(Ty.vec 16 (.int 1)).wideVecArg && !(Ty.vec 16 (.int 8)).wideVecArg
  && !(Ty.vec 2 (.fp .double)).wideVecArg && !(Ty.vec 2 (.ptr)).wideVecArg
  && !(Ty.struct false [.vec 4 (.fp .float), .vec 2 (.int 64)]).wideVecArg
  && !(Ty.arr 4 (.int 64)).wideVecArg

/-! ## Through a function pointer: the same shapes, at the callee's type

Clang's `-O0` call through a pointer variable: the pointer is stored, loaded and called. The
semantics accepts the two shapes as for a direct call (`IR.Call.knrOk`) and runs the call at its
callee's type, so the extra arguments of shape 2 are the callee's variadic ones. -/

/-- A call through a pointer variable holding `@callee`: `decls`, then `main` storing the pointer,
loading it as `%p` and running `body`. -/
def viaPtr (decls callee body : String) : String := s!"
{decls}
define i32 @main() \{
  %a = alloca ptr
  store ptr @{callee}, ptr %a
  %p = load ptr, ptr %a
{body}
}"

/-- Shape 1, `void (*p)() = f; p();`, Clang's IR `call void (...) %p()`: defined. -/
def knrIndirect : String := viaPtr "define void @f() {\n  ret void\n}" "f"
  "  call void (...) %p()\n  ret i32 0"

#guard result (runText knrIndirect "main") == "0"

/-- Shape 1 with an argument: `int (*p)() = k; p(7)` against `int k(int x) { return x; }`. -/
def knrIndirectArg : String := viaPtr "define i32 @k(i32 noundef %x) {\n  ret i32 %x\n}" "k"
  "  %r = call i32 (i32, ...) %p(i32 noundef 7)\n  ret i32 %r"

#guard result (runText knrIndirectArg "main") == "7"

/-- Shape 2, `int (*p)() = g; p(1, 2)` against `declare i32 @g(...)`: the call reaches the
environment. -/
def knrIndirectVariadic : String := viaPtr "declare i32 @g(...)" "g"
  "  %r = call i32 (i32, i32, ...) %p(i32 noundef 1, i32 noundef 2)\n  ret i32 %r"

#guard result (runTextAt (returns 42) knrIndirectVariadic "main") == "42"

/-- Shape 2 with an `sret` argument, `struct S (*p)() = h; p();`: at the callee's type `(...)` the
`sret` pointer is a variadic argument, checked against its call-site attributes, as for the direct
call (`knrSret`). At the call's own type it would be a declared parameter whose `sret` the callee
lacks, refused (`abiMismatchReads`). -/
def knrIndirectSret : String := viaPtr "%struct.S = type { i64, i64, i64 }\ndeclare void @h(...)" "h"
  "  %t = alloca %struct.S, align 8
  call void (ptr, ...) %p(ptr dead_on_unwind writable sret(%struct.S) align 8 %t)
  ret i32 0"

#guard result (runText knrIndirectSret "main") == "0"

#guard ubWith "violates sret"
  (runText (knrIndirectSret.replace "alloca %struct.S, align 8" "alloca i64, align 8") "main")

-- Every other mismatch is `unsupported` through a pointer: another return type, an extra
-- argument in shape 1, a non-variadic call of a variadic declaration, a vector wider than 128 bits
-- in shape 1.
#guard unsupWith "mismatched function type"
  (runText (knrIndirect.replace "call void (...) %p()" "%u = call i32 (...) %p()") "main")

#guard unsupWith "mismatched function type"
  (runText (knrIndirect.replace "call void (...) %p()" "call void (...) %p(i32 1)") "main")

#guard unsupWith "mismatched function type"
  (runTextAt (returns 42) (knrIndirectVariadic.replace "(i32, i32, ...) %p" "(i32, i32) %p") "main")

#guard unsupWith "mismatched function type"
  (runText (viaPtr "define void @f(<8 x i32> %v) {\n  ret void\n}" "f"
    "  call void (<8 x i32>, ...) %p(<8 x i32> zeroinitializer)\n  ret i32 0") "main")

/-! ## Built-in library functions: every mismatch is `unsupported`

LangRef's library rule (`LangRef c46feed:14373-14377`) reads two ways for a call at another type
than a built-in's (`IR.Decl.builtin?`): a mismatched call is not a recognised library call, so the
target decides it (a K&R shape runs, as into any declaration); or C's UB of the call expression
carries over (C17 6.5.2.2p6: a K&R call of `printf`, whose prototype ends with an ellipsis; p9:
another type; shape 1 depends on the source's C types). No mismatch is UB under both, so each is
`unsupported` (`IR.Code.isBuiltin`). Through a pointer, `int (*p)() = (int (*)())printf;
p("%d\n", 5)`; the direct call at that type becomes an indirect call, refused too. -/

/-- `printf` and the format `"%d\n"`. -/
def printfDecls : String :=
  "@.s = private constant [4 x i8] c\"%d\\0A\\00\"\ndeclare i32 @printf(ptr noundef, ...)"

/-- Shape 2 through a pointer to `printf`. -/
def knrPrintf : String := viaPtr printfDecls "printf"
  "  %r = call i32 (ptr, i32, ...) %p(ptr noundef @.s, i32 noundef 5)\n  ret i32 %r"

#guard unsupWith "built-in library function at another type" (runText knrPrintf "main")
-- The declaration's checks come first: a poison format to `printf`'s `noundef` parameter, with no
-- call-site `noundef`, is UB.
#guard ubWith "noundef"
  (runText (knrPrintf.replace "ptr noundef @.s, i32 noundef 5" "ptr poison, i32 5") "main")

-- At `printf`'s own type the same call runs the built-in, which writes "5\n": 2 bytes.
#guard result (runText (knrPrintf.replace "(ptr, i32, ...) %p" "(ptr, ...) %p") "main") == "2"

/-- Shape 2 directly into `printf`. -/
def knrPrintfDirect : String := s!"{printfDecls}
define i32 @main() \{
  %r = call i32 (ptr, i32, ...) @printf(ptr noundef @.s, i32 noundef 5)
  ret i32 %r
}"

#guard match firstInst? knrPrintfDirect 0 0 with
  | some (.call { callee := .indirect (.const (.extern 0)), fty := { varargs := true, .. }, .. }) =>
    true
  | _ => false

#guard unsupWith "built-in library function at another type" (runText knrPrintfDirect "main")

/-! ## The call-site conditions (`IR.FnTy.knrCallOk`, `IR.Call.knrOk`)

A checked module cannot hold some of them: `musttail` at a type other than the caller's fails
`Block.musttailOk`, and the elaborator takes no address of a non-C function nor makes a non-C
indirect call. The rule is checked on the call itself. -/

/-- `call void (...) %p()`, of a callee `void ()`. -/
def knrCall : Call :=
  { callee := .indirect (.const (.func 0)), fty := { params := [], ret := .void, varargs := true },
    args := [] }

/-- The callee's type `void ()`. -/
def voidFn : FnTy := { params := [], ret := .void }

#guard knrCall.knrOk {} voidFn none
-- Under `musttail`; at another convention, the call's or the callee's; in an `nvptx64` module.
#guard !({ knrCall with tail := .musttail } : Call).knrOk {} voidFn none
#guard !({ knrCall with cc := some 8 } : Call).knrOk {} voidFn none
#guard !knrCall.knrOk {} voidFn (some 8)
#guard !knrCall.knrOk { target := .nvptx } voidFn none
-- Ill formed at its own type, the shape holding (`FnTy.knrCompatible`): shape 1 whose fixed argument
-- has another type than the call type's `i32` parameter, and shape 2 with fewer arguments than the
-- call type's fixed parameters. Each against its well-formed control.
/-- Shape 1 `call void (i32, ...) %p(<ty> 0)` of a callee `void (i32)`. -/
def knrArg (w : Nat) : Call :=
  { knrCall with fty := { params := [.int 32], ret := .void, varargs := true },
                 args := [{ ty := .int w, val := .const (.int w 0) }] }

#guard (FnTy.knrCompatible (knrArg 64).fty { params := [.int 32], ret := .void } 1)
#guard !(knrArg 64).knrOk {} { params := [.int 32], ret := .void } none
#guard (knrArg 32).knrOk {} { params := [.int 32], ret := .void } none

/-- Shape 2 `call void (i32, i32, ...) %p(...)` with `n` `i32` arguments, of a callee
`void (i32, ...)`. -/
def knrFew (n : Nat) : Call :=
  { knrCall with fty := { params := [.int 32, .int 32], ret := .void, varargs := true },
                 args := List.replicate n { ty := .int 32, val := .const (.int 32 1) } }

#guard (FnTy.knrCompatible (knrFew 1).fty { params := [.int 32], ret := .void, varargs := true } 1)
#guard !(knrFew 1).knrOk {} { params := [.int 32], ret := .void, varargs := true } none
#guard (knrFew 2).knrOk {} { params := [.int 32], ret := .void, varargs := true } none

/-! ## K&R shape 1 into a non-variadic built-in is `unsupported`

`size_t (*p)() = strlen; p(s);` with `const char *s`: Clang's `call i64 (ptr, ...) %p(ptr @.t)`
against `declare i64 @strlen(ptr)`. C17 defines it when the call has no prototype and every
promoted argument is compatible with its parameter (6.5.2.2p6, 6.7.6.3p15), source facts the IR
does not carry: refused until such a fact is a named assumption. -/

/-- `strlen` of `"abc"` through a pointer at the K&R type `(ptr, ...)`. -/
def knrStrlen : String := viaPtr
  "@.t = private constant [4 x i8] c\"abc\\00\"\ndeclare i64 @strlen(ptr noundef)" "strlen"
  "  %n = call i64 (ptr, ...) %p(ptr noundef @.t)\n  %r = trunc i64 %n to i32\n  ret i32 %r"

#guard unsupWith "built-in library function at another type" (runText knrStrlen "main")
-- The declaration's `noundef` is checked first: a poison argument, with no call-site `noundef`.
#guard ubWith "noundef" (runText (knrStrlen.replace "(ptr noundef @.t)" "(ptr poison)") "main")
-- At `strlen`'s own type the same call runs the built-in.
#guard result (runText (knrStrlen.replace "(ptr, ...) %p" "(ptr) %p") "main") == "3"
-- Another mismatch into the same built-in (a parameter type differs): refused too.
#guard unsupWith "mismatched function type"
  (runText (knrStrlen.replace "(ptr, ...) %p(ptr noundef @.t)" "(i64, ...) %p(i64 noundef 0)")
    "main")

/-! ## Callees that are not functions

A pointer that designates no function (a block that is not code, a provenance-less address) calls
what LangRef does not say: `unsupported`, after the UB the call site decides (its arguments against
its own attributes, its store-backs' writes). A poison callee is UB, and so is a null one, LLVM
23.1.6's reading (InstCombine makes the call `unreachable`; `corpus/stage0/coverage/icall_null.ll`;
docs: readings of LangRef, "Calls through a null pointer"). -/

/-- A call through `%c`, a pointer `main` makes by `make`, with the arguments `args`. -/
def badCallee (make args : String) : String := s!"
@g = global i32 0
define i32 @main() \{
{make}
  call void %c({args})
  ret i32 0
}"

-- A call into a block that is not code is UB (ledger row R13, llubi's reading).
#guard ubWith "call through a pointer into a block that is not code"
  (runText (badCallee "  %c = getelementptr i8, ptr @g, i64 0" "") "main")
#guard unsupWith "without provenance"
  (runText (badCallee "  %c = inttoptr i64 4096 to ptr" "") "main")
#guard ubWith "call through a null pointer" (runText (badCallee "  %c = inttoptr i64 0 to ptr" "") "main")
#guard ubWith "call through a null pointer"
  (runText (badCallee "  %c = getelementptr i8, ptr null, i64 0" "") "main")
#guard ubWith "call through a null pointer" (runText (badCallee "  %c = select i1 true, ptr null, ptr @g" "") "main")
-- A pointer into the null block past its start designates no function either, and is not null:
-- outside its block, its address may be a function's (llubi would call it): `unsupported`.
#guard unsupWith "outside its block"
  (runText (badCallee "  %c = getelementptr i8, ptr null, i64 8" "") "main")
#guard ubWith "poison" (runText (badCallee "  %c = getelementptr i8, ptr poison, i64 0" "") "main")
-- The check order: a `noundef` poison argument is UB whatever the callee, so the run is UB, not
-- `unsupported`.
#guard ubWith "noundef"
  (runText (badCallee "  %c = inttoptr i64 4096 to ptr" "i32 noundef poison") "main")
#guard ubWith "noundef"
  (runText (badCallee "  %c = inttoptr i64 4096 to ptr" "i32 noundef poison") "main")
-- A type mismatch into a defined function: likewise after the call site's UB.
#guard ubWith "noundef"
  (runText (knrDefArg.replace "call i32 (i32, ...) @k(i32 noundef 7)"
    "call i32 (i64) @k(i64 noundef poison)") "main")
#guard unsupWith "mismatched function type"
  (runText (knrDefArg.replace "call i32 (i32, ...) @k(i32 noundef 7)"
    "call i32 (i64) @k(i64 noundef 7)") "main")

-- A refused call's store-backs are checked first: a `writable` argument through `@k`'s `readonly`
-- parameter is a write the call site makes, UB whatever the callee.
def refusedStoreBack (callee : String) : String := s!"
@g = global i32 0
define void @k(ptr readonly %q) \{
  %c = getelementptr i8, ptr {callee}, i64 0
  call void %c(ptr writable dereferenceable(4) %q)
  ret void
}
define i32 @main() \{
  %x = alloca i32
  call void @k(ptr %x)
  ret i32 0
}"

#guard result (runText (refusedStoreBack "@g") "main") == "ub"
#guard unsupWith "no block of the module holds" (runText ((refusedStoreBack
  "inttoptr (i64 4096 to ptr)").replace "ptr readonly %q" "ptr %q") "main")

/-! ## `returns_twice`: refused after the callee's checks

A call that enters a declaration that may return twice is `unsupported`, after the UB of its
arguments against the declaration's parameter attributes (LangRef `noundef`). -/

def twiceNoundef (arg : String) : String := s!"
declare i32 @save_ctx(ptr noundef) returns_twice
@g = global i32 0
define i32 @main() \{
  %r = call i32 @save_ctx(ptr {arg})
  ret i32 %r
}"

#guard ubWith "noundef" (runText (twiceNoundef "poison") "main")
#guard unsupWith "return twice" (runText (twiceNoundef "@g") "main")

/-! ## An indirect call at a convention other than its callee's is UB

LangRef: "The calling convention of the call must match the calling convention of the target
function, or else the behavior is undefined" (`LangRef c46feed:14311-14312`). The front end takes
no address of a non-C function, so the module is changed after elaboration: `@f` becomes `fastcc`
(8) while the call through `%p` stays C. -/

/-- `knrIndirect`'s module at the call type `void ()`, `@f` (function 0) at convention `cc`. -/
def ccRun (cc : Option CallConv) : Except String (Except Outcome Ret) := do
  let m ← elaborateText
    (knrIndirect.replace "call void (...) %p()" "call void %p()")
  let m := { m with funcs := m.funcs.modify 0 fun f => { f with cc := cc } }
  m.wf
  let some f := m.funcs.findIdx? (·.name == "main") | throw "no main"
  match IR.runAt {} m f [] Orc.zero with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

#guard result (ccRun none) == "0"
#guard ubWith "calling convention" (ccRun (some 8))

/-! ## A broken `returned` and `noreturn`

A `noreturn` definition that returns is UB at its `ret`, before its broken `returned` is judged.
A call site's `noreturn` into a definition whose result breaks `returned` is UB under every reading,
and the caller finds it first: the callee's `returned` is judged in the caller, after its checks of
the result (docs: attributes and operand bundles, "A call's result: one combined check"). -/

def retNoreturn (fnAttr callAttr : String) : String := s!"
define i32 @f(i32 returned %x) {fnAttr} \{
  ret i32 5
}
define i32 @main() \{
  %r = call i32 @f(i32 3) {callAttr}
  ret i32 %r
}"

#guard ubWith "return from a noreturn function" (runText (retNoreturn "noreturn" "") "main")
-- The callee's `returned` is judged in the caller after its checks of the result (`CalleeLate`,
-- `fnResume`): a call-site `noreturn` is UB first (it was `unsupported`), and so is a call-site
-- return attribute the result breaks.
#guard ubWith "a noreturn call returned" (runText (retNoreturn "" "noreturn") "main")
#guard ubWith "call result violates noundef"
  (runText ((retNoreturn "" "").replace "call i32 @f" "call noundef range(i32 0, 4) i32 @f") "main")
#guard ubWith "returned: the result is not the argument" (runText (retNoreturn "" "") "main")
#guard ubWith "returned: the result is not the argument"
  (runText ((retNoreturn "" "").replace "call i32 @f" "call noundef range(i32 0, 8) i32 @f") "main")
-- UB before the callee's other claims, which stay `unsupported`: a `noalias` result into a heap
-- block the callee made, into one the caller made before the call, or into the caller's `alloca`.
def retdNoalias (mk : String) : String := s!"
declare ptr @malloc(i64)
define noalias ptr @f(ptr returned %x) \{
  %y = getelementptr i8, ptr %x, i64 1
  ret ptr %y
}
define i32 @main() \{
  %a = {mk}
  %r = call ptr @f(ptr %a)
  ret i32 0
}"
#guard ubWith "returned: the result is not the argument"
  (runText ((retdNoalias "call ptr @malloc(i64 2)").replace
    "  %y = getelementptr i8, ptr %x, i64 1" "  %y = call ptr @malloc(i64 2)") "main")
#guard ubWith "returned: the result is not the argument"
  (runText (retdNoalias "call ptr @malloc(i64 2)") "main")
#guard ubWith "returned: the result is not the argument"
  (runText (retdNoalias "alloca [2 x i8]") "main")
-- Where the caller is outside the module (the entry function), no call is there for LLVM to
-- rewrite: `unsupported`, as LangRef gives no consequence (`Func.outerWhy?`).
#guard unsupWith "returned: the result is not the argument" (runTextAt Orc.zero "
define i32 @f(i32 returned %x) {
  ret i32 5
}" "f" [.int 32 (.val 3)])
#guard (match runTextAt Orc.zero "
define i32 @f(i32 returned %x) {
  ret i32 %x
}" "f" [.int 32 (.val 3)] with
  | .ok (.ok _) => true
  | _ => false)
-- An `invoke` judges it at its normal edge alike.
#guard ubWith "a noreturn call returned" (runText "
define i32 @f(i32 returned %x) {
  ret i32 5
}
define i32 @main() personality ptr @__gxx_personality_v0 {
  %r = invoke i32 @f(i32 3) noreturn to label %ok unwind label %lp
ok:
  ret i32 %r
lp:
  %e = landingpad { ptr, i32 } cleanup
  ret i32 1
}
declare i32 @__gxx_personality_v0(...)" "main")

/-! ## A call-site `returned` argument (`callResult`, `returnedArgsBad`) -/

/-- `@f` returns 5; the call site marks its argument 3 `returned`, with the call-site return
attributes `ra`. -/
def retSite (ra : String) : String := s!"
define i32 @f(i32 %x) \{
  ret i32 5
}
define i32 @main() \{
  %r = call {ra} i32 @f(i32 returned 3)
  ret i32 %r
}"

-- LangRef gives a broken `returned` no consequence, but LLVM 23.1.6 replaces the call's result by
-- the argument (InstCombine): UB (it was `unsupported`; docs: readings of LangRef, "A result other
-- than the returned argument"), after the result's checks, whose UB comes first.
#guard ubWith "returned: the call's result is not its argument" (runText (retSite "") "main")
#guard ubWith "call result violates noundef" (runText (retSite "noundef range(i32 0, 4)") "main")
#guard ubWith "returned: the call's result is not its argument"
  (runText (retSite "noundef range(i32 0, 8)") "main")
#guard result (runText ((retSite "").replace "ret i32 5" "ret i32 %x") "main") == "3"

/-! ## `noalias` on a definition's result (`CalleeLate`) -/

/-- `@f`, whose result is `noalias`, returns `ret`, called with the call-site return attributes
`ra` and function attributes `fa`. -/
def noaliasRet (ret : String) (ra fa : String := "") : String := s!"
@g = global i32 7
define noalias ptr @f() \{
  ret ptr {ret}
}
define i32 @main() \{
  %p = call {ra} ptr @f() {fa}
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 0, i32 1
  ret i32 %r
}"

-- A non-null result is `unsupported` whatever it points into (`CalleeLate.why?`), a global too,
-- which LLVM reads as a new object all the same (`corpus/llvm-readings/c03-noalias-result.ll`, GVN
-- through `isNoAliasCall`); a null one is defined.
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasRet "@g") "main")
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasRet "getelementptr (i8, ptr @g, i64 2)") "main")
#guard result (runText (noaliasRet "null") "main") == "0"
/-- `@f`, whose result is `noalias`, returns `body`'s pointer `%q`; the caller passes its alloca. -/
def noaliasRetBody (body : String) : String := s!"
declare ptr @malloc(i64)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
declare ptr @llvm.stacksave.p0()
define noalias ptr @f(ptr %a) \{
{body}
  ret ptr %q
}
define i32 @main() \{
  %a = alloca i32
  %p = call ptr @f(ptr %a)
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 0, i32 1
  ret i32 %r
}"
-- A non-null result into an alloca of the running thread's stack: `unsupported`, though LLVM
-- reads it as a new object (`corpus/llvm-readings/c30-noalias-caller-alloca.ll`, BasicAA's two
-- identified objects): the caller's own alloca, at an offset too, and outside its lifetime
-- (`c32-noalias-ended-alloca.ll`).
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasRetBody "  %q = getelementptr i8, ptr %a, i64 0") "main")
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasRetBody "  %q = getelementptr i8, ptr %a, i64 2") "main")
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText ((noaliasRetBody "  %q = getelementptr i8, ptr %a, i64 0").replace
    "  %p = call ptr @f(ptr %a)"
    "  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  %p = call ptr @f(ptr %a)") "main")
-- A heap block the caller made after its own entry, before the call: `unsupported`
-- (`corpus/llvm-readings/c34-noalias-heap-malloc.ll`).
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText ((noaliasRetBody "  %q = getelementptr i8, ptr %a, i64 0").replace
    "  %a = alloca i32" "  %a = call ptr @malloc(i64 4)") "main")
-- So is a new heap block, whose disjointness from what the caller reaches the semantics does not
-- check, the callee's own alloca (its frame popped: a dead block), a `stacksave` token of the
-- caller's frame, and the callee's own `byval` copy, which ends when the call returns.
#guard unsupWith "noalias on a defined function's result"
  (runText (noaliasRetBody "  %q = call ptr @malloc(i64 4)") "main")
#guard unsupWith "noalias on a defined function's result"
  (runText (noaliasRetBody "  %q = alloca i32") "main")
#guard unsupWith "noalias on a defined function's result"
  (runText ((noaliasRetBody "  %q = getelementptr i8, ptr %a, i64 0").replace
    "  %a = alloca i32" "  %a = call ptr @llvm.stacksave.p0()") "main")
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (((noaliasRetBody "  %q = getelementptr i8, ptr %a, i64 0").replace
    "define noalias ptr @f(ptr %a)"
    "define noalias ptr @f(ptr byval(i32) align 4 %a)").replace
    "call ptr @f(ptr %a)" "call ptr @f(ptr byval(i32) align 4 %a)") "main")

/-- A variadic caller passes its `va_list` to `@f`, whose result is `noalias` and points into the
register save area (the tag's field at 16) that `va_start` made in the caller's frame. -/
def noaliasVaArea : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
define noalias ptr @f(ptr %ap) {
  %rsap = getelementptr i8, ptr %ap, i64 16
  %q = load ptr, ptr %rsap, align 8
  ret ptr %q
}
define i32 @v(i32 %n, ...) {
  %ap = alloca [24 x i8], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %p = call ptr @f(ptr %ap)
  call void @llvm.va_end.p0(ptr %ap)
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 0, i32 1
  ret i32 %r
}
define i32 @main() {
  %r = call i32 (i32, ...) @v(i32 1, i32 2)
  ret i32 %r
}"
-- A variable argument area of the caller's frame, the register save area and the overflow area:
-- `unsupported`, as an alloca (`corpus/llvm-readings/c37-noalias-va-area.ll`, GVN).
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText noaliasVaArea "main")
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasVaArea.replace "i64 16" "i64 8") "main")

/-- `@main` makes a heap block and passes it to `@mid`, which passes it to `@f`, whose result is
`noalias`, and `@f` returns it: the block is older than `@mid`'s activation. -/
def noaliasHeapOlder : String := "
declare ptr @malloc(i64)
declare void @free(ptr)
define noalias ptr @f(ptr %a) {
  ret ptr %a
}
define ptr @mid(ptr %x) {
  %p = call ptr @f(ptr %x)
  ret ptr %p
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  %p = call ptr @mid(ptr %m)
  ret i32 1
}"
-- A live heap block made before the caller began: `unsupported`
-- (`corpus/llvm-readings/c33-noalias-heap-loaded.ll`, BasicAA's escape-source rule). Controls: the
-- same call without `noalias` returns, and the block freed before the call is `unsupported` too.
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText noaliasHeapOlder "main")
#guard result (runText (noaliasHeapOlder.replace "define noalias ptr @f" "define ptr @f") "main")
  == "1"
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasHeapOlder.replace "  %p = call ptr @mid(ptr %m)"
    "  call void @free(ptr %m)\n  %p = call ptr @mid(ptr %m)") "main")

/-- `corpus/llvm-readings/c34-noalias-heap-malloc.ll`: `@main` makes a heap block with a `malloc` it
sees, stores it in `@gp` and calls `@f`, whose result is `noalias` and which returns the block,
loaded from `@gp`. The block is newer than `@main`'s activation and older than `@f`'s. -/
def noaliasHeapCaller : String := "
@gp = global ptr null
declare ptr @malloc(i64)
define noalias ptr @f() {
  %r = load ptr, ptr @gp
  ret ptr %r
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @gp
  %p = call ptr @f()
  store i32 1, ptr %m
  store i32 2, ptr %p
  %v = load i32, ptr %m
  ret i32 %v
}"
-- `unsupported` (under `gvn` and at `-O2` `c34` returns the stale `1`). Controls: without
-- `noalias`, `2`; a block `@f` makes itself is `unsupported` too (a fresh block, a listed limit).
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText noaliasHeapCaller "main")
#guard result (runText (noaliasHeapCaller.replace "define noalias ptr @f" "define ptr @f") "main")
  == "2"
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText (noaliasHeapCaller.replace "  %r = load ptr, ptr @gp" "  %r = call ptr @malloc(i64 4)")
    "main")

/-- `@main`'s alloca reaches `@mid` as an argument; `@mid` passes it to `@f`, whose result is
`noalias`, and `@f` returns it. -/
def noaliasOuter : String := "
define noalias ptr @f(ptr %a) {
  ret ptr %a
}
define ptr @mid(ptr %x) {
  %p = call ptr @f(ptr %x)
  ret ptr %p
}
define i32 @main() {
  %a = alloca i32
  %p = call ptr @mid(ptr %a)
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 0, i32 1
  ret i32 %r
}"
-- An alloca of a frame further up: `unsupported` in `@mid`, which sees `@f`'s result
-- (`corpus/llvm-readings/c31-noalias-outer-alloca.ll`, BasicAA's argument rule). Without `noalias`,
-- defined.
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText noaliasOuter "main")
#guard result (runText (noaliasOuter.replace "define noalias ptr" "define ptr") "main") == "1"

/-- `@g` receives `@main`'s alloca as a `byval` copy and passes the copy to `@f`, whose result is
`noalias`, and `@f` returns it: a copy of a pending call, live while `@g` runs. -/
def noaliasByval : String := "
define noalias ptr @f(ptr %a) {
  ret ptr %a
}
define i32 @g(ptr byval(i32) align 4 %x) {
  %p = call ptr @f(ptr %x)
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 0, i32 1
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  ret i32 %r
}"

/-- As `noaliasByval`, `@g` passing its copy to `@mid` as a plain pointer, `@mid` calling `@f`. -/
def noaliasByvalOuter : String := "
define noalias ptr @f(ptr %a) {
  ret ptr %a
}
define i32 @mid(ptr %x) {
  %p = call ptr @f(ptr %x)
  %c = icmp eq ptr %p, null
  %r = select i1 %c, i32 0, i32 1
  ret i32 %r
}
define i32 @g(ptr byval(i32) align 4 %y) {
  %r = call i32 @mid(ptr %y)
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  %r = call i32 @g(ptr byval(i32) align 4 %a)
  ret i32 %r
}"
-- A copy of a pending call of the running thread: `unsupported`
-- (`corpus/llvm-readings/c47-noalias-byval-param.ll`, BasicAA counts a `byval` argument as an
-- identified object), and one further up that reached the caller as a plain argument (`@mid`,
-- `c48-noalias-outer-byval.ll`). Without `noalias`, defined.
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText noaliasByval "main")
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText noaliasByvalOuter "main")
#guard result (runText (noaliasByval.replace "define noalias ptr" "define ptr") "main") == "1"
-- A `noalias` written only at the call site binds as the definition's does: LLVM's `isNoAliasCall`
-- reads either side (`corpus/llvm-readings/c113-noalias-site-only.ll`). On a built-in that makes
-- no new block, such as `strcpy` returning its argument, a non-null result is `unsupported` too; a
-- C library allocator's fresh block is not, and a declaration the environment runs draws null or a
-- fresh block (`Tests/IR/Sem/Env.lean`, `resultIntoGSite`).
#guard unsupWith "noalias on a defined function's result: a non-null result"
  (runText ((noaliasRet "@g" "noalias").replace "define noalias ptr" "define ptr") "main")
#guard result (runText ((noaliasRet "null" "noalias").replace "define noalias ptr" "define ptr")
  "main") == "0"
#guard unsupWith "noalias at a call site of a library function the semantics runs" (runText "
@s = global [2 x i8] c\"a\\00\"
declare ptr @strcpy(ptr, ptr)
define i32 @main() {
  %a = alloca [4 x i8]
  %p = call noalias ptr @strcpy(ptr %a, ptr @s)
  ret i32 0
}" "main")
#guard result (runText "
declare ptr @malloc(i64)
define i32 @main() {
  %p = call noalias ptr @malloc(i64 4)
  ret i32 0
}" "main") == "0"
-- The caller's checks of the result come first: a call-site `noreturn`, a misaligned `align`.
#guard ubWith "a noreturn call returned" (runText (noaliasRet "@g" (fa := "noreturn")) "main")
#guard ubWith "call result violates noundef" (runText (noaliasRet "@g" "noundef align 64") "main")
-- Without `noalias`, defined.
#guard result (runText ((noaliasRet "@g").replace "define noalias ptr" "define ptr") "main") == "1"

/-- **The entry function's `noalias` result**: no defined function is left below it when it returns
(`St.active` empty), so its caller is outside the module and judges nothing; a non-null result is
`unsupported` at its exit (`leave`, `Func.outerWhy?`), after the exit's UB; null is defined. -/
def entryNoalias (ret attrs : String) : String := s!"
@g = global i32 7
define noalias ptr @f() {attrs} \{
  ret ptr {ret}
}"

/-- The run ended with a value. -/
def endsOk : Except String (Except Outcome Ret) → Bool
  | .ok (.ok _) => true
  | _ => false

#guard unsupWith "noalias on a defined function's result" (runText (entryNoalias "@g" "") "f")
#guard endsOk (runText (entryNoalias "null" "") "f")
#guard endsOk (runText ((entryNoalias "@g" "").replace "define noalias ptr" "define ptr") "f")
#guard ubWith "return from a noreturn function" (runText (entryNoalias "@g" "noreturn") "f")

/-! ## The order of the call-site refusals (`Call.refusal?`, `Call.intrinsicRefusal?`,
`Call.intrinsicWriteRefusal?`) -/

-- A call-site `initializes` next to a poison argument to a call-site `noundef` parameter: UB, the
-- poison argument before or after it (`argsRefusal?` waits for every argument's check).
def initsPoison (arg : String) : String := s!"
define void @g(i32 %v, ptr %p) \{
  ret void
}
define i32 @main() \{
  %x = alloca i32
  call void @g(i32 noundef {arg}, ptr initializes((0, 4)) %x)
  ret i32 0
}"

def initsPoisonAfter (arg : String) : String := s!"
define void @g(ptr %p, i32 %v) \{
  ret void
}
define i32 @main() \{
  %x = alloca i32
  call void @g(ptr initializes((0, 4)) %x, i32 noundef {arg})
  ret i32 0
}"

#guard ubWith "noundef" (runText (initsPoison "poison") "main")
#guard unsupWith "initializes" (runText (initsPoison "1") "main")
#guard ubWith "noundef" (runText (initsPoisonAfter "poison") "main")
#guard unsupWith "initializes" (runText (initsPoisonAfter "1") "main")

-- An intrinsic call with a call-site `nofree`: its arguments' UB, then its own run's UB (a
-- `memset` through null), then the refusal.
def nofreeMemset (dst arg : String) : String := s!"
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @main() \{
  %x = alloca i32, align 4
  call void @llvm.memset.p0.i64(ptr {dst}, i8 noundef {arg}, i64 4, i1 false) nofree
  ret i32 0
}"

#guard ubWith "noundef" (runText (nofreeMemset "%x" "poison") "main")
#guard result (runText (nofreeMemset "null" "0") "main") == "ub"
#guard unsupWith "nofree" (runText (nofreeMemset "%x" "0") "main")

-- A `writable` argument of an intrinsic call: its store-back through `@k`'s `readonly` parameter
-- is UB before the refusal (which comes after the intrinsic's run, `CallOrder.lean`).
def writableIntrinsicRO (attr : String) : String := s!"
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define void @k(ptr {attr} %q) \{
  call void @llvm.memset.p0.i64(ptr writable dereferenceable(4) %q, i8 0, i64 4, i1 false)
  ret void
}
define i32 @main() \{
  %x = alloca i32, align 4
  call void @k(ptr %x)
  ret i32 0
}"

#guard result (runText (writableIntrinsicRO "readonly") "main") == "ub"
#guard unsupWith "writable or byval" (runText (writableIntrinsicRO "noundef") "main")

end LLVM2Lean.Tests.IR.Sem.CallType
