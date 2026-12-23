import LLVM2Lean.Tests.Frontend.Elab.Basic
import LLVM2Lean.Tests.Frontend.Elab.AddrSpace
import LLVM2Lean.IR.Sem.Run

/-!
# Tests of the elaboration of atomics

(docs: memory model and atomic orderings, "Which atomic accesses are modelled")

`load atomic`, `store atomic`, `cmpxchg`, `atomicrmw` and `fence`: what each elaborates to (the
ordering and `syncscope` as data, the default alignment of a read-modify-write), that the checker
accepts the result, and the rejections: LLVM verifier rules (types, sizes, orderings), and the
constructs the semantics answers `unsupported` for (vector and `elementwise` atomics, target
`syncscope`s, the `llvm.maxnum` family of `atomicrmw` operations). Last, `!noalias.addrspace` on
`cmpxchg` and `atomicrmw`: elaborated, checked, and run.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Atomic

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab

/-- The instructions of the entry block of the first function. -/
def insts (s : String) : List Inst := (block (elab! s) 0 0).insts

def wrapA (body : String) : String :=
  "define i32 @f(i32 %a, double %d, ptr %p, ptr %q) {\n" ++ body ++ "\n  ret i32 0\n}\n"

/-! ## Every atomic instruction, elaborated and checked -/

def allSrc := wrapA "
  %l = load atomic i32, ptr %p acquire, align 4
  store atomic i32 %a, ptr %p release, align 4
  %u = load atomic ptr, ptr %q syncscope(\"singlethread\") unordered, align 8
  %c = cmpxchg weak ptr %p, i32 0, i32 1 acq_rel monotonic
  %c2 = cmpxchg volatile ptr %p, ptr null, ptr %q seq_cst seq_cst, align 16
  %r = atomicrmw add ptr %p, i32 1 monotonic
  %x = atomicrmw xchg ptr %q, ptr %p syncscope(\"singlethread\") seq_cst, align 8
  %fa = atomicrmw fadd ptr %p, double %d release
  %w = atomicrmw udec_wrap ptr %p, i32 7 acquire
  fence seq_cst
  fence syncscope(\"singlethread\") acquire"

#guard wfOk allSrc
#guard match insts allSrc with
  | [.load (.int 32) _ 4 false _ (some ⟨.acquire, .system⟩),
     .store (.int 32) _ _ 4 false (some ⟨.release, .system⟩),
     .load .ptr _ 8 false _ (some ⟨.unordered, .singleThread⟩),
     .cmpxchg (.int 32) _ _ _ 4 true false .acqRel .monotonic .system,
     .cmpxchg .ptr _ _ _ 16 false true .seqCst .seqCst .system,
     .atomicrmw .add (.int 32) _ _ 4 false ⟨.monotonic, .system⟩,
     .atomicrmw .xchg .ptr _ _ 8 false ⟨.seqCst, .singleThread⟩,
     .atomicrmw .fadd (.fp .double) _ _ 8 false ⟨.release, .system⟩,
     .atomicrmw .udecWrap (.int 32) _ _ 4 false ⟨.acquire, .system⟩,
     .fence ⟨.seqCst, .system⟩,
     .fence ⟨.acquire, .singleThread⟩] => true
  | _ => false
/- A `cmpxchg` yields `{ t, i1 }`, an `atomicrmw` its operand type, a `fence` nothing. -/
#guard (insts allSrc).map Inst.resultTy ==
  [.int 32, .void, .ptr, .struct false [.int 32, .int 1], .struct false [.ptr, .int 1], .int 32,
   .ptr, .fp .double, .int 32, .void, .void]

/- Every `atomicrmw` operation of the semantics elaborates. -/
#guard ["xchg", "add", "sub", "and", "nand", "or", "xor", "max", "min", "umax", "umin",
    "uinc_wrap", "udec_wrap", "usub_cond", "usub_sat"].all fun op =>
  wfOk (wrapA s!"  %r = atomicrmw {op} ptr %p, i64 3 seq_cst")
#guard ["fadd", "fsub"].all fun op =>
  ["half", "bfloat", "float", "double", "fp128"].all fun t =>
    wfOk (wrapA s!"  %r = atomicrmw {op} ptr %p, {t} 0.0 seq_cst")

/-! ## LLVM's verifier rules -/

-- Types and sizes (`Verifier::checkAtomicMemAccessSize`).
#guard rejects (wrapA "  %x = load atomic i7, ptr %p monotonic, align 1") "power-of-two size"
#guard rejects (wrapA "  %x = load atomic i24, ptr %p monotonic, align 4") "power-of-two size"
#guard rejects (wrapA "  %x = load atomic x86_fp80, ptr %p monotonic, align 16") "power-of-two"
#guard rejects (wrapA "  store atomic { i32 } zeroinitializer, ptr %p monotonic, align 4")
  "integer, pointer, or floating point"
#guard rejects (wrapA "  %x = cmpxchg ptr %p, double 0.0, double 1.0 seq_cst seq_cst")
  "cmpxchg operand must have integer or pointer type"
#guard rejects (wrapA "  %x = cmpxchg ptr %p, i32 0, i64 1 seq_cst seq_cst") "different types"
#guard rejects (wrapA "  %x = atomicrmw add ptr %p, double 1.0 seq_cst") "integer type"
#guard rejects (wrapA "  %x = atomicrmw add ptr %p, ptr null seq_cst") "integer type"
#guard rejects (wrapA "  %x = atomicrmw fadd ptr %p, i32 1 seq_cst") "floating-point type"
#guard rejects (wrapA "  %x = atomicrmw xchg ptr %p, { i32 } zeroinitializer seq_cst")
  "atomicrmw xchg operand"
-- `elementwise` on a scalar is invalid (`LangRef c46feed:4317-4319`; llvm-as: "atomicrmw
-- elementwise operand must be a fixed vector type"), reported before the `unsupported` answer.
#guard rejects (wrapA "  %x = atomicrmw elementwise add ptr %p, i32 1 monotonic")
  "atomicrmw elementwise operand must be a fixed vector type"
#guard rejects (wrapA "  %x = load atomic elementwise i32, ptr %p monotonic, align 4")
  "atomic load elementwise operand must be a fixed vector type"
#guard rejects (wrapA "  store atomic elementwise i32 0, ptr %p monotonic, align 4")
  "atomic store elementwise operand must be a fixed vector type"
#guard Elab.ErrKind.of (errOf (wrapA "  %x = atomicrmw elementwise add ptr %p, i32 1 monotonic")) ==
  .invalid
-- So an unreachable block holding one rejects the module, as llvm-as does; the vector form,
-- `unsupported`, is skipped there (the code never runs).
#guard rejects "
define i32 @main() {
entry:
  ret i32 0
dead:
  %p = alloca i32, align 4
  %v = atomicrmw elementwise add ptr %p, i32 1 monotonic
  ret i32 1
}" "elementwise operand must be a fixed vector type"
#guard wfOk "
define i32 @main() {
entry:
  ret i32 0
dead:
  %p = alloca <2 x i32>, align 8
  %v = atomicrmw elementwise add ptr %p, <2 x i32> zeroinitializer monotonic
  ret i32 1
}"

/-! ## `unsupported` -/

#guard rejects (wrapA "  %x = load atomic <2 x i32>, ptr %p monotonic, align 8")
  "unsupported atomic load of <2 x i32> (vector atomics are out of scope)"
#guard rejects (wrapA "  %x = load atomic elementwise <2 x i32>, ptr %p monotonic, align 8")
  "unsupported atomic load elementwise"
#guard rejects (wrapA "  store atomic elementwise <2 x i32> zeroinitializer, ptr %p release, align 8")
  "unsupported atomic store elementwise"
#guard rejects (wrapA "  %x = atomicrmw elementwise add ptr %p, <2 x i32> zeroinitializer monotonic")
  "unsupported atomicrmw elementwise"
#guard rejects (wrapA "  %x = atomicrmw xchg ptr %p, <2 x i32> zeroinitializer monotonic")
  "vector atomics"
#guard rejects (wrapA "  %x = load atomic i32, ptr %p syncscope(\"agent\") monotonic, align 4")
  "unsupported syncscope(\"agent\")"
#guard rejects (wrapA "  fence syncscope(\"workgroup\") release") "unsupported syncscope"
#guard ["fmax", "fmin", "fmaximum", "fminimum", "fmaximumnum", "fminimumnum"].all fun op =>
  rejects (wrapA s!"  %r = atomicrmw {op} ptr %p, double 1.0 seq_cst")
    s!"unsupported atomicrmw {op}"
-- An invalid type is reported before the `unsupported` operation.
#guard rejects (wrapA "  %r = atomicrmw fmax ptr %p, i32 1 seq_cst") "floating-point type"

/-! ## The checker's atomic rules on hand-made instructions -/

/-- A one-block function `ptr → void` running `i` (whose operands may use level 0, the pointer). -/
def oneInst (i : Inst) : IR.Module :=
  let b : Block := { idom := none, inherit := 0, params := [.ptr], insts := [i], term := .ret none }
  let f : Func := { name := "f", ty := { params := [.ptr], ret := .void }, blocks := #[b] }
  { funcs := #[f] }

#guard (oneInst (.load (.int 32) (.loc 0) 4 false {} (some ⟨.acquire, .system⟩))).check
#guard !(oneInst (.load (.int 32) (.loc 0) 4 false {} (some ⟨.release, .system⟩))).check
#guard !(oneInst (.store (.int 32) (.const (.int 32 0)) (.loc 0) 4 false (some ⟨.acqRel, .system⟩))).check
#guard !(oneInst (.load (.int 12) (.loc 0) 2 false {} (some ⟨.monotonic, .system⟩))).check
#guard !(oneInst (.cmpxchg (.int 32) (.loc 0) (.const (.int 32 0)) (.const (.int 32 1)) 4 false false
  .seqCst .release .system)).check
#guard !(oneInst (.cmpxchg (.int 32) (.loc 0) (.const (.int 32 0)) (.const (.int 32 1)) 4 false false
  .unordered .monotonic .system)).check
#guard !(oneInst (.atomicrmw .add (.int 32) (.loc 0) (.const (.int 32 0)) 4 false
  ⟨.unordered, .system⟩)).check
#guard !(oneInst (.atomicrmw .fadd (.int 32) (.loc 0) (.const (.int 32 0)) 4 false
  ⟨.monotonic, .system⟩)).check
#guard (oneInst (.fence ⟨.acqRel, .system⟩)).check
#guard !(oneInst (.fence ⟨.monotonic, .system⟩)).check

#guard (oneInst (.atomicrmw .add (.int 32) (.loc 0) (.const (.int 32 0)) 4 false
  ⟨.monotonic, .system⟩ ⟨0, [(5, 6)]⟩)).check
#guard !(oneInst (.atomicrmw .add (.int 32) (.loc 0) (.const (.int 32 0)) 4 false
  ⟨.monotonic, .system⟩ ⟨0, [(5, 5)]⟩)).check
#guard !(oneInst (.cmpxchg (.int 32) (.loc 0) (.const (.int 32 0)) (.const (.int 32 1)) 4 false false
  .seqCst .seqCst .system ⟨0, [(5, 5)]⟩)).check

/-! ## `!noalias.addrspace` on `cmpxchg` and `atomicrmw`

LangRef attaches it to both (`LangRef c46feed:9263-9267`, its example an `atomicrmw`,
`:9276-9285`): the ranges elaborate into the instruction's `AccSpace`, as on a load, and an access
to an object of an excluded space is UB (`:9291-9292`). On x86-64 every object is in space 0, so
excluding space 0 makes the access UB, and LangRef's `!{i32 5, i32 6}` leaves it defined. -/

/-- Parse, elaborate, check and run `@f` without arguments. -/
def run (src : String) : Except String (Except Outcome Ret) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == "f") | throw "no function f"
  match runAt {} m f [] with
  | .ret _ (r, _) => return r
  | .div _ => throw "diverges"

/-- An `atomicrmw add 1` on an `i32` holding `6`, with `!noalias.addrspace` `md`: the value read
plus the value after, `6 + 7`. -/
def rmwSrc (md : String) : String :=
  "define i32 @f() {\n  %a = alloca i32, align 4\n  store i32 6, ptr %a, align 4\n" ++
  "  %r = atomicrmw add ptr %a, i32 1 seq_cst, !noalias.addrspace !0\n" ++
  "  %v = load i32, ptr %a, align 4\n  %s = add i32 %r, %v\n  ret i32 %s\n}\n!0 = " ++ md ++ "\n"

/-- A `cmpxchg` of `6` for `9` on an `i32` holding `6`, with `!noalias.addrspace` `md`: the value
after, `9`. -/
def casSrc (md : String) : String :=
  "define i32 @f() {\n  %a = alloca i32, align 4\n  store i32 6, ptr %a, align 4\n" ++
  "  %p = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, !noalias.addrspace !0\n" ++
  "  %v = load i32, ptr %a, align 4\n  ret i32 %v\n}\n!0 = " ++ md ++ "\n"

#guard wfOk (rmwSrc "!{i32 5, i32 6}") && wfOk (casSrc "!{i32 5, i32 6}")
#guard match insts (rmwSrc "!{i32 5, i32 6}") with
  | [_, _, .atomicrmw .add (.int 32) _ _ 4 false ⟨.seqCst, .system⟩ ⟨0, [(5, 6)]⟩, _, _] => true
  | _ => false
#guard match insts (casSrc "!{i32 5, i32 6}") with
  | [_, _, .cmpxchg (.int 32) _ _ _ 4 false false .seqCst .seqCst .system ⟨0, [(5, 6)]⟩, _] => true
  | _ => false
-- Malformed ranges are rejected as on a load (the verifier's `!range` rules).
#guard rejects (rmwSrc "!{}") "malformed !noalias.addrspace"
#guard rejects (casSrc "!{i32 0, i32 0}") "malformed !noalias.addrspace"

#guard AddrSpace.returns (run (rmwSrc "!{i32 5, i32 6}")) 13
#guard AddrSpace.isUB (run (rmwSrc "!{i32 0, i32 1}"))
#guard AddrSpace.returns (run (casSrc "!{i32 5, i32 6}")) 9
#guard AddrSpace.isUB (run (casSrc "!{i32 0, i32 1}"))

-- Under the GPU mode, through a generic pointer to a global of space 1: excluding space 1 is UB,
-- excluding the shared space 3 is defined (the value read, `6`).
def gpuRmw (md : String) : String := AddrSpace.nv ("
@gbl = internal addrspace(1) global i32 6, align 4
define i32 @f() {
  %r = atomicrmw add ptr addrspacecast (ptr addrspace(1) @gbl to ptr), i32 1 monotonic, " ++
  "!noalias.addrspace !0
  ret i32 %r
}
!0 = " ++ md)

#guard AddrSpace.isUB (AddrSpace.run (gpuRmw "!{i32 1, i32 2}"))
#guard AddrSpace.returns (AddrSpace.run (gpuRmw "!{i32 3, i32 4}")) 6

end LLVM2Lean.Tests.Frontend.Elab.Atomic
