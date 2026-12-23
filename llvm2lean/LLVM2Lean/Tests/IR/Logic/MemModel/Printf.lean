import LLVM2Lean.IR.Spec.MemModel.Printf

/-!
# `printf`'s final memory, reached by `store`s

`format_stores` (`IR/Spec/MemModel/Printf.lean`) relates the memory `Libc.format` reads to the one
it returns by the instance's successful `store`s: the final memory keeps `Mem.Wf` and is within the
rely (`Stores.wf`, `Stores.grel`). On a concrete run, a `%n` conversion writes the count where one
`Op.store` of it would.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Printf

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.Memory

/-- **The memory `printf` sets keeps `Mem.Wf` and moves the global part within the rely.** -/
example {mem mem' : Mem} {fmt : List Char} {args : List Libc.Arg} {bulk : Option Nat}
    {out : Array Char} {accs : List Libc.Acc} (hw : mem.Wf)
    (h : Libc.format mem fmt args bulk = .ok (out, mem', accs)) :
    mem'.Wf ∧ MemInst.GRel (globOf mem) (globOf mem') :=
  ⟨(format_stores h).wf hw, (format_stores h).grel hw⟩

/-- A memory with one frame and one alloca of 8 bytes (block 1). -/
def m1 : Mem := match MemInst.run (Op.alloca 8 8 false 0) Mem.empty.pushFrame with
  | .ok (_, m) => m
  | .error _ => Mem.empty

/-- The pointer to block 1. -/
def p1 : Ptr := ⟨1, 0, []⟩

/-- The first cells of block 1. -/
def cells (m : Mem) : List (Option (Option Byte)) := (List.range 5).map fun o => cellOf m (1, o)

-- `"ab%n"` writes the count 2 into block 1 as an `i32`, as one `store` of it does; the output is
-- `"ab"`.
#guard (match Libc.format m1 "ab%n".toList [(.ptr, .ptr (.val p1))] with
    | .ok (out, m', _) => some (out.toList, cells m')
    | .error _ => none) ==
  (match MemInst.run (Op.store {} (.int 32) (.val p1) (.int 32 (.val 2)) 4) m1 with
    | .ok ((), m') => some ("ab".toList, cells m')
    | .error _ => none)
-- The count is there: the first byte is 2.
#guard (match Libc.format m1 "ab%n".toList [(.ptr, .ptr (.val p1))] with
    | .ok (_, m', _) => (cells m').head? == some (some (some (.ofBits 2)))
    | .error _ => false)

end LLVM2Lean.Tests.IR.Logic.MemModel.Printf
