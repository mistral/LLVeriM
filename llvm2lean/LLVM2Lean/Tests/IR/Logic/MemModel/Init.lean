import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Spec.MemModel.Init

/-!
# Module initialisation through the lens: `initModule` and `initModuleL`

`initModule_eq` (`IR/Spec/MemModel/Init.lean`) rewrites `initModule` into `initModuleL`, whose
allocations and initialiser writes are `memOp` of the instance's operations. Here: both programs
run on a module with flags (an `unnamed_addr` constant), pointer and `ptrtoint` initialisers, at the
zero oracle, and end in the same memory (the records and every block's first cell); the
`ptrtoint` initialiser has escaped `@g` (constant evaluation's `escape`, `expose_eq`, which neither
`alloc` nor `initGlobal` does); and the equation rewrites a run.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Init

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.Frontend
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def src : String := "
@g = global i32 7, align 4
@c = unnamed_addr constant i32 1, align 4
@pg = global ptr @g, align 8
@p2i = global i64 ptrtoint (ptr @g to i64), align 8
define i32 @main() {
entry:
  ret i32 0
}
"

/-- The module of `src`. -/
def mod? : Option Module := match elaborateText src with
  | .ok m => some m
  | .error _ => none

/-- The memory a program leaves from the empty state at the zero oracle: every record, and every
block's first cell. -/
def after (x : M Unit) : Option (List BlockMeta × List (Option (Option Byte))) :=
  match (x.run Orc.zero { mem := Mem.empty } : T Event (Except Outcome Unit × St)) with
  | .ret _ (.ok (), s) =>
    some (s.mem.blocks.toList, (List.range s.mem.blocks.size).map fun b => cellOf s.mem (b, 0))
  | _ => none

-- Both programs succeed and agree.
#guard (mod?.bind fun m => after (initModule m)).isSome
#guard (mod?.bind fun m => after (initModule m)) == (mod?.bind fun m => after (initModuleL m))
-- `@g` (block 1) escaped during constant evaluation; `@c` (block 2) is `unnamed` (in the final
-- state only: that the flag is given at allocation is `LLVM2Lean/Tests/IR/Sem/InitFlags.lean`'s `oomAt`).
#guard (mod?.bind fun m => after (initModuleL m)).map (fun r => (r.1[1]?.map (·.escaped),
    r.1[2]?.map (·.unnamed))) == some (some true, some true)
-- `@g`'s initialiser is in its first cell.
#guard (mod?.bind fun m => after (initModuleL m)).map (fun r => r.2[1]?) ==
  some (some (some (some (.ofBits 7))))

/-- A run of `initModule` is a run of `initModuleL`. -/
example (m : Module) (o : Orc) (s : St) : (initModule m).run o s = (initModuleL m).run o s := by
  rw [initModule_eq]

end LLVM2Lean.Tests.IR.Logic.MemModel.Init
