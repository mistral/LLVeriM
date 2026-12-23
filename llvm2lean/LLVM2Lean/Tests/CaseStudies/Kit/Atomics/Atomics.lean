import LLVM2Lean.IR.Syntax.Ast

/-!
# Kit: the orderings of a module's atomic instructions

`Module.atomicOrds m`: the ordering of every atomic instruction of `m`, in order (both orderings of
a `cmpxchg`). A `#guard` on it pins which fragment of the memory models a module is in: the race
rule's DRF-SC route (`Binding.RuleFrag`) needs every atomic access SC, the guard discipline
(`PSpec.Guarded`) acquiring and releasing updates.
-/

namespace CaseStudies.Kit.Atomics

open LLVM2Lean.IR

/-- The orderings an instruction carries. -/
def instOrds : Inst → List AtomicOrd
  | .load (atomic := some a) .. => [a.ord]
  | .store (atomic := some a) .. => [a.ord]
  | .cmpxchg (success := s) (failure := f) .. => [s, f]
  | .atomicrmw (atomic := a) .. => [a.ord]
  | .fence a => [a.ord]
  | _ => []

/-- The orderings of every atomic instruction of a module. -/
def atomicOrds (m : Module) : List AtomicOrd :=
  m.funcs.toList.flatMap fun fn => fn.blocks.toList.flatMap fun b => b.insts.flatMap instOrds

end CaseStudies.Kit.Atomics
