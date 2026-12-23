import LLVM2Lean.IR.Sem.Inst
import Std.Tactic.Do

/-!
# A `vcgen` proof on a straight-line block

```llvm
%a = and i32 %x, 7
%b = udiv i32 %x, %a        ; UB if %a = 0
%c = icmp ule i32 %b, %x
```

Under the precondition `x &&& 7 ≠ 0` the block has no UB, leaves the memory and the oracle
counters unchanged, and `%c` is `x / (x &&& 7) ≤ x`.
-/

open Std.WP

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Sem.Vcgen
open LLVM2Lean FVM LLVM2Lean.IR
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def blk (x : BitVec 32) : M (Val × Val × Val) := do
  let ρ : Env := #[.int 32 (.val x)]
  let a ← (Inst.bin .and {} 32 (.loc 0) (.const (.int 32 7))).exec ρ
  let ρ := ρ.push a
  let b ← (Inst.bin .udiv {} 32 (.loc 0) (.loc 1)).exec ρ
  let ρ := ρ.push b
  let c ← (Inst.icmp .ule false (.int 32) (.loc 2) (.loc 0)).exec ρ
  return (a, b, c)

theorem blk_spec (x : BitVec 32) (s₀ : St) (h₀ : List Event) (hx : x &&& 7 ≠ 0) :
    ⦃ fun (_ : Orc) (s : St) (h : List Event) => s = s₀ ∧ h = h₀ ⦄ blk x
    ⦃ fun r _ s h => s = s₀ ∧ h = h₀ ∧
        r = (.int 32 (.val (x &&& 7)), .int 32 (.val (x / (x &&& 7))),
             .int 1 (.val (BitVec.ofBool ((x / (x &&& 7)).ule x))));
      ((fun _ _ _ => False), DivPost.total) ⦄ := by
  simp [blk, Inst.exec, icmpVal, Opd.eval]
  vcgen [IBinOp.run]
  all_goals simp_all [IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, PVal.mayBe, IBinOp.eval,
    IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, ICmpPred.eval, ICmpPred.evalBits,
    ICmpPred.bits, PVal.lift2]

end LLVM2Lean.Tests.IR.Sem.Vcgen
