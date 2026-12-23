import LLVM2Lean.IR.Syntax.Ast

/-!
# Tests for `LLVM2Lean.IR.Syntax.Ast`: three hand-built modules

The same modules are the positive cases of the checker tests (`LLVM2Lean.Tests.IR.Syntax.Wf`).
-/

namespace LLVM2Lean.Tests.IR.Syntax.Ast
open LLVM2Lean.IR

/-- `iN` literal operand. -/
def lit (w : Nat) (k : Nat) : Opd := .const (.int w (BitVec.ofNat w k))

/-! ## 1. Loop: `sum(n) = 0 + 1 + … + (n-1)`

```
bb0(n):                         br bb1(0, 0)
bb1[n](i, acc):                 %c = icmp ult i, n ; br %c, bb2, bb3
bb2[n, i, acc, c]:              %i' = add nsw i, 1 ; %a' = add acc, i ; br bb1(%i', %a')
bb3[n, i, acc, c]:              ret acc
```
Levels: `n = 0`, `i = 1`, `acc = 2`, `c = 3`, `i' = 4`, `a' = 5`. `n` is read in `bb1`/`bb2`
from the dominator scope, never threaded through the back edge. -/
def sumF : Func :=
  { name := "sum", ty := { params := [.int 32], ret := .int 32 }
    blocks := #[
      { idom := none, inherit := 0, params := [.int 32], insts := []
        term := .br ⟨1, [lit 32 0, lit 32 0]⟩ },
      { idom := some 0, inherit := 1, params := [.int 32, .int 32]
        insts := [.icmp .ult false (.int 32) (.loc 1) (.loc 0)]
        term := .condBr (.loc 3) ⟨2, []⟩ ⟨3, []⟩ },
      { idom := some 1, inherit := 4, params := []
        insts := [.bin .add { nsw := true } 32 (.loc 1) (lit 32 1),
                  .bin .add {} 32 (.loc 2) (.loc 1)]
        term := .br ⟨1, [.loc 4, .loc 5]⟩ },
      { idom := some 1, inherit := 4, params := [], insts := [], term := .ret (some (.loc 2)) }] }

def sumM : Module := { funcs := #[sumF] }

#guard sumM.funcs.size = 1
#guard sumF.blocks.size = 4
#guard (sumF.blocks[2]!.insts.map Inst.resultTy) = [.int 32, .int 32]
#guard (sumF.blocks[1]!.insts.map Inst.resultTy) = [.int 1]
#eval sumF.blocks[2]!.term

/-! ## 2. Diamond with a join

```
bb0(c, a, b):         br c, bb1, bb2
bb1[c, a, b]:         %x = add a, 1 ; br bb3(%x)
bb2[c, a, b]:         %y = sub b, 1 ; br bb3(%y)
bb3[c, a, b](r):      %s = select c, r, a ; ret %s
```
`bb3`'s immediate dominator is `bb0`, not either arm: it inherits only `c, a, b`; the arm results
arrive as the phi `r`. -/
def diamondF : Func :=
  { name := "diamond", ty := { params := [.int 1, .int 32, .int 32], ret := .int 32 }
    blocks := #[
      { idom := none, inherit := 0, params := [.int 1, .int 32, .int 32], insts := []
        term := .condBr (.loc 0) ⟨1, []⟩ ⟨2, []⟩ },
      { idom := some 0, inherit := 3, params := []
        insts := [.bin .add {} 32 (.loc 1) (lit 32 1)]
        term := .br ⟨3, [.loc 3]⟩ },
      { idom := some 0, inherit := 3, params := []
        insts := [.bin .sub {} 32 (.loc 2) (lit 32 1)]
        term := .br ⟨3, [.loc 3]⟩ },
      { idom := some 0, inherit := 3, params := [.int 32]
        insts := [.select (.int 1) (.int 32) (.loc 0) (.loc 3) (.loc 1)]
        term := .ret (some (.loc 4)) }] }

def diamondM : Module := { funcs := #[diamondF] }

#guard diamondF.blocks[3]!.inherit = 3
#guard (diamondF.blocks.toList.map (·.idom)) = [none, some 0, some 0, some 0]
#eval diamondF.blocks[3]!.insts

/-! ## 3. `invoke` and a landing pad

```
declare i32 @may_throw(i32)
declare i32 @__gxx_personality_v0(...)

define i32 @guarded(i32 %x) personality ptr @__gxx_personality_v0 {
bb0(x):                   invoke @may_throw(x) to bb1(%r) unwind bb2()
bb1[x](r):                ret r
bb2[x](lp : {ptr, i32}):  landingpad cleanup ; resume lp
}
```
The call result `%r` is level `1` on the normal edge only (the scope of `bb0` extended by the
result); the landing pad receives the payload as its first parameter. -/
def payloadTy : Ty := Ty.lpad

def mayThrow : Decl := { name := "may_throw", ty := { params := [.int 32], ret := .int 32 } }

def personality : Decl :=
  { name := "__gxx_personality_v0", ty := { params := [], ret := .int 32, varargs := true }
    attrs := { nounwind := true } }

def guardedF : Func :=
  { name := "guarded", ty := { params := [.int 32], ret := .int 32 }
    personality := some (.extern 1)
    blocks := #[
      { idom := none, inherit := 0, params := [.int 32], insts := []
        term := .invoke { callee := .external 0, fty := mayThrow.ty, args := [{ ty := .int 32, val := .loc 0 }] }
          ⟨1, [.loc 1]⟩ ⟨2, []⟩ },
      { idom := some 0, inherit := 1, params := [.int 32], insts := []
        term := .ret (some (.loc 1)) },
      { idom := some 0, inherit := 1, params := [payloadTy], insts := []
        term := .resume (.loc 1), landing := some { cleanup := true, catches := [] } }] }

def guardedM : Module := { decls := #[mayThrow, personality], funcs := #[guardedF] }

#guard guardedM.decls.size = 2
#guard (guardedF.blocks[2]!.landing.map (·.cleanup)) = some true
#guard guardedF.blocks[1]!.params = [.int 32]
#eval guardedF.blocks[0]!.term

/-! ## Independent capture permissions -/

#guard (⟨.all, .none⟩ : Captures) ≠ ⟨.none, .all⟩
#guard ¬ ((⟨.all, .none⟩ : Captures) ≤ ⟨.none, .all⟩)
#guard ¬ ((⟨.none, .all⟩ : Captures) ≤ ⟨.all, .none⟩)
#guard (⟨.isNull, .none⟩ : Captures) ≤ ⟨.all, .none⟩
#guard (⟨.none, .read⟩ : Captures) ≤ ⟨.none, .all⟩
#guard (⟨.isNull, .none⟩ : Captures).join ⟨.none, .read⟩ = ⟨.isNull, .read⟩
#guard (⟨.all, .none⟩ : Captures).join ⟨.none, .all⟩ = .all

example (a b c : Captures) : a ≤ b → b ≤ c → a ≤ c :=
  Std.IsPreorder.le_trans a b c

example (a b : Captures) : a ≤ b → b ≤ a → a = b :=
  Std.IsPartialOrder.le_antisymm a b

example (a b c : Captures) : a.join b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  Std.LawfulOrderSup.max_le_iff a b c

/-! ## Full-capture simplification -/

example (c : Captures) : (c == .all) = (c.address == .all && c.provenance == .all) := by
  simp

example (c : Captures) : (c != .all) = !(c.address == .all && c.provenance == .all) := by
  simp only [bne, Captures.beq_all]

example : (⟨.all, .all⟩ : Captures) = .all := by simp
example : ((⟨.none, .all⟩ : Captures) != .all) = true := by simp
example : ((⟨.all, .read⟩ : Captures) != .all) = true := by simp

/-! ## Result types of the remaining instructions -/

#guard (Inst.extractValue payloadTy (.loc 0) [1]).resultTy = .int 32
#guard (Inst.extractValue payloadTy (.loc 0) [2]).resultTy = .void
#guard (Inst.shuffleVector (.vec 4 (.int 8)) (.loc 0) (.loc 1) [some 0, none]).resultTy =
  .vec 2 (.int 8)
#guard (Inst.icmp .eq false (.vec 4 .ptr) (.loc 0) (.loc 1)).resultTy = .vec 4 (.int 1)
#guard (Inst.store (.int 8) (.loc 0) (.loc 1) 1 false).resultTy = .void
#guard (Inst.gep {} (.int 8) (.loc 0) [(64, .loc 1)]).opdTys.map (·.2) = [.ptr, .int 64]
#guard (Const.struct false [.int 8 3, .null]).ty = .struct false [.int 8, .ptr]
#guard (Const.arr (.int 8) [.int 8 104, .int 8 105, .int 8 0]).ty = .arr 3 (.int 8)

end LLVM2Lean.Tests.IR.Syntax.Ast
