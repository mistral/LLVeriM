import Equiv.Sim.InstrF2

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Equiv.Bridge (PtrMap)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Module LHeap Who)

set_option autoImplicit false

/-! # An instance and mutations of `Equiv.Sim.InstrF2.instr_sim2`

* `shuf_sim`: `instr_sim2` on `shufflevector <2 x i32> <i32 1, i32 2>, <2 x i32> <i32 3, i32 4>,
  <2 x i32> <i32 3, i32 0>`. Its hypotheses (`ExpInstRel` by `expInst?`, `opOkD2`, `Inst.wf`) are
  discharged by the kernel (`decide +kernel`), so the lemma applies to a real F2 instruction.
* `shuf_swapped_rejected` (**mutation**): the instruction with the mask lanes swapped is not
  related.
* `mask_big_rejected` (**mutation**): a mask lane of `2^32` (Vellvm reads it modulo `2^32`, as
  lane `0`; LLVM2Lean reads lane `2^32`) is rejected by `maskLane?`, the `k < 2^32` bound of
  `MaskLane`.
* `mask_i8_poison_rejected` (**mutation**): a poison mask lane at `i8` is rejected; `MaskLane`'s
  `undef`/`poison` lanes are at `i32` only.
* `zero_b8_not_tyD2` (**mutation**): `opd_sim2`'s premise `tyD2 dt` excludes a `zeroinitializer` at
  `b8` (`DTYPE_B`), where Vellvm's `default_dvalue_of_dtyp` fails while LLVM2Lean has a value.
-/

namespace Equiv.Sim.InstrF2.Examples
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def lit (k : Nat) : exp dtyp :=
  .EXP_Integer (.IntDecimal (.Pos (Nat.toDigits 10 k |>.foldr
    (fun c acc => match c with
      | '0' => .D0 acc | '1' => .D1 acc | '2' => .D2 acc | '3' => .D3 acc | '4' => .D4 acc
      | '5' => .D5 acc | '6' => .D6 acc | '7' => .D7 acc | '8' => .D8 acc | _ => .D9 acc)
    Decimal.uint.Nil)))

def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
def v2 : dtyp := .DTYPE_Array true 2 i32

def shufE : exp dtyp :=
  .OP_ShuffleVector (v2, .EXP_Vector [(i32, lit 1), (i32, lit 2)])
    (v2, .EXP_Vector [(i32, lit 3), (i32, lit 4)]) (v2, .EXP_Vector [(i32, lit 3), (i32, lit 0)])

def shufI : Inst :=
  .shuffleVector (.vec 2 (.int 32)) (.const (.vec (.int 32) [.int 32 1, .int 32 2]))
    (.const (.vec (.int 32) [.int 32 3, .int 32 4])) [some 3, some 0]

def m0 : Module := {}

theorem hI : Equiv.Corr.ExpInstRel m0 [] shufE shufI := Equiv.Corr.expInst?_sound (by decide +kernel)
theorem hF : Equiv.Corr.opOkD2 false shufE = true := by decide +kernel
theorem hw : LLVM2Lean.IR.Inst.wf m0 #[] shufI = .ok () := by decide +kernel
theorem hE : Equiv.Sim.Instr.EnvRel PtrMap.empty [] #[] Maps.empty #[] :=
  ⟨rfl, rfl, fun lvl x hx => by simp at hx⟩

/-- **Instance**: `instr_sim2` on a constant `shufflevector`. Vellvm's value is `opVal2`'s. -/
theorem shuf_sim {H : Type} [LHeap H] [Who] (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice) :
    ∃ r y dt, Equiv.Sim.InstrF2.opVal2 Maps.empty shufE = some r ∧
      (Inst.exec #[] shufI [] fp sl : LLVM2Lean.IR.MG H Val) = LLVM2Lean.IR.liftExcept y ∧
      Equiv.Bridge.TyRel dt shufI.resultTy ∧ Equiv.Ops.ResultRel.Strict PtrMap.empty dt r y ∧
      y ≠ .error .oom :=
  instr_sim2 (H := H) fp sl hE hI hF hw

/-- **Mutation**: the same instruction with the mask lanes swapped (`[0, 3]` for Vellvm's
`<3, 0>`) is not related by `expInst?`, so the instance's `ExpInstRel` is not trivially true. -/
theorem shuf_swapped_rejected :
    Equiv.Corr.expInst? m0 [] shufE
      (.shuffleVector (.vec 2 (.int 32)) (.const (.vec (.int 32) [.int 32 1, .int 32 2]))
        (.const (.vec (.int 32) [.int 32 3, .int 32 4])) [some 0, some 3]) = false := by
  decide +kernel

/-- **Mutation**: a mask lane of `2^32` is not related (`MaskLane`'s `k < 2^32`). -/
theorem mask_big_rejected : Equiv.Corr.maskLane? (i32, lit (2 ^ 32)) (some (2 ^ 32)) = false := by
  decide +kernel
/-- Control: the same lane at `2^32 - 1` is related. -/
theorem mask_max_ok : Equiv.Corr.maskLane? (i32, lit (2 ^ 32 - 1)) (some (2 ^ 32 - 1)) = true := by
  decide +kernel

/-- **Mutation**: a poison mask lane at `i8` is not related (undef/poison lanes are at `i32`). -/
theorem mask_i8_poison_rejected :
    Equiv.Corr.maskLane? (.DTYPE_Base (.DTYPE_I 8), .EXP_Poison) none = false := by decide +kernel

/-- **Mutation**: `zeroinitializer` at `b8` fails `tyD2`, `opd_sim2`'s premise. -/
theorem zero_b8_not_tyD2 : Equiv.Corr.tyD2 (.DTYPE_Base (.DTYPE_B 8)) = false := by decide

end Equiv.Sim.InstrF2.Examples
