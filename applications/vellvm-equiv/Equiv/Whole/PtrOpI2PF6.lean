import Equiv.Whole.PtrOpStepF6

/-!
# `PtrOpStep6` on full F6 (an `inttoptr` head)

`PtrOpStepF6.ptrOpStep6` proves `PtrOpStep6` on F6a only: its premise `hi2p : F6.noIntToPtr p = true`
rules out every `inttoptr` head. This file states the full-F6 form, with the `inttoptr` arm as a
named premise, and proves the reduction to it.

## Statements

| name | kind | content |
|------|------|---------|
| `I2PPtrRel` | named premise (`Prop`) | `PtrRel` relates Vellvm's wildcard pointer `(a, none)` to LLVM2Lean's `noprov` at the same address **for every stamp `st`** |
| `I2PSim6` | named premise (`Prop`) | `CodeStep6 … true` at an `inttoptr` head (`isI2P`) |
| `PtrOpSimNIW6` | named premise (`Prop`) | `CodeStep6 … true` at the other address operations (`ptrOpSimNI6`'s class) |
| `ptrOpSimF6` | theorem | `CodeStep6 … true` at `cls6 = ptrOp`, from `I2PSim6` and `PtrOpSimNIW6` |

**Restated at `wild := true`**:
`WalkOkF6`'s `LocalsLive6`, `CodeOk6A`, `CodeSim6A` and
`CodeStep6` take `(wild : Bool := false)`; at `false` they are the old text (`LivePtr6 … false` is
today's disjunction literally and `RelF6.NoprovOk6 false` reduces to `NoNoprov`), so no existing
statement or proof changes.
`I2PSim6` is stated at `true`, where it is no longer refutable by `NoNoprov ρ'`. The earlier
`ptrOpStepF6`/`ptrOpStepF6'` (`PtrOpStep6` from `I2PSim6`) are **dropped**: `PtrOpStep6` is
`WalkStep6On` at `R_F6`'s F6a invariant (`MidBlockF6`'s `InvF6 … false`), and `walkStep6On_of_sim`
consumes `CodeStep6 … false`. Reaching a class `WalkStep6On` from a `wild := true` simulation needs
`walk_ok6`/`walkStep6On_of_sim`/`MidBlockF6` generalised over `wild` too, which is not stated
here.

## The two sides of an `inttoptr`

* Vellvm (`Memory.lean:169-173`): `DVALUE_Pointer (int_to_ptr (unsigned x) wildcard_prov)`, i.e. the
  `VPtr` `(a, none)`.
* LLVM2Lean (`Sem/Operand.lean:687-694`): `.ptr ((x.setWidth 64).noprov.stampR)`, i.e.
  `.noprov x' res sole (s.i2pStamp x')`; the stamp is `some _` once `x' ≠ 0` and `recsAll` holds
  (`Resolve.lean:187`).

Today's `PtrRel.noprovWild` (Bridge/Val.lean) covers only `st = none` (the constructor's default).
`I2PPtrRel` is the stamp-general relation the `inttoptr` result needs. It is discharged by
a proof using one of these constructor shapes:
(`noprovWild` made stamp-general, or a separate stamped constructor).

## Open: `I2PSim6`, `PtrOpSimNIW6`

At `wild := false`, `I2PSim6` is **refutable**: a
reached nonzero `inttoptr` puts a `noprov` local in `ρ'`, which `NoNoprov ρ'` forbids. At `true` the
output clause is `RelF6.NoprovOk6 true ρ' = True` and the result leaf `(a, none)` is `LivePtr6 … true`, so
that refutation is gone. `CodeStep6` is not monotone in `wild`, so `PtrOpSimNIW6` (and every other
class at `true`) is a separate obligation.

`I2PPtrRel` is a definition only. No declaration takes it as a premise.
The proof term is `fun ι a res sole st => .noprovWild a res sole st`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith CorrP FnWit)
open Equiv.Whole.F6 (RunHypF6)
open Equiv.Whole.WalkStepF6 (PtrOpStep6 cls6)
open Equiv.Whole.PtrOpStepF6 (PtrToIntRange6 isI2P ptrOpSimNI6 ptrToIntRange6_of_runHyp ArgvSealedOpd)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PtrOpI2PF6

/-- **Named premise: the stamped wildcard pointer relation.** For every pointer map, every Vellvm
address `a`, and every `res`/`sole`/`st` of LLVM2Lean's `noprov`, Vellvm's wildcard pointer
`(a, none)` is related to `.noprov (ofInt a) res sole st`. `PtrRel.noprovWild` gives it at
`st = none`; the stamped case is a separate obligation. -/
def I2PPtrRel : Prop :=
  ∀ (ι : Equiv.Bridge.PtrMap) (a : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool)
    (st : Option LLVM2Lean.IR.I2PStamp),
    Equiv.Bridge.PtrRel ι (a, none) (.noprov (BitVec.ofInt 64 a.toInt) res sole st)

/-- `I2PPtrRel` holds at `st = none`: `PtrRel.noprovWild`. -/
theorem i2pPtrRel_none (ι : Equiv.Bridge.PtrMap) (a : Z) (res : Option LLVM2Lean.IR.Ptr)
    (sole : Bool) :
    Equiv.Bridge.PtrRel ι (a, none) (.noprov (BitVec.ofInt 64 a.toInt) res sole none) :=
  .noprovWild a res sole

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **Named premise: the per-instruction simulation of an `inttoptr` head** (`isI2P`), as a
`CodeStep6` at **`wild := true`**: the input `InvF6 … true` and the
output `CodeOk6A … true` admit a wildcard leaf `(a, none)` (`WalkOkF6.LivePtr6 … true`) and a `noprov`
local (`RelF6.NoprovOk6 true`), so the `inttoptr` result is no longer excluded by `NoNoprov ρ'`.
The refutation applies only to the `wild := false` form. Its
`ValRel` for the result uses `I2PPtrRel`. Open. -/
def I2PSim6 (Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6 := Equiv.Whole.F6.Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Bx : Equiv.Whole.RunHypF3.VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) :
    Prop :=
  Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => isI2P i.1.2 = true) true Rq Ad Bx

/-- **Named premise: the address operations other than `inttoptr` at `wild := true`**: `ptrOpSimNI6`'s
class at the full-F6 invariant. `CodeStep6` is not monotone in `wild` (both the input `InvF6` and the
output `LocalsLive6` weaken), so this does not follow from `ptrOpSimNI6`. It is the ptrop instance of
the per-class generalisation: `ptrtoint`/`icmp` on a `noprov`
operand get their own arms. Open. -/
def PtrOpSimNIW6 (Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6 := Equiv.Whole.F6.Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Bx : Equiv.Whole.RunHypF3.VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) :
    Prop :=
  Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
    (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false) true Rq Ad Bx

/-- **The per-instruction simulation of an address operation on full F6** (`wild := true`):
`PtrOpSimNIW6` off the `inttoptr` heads and `I2PSim6` on them, at any `Rq`, `Ad` and `Bx` (the
defaults give the original statement). -/
theorem ptrOpSimF6 {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hNI : PtrOpSimNIW6 p ws m F genv o Rq Ad Bx) (hI2P : I2PSim6 p ws m F genv o Rq Ad Bx) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) true Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  cases hi : isI2P ins with
  | true =>
    exact hI2P hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv
      hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hi
  | false =>
    exact hNI hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv
      hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli ⟨hP, hi⟩

end

/-! ## `isI2P` is not vacuous -/

example (t t' : dtyp) (e : exp dtyp) :
    isI2P (INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) t e t')) = true := rfl

example (t t' : dtyp) (e : exp dtyp) :
    isI2P (INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e t')) = false := rfl

/-! ## Rule 6 for the `wild := true` locals clauses

The leaf `inttoptr` produces on Vellvm's side is `(a, none)` (`wild_inside.ll`'s `%p`). **Instance**:
it is a `LivePtr6 … true` leaf, and an environment holding a stamped `noprov` satisfies
`RelF6.NoprovOk6 true`. **Mutation**: at `false` (the F6a text, today's `LocalsLive6`) the same leaf is
rejected, and so is an unstamped `noprov` environment, so `I2PSim6`'s `wild := true` is load-bearing. -/

section Rule6
open Equiv.Whole.WalkOkF6 (LivePtr6)
open Equiv.Whole.RelF6 (NoprovOk6)

/-- **Instance**: Vellvm's `inttoptr` result is a full-F6 locals leaf. -/
theorem livePtr6_true_wild (μ : MemMap) (mem : LLVM2Lean.IR.Mem) (a : Z) :
    LivePtr6 μ mem (a, none) true := .inr (.inr (.inr (.inr rfl)))

/-- **Mutation**: it is not an F6a locals leaf (`LivePtr6`). -/
theorem not_livePtr6_false_wild (μ : MemMap) (mem : LLVM2Lean.IR.Mem) (a : Z) :
    ¬ LivePtr6 μ mem (a, none) false := by
  rintro (⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | h) <;>
    simp_all

/-- **Instance**: an environment holding LLVM2Lean's `inttoptr` result (any stamp) satisfies the
full-F6 environment clause. -/
theorem noprovOk6_true_wild (a : BitVec 64) (st : Option LLVM2Lean.IR.I2PStamp) :
    NoprovOk6 true #[.ptr (.noprov a none false st)] := trivial

/-- **Mutation**: the unstamped `noprov` environment breaks the F6a clause (`NoNoprov`).
`RelF3.valNoprov` matches `st = none` only; the stamp-general form covers every stamp. -/
theorem not_noprovOk6_false_noprov (a : BitVec 64) :
    ¬ NoprovOk6 false #[.ptr (.noprov a none false none)] := fun h => by
  have := h (.ptr (.noprov a none false none)) (by simp)
  simp [Equiv.Whole.RelF3.valNoprov] at this

end Rule6

end Equiv.Whole.PtrOpI2PF6
