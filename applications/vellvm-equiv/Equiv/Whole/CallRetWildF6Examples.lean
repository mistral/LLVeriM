import Equiv.Whole.CallRetWildF6

/-!
# `CallRetWildF6`: instances and mutations (rule 6)

The clauses of `CallRetWildF6` at `wild_inside.ll`'s leaf: `%p = inttoptr i64 %b to ptr`, which
Vellvm binds to `(a, none)` and LLVM2Lean to `.ptr (.noprov a none false st)`, passed to a call,
returned, or copied by a φ.

* `ptrShapeW_noprov`: **instance**, a `noprov` argument has `PtrShapeW true`;
  `not_ptrShapeW_noprov`: **mutation**, not `PtrShapeW false` (`CallF3.PtrShape`).
* `argsOKrPW_true_noprov`: **instance**, a `noprov` argument under `{}` meets the callee's entry at
  `true`; `not_argsOKrP_noprov`: **mutation**, it breaks `GlueF3.ArgsOKrP`, `StepF6G` alternative
  4's check: a call passing an `inttoptr` result cannot meet alternative 4.
* `plainVS_noprov`: the same value passes `checkAttrsAll` under `{}` unchanged (`PlainVS`), so
  `ArgSim6W true`'s `PlainVS` conjunct is satisfiable at this case.
* `retValOk6W_noprov` / `not_retValOk6W_noprov`: the returned `noprov` at `true` / `false`.
* `argLiveW_wild` / `not_argLiveW_wild`: one argument's liveness at the wildcard leaf, at `true` /
  `false` (`CallArgsF6.ArgLiveF6`, whose (L0) and (L4) both fail).
* `liveValW_wild` / `not_liveValW_wild`: the returned value's liveness, likewise.
-/

open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.CallRetWildF6
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Whole.CallRetWildF6Examples

/-- `%p` on the LLVM2Lean side: a pointer without provenance, stamp `st`. -/
def wN (a : BitVec 64) (st : Option I2PStamp) : Val := .ptr (.noprov a none false st)

/-- `%p` on the Vellvm side: the wildcard pointer `(a, none)`. -/
def vW (a : Z) : dvalue := DVALUE_Base (DVALUE_Pointer (a, none))

/-! ## Argument shape and the callee's entry -/

/-- **Instance**: a `noprov` pointer argument has `PtrShapeW true`. -/
theorem ptrShapeW_noprov (s : St) (a : BitVec 64) (st : Option I2PStamp) :
    PtrShapeW true s (.DTYPE_Base .DTYPE_Pointer) (wN a st) :=
  fun _ => .inr (.inr ⟨a, none, false, st, rfl⟩)

/-- **Mutation**: it is not `CallF3.PtrShape` (`PtrShapeW false`). -/
theorem not_ptrShapeW_noprov (s : St) (a : BitVec 64) (st : Option I2PStamp) :
    ¬ PtrShapeW false s (.DTYPE_Base .DTYPE_Pointer) (wN a st) := fun h => by
  rcases h rfl with h | ⟨q, k, h, -⟩ <;> cases h

/-- **Instance**: a `noprov` argument under empty attributes meets the callee's entry at `true`. -/
theorem argsOKrPW_true_noprov (m : Mem) (a : BitVec 64) (st : Option I2PStamp) :
    ArgsOKrPW true m [(wN a st, {})] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact .inr (.inr (.inr ⟨rfl, a, none, false, st, rfl⟩))

/-- **Mutation**: it breaks `GlueF3.ArgsOKrP` (`ArgsOKrPW false`), `StepF6G` alternative 4's
check: `ArgOK` covers only `.val` pointers, and a `noprov` is neither poison nor pointer-free. -/
theorem not_argsOKrP_noprov (m : Mem) (a : BitVec 64) (st : Option I2PStamp) :
    ¬ GlueF3.ArgsOKrP m [(wN a st, {})] := fun h => by
  rcases h _ (List.mem_singleton_self _) with h | ⟨-, h⟩ | ⟨-, h⟩
  · rcases h with h | ⟨-, p, h, -⟩
    · simp [wN, argOK] at h
    · cases h
  · cases h
  · simp [wN, Equiv.Sim.L.Val.ptrFreeTop] at h

/-- `ArgsOKrPW false` is `ArgsOKrP`, so the mutation is at `false` too. -/
theorem not_argsOKrPW_false_noprov (m : Mem) (a : BitVec 64) (st : Option I2PStamp) :
    ¬ ArgsOKrPW false m [(wN a st, {})] := not_argsOKrP_noprov m a st

section Plain
variable [Who] {o : Orc}

/-- The `noprov` argument passes `checkAttrsAll` under `{}` unchanged: `ArgSim6W true`'s `PlainVS`
conjunct holds at the case `arg_sim6` refutes today (`checkDeref` needs no byte). -/
theorem plainVS_noprov (s : St) (a : BitVec 64) (st : Option I2PStamp) :
    Equiv.Sim.CallF3.PlainVS (o := o) s (wN a st) := by
  intro what pend
  unfold checkAttrsAll
  simp [wN, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyPoison, Val.noFPClass,
    ValMd.applyLeaf_ptr_mem, SemM.run_bind, Equiv.Ops.HeapSite.run_getMem', checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  all_goals rfl

end Plain

/-! ## The returned value -/

/-- **Instance**: a returned `noprov` meets `RetValOk6W true`. -/
theorem retValOk6W_noprov (a : BitVec 64) (st : Option I2PStamp) : RetValOk6W true (wN a st) :=
  trivial

/-- **Mutation**: an unstamped returned `noprov` breaks `RetValOk6W false` (F6a's `RetValOk6`). -/
theorem not_retValOk6W_noprov (a : BitVec 64) : ¬ RetValOk6W false (wN a none) := by
  simp [wN, RelF3.valNoprov]

/-! ## Liveness at the wildcard leaf -/

/-- **Instance**: the wildcard argument is `ArgLiveW true` (it has no allocation id). -/
theorem argLiveW_wild (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (w : Val) :
    ArgLiveW true μ x mem (vW a) w :=
  ⟨fun p hp => by simp [vW, RelF3.dvPtrs] at hp; subst hp; exact .inr (.inr rfl),
   fun aid hp => by simp [vW, RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at hp⟩

/-- **Mutation**: it is not `ArgLiveW false` (`CallArgsF6.ArgLiveF6`'s (L0) fails). -/
theorem not_argLiveW_wild (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (w : Val) :
    ¬ ArgLiveW false μ x mem (vW a) w := fun h => by
  rcases h.1 (a, none) (by simp [vW, RelF3.dvPtrs]) with ⟨aid, h⟩ | h <;> cases h

/-- **Instance**: the wildcard returned value is `LiveValW true`. -/
theorem liveValW_wild (q : Vellvm.Syntax.CFG.mcfg dtyp) (μ : MemMap) (y : VPos) (mem : Mem) (a : Z) :
    LiveValW true q μ y mem (vW a) :=
  ⟨fun p hp => by simp [vW, RelF3.dvPtrs] at hp; subst hp; exact .inr (.inr rfl),
   fun aid hp => by simp [vW, RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at hp,
   fun aid hp => by simp [vW, RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at hp,
   fun aid hp => by simp [vW, RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at hp⟩

/-- **Mutation**: it is not `LiveValW false` (`GlueF6Step.LiveValF6`'s first conjunct fails). -/
theorem not_liveValW_wild (q : Vellvm.Syntax.CFG.mcfg dtyp) (μ : MemMap) (y : VPos) (mem : Mem)
    (a : Z) : ¬ LiveValW false q μ y mem (vW a) := fun h => by
  rcases h.1 (a, none) (by simp [vW, RelF3.dvPtrs]) with ⟨aid, h⟩ | h <;> cases h

end Equiv.Whole.CallRetWildF6Examples
