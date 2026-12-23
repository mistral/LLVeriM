import Equiv.Bridge.Val
import Equiv.Corr.FragmentF2
import Equiv.Sim.EntryA

/-! # Aggregate and vector arguments: the value lemma

The call legs of F3/F3fr/F4/F4fr (`RelF3.call_step3` and its F3fr/F4/F4fr mirrors) take the shape
of each argument value from `scalar_shape`, which needs a scalar parameter type (`scalarTyL`). Over
the aggregate-parameter fragments (`Corr.sigL3a?`, parameters of type `aggTyL`: `ptr 0` or `tyL2`)
an argument may also be an integer vector, an array or a non-packed struct of those. This file
gives the shape of such an argument on both sides:

* `ptrFreeTop_of_tyD2`: a value related at a `tyD2` type has no pointer at its top level
  (`L.Val.ptrFreeTop`), so `checkAttrs {}` passes it unchanged (`L.checkAttrs_empty_ptrFree`) and it
  needs no root.

`agg_shape` (`Whole/RelF3Lock.lean`) combines it with `scalar_shape` and `plain_of_tyD2`: an
argument of an `aggTyL` parameter type is an integer, a pointer into a block with metadata, a
poison pointer, or a pointer-free value with no Vellvm pointer leaf (`dvPtrs dv = []`) and no
`noprov` pointer.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open LLVM2Lean LLVM2Lean.IR
open Equiv.Bridge (PtrMap TyRel TyRelList ValRel)

namespace Equiv.Whole.RelF3

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The poison value of a `tyD2` type is free of pointers at its top level. -/
theorem ptrFreeTop_poisonOf_tyD2 {dt : dtyp} {t : Ty} (h : Equiv.Bridge.toTy? dt = some t)
    (hd : Equiv.Corr.tyD2 dt = true) : Equiv.Sim.L.Val.ptrFreeTop (Val.poisonOf t) = true := by
  match dt, hd with
  | .DTYPE_Base (.DTYPE_I _), _ => simp [Equiv.Bridge.toTy?] at h; subst h; rfl
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _ =>
      simp [Equiv.Bridge.toTy?] at h; subst h
      simp [Val.poisonOf, Val.fill, Equiv.Sim.L.Val.ptrFreeTop]
  | .DTYPE_Array false _ _, _ =>
      simp [Equiv.Bridge.toTy?] at h; obtain ⟨_, -, rfl⟩ := h
      simp [Val.poisonOf, Val.fill, Equiv.Sim.L.Val.ptrFreeTop]
  | .DTYPE_Struct false _, _ =>
      simp [Equiv.Bridge.toTy?] at h; obtain ⟨_, -, rfl⟩ := h
      simp [Val.poisonOf, Val.fill, Equiv.Sim.L.Val.ptrFreeTop]

/-- The elements of an integer vector are integers (`InstrF2.eltsInt`, without its section's
instances). -/
theorem eltsInt_agg {ι : PtrMap} {sz : positive} : ∀ {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelElts ι (.DTYPE_Base (.DTYPE_I sz)) vs ws → ∀ w ∈ ws, ∃ n p, w = Val.int n p
  | _, _, .nil _, w, hw => by simp at hw
  | _, _, .cons hv he, w, hw => by
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · cases hv with
      | int => exact ⟨_, _, rfl⟩
      | poison _ t ht => simp [Equiv.Bridge.toTy?] at ht; subst ht; exact ⟨_, _, rfl⟩
    · exact eltsInt_agg he w hw

/-- **A value related at a `tyD2` type is free of pointers at its top level**: an integer, an
integer vector (whose lanes are integers, `InstrF2.eltsInt`), or an aggregate. -/
theorem ptrFreeTop_of_tyD2 {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} (hV : ValRel ι dt v w)
    (hd : Equiv.Corr.tyD2 dt = true) : Equiv.Sim.L.Val.ptrFreeTop w = true := by
  cases hV with
  | int => rfl
  | struct => rfl
  | arr => rfl
  | poison _ _ ht => exact ptrFreeTop_poisonOf_tyD2 ht hd
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD2]
      rename_i b; cases b <;> simp <;> rfl
    simp only [Equiv.Sim.L.Val.ptrFreeTop, List.all_eq_true]
    intro l hl
    obtain ⟨n, p, rfl⟩ := eltsInt_agg he l hl
    rfl
  | float | double | ptr | none => simp [Equiv.Corr.tyD2] at hd

end Equiv.Whole.RelF3
