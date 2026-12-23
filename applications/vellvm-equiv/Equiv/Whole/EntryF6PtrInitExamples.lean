import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.EntryF6Examples
import Equiv.Ops.MemInvVOnlyExamples

/-!
# Rule 6 for `globInitPtr6_of_F6`'s `CorrP` binder

`EntryF6PtrInit.globInitPtr6_of_F6 (hp : InF6 p) (hc : CorrP p m) : GlobInitPtr6 (lower p)` needs its
`CorrP` premise, because `globalOk 6`'s initialiser check falls back to `Fragment.atom`, which accepts
a local identifier.

* **Instance** (`globInitPtr6_PB`): `entry_f4_ptrinit.ll` (`@g = global i32 7`, `@p = global ptr @g`)
  is `InF6` and `CorrP` with a pointer initialiser, and `GlobInitPtr6` holds.
* **Mutation** (`PL`): the same program with `@g`'s initialiser replaced by the local `%x`
  (`@g = global i32 %x`). It is still `InF6` (`inF6_PL`), but `GlobInitPtr6` is refuted
  (`not_globInitPtr6_PL`): at a global environment binding both globals (`genvBindsG_L`), `%x`'s read
  from a state with no locals never returns (`topRet_lread_none`). So `CorrP PL m` fails for every
  `m` (`not_corrP_PL`): `ConstRel` has no local case, and LLVM2Lean's elaborator rejects the text
  (`Elab/Consts.lean`). The binder is necessary.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Global Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Ops.MemInvInitF4ModExamples Equiv.Ops.MainEntryF4

set_option autoImplicit false

namespace Equiv.Whole.EntryF6PtrInitExamples

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Instance**: `GlobInitPtr6` at `entry_f4_ptrinit.ll`, an `InF6` + `CorrP` program with a
pointer initialiser. -/
theorem globInitPtr6_PB : Equiv.Whole.EntryF6Defs.GlobInitPtr6 (Equiv.Corr.lower PB) :=
  Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 Equiv.Whole.EntryF6Examples.inF6_PB corrP_PB

/-- Replace an integer global initialiser by the local `%x`. -/
def locG : toplevel_entity typ (block typ × List (block typ)) →
    toplevel_entity typ (block typ × List (block typ))
  | .TLE_Global ⟨i, t, c, some (.EXP_Integer _), ei, al, an⟩ =>
      .TLE_Global ⟨i, t, c, some (.EXP_Ident (.ID_Local (Name (string% "x")))), ei, al, an⟩
  | t => t

/-- **Mutation**: `entry_f4_ptrinit.ll` with `@g = global i32 %x`. -/
def PL : Equiv.Fragment.Prog := PB.map locG

theorem inF6_PL : Equiv.Fragment.InF6 PL := by decide +kernel

/-- A global environment binding `@g` and `@p` to one-aid pointers. -/
def genvL : global_env :=
  Maps.add (Name (string% "p")) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 2])))
    (Maps.add (Name (string% "g")) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) Maps.empty)

theorem genvBindsG_L : Equiv.Whole.EntryF6Defs.GenvBindsG (Equiv.Corr.lower PL) genvL := by
  intro g hg
  have hall : (Equiv.Corr.lower PL).m_globals.all (fun g =>
      g.g_ident == Name (string% "g") || g.g_ident == Name (string% "p")) = true := by decide +kernel
  have h := List.all_eq_true.1 hall g hg
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> rw [h]
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem gx : ∃ g ∈ (Equiv.Corr.lower PL).m_globals, ∃ x, g.g_exp = some (.EXP_Ident (.ID_Local x)) := by
  have hany : (Equiv.Corr.lower PL).m_globals.any (fun g =>
      match g.g_exp with
      | some (.EXP_Ident (.ID_Local _)) => true
      | _ => false) = true := by decide +kernel
  obtain ⟨g, hg, h⟩ := List.any_eq_true.1 hany
  refine ⟨g, hg, ?_⟩
  revert h
  split
  · intro _; exact ⟨_, ‹_›⟩
  · simp

theorem not_globInitPtr6_PL : ¬ Equiv.Whole.EntryF6Defs.GlobInitPtr6 (Equiv.Corr.lower PL) := by
  intro h
  obtain ⟨g, hg, x, hx⟩ := gx
  obtain ⟨e, he, hr, -⟩ := h genvL genvBindsG_L g hg
  rw [hx] at he; cases he
  let s : FusedS := (Equiv.Ops.MemInvVOnlyExamples.a4, ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame Maps.empty none none, []), genvL))
  have := hr s rfl
  simp only [denote_exp, Vellvm.Semantics.Denotation.lookup_id] at this
  exact Equiv.Whole.EntryF6PtrLeaves.topRet_lread_none this (Equiv.Whole.EntryF6PtrLeaves.lookup_empty_none _)

theorem not_corrP_PL (m : LLVM2Lean.IR.Module) : ¬ Equiv.Corr.CorrP PL m := fun hc =>
  not_globInitPtr6_PL (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_PL hc)

end Equiv.Whole.EntryF6PtrInitExamples
