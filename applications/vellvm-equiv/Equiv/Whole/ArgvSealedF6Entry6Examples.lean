import Equiv.Whole.ArgvSealedF6Entry6
import Equiv.Whole.EntryF6PtrExamples
import Equiv.Whole.EntryF6PtrInit

/-!
# Rule 6 for `entrySealed_of_F6`

* **Instance** (`entrySealedP_PB`): `entry_f4_ptrinit.ll` (`@g = global i32 7`,
  `@p = global ptr @g`) is `InF6`, `ModF4` fails on it (`not_modF4_PB`), so `entrySealedP_of_modF4`
  does not apply; `entrySealedP_of_F6` does, with `GlobInitPtr6` from `globInitPtr6_of_F6`
  (`InF6 PB`, `CorrP PB mB`), so the instance is unconditional. Its initialiser `@g` is stored
  as pointer bytes, which carry `@g`'s allocation id (`ser_ptr_aid`): the `ModF4` route's
  "initialiser bytes carry no id" (`IniClean`) fails there, and clause 2's bound (`IniCleanS`) is
  what holds.
* **Mutation** (`not_iniCleanS_argv`): an initialiser that names `argv`'s allocation (`argvPtr`,
  id 1) serialises to bytes carrying id 1, so the stored byte breaks clause 2. Such an initialiser
  can only come from a global environment binding a global to `argv`'s pointer (`atom_argv`: the
  atom `@g` at `stG g`); clause 3 (`build_global_environment`'s ids are > 2) excludes that.
-/

namespace Equiv.Whole.ArgvSealedF6.Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Equiv.Ops.MemInvInitF4ModExamples (PB mB not_modF4_PB)
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Whether `v`'s serialisation at `dt` has a byte carrying id `k` (a decidable check). -/
def serHas (dt : dtyp) (v : dvalue) (k : N) : Bool :=
  match Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none with
  | raise_ret bs => bs.any fun mb => (Equiv.Whole.GlueF4.mbAids mb).contains k
  | _ => false

theorem serHas_spec {dt : dtyp} {v : dvalue} {k : N} (h : serHas dt v k = true) :
    ∃ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = raise_ret bs ∧
      ∃ mb ∈ bs, k ∈ Equiv.Whole.GlueF4.mbAids mb := by
  unfold serHas at h
  split at h
  · rename_i bs hbs
    obtain ⟨mb, hmb, hk⟩ := List.any_eq_true.1 h
    exact ⟨bs, hbs, mb, hmb, by simpa using hk⟩
  · cases h

/-- **Instance**: `EntrySealedP` on the pointer-global probe, where `ModF4` fails. -/
theorem entrySealedP_PB :
    EntrySealedP PB ∧ ¬ Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower PB) mB :=
  ⟨entrySealedP_of_F6 Equiv.Whole.EntryF6Examples.inF6_PB
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 Equiv.Whole.EntryF6Examples.inF6_PB
      Equiv.Ops.MemInvInitF4ModExamples.corrP_PB), not_modF4_PB⟩

/-- A pointer initialiser's bytes carry its allocation id (`@p = global ptr @g` with `@g` at
allocation `3`): the `ModF4` route's `IniClean` fails at a pointer global. -/
theorem ser_ptr_aid :
    ∃ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes (DTYPE_Base DTYPE_Pointer)
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3]))) none = raise_ret bs ∧
      ∃ mb ∈ bs, N.ofNat 3 ∈ Equiv.Whole.GlueF4.mbAids mb := by
  exact serHas_spec (by decide +kernel)

theorem not_iniClean_ptr :
    ¬ IniClean (DTYPE_Base DTYPE_Pointer, (Z.ofInt 32, N.ofNat 4),
      DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3]))) := by
  intro h
  obtain ⟨bs, hbs, mb, hmb, hk⟩ := ser_ptr_aid
  rw [h bs hbs mb hmb] at hk; cases hk

/-- **Mutation** (clause 2): an initialiser holding `argv`'s pointer serialises to bytes that carry
`argv`'s allocation id, so `IniCleanS` fails at clause 2's bound. -/
theorem not_iniCleanS_argv (P : N → Prop) :
    ¬ IniCleanS (fun k => ¬ ArgvAid k ∧ P k) (DTYPE_Base DTYPE_Pointer, (Z.ofInt 32, N.ofNat 4), argvPtr) := by
  intro h
  have hser : ∃ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes (DTYPE_Base DTYPE_Pointer)
      argvPtr none = raise_ret bs ∧ ∃ mb ∈ bs, N.ofNat 1 ∈ Equiv.Whole.GlueF4.mbAids mb := by
    exact serHas_spec (by decide +kernel)
  obtain ⟨bs, hbs, mb, hmb, hk⟩ := hser
  exact (h bs hbs mb hmb _ hk).1 (.inl rfl)

/-- The atom `@g` evaluates, where the global environment binds `g` to `argv`'s pointer, to a
value with `argv`'s deep id: `atomDeep6`'s premise on `genv` is needed. -/
theorem atom_argv (g : raw_id) :
    Equiv.Ops.MainEntryF4.TopRet
        (Vellvm.Semantics.Denotation.denote_exp (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global g)))
        (stG g) (stG g) argvPtr ∧
      ∃ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep argvPtr, ArgvAid k := by
  refine ⟨?_, N.ofNat 1, by simp [argvPtr, Equiv.Whole.AidsDeep.dvAidsDeep, Equiv.Bridge.VPtr.aid?], .inl rfl⟩
  simp only [Vellvm.Semantics.Denotation.denote_exp, Vellvm.Semantics.Denotation.lookup_id]
  exact Equiv.Ops.MainEntryF4.TopRet.gread g argvPtr (stG g) (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)

end Equiv.Whole.ArgvSealedF6.Examples
