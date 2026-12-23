import Equiv.Whole.FreeSiteF6

/-!
# Rule-6 examples for `FreeSiteF6`'s operand arms

`OtherIntrF6.libStep6_heap`'s `free` case dispatches on `FreeSiteF6.freeArm6_cases`, a split of the
operand into five predicates. Each predicate is witnessed here on the operand shape of a corpus `free`,
with a local environment that holds the value the run gives that local in shape (address and provenance),
and each has a mutation that shows one of its clauses is needed:

| arm | instance (corpus operand) | mutation |
|-----|---------------------------|----------|
| null `FreeNullArg` | `free(ptr null)` (F6-400.ll:22); a local `%n = (0, none)` (third disjunct) | `%z` at address `0` with an allocation's provenance (the zero-address arm) |
| undef `FreePoisonArg` | `free(ptr undef)` (`poison_of_dtyp ptr`) | `null` (its value is not `poison`) |
| glob `FreeGlobArg` | `free(ptr @g)` (the `free_global` probe) | the local `%h52` |
| zero-address `FreeZeroProvArg` | `free(ptr %z)`, `%z = (0, some [3])` (D-0043.ll:8, out-of-bounds `getelementptr` of `malloc`'s block) | `%h52` at address `8` |
| root `FreeRootArg` | `free(ptr %h52)`, `%h52 = (8, some [3])` (F6-400.ll:79, `malloc`'s result) | `%z` (zero-address), `%n` (null-valued local), `@g` (not a local), and `%h52` holding `poison` |

The dispatch: `freeArm6_cases` is classical, so the examples also check that each instance falls in
exactly the arm the table names (the other four predicates fail on it). The values are
illustrative, not a run of these files: allocation `3` is the first allocation after `argv`'s `1` and
`2` (`RelF6Defs.ArgvAid`), and address `8` is the shape of a first `malloc` result
(`MemHeapExamples.malloc16V`). Each arm also has reached-head instances: a `free` head reached by
`Reach6` with that operand. The glob arm's run-level instance is
`FreeGlobF6Examples.noLiveHeapStart_argc`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeSiteF6Examples

open Equiv.Whole.FreeSiteF6

private def z : raw_id := .Name (string.ofString "z")
private def h : raw_id := .Name (string.ofString "h52")

/-- `%z` (D-0043.ll:8): address `0`, the provenance of `malloc`'s allocation `3`. -/
private abbrev zv : dvalue := .DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 3]))
/-- `%h52` (F6-400.ll:79): `malloc`'s result, address `8`, allocation `3`. -/
private abbrev hv : dvalue := .DVALUE_Base (.DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 3]))

/-- The local environment of the two `free` heads: `%z` and `%h52` bound. -/
private abbrev L : Vellvm.Semantics.Handlers.Local.local_env :=
  Maps.add h hv (Maps.add z zv Maps.empty)

private theorem L_z : Maps.lookup z L = some zv := by
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide +kernel), Equiv.Sim.RMLaw.lookup_add_eq]
private theorem L_h : Maps.lookup h L = some hv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _

private abbrev ez : exp dtyp := .EXP_Ident (.ID_Local z)
private abbrev eh : exp dtyp := .EXP_Ident (.ID_Local h)
private abbrev eg : exp dtyp := .EXP_Ident (.ID_Global (.Name (string.ofString "g")))

/-! ## Per-predicate facts on the five operands -/

theorem null_null : FreeNullArg L .EXP_Null := .inl rfl

theorem not_null_undef : ¬ FreeNullArg L .EXP_Undef := by
  rintro (h | h | ⟨y, addr, pr, he, -⟩) <;> cases h <;> cases he

theorem not_null_glob : ¬ FreeNullArg L eg := by
  rintro (h | h | ⟨y, addr, pr, he, -⟩)
  · cases h
  · cases h
  · cases he

/-- **Mutation (null)**: `%z` is at address `0`, but with an allocation's provenance `some [3]`, so
it is not a null argument. The clause `∀ aid, pr ≠ some [aid]` is needed. -/
theorem not_null_z : ¬ FreeNullArg L ez := by
  rintro (h | h | ⟨y, addr, pr, he, hl, -, hpr⟩)
  · cases h
  · cases h
  · cases he
    rw [L_z] at hl
    cases hl
    exact hpr (N.ofNat 3) rfl

theorem not_null_h : ¬ FreeNullArg L eh := by
  rintro (h | h | ⟨y, addr, pr, he, hl, h0, -⟩)
  · cases h
  · cases h
  · cases he
    rw [L_h] at hl
    cases hl
    revert h0; decide

theorem poison_undef : FreePoisonArg L .EXP_Undef := by
  simp [FreePoisonArg, Equiv.Sim.VInstr.atomVal, poison_of_dtyp, dtyp_is_empty]

/-- **Mutation (undef)**: `null`'s value at `ptr` is not `poison` (`atomVal` has no value for it;
the null arm takes it). -/
theorem not_poison_null : ¬ FreePoisonArg L .EXP_Null := by
  simp [FreePoisonArg, Equiv.Sim.VInstr.atomVal]

theorem not_poison_glob : ¬ FreePoisonArg L eg := by
  simp [FreePoisonArg, Equiv.Sim.VInstr.atomVal]

theorem not_poison_z : ¬ FreePoisonArg L ez := by
  simp [FreePoisonArg, Equiv.Sim.VInstr.atomVal, L_z]

theorem not_poison_h : ¬ FreePoisonArg L eh := by
  simp [FreePoisonArg, Equiv.Sim.VInstr.atomVal, L_h]

theorem zeroProv_z : FreeZeroProvArg L ez := ⟨z, Z.ofInt 0, N.ofNat 3, rfl, L_z, rfl⟩

/-- **Mutation (zero-address)**: `%h52` has an allocation's provenance but address `8`, so the clause
`addr.toInt = 0` is needed. -/
theorem not_zeroProv_h : ¬ FreeZeroProvArg L eh := by
  rintro ⟨y, addr, aid, he, hl, h0⟩
  cases he
  rw [L_h] at hl
  cases hl
  revert h0; decide

theorem not_zeroProv_null : ¬ FreeZeroProvArg L .EXP_Null := by
  rintro ⟨y, addr, aid, he, -⟩; cases he

theorem not_zeroProv_undef : ¬ FreeZeroProvArg L .EXP_Undef := by
  rintro ⟨y, addr, aid, he, -⟩; cases he

theorem not_zeroProv_glob : ¬ FreeZeroProvArg L eg := by
  rintro ⟨y, addr, aid, he, -⟩; cases he

theorem glob_glob : FreeGlobArg L eg := ⟨fun _ he => (by cases he), not_null_glob, not_poison_glob⟩

/-- **Mutation (glob)**: `%h52` is a local, so the clause `∀ y, e ≠ %y` is needed. -/
theorem not_glob_h : ¬ FreeGlobArg L eh := fun hg => hg.1 h rfl

theorem not_glob_z : ¬ FreeGlobArg L ez := fun hg => hg.1 z rfl

theorem not_glob_null : ¬ FreeGlobArg L .EXP_Null := fun hg => hg.2.1 null_null

theorem not_glob_undef : ¬ FreeGlobArg L .EXP_Undef := fun hg => hg.2.2 poison_undef

theorem root_h : FreeRootArg L eh := ⟨⟨h, rfl⟩, not_null_h, not_poison_h, not_zeroProv_h⟩

/-- **Mutation (root)**: `%z` is a local, not null and not poison, but it is a zero-address pointer
with an allocation's provenance, so the clause `¬ FreeZeroProvArg` is needed. -/
theorem not_root_z : ¬ FreeRootArg L ez := fun hr => hr.2.2.2 zeroProv_z

/-- **Mutation (root)**: `@g` is not a local. -/
theorem not_root_glob : ¬ FreeRootArg L eg := by
  rintro ⟨⟨y, hy⟩, -⟩; cases hy

theorem not_root_null : ¬ FreeRootArg L .EXP_Null := by
  rintro ⟨⟨y, hy⟩, -⟩; cases hy

theorem not_root_undef : ¬ FreeRootArg L .EXP_Undef := by
  rintro ⟨⟨y, hy⟩, -⟩; cases hy

/-- **Mutation (root)**: `%h52` holding `poison` is the undef arm, not the root arm, so the clause
`¬ FreePoisonArg` is needed. -/
theorem not_root_h_poison :
    ¬ FreeRootArg (Maps.add h (.DVALUE_Base .DVALUE_Poison) Maps.empty) eh := by
  rintro ⟨-, -, hp, -⟩
  apply hp
  simp [FreePoisonArg, Equiv.Sim.VInstr.atomVal, Equiv.Sim.RMLaw.lookup_add_eq]

/-- A null-valued local `%n = (0, none)` (no provenance), in its own environment. -/
private def n : raw_id := .Name (string.ofString "n")
private abbrev Ln : Vellvm.Semantics.Handlers.Local.local_env :=
  Maps.add n (.DVALUE_Base (.DVALUE_Pointer (Z.ofInt 0, none))) Maps.empty
private abbrev en : exp dtyp := .EXP_Ident (.ID_Local n)

/-- `FreeNullArg`'s third disjunct: a local at address `0` with no allocation's provenance. -/
theorem null_n : FreeNullArg Ln en :=
  .inr (.inr ⟨n, Z.ofInt 0, none, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl,
    fun _ h => by cases h⟩)

/-- **Mutation (root)**: `%n` is a local, not poison and not a zero-address pointer with an
allocation's provenance, but it is a null argument, so the clause `¬ FreeNullArg` is needed. -/
theorem not_root_n : ¬ FreeRootArg Ln en := fun hr => hr.2.1 null_n

/-! ## The dispatch: each instance is in exactly one arm -/

/-- `free(ptr null)` (F6-400.ll:22) is in the null arm only. -/
theorem arm_null : FreeNullArg L .EXP_Null ∧ ¬ FreePoisonArg L .EXP_Null ∧
    ¬ FreeGlobArg L .EXP_Null ∧ ¬ FreeZeroProvArg L .EXP_Null ∧ ¬ FreeRootArg L .EXP_Null :=
  ⟨null_null, not_poison_null, not_glob_null, not_zeroProv_null, not_root_null⟩

/-- `free(ptr undef)` is in the undef arm only. -/
theorem arm_undef : ¬ FreeNullArg L .EXP_Undef ∧ FreePoisonArg L .EXP_Undef ∧
    ¬ FreeGlobArg L .EXP_Undef ∧ ¬ FreeZeroProvArg L .EXP_Undef ∧ ¬ FreeRootArg L .EXP_Undef :=
  ⟨not_null_undef, poison_undef, not_glob_undef, not_zeroProv_undef, not_root_undef⟩

/-- `free(ptr @g)` is in the glob arm only. -/
theorem arm_glob : ¬ FreeNullArg L eg ∧ ¬ FreePoisonArg L eg ∧ FreeGlobArg L eg ∧
    ¬ FreeZeroProvArg L eg ∧ ¬ FreeRootArg L eg :=
  ⟨not_null_glob, not_poison_glob, glob_glob, not_zeroProv_glob, not_root_glob⟩

/-- `free(ptr %z)` (D-0043.ll:8) is in the zero-address arm only. -/
theorem arm_zeroProv : ¬ FreeNullArg L ez ∧ ¬ FreePoisonArg L ez ∧ ¬ FreeGlobArg L ez ∧
    FreeZeroProvArg L ez ∧ ¬ FreeRootArg L ez :=
  ⟨not_null_z, not_poison_z, not_glob_z, zeroProv_z, not_root_z⟩

/-- `free(ptr %h52)` (F6-400.ll:79) is in the root arm only. -/
theorem arm_root : ¬ FreeNullArg L eh ∧ ¬ FreePoisonArg L eh ∧ ¬ FreeGlobArg L eh ∧
    ¬ FreeZeroProvArg L eh ∧ FreeRootArg L eh :=
  ⟨not_null_h, not_poison_h, not_glob_h, not_zeroProv_h, root_h⟩

end Equiv.Whole.FreeSiteF6Examples
