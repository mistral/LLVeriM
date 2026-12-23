import Equiv.Whole.RelF6LiveW

/-!
# `AddrOpdF6W` / `RelF6LiveW`: instances and mutations (rule 6)

`AddrOpdF6W.AidOpd` (`hW` of `addr_opd6W`) and `¬ F6.BadWild` are added to `livePtr4_accessW`.
At `wild := true` a local may hold `wild_inside.ll`'s `%p`: Vellvm's wildcard leaf
`(a, none)`, related by `PtrRel.noprovWild` to an LLVM2Lean `noprov` pointer, or a `(a, some [])` leaf
related by `PtrRel.noprovNil`.

* `aidOpd_alloc`: **instance**, a local holding an allocation's pointer `(a, some [aid])` satisfies
  `AidOpd`; `aidOpd_const`: it is vacuous at a constant operand (`null`).
* `not_aidOpd_wild` / `not_aidOpd_nil`: **mutations**, the same local holding the wildcard leaf, or
  the empty-provenance leaf, breaks `AidOpd`.
* `leafProv6_wild_not_livePtr4`: the wildcard leaf is an (L0) leaf at `wild := true`
  (`RelF6.LeafProv6 true`) and is no `LivePtr4` pointer at any map and memory, so
  `livePtr4_accessW` needs `¬ F6.BadWild` (it is the case `hW` refutes).
* `noprov_not_addrCase4`: an LLVM2Lean `noprov` pointer, which `PtrRel.noprovNil` relates to
  `(a, some [])` (`ptrRel_noprovNil`), is not an `AddrCase4` value for any Vellvm value, so `addr_opd6W`
  needs `hW` to refute the `noprovNil` case of its local arm (`addr_opd6`'s `hN` does that).
-/

namespace Equiv.Whole.RelF6LiveWExamples

open Equiv.Sim.AddrOpdF6W (AidOpd)
open Equiv.Sim.LocalsLive4 (LivePtr4)
open Equiv.Sim.InstrF4Mem (AddrCase4)
open Equiv.Whole.RelF6 (LeafProv6)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- One local `x` holding the Vellvm pointer `q`. -/
def env1 (x : local_id) (q : Equiv.Bridge.VPtr) : Vellvm.Semantics.Handlers.Local.local_env :=
  Maps.add x (DVALUE_Base (DVALUE_Pointer q)) Maps.empty

/-- The operand naming `x`. -/
def opd (x : local_id) : exp dtyp := EXP_Ident (ID_Local x)

theorem lookup_env1 (x : local_id) (q : Equiv.Bridge.VPtr) :
    Maps.lookup x (env1 x q) = some (DVALUE_Base (DVALUE_Pointer q)) := by
  simp [env1, Equiv.Sim.RMLaw.lookup_add]

/-- If `AidOpd` holds at `x` holding `q` (with `x ≠ ex`), then `q` has one allocation id. -/
theorem aid_of_aidOpd {ex : Option local_id} {x : local_id} {q : Equiv.Bridge.VPtr}
    (h : AidOpd ex (env1 x q) (opd x)) (hex : ex ≠ some x) : Equiv.Bridge.VPtr.aid? q ≠ none :=
  h x q rfl (lookup_env1 x q) hex

/-- **Instance**: a local holding an allocation's pointer satisfies `AidOpd`. -/
theorem aidOpd_alloc (ex : Option local_id) (x : local_id) (a : Z) (aid : N) :
    AidOpd ex (env1 x (a, some [aid])) (opd x) := by
  intro y q he hl _
  cases he
  rw [lookup_env1] at hl
  cases hl
  simp [Equiv.Bridge.VPtr.aid?]

/-- **Instance**: `AidOpd` is vacuous at a constant operand. -/
theorem aidOpd_const (ex : Option local_id) (l : Vellvm.Semantics.Handlers.Local.local_env) :
    AidOpd ex l (EXP_Null : exp dtyp) := by
  intro y q he
  cases he

/-- **Mutation**: the wildcard leaf (`wild_inside.ll`'s `%p`) breaks `AidOpd`. -/
theorem not_aidOpd_wild (x : local_id) (a : Z) : ¬ AidOpd none (env1 x (a, none)) (opd x) :=
  fun h => aid_of_aidOpd (q := (a, none)) h (by simp) rfl

/-- **Mutation**: the empty-provenance leaf (a `noprovNil` local) breaks `AidOpd`. -/
theorem not_aidOpd_nil (x : local_id) (a : Z) : ¬ AidOpd none (env1 x (a, some [])) (opd x) :=
  fun h => aid_of_aidOpd (q := (a, some [])) h (by simp) rfl

/-- **The wildcard leaf is an F6 (L0) leaf and no `LivePtr4` pointer**: what `¬ F6.BadWild` refutes
in `livePtr4_accessW`. -/
theorem leafProv6_wild_not_livePtr4 (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (a : Z) :
    LeafProv6 true (a, none) ∧ ¬ LivePtr4 μ m (a, none) := by
  refine ⟨.inr (.inr rfl), ?_⟩
  rintro (⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | h) <;> cases h

/-- `PtrRel.noprovNil` relates the empty-provenance leaf to a `noprov` pointer. -/
theorem ptrRel_noprovNil (ι : Equiv.Bridge.PtrMap) (a : Z) :
    Equiv.Bridge.PtrRel ι (a, some []) (.noprov (BitVec.ofInt 64 a.toInt) none false) :=
  .noprovNil a none false

/-- **Mutation**: a `noprov` pointer is not an `AddrCase4` value, whatever the Vellvm value. -/
theorem noprov_not_addrCase4 (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (v : dvalue)
    (a : BitVec 64) : ¬ AddrCase4 μ m v (.noprov a none false) := by
  rintro (⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, _, _, _, -, -, h, -⟩) <;> cases h

end Equiv.Whole.RelF6LiveWExamples
