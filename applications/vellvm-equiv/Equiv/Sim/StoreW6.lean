import Equiv.Sim.LdStW6
import Equiv.Sim.InstrF6StoreW

/-!
# The `store` class at full F6: statement

`LdStW6.StoreSimW6` is the target, `CodeStep6 … (cls6 = .store) true`, which
`WalkOkF6.walkStep6On_of_simW` consumes. The statement uses `MemF6 … wild` on `CodeStep6`'s input
and `CodeOk6A`'s output, and the pairing clause `WildPairsF6.EnvRel6 wild`.

| Name | Kind | Content |
|---|---|---|
| `StoreW6Stmt` | statement (`Prop`) | `StoreSimW6` from `storeSim6`'s premises less `SerFragFacing`: `CorrWith`, `CorrP`, `InF6`, `RunHypF6`, `ArgvSealedOpd` |

## Premises

`InstrF6Mem.storeSim6` (F6a) takes `CorrWith`, `CorrP`, `InF6`, `RunHypF6`, `ArgvSealedOpd` and
`SerFragFacing`. At `wild := true`:

* `SerFragFacing` (F6a's form, with `valNoprov w = false`) is replaced by
  `SerFragFacingW.serFragFacingW`, which is proved. Its pairing premise is `WildPairV v w`
  (stated over the `Prop`, no `Bool` twin); it comes from `CodeStep6`'s input
  `EnvRel6 true` (a local operand's `WildPairs6` conjunct) or from the operand's shape (a global's `(a, some [aid])` against `.val`,
  `null` against `.val`). So it is not a named premise.
* `ArgvSealedOpd` is unchanged (the address's aid is not `argv`'s; discharged by
  `ArgvSealedF6.argvSealed_opd`).
* No new premise. `CodeOk6A`'s output has no `MemPtrsLive6` conjunct (that is `InvF6`'s, kept by the
  walk through `MemPtrsCode6 p F true`).

## Proof plan

`Equiv.Sim.StoreW6Proof` contains `storeSim6W : StoreW6Stmt`; its module docstring lists the F6a
facts replaced. The plan is:

* `store_sim6AW`: `InstrF6Mem.store_sim6A` with `MemF6 … true` in and out (`InstrF6StoreW.MemF6.storeW`),
  `hval`'s `valNoprov w = false` replaced by `WildPairV dv w`, and `hpre`'s `q.2 ≠ none` dropped
  (`PtrBytesOk … true` asks only `InRange64`).
* The address through `addr_opd6W`, `livePtr4_accessW_memF6`; `¬ Bad6`'s
  `BadWild` excludes a wildcard address.
* The stored value through `opd_val6` at `LocalsLive6 … true`: `ValRel` from `EnvRel6.toEnvRel`, range
  from `¬ BadStoreRange`, pairing as above.
* `StepSide6` as at F6a (locals unchanged, `LeafConcl4` from `atomAids5`, `RootsF4` kept).

## Rule 6

* The pairing's instance and mutations are `WildPairsF6`'s (`wildPair_noprovWild`,
  `not_wildPair_nullBlockWild`/`noprovNil`) and `SerFragFacingW.Examples`.
* `wild := true` is load-bearing in `StoreSimW6`'s conclusion through `MemF6 … true`: a stored
  `(a, none)` byte meets `PtrBytesOk … true`'s condition and not `PtrBytesOk … false`'s
  (`storeW_byteOk` / `not_storeW_byteOk`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Bridge (PtrMap PtrRel ValRel ValRelFields ValRelElts VPtr)
open LLVM2Lean.IR (Val PPtr)
open Equiv.Whole.WildPairsF6 (WildPair WildPairV)
set_option autoImplicit false

namespace Equiv.Sim.StoreW6

/-! ## The statement -/

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
  (o : FVM.Orc)

/-- **The `store` class at full F6, from `storeSim6`'s premises less `SerFragFacing`** (module
docstring): `CorrWith`, `CorrP`, `InF6`, `RunHypF6` and `ArgvSealedOpd`. The pairing that
`serFragFacingW` needs is read from `CodeStep6`'s input `EnvRel6 true`, so it is not a premise. -/
def StoreW6Stmt : Prop :=
  Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m → Equiv.Corr.CorrP p m →
    Equiv.Fragment.InF6 p → Equiv.Whole.F6.RunHypF6 p →
    Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F →
    Equiv.Sim.LdStW6.StoreSimW6 p ws m F genv o

end

/-! ## Rule 6 -/

namespace Examples

/-- `PtrBytesOk … true`'s condition on a stored byte's pointer is `InRange64`. -/
theorem storeW_byteOk (a : Z) (h : Equiv.Bridge.InRange64 (a, none)) :
    Equiv.Bridge.InRange64 (a, none) := h

/-- Mutation: `PtrBytesOk … false`'s condition (`InRange64 p ∧ p.2 ≠ none`) refuses a stored
`(a, none)` byte, so `StoreSimW6`'s `MemF6 … true` output is not `MemF6 … false`. -/
theorem not_storeW_byteOk (a : Z) : ¬ (Equiv.Bridge.InRange64 (a, none) ∧ (a, none).2 ≠ (none : Option (List N))) :=
  fun h => h.2 rfl

end Examples

end Equiv.Sim.StoreW6
