import Equiv.Sim.InstrF6Mem
import Equiv.Whole.PtrOpI2PF6

/-!
# The `load` and `store` classes at `wild := true` (statements)

Full F6 (with `inttoptr`) runs the block walk at `RelF6.InvF6 … true`, and
`WalkOkF6.walkStep6On_of_simW` turns `CodeStep6 P true` into `WalkStep6On P true`. Every class
therefore owes `WalkOkF6.CodeStep6 p ws m F genv o P true`. `CodeStep6` is not monotone in `wild`
(its `InvF6` premise and its `LocalsLive6` conclusion both weaken), so `InstrF6Mem.loadSim6` /
`storeSim6` (at `false`) do not give it. This file states the two class targets and the load's
statement. **Statements only**: no proof is given here and no `sorry` is used.

## Statements

| name | kind | content |
|------|------|---------|
| `LoadSimW6` | target (`Prop`) | `CodeStep6 … true` at the `load` heads (`cls6 = .load`) |
| `StoreSimW6` | target (`Prop`) | `CodeStep6 … true` at the `store` heads (`cls6 = .store`) |
| `LoadW6Stmt` | statement (`Prop`) | `LoadSimW6` from `loadSim6`'s premises: `CorrWith`, `CorrP`, `InF6`, `RunHypF6`, `ArgvSealedMem` |

`LoadW6Stmt`'s premises are `InstrF6Mem.loadSim6`'s, unchanged: no new named premise. What changes
is inside the proof, against the wild-general twins of the facts `loadSim6` reads at `false`:
* the address operand: `AddrOpdF6W.addr_opd6W` with `hW : AidOpd` from `¬ F6.BadWild`
  (`RelF6LiveW.aidOpd_access`) for `addr_opd6`'s `hN : NoNoprov ρ`;
* the address's `LivePtr4` (`hLe`): `RelF6LiveW.livePtr4_accessW_memF6` over `LiveF6 … true`, with
  `¬ BadWild` next to `¬ BadDangling`;
* the loaded value: memory bytes' pointers satisfy `MemPtrsByte6`'s (L0). The wildcard-byte form
  of (L0) also admits `p.2 = none`. LLVM2Lean's `PPtr.decode` then
  reads the bytes back as an unstamped `.noprov a none false none`, which is today's
  `PtrRel.noprovWild` against Vellvm's `(a, none)`. So the load needs no stamp (`loadW_valRel`), and
  the post-state needs `LivePtr6 … true` and `RelF6.NoprovOk6 true` (`loadW_leaf`,
  `loadW_env`). `MemF6` is named, not unfolded, in `CodeStep6`, so the byte-level change to it does
  not change this statement;
* `localsLive6_of_liveF6`, `ExcusedF6Load.load_excused_bad4`, `LoadPostF6.loadPost_livePtr6` and
  `OpSimF6.LocalsLive6.add` (all at `false` today) get `wild`-general forms. The last one drops its
  `valNoprov w = false` premise at `true`.

## The store: target only

`StoreSimW6` is **refutable** under the current `MemF6` lock. At `wild := true` a reached `store` may
write an `inttoptr` result `(a, none)` (`wild_inside.ll`'s `%p`). Vellvm writes `BYTE_Pointer (a, none)` bytes
there, and today's `MemF6` lock rejects them: `PtrFragCanonRange.PtrBytesOk` asks `p.2 ≠ none`, and
`MemPtrsF6Defs.MemPtrsByte6` (L0) asks `p.2 = some [aid] ∨ p.2 = some []`. The step is ok on both sides,
not UB, so `CodeSim6A`'s UB arm does not help. `InstrF6Store.SerFragFacing` also assumes
`valNoprov w = false`, which a stored `noprov` breaks.

## Rule 6

* `cls6` picks out a `load` and a `store` (non-vacuity of the class predicates).
* `loadW_valRel`: **instance**, the value a `load` of a stored wild pointer gives on both sides is
  `ValRel`-related through today's `PtrRel.noprovWild`, with LLVM2Lean's stamp `none`.
* `loadW_leaf` / `not_loadW_leaf`: that value's Vellvm leaf `(a, none)` is a `LivePtr6 … true`
  leaf and not a `LivePtr6 … false` one. `loadW_env` / `not_loadW_env`: an environment holding
  LLVM2Lean's side satisfies `NoprovOk6 true` and not `NoprovOk6 false`. So `wild := true` in
  `LoadSimW6`'s conclusion is load-bearing: at `false`, a load of a stored wild pointer has no
  `CodeOk6A` post-state.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (MemMap)
open Equiv.Whole.WalkStepF6 (cls6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.LdStW6

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)

/-- **Target: the `load` class at full F6** (`wild := true`): `InstrF6Mem.loadSim6`'s conclusion at
the full-F6 block invariant, which `WalkOkF6.walkStep6On_of_simW` consumes. -/
def LoadSimW6 : Prop :=
  Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .load) true

/-- **Target: the `store` class at full F6** (`wild := true`). Refutable while the lock and
`MemPtrsByte6` cannot hold wildcard pointer bytes (module docstring). No declaration takes or
concludes it yet. -/
def StoreSimW6 : Prop :=
  Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .store) true

/-- **The `load` class at full F6, from `loadSim6`'s premises** (module docstring). The proof is
`LdStW6Load.loadSim6W : LoadW6Stmt p ws m F genv o` (in `Equiv.Sim.LdStW6Load`); it reads its address
operand through `addr_opd6W`/`livePtr4_accessW_memF6`, its loaded leaves
through `MemPtrsLive6 … true` (`LoadPostF6W`, no `.weaken`), its bytes through `MemF6 … true`
(`InstrF6MemW`) and the new local's `WildPairV` through `LoadWildPairF6W.load_wildPairV6W`. -/
def LoadW6Stmt : Prop :=
  Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m → Equiv.Corr.CorrP p m →
    Equiv.Fragment.InF6 p → Equiv.Whole.F6.RunHypF6 p →
    Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F →
    LoadSimW6 p ws m F genv o

end

/-! ## Rule 6 -/

/-! ### The class predicates are not vacuous -/

example (t : dtyp) (e : texp dtyp) (anns : List (annotation dtyp)) :
    cls6 (INSTR_Load t e anns) = .load := rfl

example (v e : texp dtyp) (anns : List (annotation dtyp)) :
    cls6 (INSTR_Store v e anns) = .store := rfl

/-! ### A load of a stored wild pointer -/

section Rule6
open Equiv.Whole.WalkOkF6 (LivePtr6)
open Equiv.Whole.RelF6 (NoprovOk6)

/-- **Instance**: Vellvm's reloaded `(a, none)` and LLVM2Lean's decoded `.noprov a none false none`
(`PPtr.decode` drops the stamp) are related by today's `PtrRel.noprovWild`: the load needs no stamp. -/
theorem loadW_valRel (ι : Equiv.Bridge.PtrMap) (a : Z) :
    Equiv.Bridge.ValRel ι (.DTYPE_Base .DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (a, none)))
      (.ptr (.noprov (BitVec.ofInt 64 a.toInt) none false)) :=
  .ptr _ _ (.noprovWild a none false)

/-- **Instance**: the loaded Vellvm leaf is a full-F6 locals leaf. -/
theorem loadW_leaf (μ : MemMap) (mem : LLVM2Lean.IR.Mem) (a : Z) :
    LivePtr6 μ mem (a, none) true :=
  Equiv.Whole.PtrOpI2PF6.livePtr6_true_wild μ mem a

/-- **Mutation**: it is not an F6a locals leaf, so `LoadSimW6` at `false` would have no post-state. -/
theorem not_loadW_leaf (μ : MemMap) (mem : LLVM2Lean.IR.Mem) (a : Z) :
    ¬ LivePtr6 μ mem (a, none) false :=
  Equiv.Whole.PtrOpI2PF6.not_livePtr6_false_wild μ mem a

/-- **Instance**: an environment holding LLVM2Lean's loaded value satisfies the full-F6 clause. -/
theorem loadW_env (a : Z) :
    NoprovOk6 true #[.ptr (.noprov (BitVec.ofInt 64 a.toInt) none false none)] :=
  Equiv.Whole.PtrOpI2PF6.noprovOk6_true_wild _ none

/-- **Mutation**: it breaks the F6a clause (`NoNoprov`). -/
theorem not_loadW_env (a : Z) :
    ¬ NoprovOk6 false #[.ptr (.noprov (BitVec.ofInt 64 a.toInt) none false none)] :=
  Equiv.Whole.PtrOpI2PF6.not_noprovOk6_false_noprov _

end Rule6

end Equiv.Sim.LdStW6
