import Equiv.Ops.MemInvInitF4
import Equiv.Corr.FragmentF5
import Equiv.Whole.EntryF6Defs
import Equiv.Whole.RelF6Defs

/-!
# The entry map with pointer-typed globals (statements)

`memInv_init_F4_main0_back` / `memInv_init_F4_argc_back` (`MemF6InitF6`) give
the map `μ0` at `@main`'s entry, with the back map (every mapped allocation is a global's at block
`j + 1`, or `argv`'s), at `ModF4 q m`. They go through `MemInvInitF4.post_initG_back`, whose parts
fail with pointer initialisers:

* `heval_of` (`initModule_run_inv`'s `heval`): `Const.eval` of a pointer constant reads the address
  table, so it is not a state-free `pure v` (`EntryF6Ptr.LQuiet6Stmt`'s root cause);
* `memInv_coreG` and `global_init`: each initialiser's `ValRel` is at `PtrMap.empty`, so a pointer
  leaf `@g` is not related (it needs `μ0.ι`, which maps `@g`'s aid to its block);
* `side_L`'s `NoFrag`: a pointer global holds `.frag` bytes.

This file states the two F6 versions as named `Prop`s.
Each is the F4 statement with `ModF4 q m` replaced by `EntryF6Defs.ModF6 q m` and
`EntryF6Defs.GlobInitPtr6 q` (every initialiser meets `GInit6` at the set-up genv), and with
`PtrFragCanon` removed from the conclusion. `NoFrag` was never in the F4 `_back` conclusions.
`PtrFragCanon` is rebuilt downstream from the initial `LockF6` (via
`memF6_init_{main0,argc}_ext6`, which consumes these statements). The other premises (`hba`, `VPre`,
`GlobalsLow`, the LLVM2Lean run) and the remaining conclusion conjuncts are the F4 text unchanged.

`ModF4 q m → ModF6 q m` (`modF6_of_modF4`), and `ModF6` holds on `entry_f4_ptrinit.ll`
(`@p = global ptr @g`) where `ModF4` fails (`EntryF6PtrExamples.modF6_PB_not_modF4`), so the
statements cover strictly more modules than the F4 ones.

Both statements also take `Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident))`: no LLVM2Lean
function or declaration has a global's name. `ModF6` carries only Vellvm's name `Nodup`. Without
`GlobOnly`, a pointer leaf `@h` of an initialiser can be related (`ConstRel`'s `.func`/`.decl` arms,
since `atomD5` accepts any global name) to an LLVM2Lean function or declaration of the same name. Its
initialiser then stores a code-block pointer, which `μ0` leaves unmapped, and `MemInv` fails. Under
`ModF4` this could not arise, because `memTyD5` is pointer-free. `GlobOnly` follows from the program
correspondence (`globOnly_of_corrWith`), which has the LLVM2Lean names `Nodup`.
-/

namespace Equiv.Whole.MemInvInitF6Back

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain
open Equiv.Whole.EntryF6Defs (ModF6 GlobInitPtr6)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`i32 @main()`'s entry map with the back map, F6** (`MemF6InitF6.memInv_init_F4_main0_back` at
`ModF6` and `GlobInitPtr6`, without `PtrFragCanon`). -/
def MemInvInitBack6Main0Stmt : Prop :=
  ∀ {q : mcfg dtyp} {m : Module}, ModF6 q m → GlobInitPtr6 q →
    Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident)) →
    mcfg_block_addresses q = [] → ∀ {s0 : FusedS}, VPre q s0 → GlobalsLow q s0.2.2 →
    ∀ (o : Orc) (sL : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1) ∧
      (∀ aid, RelF6.ArgvAid aid → VOnly μ0.ι μ0.vo aid)

/-- **`i32 @main(i32, ptr)`'s entry map with the back map, F6** (`MemF6InitF6.memInv_init_F4_argc_back`
at `ModF6` and `GlobInitPtr6`, without `PtrFragCanon`): after `mainSetupL` (file `"todo"`), the map
also relates `argv` (ids 1/2) and the back map has `argv`'s disjunct. -/
def MemInvInitBack6ArgcStmt : Prop :=
  ∀ {q : mcfg dtyp} {m : Module}, ModF6 q m → GlobInitPtr6 q →
    Equiv.Corr.GlobOnly m (q.m_globals.map (·.g_ident)) →
    mcfg_block_addresses q = [] → ∀ {s0 : FusedS}, VPre q s0 → GlobalsLow q s0.2.2 →
    ∀ (f : FnId) (o : Orc) (pl : Ptr) (sL : St),
      (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsBlk μ0 q m s0.2.2 sL.mem ∧
      μ0.pad = padF4 m ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) →
        (∃ j, j < q.m_globals.length ∧ b = j + 1 ∧ ¬ RelF6.ArgvAid aid) ∨
        (RelF6.ArgvAid aid ∧ sL.mem.blocks.size ≤ b + 2 ∧
          ∃ k, sL.mem.meta? b = some k ∧ k.live = .alive ∧ k.kind = .global ∧ k.unnamed = false)) ∧
      (∀ aid, RelF6.ArgvAid aid → 0 < μ0.size aid) ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false)

/-- **`GlobOnly` from the correspondence**: `CorrWith`'s global/declaration/function name `Nodup` and
its globals' `GlobalRel` (`Equiv.Corr.globOnly_of`). The consumers of the two statements discharge
their `GlobOnly` premise with this, not with a positional projection of `CorrWith`. -/
theorem globOnly_of_corrWith {ws : List Equiv.Corr.FnWit} {q : mcfg dtyp} {m : Module}
    (hw : Equiv.Corr.CorrWith ws q m) : Equiv.Corr.GlobOnly m (Equiv.Corr.globNamesD q) :=
  Equiv.Corr.globOnly_of hw.globals hw.2.2.2.2.2.2.1

end Equiv.Whole.MemInvInitF6Back
