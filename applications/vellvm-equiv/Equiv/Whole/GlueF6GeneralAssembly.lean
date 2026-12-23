import Equiv.Whole.GlueF6GeneralParts
import Equiv.Whole.EntryF6VEntry
import Equiv.Whole.EntryF6PtrLRet
import Equiv.Whole.EntryF6LSet
import Equiv.Whole.EntryF6PtrMemLog
import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Whole.MemF6InitF6Ext6Argc
import Equiv.Whole.EntryF6NoPad
import Equiv.Whole.MemInvInitF6BackMain0
import Equiv.Whole.MemInvInitF6BackArgc
import Equiv.Whole.MemF6InitF6NullExt6

/-! # The general F6a headline

`GlueF6General.equiv_F6a_of_general'` with every entry premise that is proved plugged in, so
that the general headline (no `NoPtrGlob6`) is one application when the leaves below close:

* `hgi`: `EntryF6PtrInit.globInitPtr6_of_F6`;
* `hG : Entry6GluePartsN`: `GlueF6GeneralParts.Entry6GluePartsN.of_rest` from
  `EntryF6VEntry.vEntry6`, `EntryF6LSet.lQuiet6`/`allSane6`,
  `EntryF6PtrMemLog.memInLogG6` and `EntryF6PtrLRet.lret6`;
* `hMF0`/`hMFA`: (C) `MemPtrsEntry6Init.memF6InitMain0_of_ext6`/`memF6InitArgc_of_ext6` after (A)
  `MemF6InitF6Ext6.memF6_init_main0_ext6`/`MemF6InitF6Ext6Argc.memF6_init_argc_ext6` (both proved),
  whose remaining premises are the `back0`/`backA` and
  `null0`/`nullA` leaves, all proved (`MemInvInitF6Back`, `MemF6InitF6NullExt6`). `noPad`/`noTail`
  are discharged inside (A) by `EntryF6NoPad`.

`GeneralLeaves` lists the leaves; `equiv_F6a_of_leaves` is the headline from it, with no
`sorry`. `hS` (the step parts, `StepPartsF6a.stepParts6_of_F6a`) is
a premise in `equiv_F6a_of_general'`'s shape.

`equiv_F6a_general` instantiates the leaves with the named theorems at the end of this file.
Every leaf is proved: `#print axioms equiv_F6a_general` gives `propext`,
`Classical.choice` and `Quot.sound` only, with `hS` its one premise.

Rule 6: the leaf statements are `Prop` abbreviations of existing statements at every `InF6` program
with `CorrP`; their instances use `EntryF6PtrExamples` for
`LRet6Stmt` and `MemInvInitF6Back`'s rule-6 instance on `entry_f4_ptrinit.ll` for the back maps. -/

namespace Equiv.Whole.GlueF6GeneralAssembly

set_option autoImplicit false

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.Whole.GlueF6General (Entry6GluePartsN)
open Equiv.Whole.MemF6InitF6Ext6 (NullEntry6Main0 NullEntry6Argc)

/-! ## The leaves (all proved, see the end of this file) -/

/-- `NoInitPad m` at every `InF6` program with `CorrP` (`hnp` of (A), which (A) now discharges itself by
`EntryF6NoPad.noInitPad_of_F6`, so this leaf is documentary and not consumed; its F6 form
`EntryF6.noPadF4_of_F6` is stated under `NoPtrGlob6`). -/
def NoInitPad6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m → Equiv.Ops.MemF3InitF4Live.NoInitPad m

/-- `GlobalsNoTail (lower p)` at every `InF6` program with `CorrP` (`hnt` of (A), which (A) now discharges
itself by `EntryF6NoPad.globalsNoTail_of_F6'`, so this leaf is documentary and not consumed; its F6 form
`EntryF6.globalsNoTail_of_F6` is stated under `NoPtrGlob6`). -/
def GlobalsNoTail6Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    Equiv.Ops.MemInvInitF4.GlobalsNoTail (lower p)

/-- `NullEntry6Main0` at every `InF6` program with `CorrP` (`hnull` of (A) at `i32 @main()`). -/
def NullEntry6Main0Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m → NullEntry6Main0 p m

/-- `NullEntry6Argc` at every `InF6` program with `CorrP` (`hnull` of (A) at
`i32 @main(i32, ptr)`). -/
def NullEntry6ArgcStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m → NullEntry6Argc p m

/-- **The leaves of the general headline** (apart from `hS`), each an existing statement, all proved
(`equiv_F6a_general`). `noPad`/`noTail` are documentary: (A) discharges `hnp`/`hnt` itself through
`EntryF6NoPad`, so `equiv_F6a_of_leaves` does not read them. -/
structure GeneralLeaves : Prop where
  /-- (d) LLVM2Lean's set-up returns. -/
  lRet : Equiv.Whole.EntryF6Ptr.LRet6Stmt
  /-- (b) the back map at `i32 @main()`. -/
  back0 : Equiv.Whole.MemInvInitF6Back.MemInvInitBack6Main0Stmt
  /-- (b) the back map at `i32 @main(i32, ptr)`. -/
  backA : Equiv.Whole.MemInvInitF6Back.MemInvInitBack6ArgcStmt
  /-- `hnp` of (A). -/
  noPad : NoInitPad6Stmt
  /-- `hnt` of (A). -/
  noTail : GlobalsNoTail6Stmt
  /-- `hnull` of (A) at `i32 @main()`. -/
  null0 : NullEntry6Main0Stmt
  /-- `hnull` of (A) at `i32 @main(i32, ptr)`. -/
  nullA : NullEntry6ArgcStmt

/-! ## The headline from the leaves -/

/-- `Entry6GluePartsN` from the proved entry statements and `LRet6Stmt`. -/
theorem partsN (hR : Equiv.Whole.EntryF6Ptr.LRet6Stmt) : Entry6GluePartsN :=
  Equiv.Whole.GlueF6GeneralParts.Entry6GluePartsN.of_rest Equiv.Whole.EntryF6VEntry.vEntry6 hR
    Equiv.Whole.EntryF6LSet.lQuiet6 Equiv.Whole.EntryF6LSet.allSane6
    Equiv.Whole.EntryF6PtrMemLog.memInLogG6

/-- `hMF0` of `equiv_F6a_of_general'`: (C) after (A) at `i32 @main()`. -/
theorem memF6InitMain0_of_leaves (hL : GeneralLeaves) :
    ∀ p m, InF6 p → CorrP p m → Equiv.Whole.EntryF6Defs.GlobInitPtr6 (lower p) →
      Equiv.Whole.EntryF6.MemF6InitMain0 p m :=
  fun p m hp hc hgi => Equiv.Whole.MemPtrsEntry6Init.memF6InitMain0_of_ext6 p m hp hc hgi
    (Equiv.Whole.MemF6InitF6Ext6.memF6_init_main0_ext6 p m hp hc hL.back0 (hL.null0 p m hp hc))

/-- `hMFA` of `equiv_F6a_of_general'`: (C) after (A) at `i32 @main(i32, ptr)`. -/
theorem memF6InitArgc_of_leaves (hL : GeneralLeaves) :
    ∀ p m, InF6 p → CorrP p m → Equiv.Whole.EntryF6Defs.GlobInitPtr6 (lower p) →
      Equiv.Whole.EntryF6.MemF6InitArgc p m :=
  fun p m hp hc hgi => Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 p m hp hc hgi
    (Equiv.Whole.MemF6InitF6Ext6Argc.memF6_init_argc_ext6 p m hp hc hL.backA (hL.nullA p m hp hc))

/-- **`equiv_F6a`, any globals, from the leaves**: `equiv_F6a_of_general'` with `hgi`, `hG`,
`hMF0` and `hMFA` discharged. The premises are `GeneralLeaves` and `hS`. -/
theorem equiv_F6a_of_leaves (hL : GeneralLeaves)
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Corr.CorrWith ws (lower p) m → Equiv.Whole.F6.RunHypF6 p →
      Equiv.Whole.ArgvSealedF6.EntrySealedP p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Whole.FileOk file → Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.GlueF6General.equiv_F6a_of_general'
    (fun _ _ hp hc => Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)
    (partsN hL.lRet) (memF6InitMain0_of_leaves hL) (memF6InitArgc_of_leaves hL) hS

/-! ## The leaves

Each theorem below is one leaf, named after its statement and citing the theorem that proves it. -/

/-- `lRet` (d), proved: `EntryF6PtrLRet.lret6`. -/
theorem lRet6_leaf : Equiv.Whole.EntryF6Ptr.LRet6Stmt :=
  Equiv.Whole.EntryF6PtrLRet.lret6

/-- `back0` of (A), proved: `MemInvInitF6Back.memInv_init_F6_main0_back`. -/
theorem back0_leaf : Equiv.Whole.MemInvInitF6Back.MemInvInitBack6Main0Stmt :=
  Equiv.Whole.MemInvInitF6Back.memInv_init_F6_main0_back

/-- `backA` of (A), proved: `MemInvInitF6Back.memInv_init_F6_argc_back`. -/
theorem backA_leaf : Equiv.Whole.MemInvInitF6Back.MemInvInitBack6ArgcStmt :=
  Equiv.Whole.MemInvInitF6Back.memInv_init_F6_argc_back

/-- `hnp` of (A), proved: `EntryF6NoPad.noInitPad_of_F6`. -/
theorem noPad_leaf : NoInitPad6Stmt :=
  fun _ _ hp hc => Equiv.Whole.EntryF6NoPad.noInitPad_of_F6 hp hc

/-- `hnt` of (A), proved: `EntryF6NoPad.globalsNoTail_of_F6'`. -/
theorem noTail_leaf : GlobalsNoTail6Stmt :=
  fun _ _ hp _ => Equiv.Whole.EntryF6NoPad.globalsNoTail_of_F6' hp

/-- `hnull` of (A) at `i32 @main()`, proved: `MemF6InitF6NullExt6.nullEntry6Main0_of_F6`. -/
theorem null0_leaf : NullEntry6Main0Stmt :=
  fun p m hp hc => Equiv.Whole.MemF6InitF6NullExt6.nullEntry6Main0_of_F6 p m hp hc

/-- `hnull` of (A) at `i32 @main(i32, ptr)`, proved: `MemF6InitF6NullExt6.nullEntry6Argc_of_F6`. -/
theorem nullA_leaf : NullEntry6ArgcStmt :=
  fun p m hp hc => Equiv.Whole.MemF6InitF6NullExt6.nullEntry6Argc_of_F6 p m hp hc

/-- **`equiv_F6a`, any globals**: `equiv_F6a_of_leaves` at the named leaves above. The
only premise is `hS`. -/
theorem equiv_F6a_general
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Corr.CorrWith ws (lower p) m → Equiv.Whole.F6.RunHypF6 p →
      Equiv.Whole.ArgvSealedF6.EntrySealedP p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Whole.FileOk file → Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  equiv_F6a_of_leaves
    ⟨lRet6_leaf, back0_leaf, backA_leaf, noPad_leaf, noTail_leaf, null0_leaf, nullA_leaf⟩ hS

end Equiv.Whole.GlueF6GeneralAssembly
