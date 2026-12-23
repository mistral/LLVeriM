import Equiv.Whole.GlueF6General
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.MemF6InitAA
import Equiv.Whole.RelocFreshEntryAA
import Equiv.Whole.GlueF6RqKeyExamples
import Equiv.Whole.F6FullAA

/-!
# Entry statements at `Ad0AA`

`GlueF6Full.equiv_F6_of_lock_gen` / `equiv_F6_of_parts_gen` take the entry statements at the entry
agreement `Ad0 p` (`hE0`/`hEA`). On the relocation route `Ad0 p := Ad0AA (R p)`
(`GlueF6RqKeyExamples.Ad0AA`: `AddrAgreeNoArgv`, no mapped id in `R`, and `RegionsR R`), with
`R p := relocR p (F0 p)` (`RelocTestAA`). This file proves those two premises.

The proof is assembly, with no new proof of either conjunct:
* the default entry proof `GlueF6General.entryMain0F6_of_partsI` / `entryArgcF6_of_partsI`,
  generic in `Ad`, applied to (C) at `Ad0AA R` (`MemPtrsEntry6Init.memF6InitMain0_of_ext6` /
  `memF6InitArgc_of_ext6`, also generic in `Ad`);
* (A) at `Ad0AA R` from `MemF6InitAA.memF6_init_main0_ext6_AA` /
  `memF6_init_argc_ext6_AA`: the `MemF6` of (A) keeps its map, and its agreement field becomes
  `Ad0AA R`'s triple, with the unmapped half from `MemF6InitAA.unmapped_of_fresh` and the regions
  from the conclusion's `RegionsR`;
* `R`'s freshness at the entry (`hfresh`), at any `R`, as a premise of the generic forms
  (`entryMain0F6_Ad0AA` / `entryArgcF6_Ad0AA`), and at `R := relocR p (F0 p)` from
  `RelocTestAA.relocR_fresh_main0` / `relocR_fresh_argc` (`entryMain0F6_AA` / `entryArgcF6_AA`).

`AddrAdmInit p` is the init arm of `RunHypF6AA p` (`hr.1.2.1.1`, as in `GlueF6AA`).

Rule 6 is in `GlueF6EntryAAExamples`.
-/

namespace Equiv.Whole.GlueF6EntryAA

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr
open Equiv.Whole.F6 (Entry6)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Equiv.Whole.GlueF6RqKeyExamples (Ad0AA)
open Equiv.Whole.GlueF6GeneralAssembly (partsN lRet6_leaf back0_leaf backA_leaf null0_leaf nullA_leaf)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `R` fresh at `i32 @main()`'s entry: every id up to the counter after `main`'s `va` alloca and
store is not in `R` (`memF6_init_main0_ext6_AA`'s `hfresh`, at every entry). -/
def FreshMain0 (p : Equiv.Fragment.Prog) (R : N → Prop) : Prop :=
  ∀ e, Entry6 p e → ∀ (σ1 σ2 : state) (va : ptr),
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
      (mkState (pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
        Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
    Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
        Ret (σ2, ()) →
    ∀ aid : N, aid.toNat ≤ σ2.state_provenance.toNat → ¬ R aid

/-- `R` fresh at `i32 @main(i32, ptr)`'s entry: every id up to the entry state's counter is not in
`R` (`memF6_init_argc_ext6_AA`'s `hfresh`, at every entry). -/
def FreshArgc (p : Equiv.Fragment.Prog) (R : N → Prop) : Prop :=
  ∀ e, Entry6 p e → ∀ aid : N, aid.toNat ≤ e.2.2.2.1.1.state_provenance.toNat → ¬ R aid

/-- **(A) at `i32 @main()`, at `Ad0AA R`**: `Ext6Main0` at the relocation route's entry agreement,
for every `R` fresh at the entry. -/
theorem ext6Main0_Ad0AA (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    {R : N → Prop} (hR : FreshMain0 p R) :
    Equiv.Whole.MemPtrsEntry6Init.Ext6Main0 p m (Ad := Ad0AA R) := by
  intro e he hbad o hstart sL hrun σ1 σ2 va hal hst
  have hfresh := hR e he σ1 σ2 va hal hst
  obtain ⟨μ0, hE, -, hg⟩ := MemF6InitAA.memF6_init_main0_ext6_AA p m hp hc back0_leaf
    (null0_leaf p m hp hc) R 0 e he hbad o hstart sL hrun σ1 σ2 va hal hst hfresh
  obtain ⟨hM, hrest⟩ := hE
  exact ⟨μ0, { hM with addr := ⟨hM.addr, MemF6InitAA.unmapped_of_fresh hM hfresh, hg⟩ }, hrest⟩

/-- **(A) at `i32 @main(i32, ptr)`, at `Ad0AA R`**: `Ext6Argc` at the relocation route's entry
agreement, for every `R` fresh at the entry. `Ext6Argc`'s `ArgvBlocksHigh` premise is not read
(`memF6_init_argc_ext6_AA` derives it from the run). -/
theorem ext6Argc_Ad0AA (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    {R : N → Prop} (hR : FreshArgc p R) :
    Equiv.Whole.MemPtrsEntry6Init.Ext6Argc p m (Ad := Ad0AA R) := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun _
  have hfresh := hR e he
  obtain ⟨μ0, hE, -, hg⟩ := MemF6InitAA.memF6_init_argc_ext6_AA p m hp hc backA_leaf
    (nullA_leaf p m hp hc) R 0 e he hbad o hstart f pl sL hmi fn hf hty hrun hfresh
  obtain ⟨hM, hrest⟩ := hE
  exact ⟨μ0, { hM with addr := ⟨hM.addr, MemF6InitAA.unmapped_of_fresh hM hfresh, hg⟩ }, hrest⟩

/-- **`EntryMain0F6` at `Ad0AA R`**, for every `R` fresh at the entry: the default entry proof
(`entryMain0F6_of_partsI`) over (C) at `Ad0AA R`. -/
theorem entryMain0F6_Ad0AA (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hadm : Equiv.Whole.GlueF6General.AddrAdmInit p) {R : N → Prop} (hR : FreshMain0 p R) :
    Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad0AA R) :=
  Equiv.Whole.GlueF6General.entryMain0F6_of_partsI (partsN lRet6_leaf) p m hp hc hadm
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitMain0_of_ext6 p m hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Main0_Ad0AA p m hp hc hR))

/-- **`EntryArgcF6` at `Ad0AA R`**, for every `R` fresh at the entry: the default entry proof
(`entryArgcF6_of_partsI`) over (C) at `Ad0AA R`. -/
theorem entryArgcF6_Ad0AA (p : Equiv.Fragment.Prog) (m : Module) (file : String) (hp : InF6 p)
    (hc : CorrP p m) (hadm : Equiv.Whole.GlueF6General.AddrAdmInit p) {R : N → Prop}
    (hR : FreshArgc p R) :
    Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad0AA R) :=
  Equiv.Whole.GlueF6General.entryArgcF6_of_partsI (partsN lRet6_leaf) p m file hp hc hadm
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 p m hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Argc_Ad0AA p m hp hc hR))

/-- `relocR p (F0 p)` is fresh at `i32 @main()`'s entry (`relocR_fresh_main0`). -/
theorem freshMain0_relocR {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    FreshMain0 p (RelocTestAA.relocR p (RelocTestAA.F0 p)) :=
  fun _ he _ _ _ hal hst => RelocTestAA.relocR_fresh_main0 hp he hal hst

/-- `relocR p (F0 p)` is fresh at `i32 @main(i32, ptr)`'s entry (`relocR_fresh_argc`). -/
theorem freshArgc_relocR {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    FreshArgc p (RelocTestAA.relocR p (RelocTestAA.F0 p)) :=
  fun _ he => RelocTestAA.relocR_fresh_argc hp he

/-- **Row 5a, `hE0`**: `EntryMain0F6` at `Ad0AA (relocR p (F0 p))`, under `RunHypF6AA`. -/
theorem entryMain0F6_AA (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) :
    Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad0AA (RelocTestAA.relocR p (RelocTestAA.F0 p))) :=
  entryMain0F6_Ad0AA p m hp hc hr.1.2.1.1 (freshMain0_relocR hp)

/-- **Row 5a, `hEA`**: `EntryArgcF6` at `Ad0AA (relocR p (F0 p))`, under `RunHypF6AA`. -/
theorem entryArgcF6_AA (p : Equiv.Fragment.Prog) (m : Module) (file : String) (hp : InF6 p)
    (hc : CorrP p m) (hr : Equiv.Whole.F6FullAA.RunHypF6AA p) :
    Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad0AA (RelocTestAA.relocR p (RelocTestAA.F0 p))) :=
  entryArgcF6_Ad0AA p m file hp hc hr.1.2.1.1 (freshArgc_relocR hp)

end Equiv.Whole.GlueF6EntryAA
