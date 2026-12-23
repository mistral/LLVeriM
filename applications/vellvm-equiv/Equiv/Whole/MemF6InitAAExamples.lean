import Equiv.Whole.MemF6InitAA
import Equiv.Whole.MemF6InitF6Ext6ArgcExamples
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.RelF6AdCarryExamples

/-!
# Rule 6 for `MemF6InitAA`

* **Instance, a real entry with a non-empty fresh `R`** (`memF6_init_argc_AA_PC`):
  `MemF6InitAA.memF6_init_argc_ext6_AA` at `argc_ptrinit.ll` (`MemF6InitF6Ext6ArgcExamples.PC`/`mC`,
  `InF6` and `CorrP` discharged, `MemInvInitF6Back`/`NullEntry6Argc` by the proved leaves of
  `GlueF6GeneralAssembly`), at `R := Rpast σ` (every id past the entry's provenance counter,
  `Rpast_nonempty`): `MemF6 … (AdAA R K)` and the regions at the entry, for every `K`. The binders
  before the conclusion are those of `MemF6InitArgc` (inhabited at the zero oracle:
  `MemF6InitF6Ext6ArgcExamples.argcBinders_PC`).
* **Instance, a real `i32 @main()` entry** (`memF6_init_main0_AA_PB`): `memF6_init_main0_ext6_AA`
  at `entry_f4_ptrinit.ll` (`MemInvInitF4ModExamples.PB`/`mB`, leaves discharged), at
  `R := Rpast σ2`, with `σ2` the state after `main`'s `va` alloca and store (where the main0 form's
  `MemF6`, and so its freshness premise, is taken). Its `band` clause is vacuous (`argv` is
  Vellvm-only there).
* **Instance, concrete** (`fresh_ok`): an unrelocated block (allocation `3`, as a global at Vellvm's
  base `24`, `RelF6AddrExceptExamples.μR`), with a non-empty `R := (· = 4)` that is fresh (no mapped
  id): `adAA_of_noArgv` gives `AdAA` and the regions hold.
* **Mutation, an `R` with an id already mapped at entry**:
  * `not_fresh_of_mapped`: a mapped id in `R` refutes the freshness premise `hfresh` of the `_AA`
    forms, at any `MemF6` state (a mapped id is at most the provenance counter).
  * `mapped_R_fails`: at the same state as `fresh_ok`, `R := (· = 3)` contains the mapped
    unrelocated id. `AddrAgreeNoArgv` still holds, but `RelocAgree` (`RelF6AddrExceptExamples.reloc_unmoved_fails`),
    `RegionsR` (its `reloc` clause: `24 < argvLow + 2^34`) and so `AdAA` fail.
-/

namespace Equiv.Whole.MemF6InitAAExamples

open LLVM2Lean FVM LLVM2Lean.IR
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr
open Equiv.Bridge (MemMap PtrMap VState)
open Equiv.Whole.RelF6 (MemF6 ArgvAid AddrAgreeNoArgv AdAA RelocAgree adAA_of_noArgv)
open Equiv.Whole.RelF6.Reloc (RegionsR)
open Equiv.Whole.F6 (Entry6 BadPlaceInit)
open Equiv.Whole.GlueF6 (StartsInit6)
open Equiv.Whole.MemF6InitF6Ext6ArgcExamples (PC mC inF6_PC corrP_PC)
open Equiv.Whole.RelF6.AddrExceptExamples (K μR heapAt blockOf_μR not_argv3)

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## A real entry -/

/-- The ids allocated after state `σ`: fresh at `σ` by construction. -/
def Rpast (σ : VState) (a : N) : Prop := σ.state_provenance.toNat < a.toNat

/-- `Rpast σ` is not empty: the next allocation id is in it. -/
theorem Rpast_nonempty (σ : VState) :
    Rpast σ (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance) :=
  Equiv.Ops.next_provenance_toNat_gt _

/-- **Instance (real entry, `i32 @main(i32, ptr)`)**: at `argc_ptrinit.ll`, the entry state is
`MemF6` at `AdAA (Rpast σ) K` with the regions, for the map of (A), for every `K`. -/
theorem memF6_init_argc_AA_PC (K : Int) :
    ∀ e, Entry6 PC e → ¬ BadPlaceInit (Equiv.Corr.lower PC) e.2.2.2.1 → ∀ o : Orc,
    StartsInit6 mC e.2.2.2.1 o →
    ∀ (f : FnId) (pl : Ptr) (sL : St), Equiv.Whole.mainIdx mC = some f →
    ∀ fn : Func, mC.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    (Equiv.Sim.L.mainSetupL mC f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    ∃ μ0, MemF6 μ0 e.2.2.2.1.1 sL.mem false (AdAA (Rpast e.2.2.2.1.1) K) ∧
      RegionsR (Rpast e.2.2.2.1.1) μ0.ι sL.mem := by
  intro e he hbad o hs f pl sL hmi fn hf hty hrun
  obtain ⟨μ0, -, hM, hg⟩ := MemF6InitAA.memF6_init_argc_ext6_AA PC mC inF6_PC corrP_PC
    GlueF6GeneralAssembly.backA_leaf (GlueF6GeneralAssembly.nullA_leaf PC mC inF6_PC corrP_PC)
    (Rpast e.2.2.2.1.1) K e he hbad o hs f pl sL hmi fn hf hty hrun
    (fun aid h hr => by unfold Rpast at hr; omega)
  exact ⟨μ0, hM, hg⟩

/-- **Instance (real entry, `i32 @main()`)**: at `entry_f4_ptrinit.ll` (`PB`/`mB`, `InF6` and
`CorrP` discharged, `hB0`/`hnull` by the proved leaves), the state `σ2` after `main`'s `va` alloca
and store is `MemF6` at `AdAA (Rpast σ2) K` with the regions, for the map of (A), for every `K`.
`σ2` is the state the freshness premise is taken at, not `Entry6`'s. -/
theorem memF6_init_main0_AA_PB (K : Int) :
    ∀ e, Entry6 Equiv.Ops.MemInvInitF4ModExamples.PB e →
    ¬ BadPlaceInit (Equiv.Corr.lower Equiv.Ops.MemInvInitF4ModExamples.PB) e.2.2.2.1 → ∀ o : Orc,
    StartsInit6 Equiv.Ops.MemInvInitF4ModExamples.mB e.2.2.2.1 o →
    ∀ sL : St, (letI : Who := Who.main;
      (initModule Equiv.Ops.MemInvInitF4ModExamples.mB : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∀ (σ1 σ2 : state) (va : ptr),
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
          Ret (σ2, ()) →
      ∃ μ0, MemF6 μ0 σ2 sL.mem.pushFrame false (AdAA (Rpast σ2) K) ∧
        RegionsR (Rpast σ2) μ0.ι sL.mem.pushFrame := by
  intro e he hbad o hs sL hrun σ1 σ2 va hal hst
  obtain ⟨μ0, -, hM, hg⟩ := MemF6InitAA.memF6_init_main0_ext6_AA
    Equiv.Ops.MemInvInitF4ModExamples.PB Equiv.Ops.MemInvInitF4ModExamples.mB
    Equiv.Whole.EntryF6Examples.inF6_PB Equiv.Ops.MemInvInitF4ModExamples.corrP_PB
    GlueF6GeneralAssembly.back0_leaf
    (GlueF6GeneralAssembly.null0_leaf _ _ Equiv.Whole.EntryF6Examples.inF6_PB
      Equiv.Ops.MemInvInitF4ModExamples.corrP_PB)
    (Rpast σ2) K e he hbad o hs sL hrun σ1 σ2 va hal hst
    (fun aid h hr => by unfold Rpast at hr; omega)
  exact ⟨μ0, hM, hg⟩

/-! ## A concrete entry-like state -/

/-- Allocation `4`: not mapped in `μR` (which maps only `3`). -/
def Rf (a : N) : Prop := a = N.ofNat 4

/-- `heapAt 24`'s block `1`, at Vellvm's base `24` (an unrelocated block, as a global). -/
theorem noArgv_24 : AddrAgreeNoArgv μR.ι (heapAt 24) :=
  (Equiv.Whole.RelF6.AddrExceptExamples.reloc_unmoved_fails).1

/-- The regions at a fresh `R`: the block ends below `argvLow`, nothing is `argv`'s or relocated. -/
theorem regions_fresh : RegionsR Rf μR.ι (heapAt 24) where
  low aid b _ k _ _ hb hk := by
    obtain ⟨rfl, rfl, -⟩ := blockOf_μR hb
    simp only [heapAt, Equiv.Ops.MemF3Examples.mem1, Mem.meta?] at hk; cases hk
    decide +kernel
  band aid _ _ _ hA hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd hA not_argv3
  reloc aid _ _ _ hr hb _ := by
    obtain ⟨rfl, -, -⟩ := blockOf_μR hb; exact absurd hr (by unfold Rf; decide)

/-- **Instance (non-empty fresh `R`)**: `adAA_of_noArgv` at `R := (· = 4)`, whose id is unmapped. -/
theorem fresh_ok : AdAA Rf K μR.ι (heapAt 24) :=
  adAA_of_noArgv (fun aid _ hb hr => by
      obtain ⟨rfl, -, -⟩ := blockOf_μR hb
      exact absurd hr (by unfold Rf; decide))
    noArgv_24 regions_fresh

/-! ## Mutations: an id already mapped at entry -/

/-- **Mutation (`hfresh`)**: an `R` containing a mapped id is not fresh at any `MemF6` state. -/
theorem not_fresh_of_mapped {R : N → Prop} {μ : MemMap} {σ : VState} {mem : Mem} {wild : Bool}
    {Ad : PtrMap → Mem → Prop} (hM : MemF6 μ σ mem wild Ad) {aid : N} {e : BlockId × Z}
    (hb : μ.ι.blockOf aid = some e) (hr : R aid) :
    ¬ (∀ aid, aid.toNat ≤ σ.state_provenance.toNat → ¬ R aid) :=
  fun h => h aid (hM.inv.prov.1 aid e hb) hr

/-- **Mutation (concrete)**: `R := (· = 3)` contains the mapped unrelocated id `3`. The default
agreement holds, but `RelocAgree`, `RegionsR` and `AdAA` all fail. -/
theorem mapped_R_fails :
    AddrAgreeNoArgv μR.ι (heapAt 24) ∧
      ¬ RelocAgree Equiv.Whole.RelF6.AddrExceptExamples.R K μR.ι (heapAt 24) ∧
      ¬ RegionsR Equiv.Whole.RelF6.AddrExceptExamples.R μR.ι (heapAt 24) ∧
      ¬ AdAA Equiv.Whole.RelF6.AddrExceptExamples.R K μR.ι (heapAt 24) := by
  refine ⟨noArgv_24, Equiv.Whole.RelF6.AddrExceptExamples.reloc_unmoved_fails.2, fun h => ?_,
    fun h => Equiv.Whole.RelF6.AddrExceptExamples.reloc_unmoved_fails.2 h.2.1⟩
  have := (h.reloc (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl).1
  revert this; decide +kernel

end Equiv.Whole.MemF6InitAAExamples
