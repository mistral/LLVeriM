import Equiv.Whole.RelocTestAA
import Equiv.Whole.FnF4AggI64RunHypPtr0
import Equiv.Whole.AllocaSimGlueF6

/-!
# `relocR p (F0 p)` is fresh at the entry

Conjunct (i): no id at or below the entry's provenance counter is
in the glue's relocated set `R p := relocR p (F0 p)`, in the `hfresh` form
(`MemF6InitAA.memF6_init_main0_ext6_AA` / `memF6_init_argc_ext6_AA`):
`∀ aid, aid.toNat ≤ σ.state_provenance.toNat → ¬ relocR p (F0 p) aid`, at

* `σ := e.2.2.2.1.1` (`i32 @main(i32, ptr)`, Entry6's state): `relocR_fresh_argc`;
* `σ := σ2` (`i32 @main()`, after main's varargs `alloca` + `store`): `relocR_fresh_main0`.

Both hold for every entry `e` (not only the chosen one): the entry state `s0` is unique
(`F6Oracle.entry6_s0`), `@main`'s entry raises the counter by exactly one (`mainEntry_prov`), and
every relocated id is the next id at a reached `malloc` head, above the entry position's counter
(`relocR_gt_s0`, by `reach6_from_entry` and `vsteps6_mono`). The map form (`relocR_unmapped`, from a
`ProvBound`) and `argv`'s ids (`relocR_not_argv_F0`) follow.

`RelocFreshEntryAAExamples`: heap_gap.ll.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.LLVMEvents
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 Entry6)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA

/-- **`@main`'s varargs `alloca` + `store` raise the counter by exactly one**: the `alloca` takes
`next_provenance` (`AllocaAux.alloca_run`), the `store` keeps the counter (`store_prov`). -/
theorem va_prov {dt : dtyp} (hv : dtyp_eqb dt (DTYPE_Base DTYPE_Void) = false) {ms : _} {pr : N}
    {σ1 σ2 : Equiv.Bridge.VState} {va : Vellvm.Semantics.Interfaces.Pointer.ptr} {v : dvalue}
    (hA : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca dt 1 none))
      (mkState ms pr) = ITree.Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hS : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer va)) v)) σ1 = ITree.Ret (σ2, ())) :
    σ2.state_provenance.toNat = pr.toNat + 1 := by
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  injection hva with hva
  rw [← hva] at hS'
  have hp2 := Equiv.Whole.FnF4AggI64RunHypPtr0.store_prov σ1 _ _ _ _ hS'
  have hp1 : σ1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance pr := by
    rw [← hσ1]; rfl
  rw [hp2, hp1]
  exact Equiv.Bridge.Num.N_succ_toNat _

/-- **`@main`'s entry position has counter `s0`'s plus one** (`VMainEntry`: push, varargs `alloca`,
`store`; `va_prov`). -/
theorem mainEntry_prov {q : mcfg dtyp} {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)}
    {s0 : FusedS} {x0 : VPos} (h : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0) :
    x0.st.1.state_provenance.toNat = s0.1.state_provenance.toNat + 1 := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := h
  have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
    cases vs <;> rfl
  exact va_prov hnv hA hS

/-- **A relocated id of an entry's table is above the entry state's counter plus one** (per `F`):
the id is the next id at a reached `malloc` head, which is reached from the entry position
(`reach6_from_entry`), whose counter is `s0`'s plus one (`mainEntry_prov`). -/
theorem relocR_gt_s0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {aid : N}
    (h : relocR p e.1 aid) : e.2.2.2.1.1.state_provenance.toNat + 1 < aid.toNat := by
  obtain ⟨y, hy, -, rfl, -⟩ := h
  have h1 : Equiv.Whole.ProvGe2F6.pv e.2.2.2.2.st ≤ Equiv.Whole.ProvGe2F6.pv y.st :=
    Equiv.Whole.ProvGe2F6.vsteps6_mono (Equiv.Whole.ProvMonoF6.runProvMono e.1)
      (reach6_from_entry hp he hy)
  have h2 := Equiv.Ops.next_provenance_toNat_gt y.st.1.state_provenance
  have h3 := mainEntry_prov he.2.1
  unfold Equiv.Whole.ProvGe2F6.pv at h1
  omega

/-- **`hfresh` per table** (the form the `F0` lemmas below instantiate at the chosen entry): for an
entry `e`, no id at or below a counter of at most `s0`'s plus one is in `relocR p e.1`. -/
theorem relocR_fresh_entry {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {n : Nat}
    (hn : n ≤ e.2.2.2.1.1.state_provenance.toNat + 1) :
    ∀ aid : N, aid.toNat ≤ n → ¬ relocR p e.1 aid := by
  intro aid hle h
  have := relocR_gt_s0 hp he h
  omega

/-- **A relocated id of the glue's set `relocR p (F0 p)` is above every entry state's counter plus
one**: `F0 p` is the chosen entry's table (`F0_spec`), and every entry has the same `s0`
(`F6Oracle.entry6_s0`). -/
theorem relocR_F0_gt {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {aid : N}
    (h : relocR p (F0 p) aid) : e.2.2.2.1.1.state_provenance.toNat + 1 < aid.toNat := by
  obtain ⟨hc, hF⟩ := F0_spec ⟨e, he⟩
  rw [← hF] at h
  have h1 := relocR_gt_s0 hp hc h
  rw [Equiv.Whole.F6.entry6_s0 hc he] at h1
  exact h1

/-- **`hfresh` at any state below the entry position's counter**: for an entry `e`, every `σ` whose
counter is at most `s0`'s plus one has no id of `relocR p (F0 p)` at or below its counter. -/
theorem relocR_fresh_le {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e)
    {σ : Equiv.Bridge.VState} (hσ : σ.state_provenance.toNat ≤ e.2.2.2.1.1.state_provenance.toNat + 1) :
    ∀ aid : N, aid.toNat ≤ σ.state_provenance.toNat → ¬ relocR p (F0 p) aid := by
  intro aid hle h
  have := relocR_F0_gt hp he h
  omega

/-- **`hfresh` for `i32 @main(i32, ptr)`** (`memF6_init_argc_ext6_AA`, `σ := e.2.2.2.1.1`). -/
theorem relocR_fresh_argc {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    ∀ aid : N, aid.toNat ≤ e.2.2.2.1.1.state_provenance.toNat → ¬ relocR p (F0 p) aid :=
  relocR_fresh_le hp he (Nat.le_succ _)

/-- **`hfresh` for `i32 @main()`** (`memF6_init_main0_ext6_AA`, `σ := σ2`, the state after main's
varargs `alloca` and `store`, with that theorem's premises verbatim; `va_prov`). -/
theorem relocR_fresh_main0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e)
    {σ1 σ2 : Equiv.Bridge.VState} {va : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hal : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Alloca Equiv.Sim.VInstr.mainVaT 1 none))
      (mkState (Equiv.Sim.VInstr.pushMS e.2.2.2.1.1.state_memory_stack)
        e.2.2.2.1.1.state_provenance) = ITree.Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hst : Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Store Equiv.Sim.VInstr.mainVaT (DVALUE_Base (DVALUE_Pointer va))
        (canonicalize_agg Equiv.Sim.VInstr.mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
        ITree.Ret (σ2, ())) :
    ∀ aid : N, aid.toNat ≤ σ2.state_provenance.toNat → ¬ relocR p (F0 p) aid :=
  relocR_fresh_le hp he (Nat.le_of_eq (va_prov rfl hal hst))

/-- **The map form**: under `ProvBound μ σ` at a state below the entry
position's counter, no mapped id is in `relocR p (F0 p)`. -/
theorem relocR_unmapped {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e)
    {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} (hM : Equiv.Ops.ProvBound μ σ)
    (hσ : σ.state_provenance.toNat ≤ e.2.2.2.1.1.state_provenance.toNat + 1) :
    ∀ aid b, μ.ι.blockOf aid = some b → ¬ relocR p (F0 p) aid :=
  fun aid b hb => relocR_fresh_le hp he hσ aid (hM.1 aid b hb)

/-- **`argv`'s ids are not relocated**: the entry state's counter is at least `2`
(`ProvGe2F6.two_le_entry`), and relocated ids are above it. -/
theorem relocR_not_argv_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {aid : N}
    (h : relocR p (F0 p) aid) : ¬ Equiv.Whole.RelF6.ArgvAid aid := by
  have h1 := relocR_F0_gt hp he h
  have h2 := Equiv.Whole.ProvGe2F6.two_le_entry he.2.2.1
  unfold Equiv.Whole.ProvGe2F6.pv at h2
  rintro (rfl | rfl) <;> rw [Equiv.Bridge.Num.N_toNat_ofNat] at h1 <;> omega

end Equiv.Whole.RelocTestAA
