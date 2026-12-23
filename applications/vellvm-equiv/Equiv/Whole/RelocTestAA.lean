import Equiv.Whole.OtherIntrMallocAA
import Equiv.Whole.F6Oracle
import Equiv.Whole.WalkLibLocalsF6
import Equiv.Whole.ProvMonoRunF6

/-!
# The relocated set `relocR` and `hRc`

The relocation route's run-global relocated set:

* `relocR p F aid`: `aid` is Vellvm's next allocation id at a reached `malloc` head of `p`'s run in
  F6's machine at table `F` whose Vellvm address `nextAddr σ 8` is `8 mod 16`.
* `F0 p`: the table of the chosen entry `Classical.choose (∃ e, Entry6 p e)` (the one `oracleOf6` and
  `oracleOf6AA` use). The glue's `R p` is `relocR p (F0 p)`. Entry tables are *not* unique
  (`PinF4` pins `F` at bound names only, GlueF4:561), so `F0` is a choice, not a uniqueness fact;
  the entry state `s0` is unique (`F6Oracle.entry6_s0`).

In this file: `relocTest_relocR :
RelocTest p F (relocR p F)` (the reached `malloc` head of a relocated id is unique,
`malloc_head_unique`: one run from the unique entry position, `reach6_from_entry`/`reach6_cmp`, and a
strict provenance increase at each `malloc`, `vstep6_malloc_prov`).
`relocR_gt_entry` and `relocR_not_alloca`/`_call` stack on it;
`reach6_from_entry` (below) is the shared link from the entry position.

Axioms: every declaration here uses only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Entry6)

open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocTestAA

/-- **The relocated set of `p`'s run at table `F`**: the next allocation ids at reached `malloc`
heads whose Vellvm address (`nextAddr σ 8`, `mallocAnsAA`'s test) is `8 mod 16`. -/
def relocR (p : Equiv.Fragment.Prog) (F : FTab) (aid : N) : Prop :=
  ∃ x : VPos, Reach6 p F x ∧ (GlueF4.headMalloc x).isSome = true ∧
    Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = aid ∧
    Equiv.Whole.RunHypF3.nextAddr x.st.1 8 % 16 = 8

/-- **The chosen entry's table**: the `FTab` of
`Classical.choose (∃ e, Entry6 p e)`, the entry that `oracleOf6`/`oracleOf6AA` read; the empty
table when `p`'s run has no entry. -/
noncomputable def F0 (p : Equiv.Fragment.Prog) : FTab :=
  haveI := Classical.propDecidable
  if h : ∃ e, Entry6 p e then (Classical.choose h).1 else Vellvm.Utils.IntMaps.empty

/-- `F0 p` is the table of the chosen entry, which is an entry. -/
theorem F0_spec {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) :
    Entry6 p (Classical.choose h) ∧ (Classical.choose h).1 = F0 p := by
  refine ⟨Classical.choose_spec h, ?_⟩
  simp only [F0, h, ↓reduceDIte]

/-- Some entry has table `F0 p`. -/
theorem F0_entry {p : Equiv.Fragment.Prog} (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ e.1 = F0 p :=
  ⟨_, F0_spec h⟩

/-! ## The run from the entry: `@main`'s entry position is unique -/

/-- **`VMainEntry` is deterministic** in `(F, a, s0)` on a module whose definitions have distinct
names: whatever `fv`, the entry position is `@main`'s unique definition's first block, with the
varargs block allocated and stored deterministically. -/
theorem vMainEntry_det {q : mcfg dtyp} {F : FTab} {fv fv' : dvalue} {a : List (dtyp × dvalue)}
    {s0 : FusedS} {x x' : VPos}
    (hnd : (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (h1 : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x)
    (h2 : Equiv.Whole.RunHypF3.VMainEntry q F fv' a s0 x') : x = x' := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hd, hn, -, hb, hc, ha, hs, rfl⟩ := h1
  obtain ⟨df', b0', bs', vs', σ1', σ2', va', hd', hn', -, hb', hc', ha', hs', rfl⟩ := h2
  have hdd : df = df' := Equiv.Whole.RunHypF3.nodup_map_inj hnd hd hd' (hn.trans hn'.symm)
  subst hdd
  rw [hb] at hb'; cases hb'
  rw [hc] at hc'; cases hc'
  rw [ha] at ha'
  have h1 := Equiv.Ops.MemInvInitF4.ret_inj'' ha'
  cases h1
  rw [hs] at hs'
  have h2 := Equiv.Ops.MemInvInitF4.ret_inj'' hs'
  cases h2
  rfl

/-- **Every reached position of `e`'s table is reached from `e`'s entry position**: on an `InF6`
program, `Reach6 p e.1 x` gives `VSteps6` from `e`'s `x0` to `x`. The entry state is unique
(`F6Oracle.entry6_s0`'s `vpre_det`), the arguments are pinned (`mainArgs`), and `@main`'s entry
position does not depend on `fv` (`vMainEntry_det`). -/
theorem reach6_from_entry {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {x : VPos}
    (hx : Reach6 p e.1 x) : VSteps6 (Equiv.Corr.lower p) e.1 e.2.2.2.2 x := by
  obtain ⟨fv, a, s0, x0, -, hm, hs, -, -, -, hpin⟩ := hx
  have hs0 : s0 = e.2.2.2.1 := Equiv.Whole.GlueF4.vpre_det hpin.1 he.2.2.2.2.2.1
  have ha : a = e.2.2.1 := hpin.2.2.2.trans he.2.2.2.2.2.2.2.2.symm
  subst hs0 ha
  rw [vMainEntry_det (Equiv.Whole.F6.nodup_of_inF6 hp) he.2.1 hm]
  exact hs

/-! ## The run is one chain; a `malloc` step takes the next id; `relocTest_relocR` -/

/-- `handle_malloc` sets the provenance counter to `next_provenance` (both size arms). -/
theorem handle_malloc_prov' (as : List dvalue_base) (al : N) (σ σ' : Equiv.Bridge.VState) (p : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (h : Equiv.Ops.runMemE (handle_malloc as al) σ = .raise_ret (σ', p)) :
    σ'.state_provenance = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance := by
  unfold handle_malloc at h
  split at h
  · rw [Equiv.Ops.runMemE_malloc_bytes] at h; cases h; rfl
  · rw [Equiv.Ops.runMemE_malloc_bytes] at h; cases h; rfl
  · cases h

/-- `malloc` as an intrinsic sets the provenance counter to `next_provenance`. -/
theorem malloc_intr_prov (dt : dtyp) (n : string) (args : List (dtyp × dvalue)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (IntrinsicE.Intrinsic dt n args va)) σ =
      .raise_ret (σ', Sum.inr v)) :
    σ'.state_provenance = Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift, hn] at h
  obtain ⟨⟨σ1, as⟩, h1, h2⟩ := Equiv.Whole.RelF4.eou_bind_retL h
  have hσ : σ1 = σ := by
    cases hm : Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (List.map Prod.snd args) <;>
      rw [hm] at h1 <;> cases h1; rfl
  subst hσ
  obtain ⟨⟨σ2, p⟩, h3, h4⟩ := Equiv.Whole.RelF4.eou_bind_retL h2
  have hp := handle_malloc_prov' _ _ _ _ _ h3
  cases h4
  exact hp

/-- A `malloc` head is a library-intrinsic head of `malloc`. -/
theorem libIntr_of_headMalloc {x : VPos} (hm : (Equiv.Whole.GlueF4.headMalloc x).isSome = true) :
    ∃ i c, x.top.code = i :: c ∧ Equiv.Whole.GlueF4.libIntr? i = some (string.ofString "malloc") := by
  unfold Equiv.Whole.GlueF4.headMalloc at hm
  split at hm
  · rename_i iid dt f t e pa anns obs md c hc
    refine ⟨_, _, hc, ?_⟩
    cases hf : Equiv.Whole.GlueF4.isMallocExp f
    · simp [hf] at hm
    unfold Equiv.Whole.GlueF4.isMallocExp at hf
    split at hf
    · rename_i n hn
      simp only [Equiv.Whole.GlueF4.libIntr?, hn, Equiv.Corr.FactsF6.string_eqb_true hf]
    · cases hf
  · cases hm

/-- `callWrite` does not touch Vellvm's memory state. -/
theorem callWrite_fst (id : instr_id) (v : dvalue) (st : FusedS) :
    (Equiv.Sim.Call.callWrite id v st).1 = st.1 := by
  cases id <;> rfl

/-- **A step at a reached `malloc` head takes the next id**: the counter after it is
`next_provenance` of the counter before (the step is `LibCallStep.intr`; `libIntr_run_inv6`). -/
theorem vstep6_malloc_prov {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x y : VPos} (hR : Reach6 p F x) (hm : (Equiv.Whole.GlueF4.headMalloc x).isSome = true)
    (h : VStep6 (Equiv.Corr.lower p) F x y) :
    y.st.1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance := by
  obtain ⟨i, c, hc, hli⟩ := libIntr_of_headMalloc hm
  obtain ⟨⟨-, hn, -⟩ | ⟨hL, -⟩, -⟩ := h
  · have := (hn i c hc).1; rw [hli] at this; cases this
  · cases hL with
    | io fr i' c' cs s s1 s' log dt cc fv args kV ld bs hc' _ hni _ _ =>
      rw [hc] at hc'; cases hc'; rw [hli] at hni; cases hni
    | intr fr i' c' cs s s' log log' n hc' hli' hrun _ =>
      rw [hc] at hc'; cases hc'
      rw [hli] at hli'; cases hli'
      obtain ⟨d, hd, b, hb, hi⟩ :=
        Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hR) hc
      obtain ⟨id, dt, args, anns, md, dvs, σ', v, -, -, -, hσ, rfl⟩ :=
        Equiv.Whole.WalkLibLocalsF6.libIntr_run_inv6 hp F i fr.va s s' _ hli ⟨d, b, hd, hb, hi⟩ hrun
      rw [callWrite_fst]
      exact malloc_intr_prov _ _ _ _ _ _ _ Equiv.Sim.MallocSim4.lookup_malloc hσ

/-- **Runs of F6's machine from one position are comparable** (`vstep6_det`). -/
theorem vsteps6_cmp {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} {x0 x y : VPos}
    (h1 : VSteps6 (Equiv.Corr.lower p) F x0 x) (h2 : VSteps6 (Equiv.Corr.lower p) F x0 y) :
    VSteps6 (Equiv.Corr.lower p) F x y ∨ VSteps6 (Equiv.Corr.lower p) F y x := by
  induction h1 generalizing y with
  | refl => exact Or.inl h2
  | @step a b c hab hbc ih =>
    cases h2 with
    | refl => exact Or.inr (.step hab hbc)
    | step hab' hb'y =>
      rw [Equiv.Whole.F6.vstep6_det hp hab hab'] at ih
      exact ih hb'y

/-- **Reached positions of one table are comparable**: one run from the unique entry position
(`reach6_from_entry`, `vsteps6_cmp`). -/
theorem reach6_cmp {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} {x y : VPos}
    (hx : Reach6 p F x) (hy : Reach6 p F y) :
    VSteps6 (Equiv.Corr.lower p) F x y ∨ VSteps6 (Equiv.Corr.lower p) F y x := by
  obtain ⟨fv, a, s0, x0, ht, hm, hs, he, hg, ha, hpin⟩ := hx
  have hE : Entry6 p (F, fv, a, s0, x0) := ⟨ht, hm, he, hg, ha, hpin⟩
  exact vsteps6_cmp hp hs (reach6_from_entry hp hE hy)

/-- A step at a reached `malloc` head strictly raises the counter. -/
theorem vstep6_malloc_lt {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x y : VPos} (hR : Reach6 p F x) (hm : (Equiv.Whole.GlueF4.headMalloc x).isSome = true)
    (h : VStep6 (Equiv.Corr.lower p) F x y) :
    Equiv.Whole.ProvGe2F6.pv x.st < Equiv.Whole.ProvGe2F6.pv y.st := by
  unfold Equiv.Whole.ProvGe2F6.pv
  rw [vstep6_malloc_prov hp hR hm h]
  exact Equiv.Ops.next_provenance_toNat_gt _

/-- The next id at a reached `malloc` head is not the next id at any later position. -/
theorem malloc_np_ne {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x y z : VPos} (hR : Reach6 p F x) (hm : (Equiv.Whole.GlueF4.headMalloc x).isSome = true)
    (hxy : VStep6 (Equiv.Corr.lower p) F x y) (hyz : VSteps6 (Equiv.Corr.lower p) F y z) :
    Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance ≠
      Vellvm.Semantics.Interfaces.Provenance.next_provenance z.st.1.state_provenance := by
  intro he
  have h1 : Equiv.Whole.ProvGe2F6.pv y.st ≤ Equiv.Whole.ProvGe2F6.pv z.st :=
    Equiv.Whole.ProvGe2F6.vsteps6_mono (Equiv.Whole.ProvMonoF6.runProvMono F) hyz
  have h2 := vstep6_malloc_prov hp hR hm hxy
  have h3 := Equiv.Ops.next_provenance_toNat_gt z.st.1.state_provenance
  unfold Equiv.Whole.ProvGe2F6.pv at h1
  rw [h2, he] at h1
  omega

/-- **The reached `malloc` head of a next id is unique.** -/
theorem malloc_head_unique {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x x' : VPos} (hx : Reach6 p F x) (hx' : Reach6 p F x')
    (hm : (Equiv.Whole.GlueF4.headMalloc x).isSome = true)
    (hm' : (Equiv.Whole.GlueF4.headMalloc x').isSome = true)
    (he : Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance =
      Vellvm.Semantics.Interfaces.Provenance.next_provenance x'.st.1.state_provenance) : x = x' := by
  rcases reach6_cmp hp hx hx' with h | h
  · cases h with
    | refl => rfl
    | step hxy hyz => exact absurd he (malloc_np_ne hp hx hm hxy hyz)
  · cases h with
    | refl => rfl
    | step hxy hyz => exact absurd he.symm (malloc_np_ne hp hx' hm' hxy hyz)

/-- **`hRc` at `relocR`** (`OtherIntrMallocAA.RelocTest`): at every reached `malloc` head, the next
id is in `relocR p F` iff Vellvm's address there is `8 mod 16`. `→`: the head that put the id in
`relocR` is this one (`malloc_head_unique`). -/
theorem relocTest_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} :
    Equiv.Whole.OtherIntrMallocAA.RelocTest p F (relocR p F) := by
  intro x hx hm
  constructor
  · rintro ⟨x', hx', hm', he, hr⟩
    rw [malloc_head_unique hp hx hx' hm hm' he.symm]
    exact hr
  · intro hr
    exact ⟨x, hx, hm, rfl, hr⟩

end Equiv.Whole.RelocTestAA
