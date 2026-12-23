import Equiv.Whole.RunHypPcoF6Clauses
import Equiv.Whole.RunHypPcoF6Callee

/-!
# `RunHypF6` for `ptr_callee_out.ll`: `@main`'s steps, the entry, and the assembly

`runHypF6_pco : RunHypF6 pcoP`, with no premise.
The route is the one of `RunHypG8csF6State`: `PcoInv` (`RunHypPcoF6Inv.lean`) holds at every
`Reach6 pcoP` position (`reach_pcoInv`), and it gives `PcoState` (`pcoState_of_inv`), from which
`runHypF6_pco_of_state` (`RunHypPcoF6Clauses.lean`) concludes. `PcoInv` is closed under one step
(`pcoInv_step`), by the frame cases of `pco_twoFrame`:
* a callee step (one caller): `pco_calleeStep` (`RunHypPcoF6Callee.lean`);
* `@main`'s calls (`drop 3`, `drop 4`): `pco_callStep` (`RunHypPcoF6Call.lean`);
* `@main`'s first three instructions (`main_instr_step`, below):
  - `%x = alloca i32, align 4` (`main_step0`): Vellvm's keys go from below `B` to below `B + 8`, and
    `%x` is a logged block whose allocation id is the new provenance;
  - `%slot = alloca ptr, align 8` (`main_step1`): `%slot`'s block lies above `%x`'s (`lt_nk`), its
    allocation id is a fresh provenance (so it differs from `%x`'s), and `%x`'s block and log entry stay;
  - `store i32 %argc, ptr %x, align 4` (`main_step2`): it writes `%x`'s four bytes, which lie below
    `%slot`'s, so `MainBlks` stays;
* `@main`'s `ret` (empty code): no jump (`ret_term_not_jump`), and no caller to return to.
At the entry (`reach_pcoInv`), `%argc` is `i32 1` (`mainArgs`), and Vellvm's keys are below
`lowBound (lower pcoP) < 100` (`keysBelow_of_vpre`; the varargs block of `@main`'s entry is
empty, as `@main` takes exactly two arguments).
-/

namespace Equiv.Whole.RunHypPcoF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 pId)
open Equiv.Whole.F6RunHypInst (vId)
open Equiv.Whole.F6PtrMixRun (locE allocSt nkS npS szT read_allocSt_in read_allocSt_out read_setRange_in
  read_setRange_out)
open Equiv.Whole.F6RunHypInst (alloca_res store_res keysBelow_allocSt keysBelow_setRange nk_bound lt_nk
  szT_i32 szT_ptr ss_i32N4 bb_i32_len)
open Equiv.Whole.RunHypG8csF6State (step_instr step_nil)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Code facts -/

theorem main_put_len : putB0.blk_code.length = 1 := by
  obtain ⟨mdS, hp⟩ := callee_put_code
  rw [hp]; rfl

theorem main_get_len : getB0.blk_code.length = 2 := by
  obtain ⟨m1, m2, hg, -⟩ := callee_get_code
  rw [hg]; rfl

/-- A suffix of `@main`'s block is determined by its length. -/
theorem main_drop_eq {c : code dtyp} {j k : Nat} (hc : c = mainB0.blk_code.drop k) (hk : k ≤ 5) (hj : j ≤ 5)
    (h : c = mainB0.blk_code.drop j) : j = k := by
  have := congrArg List.length (hc.symm.trans h)
  rw [List.length_drop, List.length_drop, callee_main_len] at this
  omega

/-- A callee's code is not one of `@main`'s first three positions (lengths). -/
theorem callee_ne_main {c : code dtyp} (hc : (∃ k, c = putB0.blk_code.drop k) ∨ ∃ k, c = getB0.blk_code.drop k)
    {j : Nat} (hj : j ≤ 2) : c ≠ mainB0.blk_code.drop j := by
  intro h
  have hl := congrArg List.length h
  rw [List.length_drop, callee_main_len] at hl
  rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [List.length_drop, main_put_len] at hl; omega
  · rw [List.length_drop, main_get_len] at hl; omega

set_option maxRecDepth 10000 in
/-- `@main`'s positions are not `@put`'s or `@get`'s heads. -/
theorem main_ne_callee (k : Nat) :
    mainB0.blk_code.drop k ≠ putB0.blk_code ∧ mainB0.blk_code.drop k ≠ getB0.blk_code ∧
      mainB0.blk_code.drop k ≠ getB0.blk_code.drop 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdP, mdG, hm⟩ := pco_facts
  obtain ⟨mdS, hp⟩ := callee_put_code
  obtain ⟨g1, g2, hg, -⟩ := callee_get_code
  rw [hm, hp, hg]
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp [List.drop_succ_cons, List.drop_nil, callPut, callGet]

set_option maxRecDepth 10000 in
/-- `@put`'s positions are not `@get`'s heads, and conversely. -/
theorem put_ne_get (k : Nat) :
    putB0.blk_code.drop k ≠ getB0.blk_code ∧ putB0.blk_code.drop k ≠ getB0.blk_code.drop 1 ∧
      getB0.blk_code.drop k ≠ putB0.blk_code := by
  obtain ⟨mdS, hp⟩ := callee_put_code
  obtain ⟨g1, g2, hg, -⟩ := callee_get_code
  rw [hp, hg]
  refine ⟨?_, ?_, ?_⟩ <;> rcases k with _ | _ | _ | k <;> simp [List.drop_succ_cons, List.drop_nil]

/-! ## `@main`'s positions -/

/-- **`PcoInv` at a caller-free position of `@main`**, from the conjuncts that apply at its index. -/
theorem inv_main {y : VPos} {k : Nat} (hk5 : k ≤ 5) (hcs : y.callers = [])
    (hc : y.top.code = mainB0.blk_code.drop k)
    (h0 : k = 0 → ∃ B, 1 ≤ B ∧ B + 24 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV y.st.1) B)
    (h1 : k = 1 → ∃ B, 1 ≤ B ∧ B + 16 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV y.st.1) B)
    (h2 : k ≤ 2 → ∃ i, Maps.lookup argcId (locals y.st) = some (DVALUE_Base (DVALUE_I 32 i)))
    (h3 : k = 1 → ∃ ax aidx, LocBlk y.st y.log xId 4 i32 al4 ax aidx ∧ y.st.1.state_provenance = aidx)
    (h4 : 2 ≤ k → k ≤ 4 → ∃ ax aidx as aids, MainBlks y.st y.st y.log ax aidx as aids ∧
      (k = 4 → PtrBytes y.st as (ax, some [aidx]) (some aids))) : PcoInv y := by
  have hd : ∀ j, j ≤ 5 → y.top.code = mainB0.blk_code.drop j → j = k := fun j hj h =>
    main_drop_eq hc hk5 hj h
  have hd0 : y.top.code = mainB0.blk_code → k = 0 := fun h =>
    (hd 0 (by omega) (by rw [List.drop_zero]; exact h)).symm
  refine ⟨fun _ => ⟨fun h => h0 (hd0 h), fun h => h1 (hd 1 (by omega) h).symm, ?_,
    fun h => h3 (hd 1 (by omega) h).symm, ?_⟩, fun cl h => by rw [hcs] at h; cases h⟩
  · rintro (h | h | h)
    · exact h2 (by have := hd0 h; omega)
    · exact h2 (by have := hd 1 (by omega) h; omega)
    · exact h2 (by have := hd 2 (by omega) h; omega)
  · intro h
    have hk : 2 ≤ k ∧ k ≤ 4 := by
      rcases h with h | h | h
      · have := hd 2 (by omega) h; omega
      · have := hd 3 (by omega) h; omega
      · have := hd 4 (by omega) h; omega
    obtain ⟨ax, aidx, as, aids, hM, hP⟩ := h4 hk.1 hk.2
    exact ⟨ax, aidx, as, aids, hM, fun h => hP (hd 4 (by omega) h).symm⟩

/-- **A step of `@main` off its calls is a `VStep`**: its other heads (two `alloca`s and a `store`)
are not intrinsics, its `ret` has no head, and ptr_callee_out has no declarations. -/
theorem main_vstep {F : FTab} {x y : VPos} {k : Nat} (hk : x.top.code = mainB0.blk_code.drop k)
    (hk34 : k ≠ 3 ∧ k ≠ 4) (h : VStep6 (lower pcoP) F x y) : VStep (lower pcoP) F x y := by
  have hdecl : (lower pcoP).m_declarations = [] := by rw [lower_pco]; exact pco_facts.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdP, mdG, hm⟩ := pco_facts
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, -⟩ | ⟨hl, hok⟩
  · exact hv
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      have hc' : fr.code = i :: c := hc
      have hk' : fr.code = mainB0.blk_code.drop k := hk
      rw [hk', hm] at hc'
      rcases k with _ | _ | _ | _ | _ | k <;>
        simp only [List.drop_succ_cons, List.drop_zero, List.drop_nil, List.cons.injEq, reduceCtorEq] at hc'
      all_goals first
        | omega
        | (obtain ⟨rfl, -⟩ := hc'; simp [GlueF4.libIntr?] at hn)
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

theorem ne_x_argc : xId ≠ argcId := by decide
theorem ne_slot_argc : slotId ≠ argcId := by decide
theorem ne_slot_x : slotId ≠ xId := by decide

set_option maxRecDepth 10000 in
/-- `%x = alloca i32, align 4`: the key bound grows by 8, `%argc` stays, and `%x` is a logged
block whose allocation id is Vellvm's new provenance. -/
theorem main_step0 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} {B : Nat} (hB : 1 ≤ B)
    (hB' : B + 24 ≤ 2 ^ 20) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B)
    {i : _} (hA : Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 i)))
    (hr : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId xId, INSTR_Alloca i32 [al4]), md) x.st y.st x.log y.log) :
    (∃ B, 1 ≤ B ∧ B + 16 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV y.st.1) B) ∧
      Maps.lookup argcId (locals y.st) = some (DVALUE_Base (DVALUE_I 32 i)) ∧
      ∃ ax aidx, LocBlk y.st y.log xId 4 i32 al4 ax aidx ∧ y.st.1.state_provenance = aidx := by
  have hs := alloca_res (al := 4) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al4] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup xId (locals (allocSt x.st xId i32 4)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hnk := nk_bound (s := x.st) hB hK 4
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk
  refine ⟨⟨B + 8, by omega, by omega, ?_⟩, ?_, nkS x.st 4, npS x.st, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hs]; rfl⟩
  · rw [hs]
    have := keysBelow_allocSt (s := x.st) hB hK xId i32 4
    rw [h4, szT_i32] at this
    exact this
  · rw [hs]
    show Maps.lookup argcId (Maps.add xId _ (locals x.st)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_x_argc]; exact hA
  · rw [hs]; exact e
  · have := hnk.1; omega
  · have := hnk.2; push_cast; omega
  · exact Equiv.Whole.RunHypF3Reach.nk_dvd4 _
  · intro i hi; rw [hs]; exact read_allocSt_in x.st xId i32 4 i (by rw [szT_i32]; exact hi)
  · rw [hlog]; simp

set_option maxRecDepth 10000 in
/-- `%slot = alloca ptr, align 8`: `%slot`'s block lies above `%x`'s, with a fresh allocation id;
`%x`'s block, its log entry and `%argc` stay. -/
theorem main_step1 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} {B : Nat} (hB : 1 ≤ B)
    (hB' : B + 16 ≤ 2 ^ 20) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B)
    {i : _} (hA : Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 i)))
    {ax : Z} {aidx : N} (hX : LocBlk x.st x.log xId 4 i32 al4 ax aidx) (hprov : x.st.1.state_provenance = aidx)
    (hr : RunsTo F (denote_instr ((IId slotId, INSTR_Alloca ptrT [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId slotId, INSTR_Alloca ptrT [al8]), md) x.st y.st x.log y.log) :
    Maps.lookup argcId (locals y.st) = some (DVALUE_Base (DVALUE_I 32 i)) ∧
      MainBlks y.st y.st y.log ax aidx (nkS x.st 8) (npS x.st) := by
  obtain ⟨hlx, hd0, hd1, hd, hown, hlg⟩ := hX
  have hs := alloca_res (al := 8) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al8] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup slotId (locals (allocSt x.st slotId ptrT 8)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hnk := nk_bound (s := x.st) hB hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hax : ax.toInt + 4 ≤ (nkS x.st 8).toInt := by
    obtain ⟨mb, h⟩ := hown 3 (by omega)
    have := lt_nk h 8
    rw [Z.toInt_ofInt] at this
    push_cast at this; omega
  have hpne : npS x.st ≠ aidx := by
    intro h
    have := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
    have h' : Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = aidx := h
    rw [h', hprov] at this; omega
  refine ⟨?_, hpne, hax, ?_, ?_, ⟨hd0, hd1, hd, fun i hi => ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hs]
    show Maps.lookup argcId (Maps.add slotId _ (locals x.st)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_slot_argc]; exact hA
  · rw [hs]
    show Maps.lookup xId (Maps.add slotId _ (locals x.st)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_slot_x]; exact hlx
  · rw [hs]; exact e
  · obtain ⟨mb, h⟩ := hown i hi
    rw [hs, read_allocSt_out x.st slotId ptrT 8 _ (by rw [Z.toInt_ofInt]; omega)]
    exact ⟨_, h⟩
  · rw [hlog]; simp only [Ne.symm hpne, ite_false]; exact hlg
  · have := hnk.1; omega
  · have := hnk.2; push_cast; omega
  · exact Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  · intro i hi; rw [hs]; exact read_allocSt_in x.st slotId ptrT 8 i (by rw [szT_ptr]; exact hi)
  · rw [hlog]; simp

set_option maxRecDepth 10000 in
/-- `store i32 %argc, ptr %x, align 4`: it writes `%x`'s four bytes, which lie below `%slot`'s, so
`MainBlks` stays. -/
theorem main_step2 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} {i : _}
    (hA : Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 i)))
    {ax : Z} {aidx : N} {as : Z} {aids : N} (hMB : MainBlks x.st x.st x.log ax aidx as aids)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, locE argcId) (ptrT, locE xId) [al4]), md) x.top.va)
      x.st () y.st)
    (hl : y.log = x.log) : MainBlks y.st y.st y.log ax aidx as aids := by
  obtain ⟨hne, hle, hlx, hls, ⟨hx0, hx1, hx2, hxown, hxlog⟩, ⟨hs0, hs1, hs2, hsown, hslog⟩⟩ := hMB
  have hs := store_res (dtb := DTYPE_I 32) (ve := locE argcId) hA hlx
    (Equiv.Whole.RunHypF3Reach.hal4 ax aidx hx2) (fun i hi => hxown i (by rw [ss_i32N4] at hi; exact hi)) hr
  have hlen := bb_i32_len (DVALUE_I 32 i)
  rw [hl]
  refine ⟨hne, hle, by rw [hs]; exact hlx, by rw [hs]; exact hls,
    ⟨hx0, hx1, hx2, fun j hj => ?_, hxlog⟩, ⟨hs0, hs1, hs2, fun j hj => ?_, hslog⟩⟩
  · rw [hs]; exact ⟨_, read_setRange_in x.st.1 aidx ax _ j (by omega)⟩
  · obtain ⟨mb, h⟩ := hsown j hj
    rw [hs]
    exact ⟨mb, (read_setRange_out _ _ _ _ _ (.inr (by rw [Z.toInt_ofInt]; omega))).trans h⟩

set_option maxRecDepth 10000 in
/-- **A step of `@main`'s first three instructions keeps `PcoInv`.** -/
theorem main_instr_step {F : FTab} {x y : VPos} (hI : PcoInv x) (h : VStep6 (lower pcoP) F x y)
    (hcs : x.callers = []) {k : Nat} (hk : x.top.code = mainB0.blk_code.drop k) (hk3 : k < 3) : PcoInv y := by
  have hv := main_vstep hk ⟨by omega, by omega⟩ h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdP, mdG, hm⟩ := pco_facts
  obtain ⟨h0, h1, h2, h3, h4⟩ := hI.1 hcs
  have hk' := hk
  rw [hm] at hk
  rcases k with _ | _ | _ | k <;> simp only [List.drop_succ_cons, List.drop_zero] at hk
  · obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hyc : y.top.code = mainB0.blk_code.drop 1 := by rw [htop, hm]; rfl
    obtain ⟨B, hB, hB', hK⟩ := h0 (by rw [hk', List.drop_zero])
    obtain ⟨i, hA⟩ := h2 (.inl (by rw [hk', List.drop_zero]))
    obtain ⟨hK', hA', hX⟩ := main_step0 hB hB' hK hA hr hl
    exact inv_main (by omega) (hcl.trans hcs) hyc (fun h => by omega) (fun _ => hK') (fun _ => ⟨i, hA'⟩)
      (fun _ => hX) (fun h => by omega)
  · obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hyc : y.top.code = mainB0.blk_code.drop 2 := by rw [htop, hm]; rfl
    obtain ⟨B, hB, hB', hK⟩ := h1 hk'
    obtain ⟨i, hA⟩ := h2 (.inr (.inl hk'))
    obtain ⟨ax, aidx, hX, hprov⟩ := h3 hk'
    obtain ⟨hA', hMB⟩ := main_step1 hB hB' hK hA hX hprov hr hl
    exact inv_main (by omega) (hcl.trans hcs) hyc (fun h => by omega) (fun h => by omega) (fun _ => ⟨i, hA'⟩)
      (fun h => by omega) (fun _ _ => ⟨ax, aidx, _, _, hMB, fun h => by omega⟩)
  · obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hyc : y.top.code = mainB0.blk_code.drop 3 := by rw [htop, hm]; rfl
    obtain ⟨i, hA⟩ := h2 (.inr (.inr hk'))
    obtain ⟨ax, aidx, as, aids, hMB, -⟩ := h4 (.inl hk')
    have hMB' := main_step2 hA hMB hr hl
    exact inv_main (by omega) (hcl.trans hcs) hyc (fun h => by omega) (fun h => by omega) (fun h => by omega)
      (fun h => by omega) (fun _ _ => ⟨ax, aidx, as, aids, hMB', fun h => by omega⟩)
  · omega

set_option maxRecDepth 10000 in
theorem main_term : ∃ iid dt op md, mainB0.blk_term = ((iid, TERM_Ret (dt, op)), md) :=
  ⟨_, _, _, _, by unfold mainB0 mainDf pcoV; rfl⟩

/-- **A step from `@main`'s `ret` keeps `PcoInv`**: a `ret` does not jump, and `@main` has no caller. -/
theorem main_nil_step {F : FTab} {x y : VPos} (h : VStep6 (lower pcoP) F x y) (hcs : x.callers = [])
    {k : Nat} (hk : x.top.code = mainB0.blk_code.drop k) (hk5 : 5 ≤ k) (hterm : x.top.term = mainB0.blk_term) :
    PcoInv y := by
  have hv := main_vstep hk ⟨by omega, by omega⟩ h
  have hc : x.top.code = [] := by
    rw [hk]; exact List.drop_eq_nil_of_le (by rw [callee_main_len]; omega)
  obtain ⟨iid, dt, op, md, hT⟩ := main_term
  rcases step_nil hv hc with ⟨-, tgt, b, s', ht, -⟩ | ⟨cl, cs, hcl, -⟩
  · rw [hterm, hT] at ht; exact (RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht).elim
  · rw [hcs] at hcl; cases hcl

/-! ## The induction -/

/-- **One F6 step keeps `PcoInv`.** -/
theorem pcoInv_step {F : FTab} {x y : VPos} (hx : Reach6 pcoP F x) (hI : PcoInv x)
    (h : VStep6 (lower pcoP) F x y) : PcoInv y := by
  rcases pco_twoFrame hx with ⟨hcs, hM⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -, -, -, -, -⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbl, -⟩ := pco_facts
    obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    obtain ⟨-, b', hb', -, hterm⟩ := hM
    rw [hbl, List.mem_singleton] at hb hb'; subst hb hb'
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · exact main_instr_step hI h hcs hk hk3
    · rcases Nat.lt_or_ge k 5 with hk5 | hk5
      · refine pco_callStep hx hI h hcs ?_
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · exact .inl hk
        · exact .inr hk
      · exact main_nil_step h hcs hk hk5 hterm
  · exact pco_calleeStep F x y cl hx hI hcs h

theorem pcoInv_steps {F : FTab} {x y : VPos} (hx : Reach6 pcoP F x) (hI : PcoInv x)
    (h : VSteps6 (lower pcoP) F x y) : PcoInv y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih => exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _))) (pcoInv_step hx hI h1)

/-! ## The entry, and the result -/

set_option maxRecDepth 100000 in
/-- **Every reached position of ptr_callee_out satisfies `PcoInv`.** At `@main`'s entry, `%argc` is
`i32 1`, and Vellvm's keys are below `lowBound (lower pcoP) < 100` (`keysBelow_of_vpre`); the entry's
varargs block is empty, and its `alloca` and `store` keep the memory. -/
theorem reach_pcoInv {F : FTab} {x : VPos} (h : Reach6 pcoP F x) : PcoInv x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 pcoP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine pcoInv_steps hR0 ?_ hs
  obtain ⟨hdf, -, -, -, -, hfM, -, -, hargs, hnP, hnG, -⟩ := pco_facts
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_pco, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl | rfl
  · exact absurd (hnP ▸ hn) putName_ne_main
  · exact absurd (hnG ▸ hn) getName_ne_main
  rw [hfM] at hb; cases hb
  subst ha
  rw [combine_lists_varargs_eq _ _ (by rw [hargs]; rfl)] at hcomb
  cases hcomb
  simp only [List.map_nil] at hA hS
  rw [alloca_ok] at hA
  cases Equiv.Whole.GlueExamples.ret_inj' hA
  rw [store_ok] at hS
  cases Equiv.Whole.GlueExamples.ret_inj' hS
  have hba : mcfg_block_addresses (lower pcoP) = [] := by rw [lower_pco]; decide +kernel
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_pco hba hV
  have hlb := lowBound_pco
  refine inv_main (k := 0) (by omega) rfl List.drop_zero.symm
    (fun _ => ⟨_, by unfold Equiv.Ops.MemInvInitF4.lowBound; omega, by omega, hK⟩)
    (fun h => by omega) (fun _ => ⟨Vellvm.Numeric.Integers.repr 32 1, ?_⟩) (fun h => by omega) (fun h => by omega)
  show Maps.lookup argcId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v))
        (List.zip (df_args mainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1]))))) = _
  rw [hargs]
  simp only [mainArgs, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil]
  exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-- **`PcoInv` gives `PcoState`.** At `@main`, by position (the key bounds weaken, and `%x`'s block is
`MainBlks`'s); at a callee, the callee's locals are the blocks of `MainBlks` (over the callee's
memory and log). -/
theorem pcoState_of_inv {F : FTab} {x : VPos} (hR : Reach6 pcoP F x) (hI : PcoInv x) : PcoState x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbl, -⟩ := pco_facts
  rcases pco_twoFrame hR with ⟨hcs, hM⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -, -, -, -, -⟩
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    rw [hbl, List.mem_singleton] at hb; subst hb
    obtain ⟨h0, h1, h2, -, h4⟩ := hI.1 hcs
    obtain ⟨np, ng, ng1⟩ := main_ne_callee k
    refine ⟨?_, fun h => ?_, fun h => absurd (hk.symm.trans h) np, fun h => absurd (hk.symm.trans h) ng,
      fun h => absurd (hk.symm.trans h) ng1⟩
    · rintro (h | h)
      · obtain ⟨B, hB, hB', hK⟩ := h0 h; exact ⟨B, hB, by omega, hK⟩
      · obtain ⟨B, hB, hB', hK⟩ := h1 h; exact ⟨B, hB, by omega, hK⟩
    · obtain ⟨ax, aidx, as, aids, ⟨-, -, hlx, -, hX, -⟩, -⟩ := h4 (.inl h)
      exact ⟨h2 (.inr (.inr h)), ax, aidx, hlx, hX⟩
  · obtain ⟨ax, aidx, as, aids, ⟨-, -, -, -, hX, hS⟩, -, hput | hget⟩ := hI.2 cl hcs
    · obtain ⟨-, -, -, ⟨k, hk⟩, hXl, -⟩ := hput
      have hc : (∃ k, x.top.code = putB0.blk_code.drop k) ∨ ∃ k, x.top.code = getB0.blk_code.drop k :=
        .inl ⟨k, hk⟩
      obtain ⟨ng, ng1, -⟩ := put_ne_get k
      refine ⟨?_, fun h => absurd h (callee_ne_main hc (j := _) (by omega)), fun h => ?_,
        fun h => absurd (hk.symm.trans h) ng, fun h => absurd (hk.symm.trans h) ng1⟩
      · rintro (h | h)
        · exact absurd (h.trans List.drop_zero.symm) (callee_ne_main hc (j := _) (by omega))
        · exact absurd h (callee_ne_main hc (j := _) (by omega))
      · obtain ⟨ho, hxl⟩ := hXl h
        exact ⟨⟨as, aids, ho, hS⟩, ax, aidx, hxl, hX⟩
    · obtain ⟨-, -, -, ⟨k, hk⟩, hB, hSl, hP⟩ := hget
      have hc : (∃ k, x.top.code = putB0.blk_code.drop k) ∨ ∃ k, x.top.code = getB0.blk_code.drop k :=
        .inr ⟨k, hk⟩
      obtain ⟨-, -, np⟩ := put_ne_get k
      refine ⟨?_, fun h => absurd h (callee_ne_main hc (j := _) (by omega)), fun h => absurd (hk.symm.trans h) np,
        fun h => ⟨as, aids, _, _, ⟨hSl h, hS⟩, hB⟩, fun h => ⟨ax, aidx, hP h, hX⟩⟩
      rintro (h | h)
      · exact absurd (h.trans List.drop_zero.symm) (callee_ne_main hc (j := _) (by omega))
      · exact absurd h (callee_ne_main hc (j := _) (by omega))

/-- **`RunHypF6` for ptr_callee_out**, with no premise. -/
theorem runHypF6_pco : RunHypF6 pcoP :=
  runHypF6_pco_of_state fun _ _ h => pcoState_of_inv h (reach_pcoInv h)

end Equiv.Whole.RunHypPcoF6
