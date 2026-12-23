import Equiv.Whole.LogClosedAtExamples
import Equiv.Whole.RelocFreshEntryAAExamples

/-!
# The `LogClosedAt` heads of `heap_gap.ll` at every entry, and at `F0`

`LogClosedAtExamples` builds the reached `ptrtoint` heads of `heap_gap.ll` at *some* table `F`
(`reach6_main0_entry_abE`'s). `RelocTestAA.F0 p` is a `Classical.choose` among entries, so a
consumer at `F0 heap_gapP` needs those heads at the chosen entry. Here they are rebuilt from an
arbitrary entry `e` (`Entry6 heap_gapP e`), at table `e.1`:

- `entry_abE_at`: at any entry `e` of a program whose `@main` takes no arguments, the entry position
  `e.2.2.2.2` is the start of `@main`'s first block, with `MainEntryF4.AidBound`, an empty log and no
  locals (`reach6_main0_entry_abE`'s facts, per entry: `GlueF4.vpre_det` fixes `s0`, `PinF4` fixes
  the arguments, and the definitions have distinct names).
- `heap_gap_p2i_reached_at`: `LogClosedAtExamples.heap_gap_p2i_reached` at table `e.1`.
- `heap_gap_relocHead_at` (**instance, per entry**): a reached `ptrtoint ptr %y` head at table `e.1`
  where `%y` holds `(a, some [aid])`, `LogClosedAt` holds, `RelocAid x aid` holds and
  `aid ∈ relocR heap_gapP e.1`. `relocR`'s `malloc` head is `%p`'s or `%q`'s, whichever base is
  `8 mod 16` (as in `not_exemptHeadOpd_heap_gap'`).
- `heap_gap_relocHead_F0`, `heap_gap_logClosedAt_F0`, `not_exemptHeadOpd_heap_gap_F0`: the same at
  `F0 heap_gapP` (`RelocTestAA.F0_spec`), so the guard is satisfiable, and the `ExemptHeadOpd`
  mutation holds, at the table the glue uses.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.LogClosedAtExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.AASinkExamples Equiv.Whole.AASink Equiv.Whole.F6FullAA Equiv.Whole.F6FullAAExamples
open Equiv.Whole.AARelocSink
open Equiv.Whole.RelocTestAA (relocR F0 F0_spec)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- An entry's position is reached at its table. -/
theorem reach6_of_entry {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    Reach6 p e.1 e.2.2.2.2 :=
  let ⟨ht, hm, hEP, hG, hA, hpin⟩ := he
  ⟨_, _, _, _, ht, hm, .refl _, hEP, hG, hA, hpin⟩

/-- **`reach6_main0_entry_abE`'s facts at every entry**: on a program whose `@main` takes no
arguments and whose definitions have distinct names, the position of any entry `e` is the start of
`@main`'s first block `b0`, with `AidBound`, an empty log and no locals. -/
theorem entry_abE_at (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hnd : ((lower p).m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    e.2.2.2.2.top.code = b0.blk_code ∧ Equiv.Ops.MainEntryF4.AidBound e.2.2.2.2.st.1 ∧
      (∀ aid, e.2.2.2.2.log aid = none) ∧ ∀ y, Maps.lookup y (locals e.2.2.2.2.st) = none := by
  obtain ⟨-, -, s0', -, -, -, -, -, hV, -, -, -, -, -, -, ⟨-, hAB, -⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨-, hm, -, -, -, hpin⟩ := he
  have hs0 : s0' = e.2.2.2.1 := Equiv.Whole.GlueF4.vpre_det hV hpin.1
  subst hs0
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hd', hn', -, hb', hc, ha, hs, hx⟩ := hm
  rw [hx]
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj hnd hd' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb'; cases hb'
  rw [hpin.2.2.2, hargs] at hc
  cases hc
  exact ⟨rfl, Equiv.Whole.F6CoverageCexRun.aidBound_va _ hAB ha hs, fun _ => rfl, fun _ => rfl⟩

set_option maxRecDepth 100000 in
/-- **`heap_gap_p2i_reached` at every entry**: from the position `x` of any entry `e` of
`heap_gap.ll`, the two `malloc(8)` steps reach the `ptrtoint ptr %p` head at table `e.1`. -/
theorem heap_gap_p2i_reached_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 heap_gapP e) : ∃ (m1 m2 m3 m4 : List (metadata dtyp)) (c : code dtyp),
    e.2.2.2.2.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧
    Reach6 heap_gapP e.1 (mallocPos (mallocPos e.2.2.2.2 pId
      (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)) qId (p2i aId pId m3 :: p2i bId qId m4 :: c)) ∧
    Equiv.Ops.MainEntryF4.AidBound e.2.2.2.2.st.1 ∧ (∀ aid, e.2.2.2.2.log aid = none) ∧
    ∀ y, Maps.lookup y (locals e.2.2.2.2.st) = none := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨hx, hAB, hlog, hloc⟩ := entry_abE_at heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (F6.nodup_of_inF6 inF6_heap_gap)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind he
  have hxc : e.2.2.2.2.top.code =
      mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower heap_gapP) e.1 e.2.2.2.2 pId m1 hm1 _ hxc
  let x1 := mallocPos e.2.2.2.2 pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
  have st2 := vstep6_malloc8 (lower heap_gapP) e.1 x1 qId m2 hm2 _ rfl
  exact ⟨m1, m2, m3, m4, c, hxc, hm1, hm2,
    Reach6.steps (reach6_of_entry he) (.step st1 (.step st2 (.refl _))), hAB, hlog, hloc⟩

set_option maxRecDepth 100000 in
/-- **Instance, per entry**: at every entry `e` of `heap_gap.ll`, a reached `ptrtoint ptr %y` head
at table `e.1` whose operand `%y` holds `(a, some [aid])`, where `LogClosedAt` holds, `aid` is
`RelocAid` and `aid ∈ relocR heap_gapP e.1`. The head is `%p`'s if `%p`'s base is `8 mod 16`, and
`%q`'s otherwise; `relocR`'s `malloc` head is the matching `malloc(8)`. -/
theorem heap_gap_relocHead_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 heap_gapP e) : ∃ (x : VPos) (d y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
      (a : Z) (aid : N), Reach6 heap_gapP e.1 x ∧ x.top.code = p2i d y m :: c ∧
      Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      AALogClosed.LogClosedAt (lower heap_gapP) x ∧ RelocAid x aid ∧ relocR heap_gapP e.1 aid := by
  obtain ⟨m1, m2, m3, m4, c, hxc, hm1, -, hR2, hAB, hlog, hloc⟩ := heap_gap_p2i_reached_at he
  have hR0 := reach6_of_entry he
  have hd : (8:Int) ∣ (nk8 e.2.2.2.2.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  by_cases h16 : (16 : Int) ∣ (nk8 e.2.2.2.2.st).toInt
  · obtain ⟨x3, hR3, hc3, hLC3, hq3, hl3⟩ := hg_step_q e.1 e.2.2.2.2 m2 m3 m4 c hR2 hAB hlog hloc
    have h8 := nk8_after e.2.2.2.2.st pId
    let x1 := mallocPos e.2.2.2.2 pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
    have hR1 : Reach6 heap_gapP e.1 x1 :=
      Reach6.steps hR0 (.step (vstep6_malloc8 (lower heap_gapP) e.1 e.2.2.2.2 pId m1 hm1 _ hxc) (.refl _))
    refine ⟨x3, bId, qId, m4, c, _, _, hR3, hc3, hq3, hLC3,
      relocAid_mLog _ _ _ hl3 (by rw [h8]; omega) (by rw [h8]; omega),
      ⟨x1, hR1, RelocTestAA.Examples.headMalloc_mallocI8 (mi := m2) rfl, rfl, ?_⟩⟩
    show (nk8 (malloc8St e.2.2.2.2.st pId)).toInt % 16 = 8
    rw [h8]; omega
  · refine ⟨_, aId, pId, m3, _, nk8 e.2.2.2.2.st, np8 e.2.2.2.2.st, hR2, rfl, ?_,
      AALogClosed.logClosedAt_of_pair rfl (fun _ h => by cases h) (hg_inLogG2 _ _ _ hAB hlog hloc),
      relocAid_mLog _ _ (nk8 e.2.2.2.2.st) ?_ hd h16,
      ⟨e.2.2.2.2, hR0, RelocTestAA.Examples.headMalloc_mallocI8 hxc, rfl, ?_⟩⟩
    · show Maps.lookup pId (locals (malloc8St (malloc8St e.2.2.2.2.st pId) qId)) = _
      rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
    · show (if np8 e.2.2.2.2.st = np8 (malloc8St e.2.2.2.2.st pId) then _ else
        if np8 e.2.2.2.2.st = np8 e.2.2.2.2.st then _ else _) = _
      rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]
    · show (nk8 e.2.2.2.2.st).toInt % 16 = 8
      omega

/-- `heap_gap.ll`'s run has an entry. -/
theorem heap_gap_entry : ∃ e, Entry6 heap_gapP e := by
  obtain ⟨_, _, _, _, _, _, hR, -⟩ := heap_gap_p2i_reached
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

/-- **Instance at `F0`**: `heap_gap_relocHead_at` at the chosen entry, whose table is
`F0 heap_gapP` (`F0_spec`). -/
theorem heap_gap_relocHead_F0 : ∃ (x : VPos) (d y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
      (a : Z) (aid : N), Reach6 heap_gapP (F0 heap_gapP) x ∧ x.top.code = p2i d y m :: c ∧
      Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      AALogClosed.LogClosedAt (lower heap_gapP) x ∧ RelocAid x aid ∧
      relocR heap_gapP (F0 heap_gapP) aid := by
  obtain ⟨he, hF⟩ := F0_spec heap_gap_entry
  rw [← hF]
  exact heap_gap_relocHead_at he

/-- **`LogClosedAt` at `F0`**: a reached `ptrtoint` head of `heap_gap.ll` at table `F0 heap_gapP`
where the guard holds. -/
theorem heap_gap_logClosedAt_F0 : ∃ x, Reach6 heap_gapP (F0 heap_gapP) x ∧
    (∃ d y m c, x.top.code = p2i d y m :: c) ∧ AALogClosed.LogClosedAt (lower heap_gapP) x := by
  obtain ⟨x, d, y, m, c, -, -, hR, hc, -, hLC, -⟩ := heap_gap_relocHead_F0
  exact ⟨x, hR, ⟨d, y, m, c, hc⟩, hLC⟩

/-- **The `ExemptHeadOpd` mutation at `F0`** (`not_exemptHeadOpd_heap_gap'` at the glue's table):
at the reached relocated `ptrtoint` head at `F0 heap_gapP`, `RelocAid`, `LogClosedAt` and `relocR`
hold, and `ExemptHeadOpd (· = aid)` fails. -/
theorem not_exemptHeadOpd_heap_gap_F0 : ∃ aid x, Reach6 heap_gapP (F0 heap_gapP) x ∧ RelocAid x aid ∧
    AALogClosed.LogClosedAt (lower heap_gapP) x ∧ relocR heap_gapP (F0 heap_gapP) aid ∧
    ¬ ExemptHeadOpd (fun a => a = aid) heap_gapP (F0 heap_gapP) := by
  obtain ⟨x, d, y, m, c, a, aid, hR, hc, hy, hLC, hS, hr⟩ := heap_gap_relocHead_F0
  exact ⟨aid, x, hR, hS, hLC, hr, fun h =>
    h x hR hLC (p2i_not_icmpSelf x d y m c hc) (ptrT, EXP_Ident (ID_Local y))
      (by simp [headAddrObs, hc]) _ (fun r _ k => VRun_atom r _ _ k _ _ hy) (a, some [aid]) aid rfl rfl rfl⟩

end Equiv.Whole.LogClosedAtExamples
