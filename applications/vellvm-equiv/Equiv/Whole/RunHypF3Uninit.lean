import Equiv.Whole.RunHypF3Pairs
/-!
# `RunHypF3fr` on `uninit_load.ll`

`ExamplesRunF3.agree_F3_uninit_load` is E2 under `RunHypF3fr.RunHypF3fr F3_uninit_loadP`: the
four clauses over `ReachFr`, F3fr's run machine, whose steps hold for every `F1fr.Good` runner.
`uninit_load.ll` is

```
define i32 @main() {
  %p = alloca i32, align 8
  %x = load i32, ptr %p, align 4
  %f = freeze i32 %x
  %r = and i32 %f, 0
  ret i32 %r
}
```

The proof inverts `ReachFr` as `RunHypF3Pairs.runHypF3_store_load` inverts `Reach`:
- `RunHypF3Pairs.main0_entry` gives the entry frame (`VMainEntry`, `EntryPin` and `ArgsPin` are
  the same in `ReachFr` as in `Reach`);
- each `VStepFr` is inverted (`vstepFr_instr_inv`). The `alloca`'s successor state is fixed by
  `RunsToFr.det` against `RunHypF3frExamples.runA`, so `%p` is `pvA s` and the log holds
  `leP8 (addrA s)`;
- the `load` through `%p` is in range and aligned against that entry (`RunHypF3Pairs.access_ok8`);
- the `freeze` and the `and` are quiet, so no clause fires there, whatever state the `freeze`
  leaves (F3fr's machine does step over it, `RunHypF3frExamples.uninit_reachFr_after`);
- the `ret` ends the run (`vstepFr_ret_nil`).
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
open Equiv.Whole.RunHypF3fr
open Equiv.Examples.P3dF3 (F3_uninit_loadP F3_uninit_loadV lower_F3_uninit_load)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
namespace Equiv.Whole.RunHypF3Uninit
open Equiv.Whole.RunHypF3Flags23 (quiet_head)
open Equiv.Whole.RunHypF3Pairs (main0_entry nk8_le leP8 access_ok8)
open Equiv.Whole.RunHypF3frExamples (uDf ub0 u_defs loadI frzI addrA aidA pvA S1 runA)

/-! ## F3fr's machine: step inversion -/

/-- **`RunsToFr` is deterministic** (through Vellvm's own runner, which is `Good`). -/
theorem RunsToFr.det {X : Type} {F : FTab} {t : CFGtop X} {s s1 s2 : FusedS} {x1 x2 : X}
    (h1 : RunsToFr F t s x1 s1) (h2 : RunsToFr F t s x2 s2) : x1 = x2 ∧ s1 = s2 := by
  have e := Equiv.Whole.GlueExamples.TauTo_ret_det (RunHypF3frExamples.RunsToFr.vrun h1)
    (RunHypF3frExamples.RunsToFr.vrun h2)
  cases e; exact ⟨rfl, rfl⟩

/-- **A non-call instruction step is the only `VStepFr`**: `RunHypF3Ctl.vstep_instr_inv`. -/
theorem vstepFr_instr_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (h : VStepFr q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsToFr F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  cases h with
  | instr _ i' c' _ _ s' _ log' hc' _ hr hl =>
    rw [hc] at hc'; cases hc'
    exact ⟨s', log', rfl, hr, hl⟩
  | call _ i' c' _ _ _ _ _ _ _ _ _ _ _ hc' hi' =>
    rw [hc] at hc'; cases hc'; rw [hnc] at hi'; cases hi'
  | jump _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | ret _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- **No `VStepFr` from the end of `@main`'s code** when its terminator is a `ret` and there is
no caller: `RunHypF3Ctl.vstep_ret_nil`. -/
theorem vstepFr_ret_nil {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) : ¬ VStepFr q F ⟨fr, [], s, log⟩ y := by
  intro h
  cases h with
  | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | jump _ _ _ _ _ _ _ _ _ hj =>
    rw [ht] at hj; exact RunHypF3frExamples.ret_term_not_jump_fr _ _ _ _ _ _ _ hj

/-! ## `uninit_load.ll` -/

set_option maxRecDepth 10000 in
theorem u_facts : RM.find (init (df_instrs uDf)) (ocfg_map (blks (df_instrs uDf))) = some ub0 ∧
    (df_args uDf).length = 0 ∧ ∃ mdA mdL mdF iA,
    ub0.blk_code = [((IId pId, INSTR_Alloca i32 [al8]), mdA), loadI mdL, frzI mdF, iA] ∧
    Equiv.Corr.loadMdNone mdL = true ∧ quietI iA = true ∧
    ∃ iid dt op mdT, ub0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, rfl, _, _, _, _, rfl, by decide +kernel, rfl, _, _, _, _, rfl⟩

theorem u_decls : F3_uninit_loadV.m_declarations = [] := by decide +kernel
theorem u_globals : F3_uninit_loadV.m_globals = [] := by decide +kernel

/-- **`RunHypF3fr` holds on `uninit_load.ll`** at every position `ReachFr` admits. -/
theorem runHypF3fr_uninit_load : RunHypF3fr F3_uninit_loadP := by
  have key : ∀ F x, ReachFr F3_uninit_loadP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_uninit_load] at hVE hs hpin
    obtain ⟨hfind, hlen, mdA, mdL, mdF, iA, hcode, hmd, hqA, iid, dt, op, mdT, hterm⟩ := u_facts
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entry u_defs u_decls u_globals hfind hlen hVE hpin hpa
    have hss : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    have hda : (declAlign i32 [al8]).toNat = 8 := by decide +kernel
    have h72 : (addrA s).toInt ≤ 72 := nk8_le _ hkeys
    have hpos : 0 < (addrA s).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
    have hc0 : ub0.blk_code = ((IId pId, INSTR_Alloca i32 [al8]), mdA) :: [loadI mdL, frzI mdF, iA] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact not_badAccess_of_none (headAccess_none_of_alloca hc0) hb
      · exact not_badInbounds_of_head hc0 (by intros; simp) hb
      · exact not_badAlign_of_none (headAccess_none_of_alloca hc0) hb
      · obtain ⟨id, t, anns, md, c, n, h', hn, hno⟩ := hb
        rw [show (RunHypF3.entryFrm uDf ub0 (some va)).code = ub0.blk_code from rfl, hc0] at h'; cases h'
        have hn1 : n = 1 := hn
        subst hn1
        apply hno
        rw [hss, hda]
        have ha : nextAddr s.1 8 ≤ 72 := h72
        show AllocOk (vlive s.1) 4 8 (nextAddr s.1 8)
        unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstepFr_instr_inv hc0 rfl h1.1
    cases (RunsToFr.det hr1 (runsTo_fr (runA F s mdA _))).2
    have hlp : Maps.lookup pId (locals (S1 s)) = some (pvA s) := RMLaw.lookup_add_eq _ _ _
    have hlog1 : log1 (aidA s) = some (leP8 (addrA s)) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leP8]
    -- position 1: the load through `%p`
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact (access_ok8 (addrA s) (aidA s) rfl hlp hlog1 (by omega) h72).1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok8 (addrA s) (aidA s) rfl hlp hlog1 (by omega) h72).2 hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h2 hs =>
    obtain ⟨s2, log2, rfl, -, -⟩ := vstepFr_instr_inv rfl rfl h2.1
    -- position 2: the freeze
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h3 hs =>
    obtain ⟨s3, log3, rfl, -, -⟩ := vstepFr_instr_inv rfl rfl h3.1
    -- position 3: the `and`
    have hnc : isCall iA = false := by
      revert hqA; unfold quietI isCall; split <;> simp_all
    cases hs with
    | refl => exact quiet_head rfl hqA
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, -, -⟩ := vstepFr_instr_inv rfl hnc h4.1
    -- position 4: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h5 _ => exact absurd h5.1 (vstepFr_ret_nil rfl iid dt op mdT hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3Uninit
