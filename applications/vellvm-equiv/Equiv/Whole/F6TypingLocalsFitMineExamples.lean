import Equiv.Whole.F6TypingLocalsFitMine
import Equiv.Whole.F6TypingLocalsFitPhi
import Equiv.Whole.F6CoverageCexRun
import Equiv.Sim.TermF5

/-!
# Rule 6 for `EntryFits`, `JumpStepFits` and `LibStepFits`

One instance per proved piece of `localsFit_of_pieces`, with every hypothesis met at a real step
of a real `CorrP` pair. Here are the three pieces of `F6TypingLocalsFitMine.lean`:

* **`EntryFits`** at `@main`'s entry on `phi2.ll` (llvm2lean corpus `stage0/fidelity`):
  `CorrP`, `InF4`, `TyOkD`, `VMainEntry` and `ArgsPin` hold, and `entryFits` gives `TopOk`
  (`entryFits_phi2`).
* **`JumpStepFits`** at `phi2.ll`'s first jump `entry → h`: the position is `Reach6`, `TopOk`
  holds, the code is empty, `br label %h` runs to `.inl h`, `h` is in the block map and its
  `φ` `%i = phi i32 [0, %entry], …` runs. `jumpStepFits phiRunLeaf` gives `h ∈ reachIds` and the
  locals after the `φ` fit (`jumpStepFits_phi2`).
* **`LibStepFits`** at `uaf_aligned.ll`'s first instruction `%p = call ptr @malloc(i64 4)` (a
  `LibCallStep.intr`, so `VStep6`'s library alternative, with `LibHeadOK`), from `@main`'s entry
  with `TopOk`. `libStepFits` gives the fit after the call for any `LibResultLeaf`
  (`libStepFits_uafAligned`). `LibResultLeaf` is proved in `F6TypingLibRes`.

The false side is `not_localsFit_reach6_noCorr` (`F6TypingLocalsFitCex`): without `CorrP`,
`dup_local.ll` passes `TyOkD` and reaches a position where `LocalsFit` fails, so the composite these
pieces prove is false there.
-/

namespace Equiv.Whole.F6TypingLocalsFitMineExamples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Typing
open Equiv.Whole.ExamplesRunF1 (phi2P phi2V phi2M lower_phi2 corrP_phi2)
open Equiv.Whole.F6CoverageCex (uafAlignedP inF4_uafAligned)
open Equiv.Whole.F6CoverageCexRun (uafAlignedV uafAlignedM lower_uafAligned uaDf uaB0 ua_facts
  modF4_uafAligned mallocI4 mallocSt malloc4_step logAfter_malloc4 hp_malloc)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- A `Reach6` position's run starts at an entry position, which is itself `Reach6`. -/
theorem entry_of_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (hR : Reach6 p F x) :
    ∃ fv a s0 x0, Reach6 p F x0 ∧ VMainEntry (lower p) F fv a s0 x0 ∧ ArgsPin a := by
  obtain ⟨fv, a, s0, x0, h1, he, -, h2, h3, h4, h5⟩ := hR
  exact ⟨fv, a, s0, x0, ⟨fv, a, s0, x0, h1, he, .refl _, h2, h3, h4, h5⟩, he, h4⟩

/-! ## `phi2.ll` -/

def p2Df : definition dtyp (cfg dtyp) := phi2V.m_definitions[0]!
def p2B0 : block dtyp := (blks (df_instrs p2Df))[0]!
def p2Bh : block dtyp := (blks (df_instrs p2Df))[1]!
abbrev hId : block_id := Name (string% "h")

theorem inF4_phi2 : Equiv.Fragment.InF4 phi2P := by decide +kernel

set_option maxRecDepth 100000 in
theorem tyOk_phi2 : TyOkD (lower phi2P) = true := by rw [lower_phi2]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_phi2 : Equiv.Ops.MemInvInitF4.ModF4 (lower phi2P) phi2M where
  globals := by rw [lower_phi2]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_phi2]; decide +kernel
  nodup := by rw [lower_phi2]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 10000 in
/-- `phi2.ll`'s `@main`: no parameters, the entry block is `br label %h` with no code, and `%h`'s
`φ`s take the literal `0` from `%entry`. -/
theorem p2_facts : phi2V.m_definitions = [p2Df] ∧ phi2V.m_globals = [] ∧
    RM.find (init (df_instrs p2Df)) (ocfg_map (blks (df_instrs p2Df))) = some p2B0 ∧
    df_args p2Df = [] ∧ p2B0.blk_code = [] ∧
    (∃ iid md, p2B0.blk_term = ((iid, TERM_Br_1 hId), md)) ∧
    RM.find hId (ocfg_map (blks (df_instrs p2Df))) = some p2Bh ∧
    ∃ vs, ∀ l g, Equiv.Sim.TermF5.phiVals5 l g (init (df_instrs p2Df)) p2Bh.blk_phis = some vs :=
  ⟨by unfold p2Df phi2V; rfl, rfl, rfl, by unfold p2Df phi2V; rfl, rfl, ⟨_, _, rfl⟩, rfl, _,
    fun _ _ => rfl⟩

set_option maxRecDepth 100000 in
/-- A `Reach6` position at `phi2.ll`'s `@main` entry. -/
theorem p2_reach : ∃ F fv a s0 x0, Reach6 phi2P F x0 ∧ VMainEntry (lower phi2P) F fv a s0 x0 ∧
    ArgsPin a := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := p2_facts
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6Mutations.reach6_main0_entry phi2P phi2M p2Df p2B0
    modF4_phi2 (by rw [lower_phi2]; decide +kernel) (by rw [lower_phi2]; decide +kernel)
    (by rw [lower_phi2, hgl]; decide) (by rw [lower_phi2, hgl]; decide)
    (by rw [lower_phi2, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold p2Df phi2V; rfl) hargs hfind
  obtain ⟨fv, a, s0, x0, hR0, he, ha⟩ := entry_of_reach6 hR
  exact ⟨F, fv, a, s0, x0, hR0, he, ha⟩

/-- **Instance of `EntryFits`** (`phi2.ll`): all its hypotheses hold at `@main`'s entry of a real
run, and `entryFits` gives the typed top frame. -/
theorem entryFits_phi2 : ∃ F fv a s0 x0, CorrP phi2P phi2M ∧ Equiv.Fragment.InF4 phi2P ∧
    TyOkD (lower phi2P) = true ∧ VMainEntry (lower phi2P) F fv a s0 x0 ∧ ArgsPin a ∧
    ∃ d, TopOk (lower phi2P) x0 d := by
  obtain ⟨F, fv, a, s0, x0, -, he, ha⟩ := p2_reach
  exact ⟨F, fv, a, s0, x0, corrP_phi2, inF4_phi2, tyOk_phi2, he, ha,
    entryFits phi2P phi2M F fv a s0 x0 corrP_phi2 (.inl inF4_phi2) tyOk_phi2 he ha⟩

/-- **Instance of `JumpStepFits`** (`phi2.ll`, the jump `entry → h`): every hypothesis holds at a
real step, and `jumpStepFits phiRunLeaf` gives `h ∈ reachIds` and the fit after `%h`'s `φ`. -/
theorem jumpStepFits_phi2 : ∃ F x d tgt b s' s'', CorrP phi2P phi2M ∧ Equiv.Fragment.InF4 phi2P ∧
    TyOkD (lower phi2P) = true ∧ Reach6 phi2P F x ∧ TopOk (lower phi2P) x d ∧ x.top.code = [] ∧
    RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s' ∧ RM.find tgt x.top.bmap = some b ∧
    RunsTo F (denote_phis x.top.cur b.blk_phis) s' () s'' ∧
    tgt ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) ∧
    EnvFits (tyEnv (lower phi2P) d) (locals s'') := by
  obtain ⟨hdf, -, hfind, -, hcode, ⟨iid, md, hterm⟩, hh, vs, hvs⟩ := p2_facts
  obtain ⟨F, fv, a, s0, x0, hR, he, ha⟩ := p2_reach
  obtain ⟨d, hT⟩ := entryFits phi2P phi2M F fv a s0 x0 corrP_phi2 (.inl inF4_phi2) tyOk_phi2 he ha
  obtain ⟨df, b0, bs, vs', σ1, σ2, va, hdf', -, -, hb0, -, -, -, rfl⟩ := he
  rw [lower_phi2, hdf, List.mem_singleton] at hdf'
  subst hdf'
  rw [hfind] at hb0
  cases hb0
  let x0 : VPos := ⟨entryFrm p2Df p2B0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩
  have hc0 : x0.top.code = [] := hcode
  have hrun : RunsTo F (denote_terminator x0.top.term) x0.st (.inl hId) x0.st := by
    intro T O r _ k
    show TauTo (r.run (ITree.bind (denote_terminator p2B0.blk_term) k) _) _
    rw [hterm, Equiv.Sim.VInstr.VRun_term_br1]
    exact .refl _
  have hphi : RunsTo F (denote_phis x0.top.cur p2Bh.blk_phis) x0.st ()
      (withLocals x0.st (addAll (locals x0.st) vs)) :=
    fun r _ k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k _ vs (hvs _ _)
  have hfit := jumpStepFits Equiv.Whole.F6Typing.phiRunLeaf phi2P phi2M F x0 d hId p2Bh _ _
    corrP_phi2 (.inl inF4_phi2) tyOk_phi2 hR hT hc0 hrun hh hphi
  exact ⟨F, x0, d, hId, p2Bh, _, _, corrP_phi2, inF4_phi2, tyOk_phi2, hR, hT, hc0, hrun, hh, hphi,
    hfit.1, hfit.2⟩

/-! ## `uaf_aligned.ll` -/

set_option maxRecDepth 100000 in
theorem corrP_uafAligned : CorrP uafAlignedP uafAlignedM :=
  ⟨lower_uafAligned ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem tyOk_uafAligned : TyOkD (lower uafAlignedP) = true := by
  rw [lower_uafAligned]; decide +kernel

set_option maxRecDepth 100000 in
/-- **Instance of `LibStepFits`** (`uaf_aligned.ll`, `%p = call ptr @malloc(i64 4)` at `@main`'s
entry): every hypothesis holds at a real library step, and `libStepFits` gives the fit after the
call from any `LibResultLeaf`. -/
theorem libStepFits_uafAligned : ∃ F x y d, CorrP uafAlignedP uafAlignedM ∧
    Equiv.Fragment.InF4 uafAlignedP ∧ TyOkD (lower uafAlignedP) = true ∧ Reach6 uafAlignedP F x ∧
    TopOk (lower uafAlignedP) x d ∧ VStep6 (lower uafAlignedP) F x y ∧
    Equiv.Whole.GlueF4.LibCallStep F x y ∧ Equiv.Whole.GlueF4.LibHeadOK (lower uafAlignedP) x ∧
    (LibResultLeaf → EnvFits (tyEnv (lower uafAlignedP) d) (locals y.st)) := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, m3, m4, c, hcode, hm1, -⟩ := ua_facts
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6Mutations.reach6_main0_entry uafAlignedP uafAlignedM uaDf uaB0
    modF4_uafAligned (by rw [lower_uafAligned]; decide +kernel) (by rw [lower_uafAligned]; decide +kernel)
    (by rw [lower_uafAligned, hgl]; decide) (by rw [lower_uafAligned, hgl]; decide)
    (by rw [lower_uafAligned, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold uaDf uafAlignedV; rfl) hargs hfind
  obtain ⟨fv, a, s0, x0, hR0, he, ha⟩ := entry_of_reach6 hR
  obtain ⟨d, hT⟩ := entryFits uafAlignedP uafAlignedM F fv a s0 x0 corrP_uafAligned
    (.inl inF4_uafAligned) tyOk_uafAligned he ha
  obtain ⟨df, b0, bs, vs', σ1, σ2, va, hdf', -, -, hb0, -, -, -, rfl⟩ := he
  rw [lower_uafAligned, hdf, List.mem_singleton] at hdf'
  subst hdf'
  rw [hfind] at hb0
  cases hb0
  let fr := entryFrm uaDf uaB0 (some va)
  let st := callStV s0 σ2 bs
  let rest := Equiv.Whole.F6CoverageCexRun.storeI m2 :: Equiv.Whole.FreeF4Examples.freeI 1 m3 ::
    Equiv.Whole.F6CoverageCexRun.loadI (EXP_Ident (ID_Local Equiv.Whole.F6Mutations.pId)) m4 :: c
  have hxc : fr.code = mallocI4 m1 :: rest := hcode
  have hl : Equiv.Whole.GlueF4.LibCallStep F ⟨fr, [], st, fun _ => none⟩
      ⟨{ fr with code := rest }, [], mallocSt st, _⟩ :=
    Equiv.Whole.GlueF4.LibCallStep.intr fr _ _ [] st _ (fun _ => none) _ (string% "malloc") hxc rfl
      (malloc4_step F m1 hm1 fr.va st)
      (logAfter_malloc4 F m1 st _ (fun _ => none) _ _ (hp_malloc st))
  have hlo : Equiv.Whole.GlueF4.LibHeadOK (lower uafAlignedP) ⟨fr, [], st, fun _ => none⟩ :=
    Equiv.Whole.GlueF4.LibHeadOK.of_intr hxc rfl
  have h6 : VStep6 (lower uafAlignedP) F ⟨fr, [], st, fun _ => none⟩ _ := ⟨.inr ⟨hl, hlo⟩, rfl⟩
  exact ⟨F, _, _, d, corrP_uafAligned, inF4_uafAligned, tyOk_uafAligned, hR0, hT, h6, hl, hlo,
    fun hLib => libStepFits hLib uafAlignedP uafAlignedM F _ _ d corrP_uafAligned (.inl inF4_uafAligned)
      tyOk_uafAligned hR0 hT h6 hl hlo⟩

end Equiv.Whole.F6TypingLocalsFitMineExamples
