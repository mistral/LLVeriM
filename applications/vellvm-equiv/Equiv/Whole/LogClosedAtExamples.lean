import Equiv.Whole.LogClosedAt
import Equiv.Whole.AASinkExamples
import Equiv.Whole.F6CoverageCexRun
import Equiv.Whole.LocalsInLogGExamples
import Equiv.Whole.AARelocSinkOpd
import Equiv.Whole.F6FullAAExamples

/-!
# Rule 6 for the log guard `LogClosedAt`

`AALogClosed.LogClosedAt (lower p) x` (hLC) is the guard that the head-local relocation links and
the run-level premise predicates above them take after `Reach6`. On Vellvm's run of
`heap_gap.ll` (`%p = malloc(8)`, `%q = malloc(8)`, `%a = ptrtoint ptr %p`, …):

- `heap_gap_logClosedAt` (**instance**): at the reached `ptrtoint ptr %p` head, after the two
  `malloc(8)` steps, the guard holds through `logClosedAt_of` with no excluded local. The locals are
  `%p` and `%q`, whose ids are both logged by their `malloc`s. Every byte of a logged block is a
  `malloc` poison byte, which carries no id. Every other byte is an entry byte, whose owner is at
  most the entry counter (`MainEntryF4.AidBound`), so it is below both fresh ids and is not logged.
  So the guard is satisfiable at a reached head where it is consumed.
- `heap_gap_logClosedAt_q` (**instance**): one `ptrtoint` step later, at the reached
  `ptrtoint ptr %q` head, the guard still holds (`hg_step_q`, via `RelF4.inLogG_of`: the step binds
  an `i64` and keeps the log and the memory).
- `not_exemptHeadOpd_heap_gap'` (**the `ExemptHeadOpd` mutation, unconditional**): at the reached
  `ptrtoint` of the relocated block (the `%p` or the `%q` head, depending on the first base mod 16,
  as in `AARelocSinkExamples.heap_gap_ptrtoint_reloc`), `RelocAid x aid` and `LogClosedAt` both hold,
  and `ExemptHeadOpd (· = aid)` fails. This discharges the guard of
  `AARelocSinkExamples.not_exemptHeadOpd_heap_gap`.
- `heap_gap_not_logClosedAt_unlogged` (**mutation**): the same reached position with Vellvm's log
  erased fails the guard. `%p` holds an id that is neither logged nor a global's
  (`LocalsInLogGExamples.not_localsInLogG_unlogged`), and `%p` cannot be the excluded local,
  because the head `ptrtoint ptr %p` mentions it. The erased-log position is **not reached**: this
  shows only that the guard is not trivially true. A reached head where `LogClosedAt` fails would
  need a local holding an unlogged non-global id, which `InF6` may rule out.

The default dischargers do not use the guard: `PtrOpStepF6.exemptHeadOpd_of_exemptSealed` and
`InstrF6LoadArgv.loadFragHead_of_argvSealedMem` bind it as `_`.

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
open Equiv.Whole.GlueF4 (GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`@main()`'s reached entry with `AidBound`, an empty log and no locals** (the construction of
`F6CoverageCexRun.reach6_main0_entry_ab`, with `PtrOpI2PReachedF6.reach6_main0_entry_empty`'s two
extra facts). -/
theorem reach6_main0_entry_abE (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top.code = b0.blk_code ∧ Equiv.Ops.MainEntryF4.AidBound x.st.1 ∧
      (∀ aid, x.log aid = none) ∧ ∀ y, Maps.lookup y (locals x.st) = none := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, -⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower p) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 p F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, hR, rfl, Equiv.Whole.F6CoverageCexRun.aidBound_va _ hAB hal' hst, fun _ => rfl,
    fun _ => rfl⟩

/-- **A byte after `malloc(8)`** is a poison byte of the new block (owner `np8 st`, no ids), or a
byte of the memory before. -/
theorem read_malloc8 (st : FusedS) (y : raw_id) (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte)
    (o : Option N)
    (h : read_byte_raw_mem (malloc8St st y).1.state_memory_stack.Memory_stack_memory a = some (mb, o)) :
    (o = some (np8 st) ∧ GlueF4.mbAids mb = []) ∨
      read_byte_raw_mem st.1.state_memory_stack.Memory_stack_memory a = some (mb, o) := by
  have hmem : (malloc8St st y).1.state_memory_stack.Memory_stack_memory =
      Equiv.Ops.memV (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st }
        (np8 st) (nk8 st) bytes8) := rfl
  rw [hmem] at h
  by_cases hin : ∃ j : Nat, j < bytes8.length ∧ a = Z.ofInt ((nk8 st).toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    rw [Equiv.Bridge.read_allocHeap_in _ _ _ _ j hj] at h
    injection h with h
    injection h with h1 h2
    refine .inl ⟨h2.symm, ?_⟩
    subst h1
    have hm : bytes8[j] ∈ bytes8 := List.getElem_mem hj
    generalize bytes8[j] = b at hm ⊢
    have hm' : b ∈ generate_num_poison_bytes _ := hm
    rw [Equiv.Ops.generate_num_poison_bytes_eq] at hm'
    rw [List.eq_of_mem_replicate hm']; rfl
  · rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ a (fun j hj he => hin ⟨j, hj, he⟩)] at h
    exact .inr h

/-- `lower heap_gapP` has no globals, so `logG` is the log. -/
theorem logG_hg (x : VPos) (aid : N) : GlueF4.logG (lower heap_gapP) x aid = x.log aid := by
  have hgl : (lower heap_gapP).m_globals = [] := by rw [lower_heap_gap]; exact hg_facts.2.1
  simp [GlueF4.logG, GlueF4.globalLogE, hgl]

set_option maxRecDepth 100000 in
/-- **The reached `ptrtoint ptr %p` head of `heap_gap.ll`**, two `malloc(8)` steps after the entry
`x`: the position, its code (the `ptrtoint ptr %q` head follows), the entry's `AidBound`, and its
locals and log. -/
theorem heap_gap_p2i_reached : ∃ (F : FTab) (x : VPos) (m2 m3 m4 : List (metadata dtyp)) (c : code dtyp),
    Reach6 heap_gapP F (mallocPos (mallocPos x pId
      (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)) qId (p2i aId pId m3 :: p2i bId qId m4 :: c)) ∧
    Equiv.Ops.MainEntryF4.AidBound x.st.1 ∧ (∀ aid, x.log aid = none) ∧
    ∀ y, Maps.lookup y (locals x.st) = none := by
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  obtain ⟨m1, m2, m3, m4, c, hcode, hm1, hm2⟩ := hg_code
  obtain ⟨F, x, hR, hx, hAB, hlog, hloc⟩ := reach6_main0_entry_abE heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c := by
    rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower heap_gapP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
  have st2 := vstep6_malloc8 (lower heap_gapP) F x1 qId m2 hm2 _ rfl
  exact ⟨F, x, m2, m3, m4, c, Reach6.steps hR (.step st1 (.step st2 (.refl _))), hAB, hlog, hloc⟩

/-- `ptrtoint ptr %p` mentions `%p`. -/
theorem p2i_mentions (d : raw_id) (m : List (metadata dtyp)) :
    Equiv.Corr.instrMentionsD pId (p2i d pId m).1.2 = true := by
  simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD]

/-- **`LocalsInLogG` (no excluded local) and `MemInLogG` after the two `malloc(8)`s** from an entry
with `AidBound`, an empty log and no locals: `%p` and `%q` hold the two logged ids, a logged block
holds only `malloc` poison bytes, and an entry byte's owner is below both fresh ids, so unlogged. -/
theorem hg_inLogG2 (x : VPos) (c1 c2 : code dtyp) (hAB : Equiv.Ops.MainEntryF4.AidBound x.st.1)
    (hlog : ∀ aid, x.log aid = none) (hloc : ∀ y, Maps.lookup y (locals x.st) = none) :
    RelF4.LocalsInLogG (lower heap_gapP) (mallocPos (mallocPos x pId c1) qId c2) none ∧
      GlueF4.MemInLogG (lower heap_gapP) (mallocPos (mallocPos x pId c1) qId c2) := by
  let x1 := mallocPos x pId c1
  have hlog2 : ∀ aid, (mallocPos x1 qId c2).log aid =
      if aid = np8 x1.st then some (mLog (nk8 x1.st))
      else if aid = np8 x.st then some (mLog (nk8 x.st)) else none := by
    intro aid; show (if _ = _ then _ else if _ = _ then _ else _) = _; rw [hlog]
  have hnp1 : (np8 x1.st).toNat = (np8 x.st).toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hnp0 : x.st.1.state_provenance.toNat < (np8 x.st).toNat :=
    Equiv.Ops.next_provenance_toNat_gt _
  refine ⟨?_, ?_⟩
  · -- the locals: `%q` and `%p`, both logged
    intro i v hi _ aid ha
    rw [logG_hg, hlog2]
    by_cases hq : i = qId
    · subst hq
      rw [show Maps.lookup qId (locals (malloc8St x1.st qId)) = _ from lookup_malloc8 _ _] at hi
      cases hi
      simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
      simp [ha]
    · rw [show Maps.lookup i (locals (malloc8St x1.st qId)) = _ from lookup_malloc8_ne _ _ _ (Ne.symm hq)] at hi
      by_cases hp : i = pId
      · subst hp
        rw [show Maps.lookup pId (locals (malloc8St x.st pId)) = _ from lookup_malloc8 _ _] at hi
        cases hi
        simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha
        split <;> simp
      · rw [show Maps.lookup i (locals (malloc8St x.st pId)) = _ from lookup_malloc8_ne _ _ _ (Ne.symm hp),
          hloc] at hi
        cases hi
  · -- the memory: a logged owner owns only `malloc` poison bytes
    intro a mb aid0 hr hl aid ha
    exfalso
    rw [logG_hg, hlog2] at hl
    rcases read_malloc8 x1.st qId a mb (some aid0) hr with ⟨-, hm⟩ | hr1
    · rw [hm] at ha; cases ha
    rcases read_malloc8 x.st pId a mb (some aid0) hr1 with ⟨-, hm⟩ | hr0
    · rw [hm] at ha; cases ha
    have hb := hAB a mb aid0 hr0
    by_cases h1 : aid0 = np8 x1.st
    · subst h1; omega
    by_cases h0 : aid0 = np8 x.st
    · subst h0; omega
    simp [h1, h0] at hl

/-- **Instance**: `LogClosedAt` holds at the reached `ptrtoint ptr %p` head of `heap_gap.ll`
(`logClosedAt_of`, no excluded local). -/
theorem heap_gap_logClosedAt : ∃ F x, Reach6 heap_gapP F x ∧
    (∃ d y m c, x.top.code = p2i d y m :: c) ∧ AALogClosed.LogClosedAt (lower heap_gapP) x := by
  obtain ⟨F, x, m2, m3, m4, c, hR, hAB, hlog, hloc⟩ := heap_gap_p2i_reached
  exact ⟨F, _, hR, ⟨_, _, _, _, rfl⟩,
    AALogClosed.logClosedAt_of_pair rfl (fun _ h => by cases h) (hg_inLogG2 x _ _ hAB hlog hloc)⟩

/-- **Binding an integer local keeps the log closed** (`RelF4.inLogG_of`): a step that binds `d` to
an `i64` and keeps the log, the globals and Vellvm's memory. -/
theorem inLogG_bindInt (x : VPos) (c : code dtyp) (d : raw_id) (i : _)
    (h : RelF4.LocalsInLogG (lower heap_gapP) x none ∧ GlueF4.MemInLogG (lower heap_gapP) x) :
    RelF4.LocalsInLogG (lower heap_gapP) ⟨{ x.top with code := c }, x.callers,
        withLocals x.st (Maps.add d (DVALUE_Base (DVALUE_I 64 i)) (locals x.st)), x.log⟩ none ∧
      GlueF4.MemInLogG (lower heap_gapP) ⟨{ x.top with code := c }, x.callers,
        withLocals x.st (Maps.add d (DVALUE_Base (DVALUE_I 64 i)) (locals x.st)), x.log⟩ := by
  refine RelF4.inLogG_of h rfl rfl rfl fun j v hv _ => ?_
  change Maps.lookup j (Maps.add d _ (locals x.st)) = some v at hv
  rw [Equiv.Sim.RMLaw.lookup_add] at hv
  split at hv
  · cases hv; exact .inr rfl
  · exact .inl hv

set_option maxRecDepth 100000 in
/-- **The `ptrtoint ptr %p` step**: from the reached `ptrtoint ptr %p` head of
`heap_gap_p2i_reached`, the reached `ptrtoint ptr %q` head `x3`, where `LogClosedAt` still holds
(`RelF4.inLogG_of`: the step binds `%a` to an `i64` and keeps the log, the globals and Vellvm's
memory), with `%q`'s value and its log entry. -/
theorem hg_step_q (F : FTab) (x : VPos) (m2 m3 m4 : List (metadata dtyp)) (c : code dtyp)
    (hR2 : Reach6 heap_gapP F (mallocPos (mallocPos x pId
      (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)) qId (p2i aId pId m3 :: p2i bId qId m4 :: c)))
    (hAB : Equiv.Ops.MainEntryF4.AidBound x.st.1) (hlog : ∀ aid, x.log aid = none)
    (hloc : ∀ y, Maps.lookup y (locals x.st) = none) :
    ∃ x3 : VPos, Reach6 heap_gapP F x3 ∧ x3.top.code = p2i bId qId m4 :: c ∧
      AALogClosed.LogClosedAt (lower heap_gapP) x3 ∧
      Maps.lookup qId (locals x3.st) =
        some (DVALUE_Base (DVALUE_Pointer (nk8 (malloc8St x.st pId), some [np8 (malloc8St x.st pId)]))) ∧
      x3.log (np8 (malloc8St x.st pId)) = some (mLog (nk8 (malloc8St x.st pId))) := by
  let x2 := mallocPos (mallocPos x pId (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)) qId
    (p2i aId pId m3 :: p2i bId qId m4 :: c)
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
  obtain ⟨i, hr⟩ := ptrtoint_local_step F aId pId m3 x2.top.va x2.st _ hp2
  have st3 := vstep6_instr (q := lower heap_gapP) x2.top _ (p2i bId qId m4 :: c) x2.callers x2.st _ x2.log x2.log
    rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
  have hL2 := hg_inLogG2 x (mallocI8 qId m2 :: p2i aId pId m3 :: p2i bId qId m4 :: c)
    (p2i aId pId m3 :: p2i bId qId m4 :: c) hAB hlog hloc
  have hR3 := Reach6.steps hR2 (.step st3 (.refl _))
  refine ⟨_, hR3, rfl, AALogClosed.logClosedAt_of_pair rfl (fun _ h => by cases h)
    (inLogG_bindInt x2 _ aId i hL2), ?_, ?_⟩
  · show Maps.lookup qId (Maps.add aId _ (locals x2.st)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ aId_ne_qId]
    exact lookup_malloc8 _ _
  · show (if _ = _ then _ else _) = _
    rw [if_pos rfl]

/-- **Instance at the next head**: `LogClosedAt` holds at the reached `ptrtoint ptr %q` head of
`heap_gap.ll` (`hg_step_q`). -/
theorem heap_gap_logClosedAt_q : ∃ F x m4 c, Reach6 heap_gapP F x ∧
    x.top.code = p2i bId qId m4 :: c ∧ AALogClosed.LogClosedAt (lower heap_gapP) x := by
  obtain ⟨F, x, m2, m3, m4, c, hR2, hAB, hlog, hloc⟩ := heap_gap_p2i_reached
  obtain ⟨x3, hR3, hc3, hLC3, -, -⟩ := hg_step_q F x m2 m3 m4 c hR2 hAB hlog hloc
  exact ⟨F, x3, m4, c, hR3, hc3, hLC3⟩

/-- **Mutation**: the same reached position with Vellvm's log erased fails `LogClosedAt`. `%p` holds
an id that is neither logged nor a global's, and it cannot be the excluded local, because the head
`ptrtoint ptr %p` mentions it. The erased-log position is not reached; this shows only that the
guard is not trivially true. -/
theorem heap_gap_not_logClosedAt_unlogged : ∃ F x, Reach6 heap_gapP F x ∧
    ¬ AALogClosed.LogClosedAt (lower heap_gapP) { x with log := fun _ => none } := by
  obtain ⟨F, x, m2, m3, m4, c, hR, -, -, -⟩ := heap_gap_p2i_reached
  refine ⟨F, _, hR, ?_⟩
  rintro ⟨ex, hxa, hLG, -⟩
  by_cases he : ex = some pId
  · have := hxa pId he _ _ rfl
    rw [p2i_mentions] at this; cases this
  · have hgl : (lower heap_gapP).m_globals = [] := by rw [lower_heap_gap]; exact hg_facts.2.1
    refine LocalsInLogGExamples.not_localsInLogG_unlogged _ _ ex hgl pId he (nk8 x.st) (np8 x.st)
      ?_ rfl hLG
    show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
    rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]

set_option maxRecDepth 100000 in
/-- **Mutation of `ExemptHeadOpd`, unconditional** (closes `AARelocSinkExamples.not_exemptHeadOpd_heap_gap`'s
guard): on `heap_gap.ll`, the reached `ptrtoint` of the relocated `malloc(8)` block (base `8 mod 16`)
is a head where `LogClosedAt` holds (`hg_inLogG2` at the `%p` head, `hg_step_q` at the `%q` head), and
it observes the block's id, so the head premise fails at the exempt set `{aid}`. Which of the two
blocks is relocated depends on the first block's base (`h16`), as in
`AARelocSinkExamples.heap_gap_ptrtoint_reloc`. -/
theorem not_exemptHeadOpd_heap_gap' : ∃ F aid x, Reach6 heap_gapP F x ∧ RelocAid x aid ∧
    AALogClosed.LogClosedAt (lower heap_gapP) x ∧ ¬ ExemptHeadOpd (fun a => a = aid) heap_gapP F := by
  obtain ⟨F, x, m2, m3, m4, c, hR2, hAB, hlog, hloc⟩ := heap_gap_p2i_reached
  have fin : ∀ x' (d y : raw_id) m c' a aid, Reach6 heap_gapP F x' → x'.top.code = p2i d y m :: c' →
      Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) →
      RelocAid x' aid → AALogClosed.LogClosedAt (lower heap_gapP) x' →
      ∃ F aid x, Reach6 heap_gapP F x ∧ RelocAid x aid ∧
        AALogClosed.LogClosedAt (lower heap_gapP) x ∧ ¬ ExemptHeadOpd (fun a => a = aid) heap_gapP F :=
    fun x' d y m c' a aid hR hc hy hS hLC => ⟨F, aid, x', hR, hS, hLC, fun h =>
      h x' hR hLC (p2i_not_icmpSelf x' d y m c' hc) (ptrT, EXP_Ident (ID_Local y))
        (by simp [headAddrObs, hc]) _ (fun r _ k => VRun_atom r _ _ k _ _ hy) (a, some [aid]) aid rfl rfl rfl⟩
  have hd : (8:Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · obtain ⟨x3, hR3, hc3, hLC3, hq3, hl3⟩ := hg_step_q F x m2 m3 m4 c hR2 hAB hlog hloc
    refine fin x3 bId qId m4 c _ _ hR3 hc3 hq3 (relocAid_mLog _ _ _ hl3 ?_ ?_) hLC3
    · rw [nk8_after]; omega
    · rw [nk8_after]; omega
  · refine fin _ aId pId m3 _ (nk8 x.st) (np8 x.st) hR2 rfl ?_ (relocAid_mLog _ _ (nk8 x.st) ?_ hd h16)
      (AALogClosed.logClosedAt_of_pair rfl (fun _ h => by cases h) (hg_inLogG2 x _ _ hAB hlog hloc))
    · show Maps.lookup pId (locals (malloc8St (malloc8St x.st pId) qId)) = _
      rw [lookup_malloc8_ne _ _ _ qId_ne_pId, lookup_malloc8]
    · show (if np8 x.st = np8 (malloc8St x.st pId) then _ else if np8 x.st = np8 x.st then _ else _) = _
      rw [if_neg (Ne.symm (np8_malloc8 _ _)), if_pos rfl]

end Equiv.Whole.LogClosedAtExamples
