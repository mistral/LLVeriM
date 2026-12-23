import Equiv.Whole.AARelocSinkF6LoadPuts
import Equiv.Whole.PutsScanSite
import Equiv.Whole.LogClosedAtExamples
import Equiv.Whole.EntryF6PtrMemLog
import Equiv.Whole.FnF4AggI64RunHypMem912
import Equiv.Whole.LogClosedAtF0

/-!
# The reached `PutsScanOk` mutation

The site-level refutation `PutsScanSite.not_putsScanOk_of_site`
is instantiated at a position of Vellvm's real run. On `mut_puts.ll` (`malloc(8)` twice, `store ptr %p,
ptr @buf, align 1`, `%c = call i32 @puts(ptr @buf)`), the `@puts` head `x` is reached, and at `x`:

- `LogClosedAt (lower mut_putsP) x` holds (hLC: `%p` and `%q` hold the two logged `malloc` ids, the
  bytes `%p` was stored into carry `%p`'s logged id, the `malloc` blocks hold only poison, and every
  other byte is an entry byte, owned by a global or by an id below both fresh ids);
- `x` is a scan site at byte `k = 0` of `@buf` (`PutsScanSite mut_putsP F x (a, some [aidb]) 0`: the
  empty prefix, the `i8` load at `@buf` runs, and its byte has an owner, `@buf`'s id);
- that byte is `%p`'s pointer byte `0`, which carries `%p`'s id, logged at its Vellvm base.

So `mut_puts_not_putsScanOk`: `PutsScanOk R mut_putsP F` fails at every `R` that holds `%p`'s id.

- `reach6_main0_entry_mil`: `F6Mutations.reach6_main0_entry` with the entry's `AidBound`, empty
  locals and `MemInLogG` (`EntryF6PtrMemLog.memInLogG_main0`) added, for an `InF6` program with a
  correspondence.
- `mut_puts_site_of`: the scan site and its byte, from any entry position with those facts;
  `mut_puts_site` at `reach6_main0_entry_mil`'s entry.
- `mut_puts_not_putsScanOk` (**mutation, reached**).
- At the glue's table `F0 mut_putsP`: `entry_mil_at` (`reach6_main0_entry_mil`'s
  facts at every entry, as `LogClosedAtF0.entry_abE_at`), `mut_puts_site_F0` and
  `mut_puts_not_putsScanOk_F0` (**mutation, reached, at `F0`**, by `RelocTestAA.F0_spec`).

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.PutsScanReachedMut
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Whole.AARelocSinkF6LoadPuts
open Equiv.Whole.PutsScanSite
open Equiv.Whole.GlueF4 (GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`@main()`'s reached entry with `GOwn`, `AidBound`, an empty log, no locals and `MemInLogG`**
(`F6Mutations.reach6_main0_entry`'s construction; `MemInLogG` is `EntryF6PtrMemLog.memInLogG_main0`). -/
theorem reach6_main0_entry_mil (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hp : Equiv.Fragment.InF6 p) (hcp : CorrP p m)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top.code = b0.blk_code ∧ GOwn (lower p) x.st ∧ (∀ aid, x.log aid = none) ∧
      (∀ y, Maps.lookup y (locals x.st) = none) ∧ Equiv.Ops.MainEntryF4.AidBound x.st.1 ∧
      GlueF4.MemInLogG (lower p) x := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, ⟨-, hAB, hT1, -, -, hT4⟩, -⟩ :=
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
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hcp
  refine ⟨F, x0, hR, rfl, ?_, fun _ => rfl, fun _ => rfl,
    Equiv.Whole.F6CoverageCexRun.aidBound_va _ hAB hal' hst,
    Equiv.Whole.EntryF6PtrMemLog.memInLogG_main0 hp hgi hV hal' hst _ _⟩
  obtain ⟨hkeep, hnew⟩ := ownPres_va _ hal' hst
  intro g hg
  have hp' : (g.g_ident, g.g_typ) ∈ Equiv.Ops.MainEntryF4.declTab ((lower p).m_declarations ++
      (lower p).m_definitions.map df_prototype) ++ Equiv.Ops.MainEntryF4.globTab (lower p).m_globals :=
    List.mem_append_right _ (List.mem_map_of_mem hg)
  obtain ⟨a, aid, hl, -, -, hle, how⟩ := hT1 _ hp'
  refine ⟨a, aid, hl, ?_, ?_⟩
  · intro j hj
    obtain ⟨mb, hmb⟩ := how j hj
    have h2 := hkeep _ _ hmb
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ2) _ = some (mb, some aid)
    revert h2
    cases read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (a.toInt + j)) with
    | none => intro h2; cases h2
    | some b => intro h2; obtain ⟨b1, b2⟩ := b; cases h2; exact ⟨b1, rfl⟩
  · intro z mb hz
    change read_byte_raw_mem (Equiv.Ops.memV σ2) z = some (mb, some aid) at hz
    cases h0 : read_byte_raw_mem (Equiv.Ops.memV s0.1) z with
    | none => have := hnew z mb aid hz h0; omega
    | some b =>
      have h2 := hkeep z b h0
      rw [hz] at h2
      obtain ⟨b1, b2⟩ := b
      simp only [Option.map_some, Option.some.injEq] at h2
      subst h2
      exact hT4 _ hp' a aid hl z b1 h0

/-- `logG` is defined wherever the log is. -/
theorem logG_of_log (q : mcfg dtyp) (x : VPos) (aid : N) (h : (x.log aid).isSome = true) :
    (GlueF4.logG q x aid).isSome = true := by
  unfold GlueF4.logG
  cases hl : x.log aid with
  | none => rw [hl] at h; cases h
  | some _ => rfl

/-- `logG` is defined wherever the global overlay is. -/
theorem logG_of_glob (q : mcfg dtyp) (x : VPos) (aid : N)
    (h : (GlueF4.globalLogE q x aid).isSome = true) : (GlueF4.logG q x aid).isSome = true := by
  unfold GlueF4.logG
  cases x.log aid with
  | none => exact h
  | some _ => rfl

/-- With an empty log, `logG` is the global overlay. -/
theorem logG_empty (q : mcfg dtyp) (x : VPos) (hlog : ∀ aid, x.log aid = none) (aid : N) :
    GlueF4.logG q x aid = GlueF4.globalLogE q x aid := by
  simp [GlueF4.logG, hlog]

set_option maxRecDepth 100000 in
/-- **The scan site of `mut_puts.ll` from an entry position**: from any reached position `x` at
`@main`'s first block, with `GOwn`, an empty log, no locals, `AidBound` and `MemInLogG` (the facts of
`reach6_main0_entry_mil`, or of `entry_mil_at` at an arbitrary entry), the `@puts(ptr @buf)` head
`x'` is reached at the same table `F`, log-closed (hLC) and a `PutsScanSite` at byte `0` of `@buf`;
that byte is `%p`'s pointer byte `0`, whose id `aid` is logged at its Vellvm base. -/
theorem mut_puts_site_of {F : FTab} {x : VPos} (hR : Reach6 mut_putsP F x)
    (hx : x.top.code = mut_putsB0.blk_code) (hO : GOwn (lower mut_putsP) x.st)
    (hlog0 : ∀ aid, x.log aid = none) (hloc0 : ∀ y, Maps.lookup y (locals x.st) = none)
    (hAB : Equiv.Ops.MainEntryF4.AidBound x.st.1) (hMIL0 : GlueF4.MemInLogG (lower mut_putsP) x) :
    ∃ x' a aidb aid base, PutsScanSite mut_putsP F x' (a, some [aidb]) 0 ∧
    x'.log aid = some (mLog base) ∧
    read_byte_raw_mem (vmem x'.st.1) (Z.ofInt ((a, some [aidb]).1.toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (base, some [aid]) (N.ofNat 0), some aidb) := by
  obtain ⟨m1, m2, mS, mC, c, hcode, hm1, hm2⟩ := mut_puts_code
  obtain ⟨hgm, hgi, hgs⟩ := bufG_facts
  obtain ⟨a, aidb, hgl, how, -⟩ := hO bufG hgm
  rw [hgi] at hgl
  rw [hgs] at how
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storePB mS :: putsC mC :: c := by
    rw [hx, hcode]
  -- `%p = malloc(8)`, `%q = malloc(8)`
  have st1 := vstep6_malloc8 (lower mut_putsP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: storePB mS :: putsC mC :: c)
  have st2 := vstep6_malloc8 (lower mut_putsP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storePB mS :: putsC mC :: c)
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    rw [lookup_malloc8_ne _ _ _ Equiv.Whole.AASinkExamples.qId_ne_pId]; exact lookup_malloc8 _ _
  have hne01 : np8 x.st ≠ np8 x1.st := Ne.symm (np8_malloc8 _ _)
  have hlog2 : x2.log (np8 x.st) = some (mLog (nk8 x.st)) := by
    show (if np8 x.st = np8 x1.st then _ else (if np8 x.st = np8 x.st then _ else _)) = _
    simp only [hne01, ↓reduceIte]
  have hg2 : Maps.lookup bufId (globals x2.st) = some (Equiv.Ops.vptr (a, some [aidb])) := hgl
  have how2 : Equiv.Ops.MainEntryF4.Owns x2.st.1 a aidb 16 := owns_malloc8 _ _ _ _ _ (owns_malloc8 _ _ _ _ _ how)
  -- `store ptr %p, ptr @buf, align 1`
  have hst := store_base_eq DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])) x2.st.1 a aidb
    (fun i hi => how2 i (by rw [ss_ptr] at hi; omega))
  have hrunS : RunsTo F (denote_instr (storePB mS) x2.top.va) x2.st ()
      (Equiv.Ops.VState.setMem x2.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x2.st.1) aidb a.toInt
        (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])))), x2.st.2) := storeG_step F 0 ptrT ptrT (EXP_Ident (ID_Local pId)) (EXP_Ident (ID_Global bufId)) [al1] mS
    x2.top.va x2.st _ (a, some [aidb]) _ hp2 hg2 (hal1 a aidb) hst
  have st3 := vstep6_instr (q := lower mut_putsP) x2.top _ (putsC mC :: c) x2.callers x2.st _
    x2.log x2.log rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  have hR3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  obtain ⟨fv, hfv, hlk⟩ := PrefixLockRetResume.reach4_libTable (F6.reach4_of_reach6 hR3) _ hmemL
  let σ' := Equiv.Ops.VState.setMem x2.st.1 (Equiv.Ops.setRange
    (Equiv.Ops.memV x2.st.1) aidb a.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))))
  let x3 : VPos := ⟨{ x2.top with code := putsC mC :: c }, x2.callers, (σ', x2.st.2), x2.log⟩
  have hf : EvalTo F none (EXP_Ident (ID_Global putsNm)) x3.st fv :=
    evalTo_global_with F none putsNm σ' x2.st fv hfv
  have he : EvalTo F (some ptrT) (EXP_Ident (ID_Global bufId)) x3.st (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) :=
    evalTo_global_with F (some ptrT) bufId σ' x2.st _ hg2
  have hrd := read_store_ptr x2.st.1 aidb a (nk8 x.st, some [np8 x.st]) 0 (by decide)
  -- hLC at `x3`
  have hprov0 : x.st.1.state_provenance.toNat < (np8 x.st).toNat := Equiv.Ops.next_provenance_toNat_gt _
  have hprov1 : (np8 x1.st).toNat = (np8 x.st).toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hlog3 : ∀ aid, x3.log aid =
      if aid = np8 x1.st then some (mLog (nk8 x1.st))
      else if aid = np8 x.st then some (mLog (nk8 x.st)) else none := by
    intro aid; show (if _ = _ then _ else if _ = _ then _ else _) = _; rw [hlog0]
  have hglob : ∀ aid, GlueF4.globalLogE (lower mut_putsP) x3 aid = GlueF4.globalLogE (lower mut_putsP) x aid :=
    fun _ => rfl
  have hLG : RelF4.LocalsInLogG (lower mut_putsP) x3 none := by
    intro i v hi _ aid ha
    refine logG_of_log _ _ _ ?_
    rw [hlog3]
    rw [show locals x3.st = locals x2.st from Equiv.Whole.FreeF4Examples.locals_pair σ' x2.st] at hi
    by_cases hq : i = qId
    · subst hq
      rw [lookup_malloc8] at hi
      cases hi
      simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
      simp [ha]
    · rw [lookup_malloc8_ne _ _ _ (Ne.symm hq)] at hi
      by_cases hp : i = pId
      · subst hp
        rw [lookup_malloc8] at hi
        cases hi
        simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha
        split <;> simp
      · rw [lookup_malloc8_ne _ _ _ (Ne.symm hp), hloc0] at hi
        cases hi
  have hMIL : GlueF4.MemInLogG (lower mut_putsP) x3 := by
    intro z mb aid0 hr hl aid ha
    change read_byte_raw_mem (Equiv.Ops.setRange (Equiv.Ops.memV x2.st.1) aidb a.toInt
      (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])))) z = some (mb, some aid0) at hr
    rw [Equiv.Ops.find_setRange] at hr
    split at hr
    · rename_i hin
      injection hr with hr
      injection hr with hmb _
      rw [← hmb, F6PtrMixRun.baseBytes_ptr_get] at ha
      simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?] at ha
      subst ha
      refine logG_of_log _ _ _ ?_
      rw [hlog3]; split <;> simp
    · rename_i hout
      rcases LogClosedAtExamples.read_malloc8 x1.st qId z mb (some aid0) hr with ⟨-, hm⟩ | hr1
      · rw [hm] at ha; cases ha
      rcases LogClosedAtExamples.read_malloc8 x.st pId z mb (some aid0) hr1 with ⟨-, hm⟩ | hr0
      · rw [hm] at ha; cases ha
      have hb := hAB z mb aid0 hr0
      have h1 : aid0 ≠ np8 x1.st := fun h => by subst h; omega
      have h0 : aid0 ≠ np8 x.st := fun h => by subst h; omega
      have hl0 : (GlueF4.logG (lower mut_putsP) x aid0).isSome = true := by
        rw [logG_empty _ _ hlog0, ← hglob]
        unfold GlueF4.logG at hl
        rw [hlog3] at hl
        simpa [h1, h0] using hl
      have := hMIL0 z mb aid0 hr0 hl0 aid ha
      rw [logG_empty _ _ hlog0, ← hglob] at this
      exact logG_of_glob _ _ _ this
  have hLC : AALogClosed.LogClosedAt (lower mut_putsP) x3 :=
    AALogClosed.logClosedAt_of (ex := none) rfl (fun _ h => by cases h) hLG hMIL
  -- the `i8` load at byte `0` of `@buf`
  obtain ⟨d, hd⟩ := FnF4AggI64RunHypMem912.load_i8_total (BYTE_Pointer (nk8 x.st, some [np8 x.st]) (N.ofNat 0))
  have hb : read_byte_raw_mem (Equiv.Ops.memV σ')
      (Z.ofInt ((Z.ofInt (a.toInt + ((0 : Nat) : Int))).toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (nk8 x.st, some [np8 x.st]) (N.ofNat 0), some aidb) := by
    have e : a.toInt + ((0 : Nat) : Int) + ((0 : Nat) : Int) = a.toInt + ((0 : Nat) : Int) := by omega
    rw [Z.toInt_ofInt, e]; exact hrd
  have hL := PutsF4Examples.load_i8_byte σ' (Z.ofInt (a.toInt + ((0 : Nat) : Int))) aidb _ d hb hd
  have hk : ∃ d, RunsTo F (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x3.st d x3.st :=
    ⟨d, PutsStrF4.strByteLoad_runsTo F a (some [aidb]) 0 x3.st d hL⟩
  have hf0 : EXP_Ident (ID_Global putsNm) = (EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) : exp dtyp) :=
    congrArg (fun n => (EXP_Ident (ID_Global n) : exp dtyp)) (by decide +kernel)
  refine ⟨x3, a, aidb, np8 x.st, nk8 x.st, ⟨hR3, hLC,
    ⟨IId cId, DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsNm), ptrT, EXP_Ident (ID_Global bufId),
      [], [], [], mC, c, fv, rfl, hf, hlk, hf0, he⟩,
    fun j hj => absurd hj (Nat.not_lt_zero _), hk, ?_⟩, hlog2, hrd⟩
  intro mb aid' h
  rw [hrd] at h
  injection h with h
  injection h with _ h
  rw [← h]; rfl

/-- **The reached scan site of `mut_puts.ll`** at the table of `reach6_main0_entry_mil`'s entry. -/
theorem mut_puts_site : ∃ F x a aidb aid base, PutsScanSite mut_putsP F x (a, some [aidb]) 0 ∧
    x.log aid = some (mLog base) ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt ((a, some [aidb]).1.toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (base, some [aid]) (N.ofNat 0), some aidb) := by
  obtain ⟨hdf, hfind, hargs, -⟩ := mut_puts_facts
  obtain ⟨F, x, hR, hx, hO, hlog0, hloc0, hAB, hMIL0⟩ := reach6_main0_entry_mil mut_putsP mut_putsM
    mut_putsDf mut_putsB0 inF6_mut_puts corrP_mut_puts modF4_mut_puts
    (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_putsDf mut_putsV; rfl) hargs hfind
  exact ⟨F, mut_puts_site_of hR hx hO hlog0 hloc0 hAB hMIL0⟩

/-- **`reach6_main0_entry_mil`'s facts at every entry** (as `LogClosedAtF0.entry_abE_at`): on an
`InF6` program with a correspondence, whose `@main` takes no arguments and whose definitions have
distinct names, the position of any entry `e` is reached at `e.1`, starts `@main`'s first block, and
has `GOwn`, an empty log, no locals, `AidBound` and `MemInLogG`. -/
theorem entry_mil_at (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hp : Equiv.Fragment.InF6 p) (hcp : CorrP p m)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    Reach6 p e.1 e.2.2.2.2 ∧ e.2.2.2.2.top.code = b0.blk_code ∧ GOwn (lower p) e.2.2.2.2.st ∧
      (∀ aid, e.2.2.2.2.log aid = none) ∧ (∀ y, Maps.lookup y (locals e.2.2.2.2.st) = none) ∧
      Equiv.Ops.MainEntryF4.AidBound e.2.2.2.2.st.1 ∧ GlueF4.MemInLogG (lower p) e.2.2.2.2 := by
  have hR := LogClosedAtExamples.reach6_of_entry he
  obtain ⟨-, -, s0', -, -, -, -, -, hV, -, -, -, -, -, -, ⟨-, hAB, hT1, -, -, hT4⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨-, hm, -, -, -, hpin⟩ := he
  have hs0 : s0' = e.2.2.2.1 := Equiv.Whole.GlueF4.vpre_det hV hpin.1
  subst hs0
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hd', hn', -, hb', hc, hal', hst, hx⟩ := hm
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj (F6.nodup_of_inF6 hp) hd' hmain
    (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb'; cases hb'
  rw [hpin.2.2.2, hargs] at hc
  cases hc
  rw [hx] at hR ⊢
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hcp
  refine ⟨hR, rfl, ?_, fun _ => rfl, fun _ => rfl,
    Equiv.Whole.F6CoverageCexRun.aidBound_va _ hAB hal' hst,
    Equiv.Whole.EntryF6PtrMemLog.memInLogG_main0 hp hgi hV hal' hst _ _⟩
  obtain ⟨hkeep, hnew⟩ := ownPres_va _ hal' hst
  intro g hg
  have hp' : (g.g_ident, g.g_typ) ∈ Equiv.Ops.MainEntryF4.declTab ((lower p).m_declarations ++
      (lower p).m_definitions.map df_prototype) ++ Equiv.Ops.MainEntryF4.globTab (lower p).m_globals :=
    List.mem_append_right _ (List.mem_map_of_mem hg)
  obtain ⟨a, aid, hl, -, -, hle, how⟩ := hT1 _ hp'
  refine ⟨a, aid, hl, ?_, ?_⟩
  · intro j hj
    obtain ⟨mb, hmb⟩ := how j hj
    have h2 := hkeep _ _ hmb
    show ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ2) _ = some (mb, some aid)
    revert h2
    cases read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (a.toInt + j)) with
    | none => intro h2; cases h2
    | some b => intro h2; obtain ⟨b1, b2⟩ := b; cases h2; exact ⟨b1, rfl⟩
  · intro z mb hz
    change read_byte_raw_mem (Equiv.Ops.memV σ2) z = some (mb, some aid) at hz
    cases h0 : read_byte_raw_mem (Equiv.Ops.memV e.2.2.2.1.1) z with
    | none => have := hnew z mb aid hz h0; omega
    | some b =>
      have h2 := hkeep z b h0
      rw [hz] at h2
      obtain ⟨b1, b2⟩ := b
      simp only [Option.map_some, Option.some.injEq] at h2
      subst h2
      exact hT4 _ hp' a aid hl z b1 h0

/-- `mut_puts.ll`'s run has an entry. -/
theorem mut_puts_entry : ∃ e, Entry6 mut_putsP e := by
  obtain ⟨_, _, _, _, _, _, hs, -⟩ := mut_puts_site
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hs.1
  exact ⟨e, he⟩

/-- **The scan site at `F0 mut_putsP`**: `mut_puts_site_of` at the chosen entry,
whose table is `F0 mut_putsP` (`RelocTestAA.F0_spec`), the glue's table. -/
theorem mut_puts_site_F0 : ∃ x a aidb aid base,
    PutsScanSite mut_putsP (RelocTestAA.F0 mut_putsP) x (a, some [aidb]) 0 ∧
    x.log aid = some (mLog base) ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt ((a, some [aidb]).1.toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (base, some [aid]) (N.ofNat 0), some aidb) := by
  obtain ⟨hdf, hfind, hargs, -⟩ := mut_puts_facts
  obtain ⟨he, hF⟩ := RelocTestAA.F0_spec mut_puts_entry
  obtain ⟨hR, hx, hO, hlog0, hloc0, hAB, hMIL0⟩ := entry_mil_at mut_putsP mut_putsM
    mut_putsDf mut_putsB0 inF6_mut_puts corrP_mut_puts modF4_mut_puts
    (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_putsDf mut_putsV; rfl) hargs hfind he
  rw [← hF]
  exact mut_puts_site_of hR hx hO hlog0 hloc0 hAB hMIL0

/-- **Mutation, reached**: at `mut_puts.ll`'s reached `@puts(ptr @buf)` head,
`@buf`'s byte `0` is `%p`'s pointer byte, which carries `%p`'s id `aid` (logged at its Vellvm base).
So `PutsScanOk R mut_putsP F` fails at every `R` that holds `aid`. -/
theorem mut_puts_not_putsScanOk : ∃ F x aid, Reach6 mut_putsP F x ∧ (∃ base, x.log aid = some (mLog base)) ∧
    ∀ R : N → Prop, R aid → ¬ PutsStrF6.PutsScanOk R mut_putsP F := by
  obtain ⟨F, x, a, aidb, aid, base, hs, hl, hrd⟩ := mut_puts_site
  exact ⟨F, x, aid, hs.1, ⟨base, hl⟩, fun R hR =>
    not_putsScanOk_of_site hs hrd (by simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]) hR⟩

/-- **Mutation, reached, at the glue's table**: `mut_puts_not_putsScanOk` at
`F0 mut_putsP`, the table of the chosen entry that the glue uses. `PutsScanOk R mut_putsP (F0 mut_putsP)`
fails at every `R` that holds `%p`'s logged id. -/
theorem mut_puts_not_putsScanOk_F0 : ∃ x aid, Reach6 mut_putsP (RelocTestAA.F0 mut_putsP) x ∧
    (∃ base, x.log aid = some (mLog base)) ∧
    ∀ R : N → Prop, R aid → ¬ PutsStrF6.PutsScanOk R mut_putsP (RelocTestAA.F0 mut_putsP) := by
  obtain ⟨x, a, aidb, aid, base, hs, hl, hrd⟩ := mut_puts_site_F0
  exact ⟨x, aid, hs.1, ⟨base, hl⟩, fun R hR =>
    not_putsScanOk_of_site hs hrd (by simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]) hR⟩

end Equiv.Whole.PutsScanReachedMut
