import Equiv.Whole.AARelocLinkHeadRelocRExamples
import Equiv.Whole.AARelocSinkF6LoadPuts
import Equiv.Whole.PutsArgSingleF6
import Equiv.Whole.EntryF6PtrMemLog
import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.PutsF4Run
import Equiv.Whole.FnF4AggI64RunHypMem912
import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.MutPutsEntryKey
import Equiv.Whole.MutPuts16

/-!
# Rule 6 for the `puts` link `RelocLinkPuts`

On Vellvm's run of `mut_puts.ll` (`%p = malloc(8)`, `%q = malloc(8)`, `store ptr %p, ptr @buf`,
`%c = call i32 @puts(ptr @buf)`): at the reached `@puts` head, byte `0` of `@buf` is `%p`'s pointer
byte `0`, owned by `@buf`'s block, and `%p`'s block is logged at its Vellvm base `nk8 y.st`
(`mut_puts_head_at`, at every entry). That is the head `puts`' scan reads at `k = 0`.

- `relocLinkPuts_relocR_at` (**the link at an entry's table**): `PutsScanAA.RelocLinkPuts` at
  `R := relocR p e.1`, for any `InF6` program and entry `e` (`relocLinkPuts_of_closedF6`). The
  `F0` form is `F6FullAAM.relocLinkPuts_relocR_F0` (on `main`, `F6FullAAMReaders`).
- `relocLinkPuts_mut_puts_inst` (**instance**): at an entry's table
  `F`, the reached `@puts(@buf)` head `x` has `LogClosedAt`, the argument `@buf` evaluates, byte
  `0`'s load runs and the byte is a pointer byte carrying `%p`'s id `aid`, at base `72` at every
  entry (`MutPutsEntryKey.mut_puts_entry_nk8`, the exact Vellvm entry memory). `72 % 16 = 8`, so
  `aid ∈ relocR mut_putsP F` and `relocLinkPuts_relocR_at` concludes `RelocAid x aid` there: every
  premise of the link is met at a non-empty `R` (with `hf0`, `k = 0`, `hown`), with its conclusion.
- `relocLinkPuts_mut_puts16_mut` (**mutation**): the same head on `mut_puts16.ll`
  (`mut_puts.ll` with an 8-byte `@buf`, `MutPuts16`), where `%p`'s base is `64` at every entry
  (`MutPuts16.mut_puts16_entry_nk8`). There `¬ RelocAid x aid`, `aid ∉ relocR mut_puts16P F`, and
  the link fails at `R := {aid}`: the head meets every premise and its log entry has base
  `0 mod 16`. Vellvm's interpreter prints byte `72` (`H`) on `mut_puts.ll` and byte `64` (`@`) on
  `mut_puts16.ll` (the `*.vellvm-i.json` files), as the two theorems say.
- `relocLinkPuts_mut_puts` (the disjunction): the same
  head on `mut_puts.ll`, instance or mutation by `%p`'s base, proved without the entry key.
- `putsObs_logged_own_mut_puts` (**instance of `AARelocObsLogged.putsObs_logged_own`**): at the same
  head and `R := {aid}`, its premises hold (`RNotGlobal` by `notGlobal_np8`), and it concludes
  that `aid` is logged at the head.

The op-head link at a non-empty `R` is `AARelocLinkHeadRelocRExamples`
(`relocLinkHead_heap_gap`, `not_relocLinkHead_plain`, `relocLinkHead_heap_gap_F0`). It is not
repeated here.

All proofs use the three standard axioms.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8)
open Equiv.Whole.F6FullAA
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Whole.AARelocSinkF6LoadPuts (bufId putsNm cId al1 storePB putsC mut_puts_code bufG bufG_facts
  hmemL storeG_step hal1 owns_malloc8 evalTo_global_with read_store_ptr)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.AARelocSink.LinkPutsExamples

/-! ## The generic link at an entry's table -/

/-- **`RelocLinkPuts` at the relocated set of an entry's table**: on an `InF6` program, at any entry
`e`, the `puts` link holds at `R := relocR p e.1` (`relocLinkPuts_of_closedF6` from
`relocLogged_relocR` and `relocR_notGlobal`). The `F0` form is
`F6FullAAM.relocLinkPuts_relocR_F0` (on `main`). -/
theorem relocLinkPuts_relocR_at {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    PutsScanAA.RelocLinkPuts (RelocTestAA.relocR p e.1) p e.1 :=
  PutsArgSingleF6.relocLinkPuts_of_closedF6 (RelocMappedRun.relocLogged_relocR hp)
    (fun _ hx => RelocTestAA.relocR_notGlobal hp he hx) hp

/-! ## The entry's globals and memory -/

/-- **`GOwn` and `MemInLogG` at every entry**: on a program whose `@main` takes no arguments and
whose definitions have distinct names, the position of any entry `e` has each global's bytes as its
own (`F6Mutations.GOwn`, as in `reach6_main0_entry`) and the globals' log closed
(`EntryF6PtrMemLog.memInLogG_main0`). -/
theorem entry_gown_memLog_at (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp))
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hnd : ((lower p).m_definitions.map (fun d => dc_name (df_prototype d))).Nodup)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) :
    GOwn (lower p) e.2.2.2.2.st ∧ GlueF4.MemInLogG (lower p) e.2.2.2.2 := by
  obtain ⟨-, -, s0', -, -, -, -, -, hV, -, -, -, -, -, -, ⟨-, -, hT1, -, -, hT4⟩, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨-, hm, -, -, -, hpin⟩ := he
  have hs0 : s0' = e.2.2.2.1 := Equiv.Whole.GlueF4.vpre_det hV hpin.1
  subst hs0
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hd', hn', -, -, hc', ha, hs, hx⟩ := hm
  rw [hx]
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj hnd hd' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hpin.2.2.2, hargs] at hc'
  cases hc'
  refine ⟨?_, Equiv.Whole.EntryF6PtrMemLog.memInLogG_main0 hp
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) hV ha hs df' b0'⟩
  obtain ⟨hkeep, hnew⟩ := ownPres_va _ ha hs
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

/-! ## `mut_puts.ll`'s reached `@puts` head -/

/-- A log entry gives a `logG` entry. -/
theorem logG_of_log {q : mcfg dtyp} {x : VPos} {aid : N} (h : (x.log aid).isSome = true) :
    (GlueF4.logG q x aid).isSome = true := by
  unfold GlueF4.logG
  cases hx : x.log aid with
  | none => rw [hx] at h; cases h
  | some _ => rfl

/-- With an empty log, `logG` is `globalLogE`. -/
theorem logG_empty {q : mcfg dtyp} {x : VPos} (hlog : ∀ aid, x.log aid = none) (aid : N) :
    GlueF4.logG q x aid = GlueF4.globalLogE q x aid := by
  simp [GlueF4.logG, hlog]

/-- The locals do not depend on Vellvm's memory. -/
theorem locals_pair (σ : state) (s : FusedS) : locals (σ, s.2) = locals s := rfl

/-- `@puts` is `nm "puts"`. -/
theorem putsNm_eq : (putsNm : raw_id) = Equiv.FragX.nm "puts" := by
  unfold Equiv.FragX.nm string.ofString; decide +kernel

set_option maxRecDepth 100000 in
/-- **The reached `@puts` head of `mut_puts.ll`, at every entry `e`**: from `e`'s position `y`
(the `%p = malloc(8)` head), `malloc(8)`, `malloc(8)` and `store ptr %p, ptr @buf, align 1` reach
`%c = call i32 @puts(ptr @buf)` at table `e.1`. There `LogClosedAt` holds (no excluded local), the
callee is `@puts` (bound to `puts_denotation`), the argument `@buf` evaluates to `(a, some [aidb])`,
the `i8` load of byte `0` runs, and byte `0` is `%p`'s pointer byte `0`, owned by `@buf`'s block.
`%p`'s block is logged at its Vellvm base `nk8 y.st`. -/
theorem puts_head_at_gen (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (g : global dtyp)
    (hp : Equiv.Fragment.InF6 p) (hcp : CorrP p m)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hdfm : df ∈ (lower p).m_definitions) (hmn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hfind : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (m1 m2 mS mC : List (metadata dtyp)) (c : code dtyp)
    (hcode : b0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: storePB mS :: putsC mC :: c)
    (hm1 : metadata_range m1 = none) (hm2 : metadata_range m2 = none)
    (hgm : g ∈ (lower p).m_globals) (hgi : g.g_ident = bufId)
    (hgs : 8 ≤ Equiv.Ops.MainEntryF4.SS g.g_typ)
    (hmemL : (putsNm, Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions (lower p).m_declarations)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 p e) : ∃ (x : VPos) (a : Z) (aidb : N) (fv : dvalue),
    Reach6 p e.1 e.2.2.2.2 ∧ (GlueF4.headMalloc e.2.2.2.2).isSome = true ∧
    Reach6 p e.1 x ∧ x.top.code = putsC mC :: c ∧
    AALogClosed.LogClosedAt (lower p) x ∧
    EvalTo e.1 none (EXP_Ident (ID_Global putsNm)) x.st fv ∧
    lookup_defn fv e.1 = some Vellvm.Semantics.Libraries.puts_denotation ∧
    EvalTo e.1 (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
    (∃ d, RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x.st d x.st) ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0), some aidb) ∧
    x.log (np8 e.2.2.2.2.st) = some (mLog (nk8 e.2.2.2.2.st)) := by
  have hnd := F6.nodup_of_inF6 hp
  obtain ⟨hx, hAB, hlog, hloc⟩ := LogClosedAtExamples.entry_abE_at p m df
    b0 hM hba hni hal hv hnd hdfm hmn hargs hfind he
  obtain ⟨hO, hML0⟩ := entry_gown_memLog_at p m df hp hcp hM hba hni hal hv hnd hdfm hmn hargs he
  have hR := LogClosedAtExamples.reach6_of_entry he
  generalize e.2.2.2.2 = x at hx hAB hlog hloc hO hML0 hR ⊢
  obtain ⟨a, aidb, hgl, how, -⟩ := hO g hgm
  rw [hgi] at hgl
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: storePB mS :: putsC mC :: c := by
    rw [hx, hcode]
  -- `%p = malloc(8)`, `%q = malloc(8)`
  have st1 := vstep6_malloc8 (lower p) e.1 x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: storePB mS :: putsC mC :: c)
  have st2 := vstep6_malloc8 (lower p) e.1 x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (storePB mS :: putsC mC :: c)
  have hp2 : Maps.lookup pId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) := by
    rw [lookup_malloc8_ne _ _ _ Equiv.Whole.AASinkExamples.qId_ne_pId]; exact lookup_malloc8 _ _
  have hlog2 : ∀ aid, x2.log aid =
      if aid = np8 x1.st then some (mLog (nk8 x1.st))
      else if aid = np8 x.st then some (mLog (nk8 x.st)) else none := by
    intro aid; show (if _ = _ then _ else if _ = _ then _ else _) = _; rw [hlog]
  have hne : np8 x.st ≠ np8 x1.st := Ne.symm (np8_malloc8 _ _)
  have hlogp : x2.log (np8 x.st) = some (mLog (nk8 x.st)) := by
    rw [hlog2]; simp only [hne, ↓reduceIte]
  have hg2 : Maps.lookup bufId (globals x2.st) = some (Equiv.Ops.vptr (a, some [aidb])) := hgl
  have how2 : Equiv.Ops.MainEntryF4.Owns x2.st.1 a aidb (Equiv.Ops.MainEntryF4.SS g.g_typ) := owns_malloc8 _ _ _ _ _ (owns_malloc8 _ _ _ _ _ how)
  -- `store ptr %p, ptr @buf, align 1`
  have hst := store_base_eq DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])) x2.st.1 a aidb
    (fun i hi => how2 i (by rw [ss_ptr] at hi; omega))
  have hrunS : RunsTo e.1 (denote_instr (storePB mS) x2.top.va) x2.st ()
      (Equiv.Ops.VState.setMem x2.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x2.st.1) aidb a.toInt
        (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])))), x2.st.2) :=
    storeG_step e.1 0 (DTYPE_Base DTYPE_Pointer) (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Local pId))
      (EXP_Ident (ID_Global bufId)) [al1] mS x2.top.va x2.st _ (a, some [aidb]) _ hp2 hg2 (hal1 a aidb) hst
  have st3 := vstep6_instr (q := lower p) x2.top _ (putsC mC :: c) x2.callers x2.st _
    x2.log x2.log rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  have hR3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  obtain ⟨fv, hfv, hlk⟩ := PrefixLockRetResume.reach4_libTable (F6.reach4_of_reach6 hR3) _ hmemL
  let σ' := Equiv.Ops.VState.setMem x2.st.1 (Equiv.Ops.setRange
    (Equiv.Ops.memV x2.st.1) aidb a.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))))
  let x3 : VPos := ⟨{ x2.top with code := putsC mC :: c }, x2.callers, (σ', x2.st.2), x2.log⟩
  have hf : EvalTo e.1 none (EXP_Ident (ID_Global putsNm)) (σ', x2.st.2) fv :=
    evalTo_global_with e.1 none putsNm σ' x2.st fv hfv
  have hev : EvalTo e.1 (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) (σ', x2.st.2)
      (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) :=
    evalTo_global_with e.1 _ bufId σ' x2.st _ hg2
  have hrd := read_store_ptr x2.st.1 aidb a (nk8 x.st, some [np8 x.st]) 0 (by decide)
  -- the `i8` load of byte `0`
  have hk : ∃ d, RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x3.st d x3.st := by
    obtain ⟨d, hd⟩ := Equiv.Whole.FnF4AggI64RunHypMem912.load_i8_total
      (BYTE_Pointer (nk8 x.st, some [np8 x.st]) (N.ofNat 0))
    refine ⟨d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo e.1 _ _ 0 _ d ?_⟩
    have := Equiv.Whole.PutsF4Examples.load_i8_byte σ' a aidb _ d hrd hd
    have e0 : Z.ofInt (a.toInt + ((0 : Nat) : Int)) = a := by simp [Equiv.Bridge.Num.Z_ofInt_toInt]
    rw [e0]; exact this
  -- `LogClosedAt`: the locals
  have hnp1 : (np8 x1.st).toNat = (np8 x.st).toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hnp0 : x.st.1.state_provenance.toNat < (np8 x.st).toNat :=
    Equiv.Ops.next_provenance_toNat_gt _
  have hLoc : RelF4.LocalsInLogG (lower p) x3 none := by
    intro i v hi _ aid ha
    rw [show x3.st = (σ', x2.st.2) from rfl, locals_pair] at hi
    change Maps.lookup i (locals (malloc8St x1.st qId)) = some v at hi
    refine logG_of_log ?_
    show (x2.log aid).isSome = true
    rw [hlog2]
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
  -- `LogClosedAt`: the memory
  have hgE : ∀ aid, GlueF4.globalLogE (lower p) x3 aid = GlueF4.globalLogE (lower p) x aid :=
    fun _ => rfl
  have hup : ∀ aid, (GlueF4.logG (lower p) x aid).isSome = true →
      (GlueF4.logG (lower p) x3 aid).isSome = true := by
    intro aid h
    rw [logG_empty hlog] at h
    unfold GlueF4.logG
    rw [hgE]
    cases x3.log aid with
    | none => exact h
    | some _ => rfl
  have hMem : GlueF4.MemInLogG (lower p) x3 := by
    intro z mb aid0 hr hl aid ha
    change read_byte_raw_mem (Equiv.Ops.setRange (Equiv.Ops.memV x2.st.1) aidb a.toInt
      (baseBytes DTYPE_Pointer (DVALUE_Pointer (nk8 x.st, some [np8 x.st])))) z = _ at hr
    rw [Equiv.Ops.find_setRange] at hr
    split at hr
    · -- a byte of the stored pointer: its id is `%p`'s, logged
      injection hr with hr
      injection hr with hmb
      subst hmb
      simp only [baseBytes, List.getElem_map, List.getElem_range, Equiv.Ops.baseGen, GlueF4.mbAids,
        Equiv.Bridge.VPtr.aid?, Option.toList_some, List.mem_singleton] at ha
      subst ha
      exact logG_of_log (by show (x2.log (np8 x.st)).isSome = true; rw [hlogp]; rfl)
    · rcases LogClosedAtExamples.read_malloc8 x1.st qId z mb (some aid0) hr with ⟨-, hm⟩ | hr1
      · rw [hm] at ha; cases ha
      rcases LogClosedAtExamples.read_malloc8 x.st pId z mb (some aid0) hr1 with ⟨-, hm⟩ | hr0
      · rw [hm] at ha; cases ha
      -- an entry byte: its owner is below both fresh ids, so a global's
      have hb := hAB z mb aid0 hr0
      have h1 : aid0 ≠ np8 x1.st := fun h => by subst h; omega
      have h0 : aid0 ≠ np8 x.st := fun h => by subst h; omega
      have hl0 : (GlueF4.logG (lower p) x aid0).isSome = true := by
        have e3 : GlueF4.logG (lower p) x3 aid0 = GlueF4.globalLogE (lower p) x aid0 := by
          show (x2.log aid0).or _ = _
          rw [hlog2]; simp only [h1, h0, ↓reduceIte, Option.none_or]; rfl
        rw [logG_empty hlog]; rw [e3] at hl; exact hl
      exact hup aid (hML0 z mb aid0 hr0 hl0 aid ha)
  refine ⟨x3, a, aidb, fv, hR, RelocTestAA.Examples.headMalloc_mallocI8 hxc, hR3, rfl,
    AALogClosed.logClosedAt_of_pair (ins := putsC mC) rfl (fun _ h => by cases h) ⟨hLoc, hMem⟩,
    hf, hlk, hev, hk, hrd, hlogp⟩


/-- **The reached `@puts` head of `mut_puts.ll`, at every entry `e`** (`puts_head_at_gen`). -/
theorem mut_puts_head_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 mut_putsP e) : ∃ (x : VPos) (mC : List (metadata dtyp)) (c : code dtyp) (a : Z) (aidb : N)
    (fv : dvalue),
    Reach6 mut_putsP e.1 e.2.2.2.2 ∧ (GlueF4.headMalloc e.2.2.2.2).isSome = true ∧
    Reach6 mut_putsP e.1 x ∧ x.top.code = putsC mC :: c ∧
    AALogClosed.LogClosedAt (lower mut_putsP) x ∧
    EvalTo e.1 none (EXP_Ident (ID_Global putsNm)) x.st fv ∧
    lookup_defn fv e.1 = some Vellvm.Semantics.Libraries.puts_denotation ∧
    EvalTo e.1 (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
    (∃ d, RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x.st d x.st) ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0), some aidb) ∧
    x.log (np8 e.2.2.2.2.st) = some (mLog (nk8 e.2.2.2.2.st)) := by
  obtain ⟨hdf, hfind, hargs, -⟩ := mut_puts_facts
  obtain ⟨m1, m2, mS, mC, c, hcode, hm1, hm2⟩ := mut_puts_code
  obtain ⟨hgm, hgi, hgs⟩ := bufG_facts
  obtain ⟨x, a, aidb, fv, h⟩ := puts_head_at_gen mut_putsP mut_putsM mut_putsDf mut_putsB0 bufG
    inF6_mut_puts corrP_mut_puts modF4_mut_puts (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_putsDf mut_putsV; rfl) hargs hfind
    m1 m2 mS mC c hcode hm1 hm2 hgm hgi (by rw [hgs]; decide) hmemL he
  exact ⟨x, mC, c, a, aidb, fv, h⟩

/-- `@main`'s entry of `mut_puts.ll` exists. -/
theorem mut_puts_entry : ∃ e, Entry6 mut_putsP e := by
  obtain ⟨hdf, hfind, hargs, -⟩ := mut_puts_facts
  obtain ⟨F, x, hR, -⟩ := reach6_main0_entry mut_putsP mut_putsM mut_putsDf
    mut_putsB0 modF4_mut_puts (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_putsDf mut_putsV; rfl) hargs hfind
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

/-! ## Rule 6 on `mut_puts.ll` -/

/-- **Instance or mutation, by `%p`'s base**: on `mut_puts.ll`, at an entry's table `F`, the reached
`@puts(@buf)` head `x` has `LogClosedAt`, its argument `@buf` evaluates to `(a, some [aidb])`, the
`i8` load of byte `0` runs, and byte `0` is a pointer byte (owned by `aidb`) whose id `aid` is
`%p`'s block. Then either `%p`'s base is `8 mod 16`, `aid ∈ relocR mut_putsP F` and the link
`relocLinkPuts_relocR_at` concludes `RelocAid x aid` there (instance at a non-empty `R`), or `%p`'s
base is `0 mod 16` and the link fails at `R := {aid}` (mutation: the same head, whose log entry has
base `0 mod 16`). This form does not compute which case holds; `relocLinkPuts_mut_puts_inst`
decides it (the instance), and `relocLinkPuts_mut_puts16_mut` exhibits the mutation on
`mut_puts16.ll`. -/
theorem relocLinkPuts_mut_puts : ∃ (F : FTab) (x : VPos) (aid : N),
    (∃ e, Entry6 mut_putsP e ∧ e.1 = F) ∧ Reach6 mut_putsP F x ∧
    AALogClosed.LogClosedAt (lower mut_putsP) x ∧ (∃ mC c, x.top.code = putsC mC :: c) ∧
    (∃ (a : Z) (aidb : N) (pp : ptr) (idx : N),
      EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
        (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
      (∃ d, RunsTo F (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x.st d x.st) ∧
      read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
        some (BYTE_Pointer pp idx, some aidb) ∧ aid ∈ GlueF4.mbAids (BYTE_Pointer pp idx)) ∧
    ((RelocTestAA.relocR mut_putsP F aid ∧ RelocAid x aid) ∨
      ¬ PutsScanAA.RelocLinkPuts (fun a => a = aid) mut_putsP F) := by
  obtain ⟨e, he⟩ := mut_puts_entry
  obtain ⟨x, mC, c, a, aidb, fv, hy, hm, hx, hc, hL, hf, hlk, hev, hk, hrd, hlog⟩ := mut_puts_head_at he
  have hmb : np8 e.2.2.2.2.st ∈ GlueF4.mbAids
      (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0)) := by
    simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]
  have hown : ∀ mb aid', read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
      some (mb, aid') → aid'.isSome := fun mb a' h => by rw [hrd] at h; cases h; rfl
  have hpre : ∀ j < 0, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false :=
    fun j hj => absurd hj (Nat.not_lt_zero _)
  have hf0 : (EXP_Ident (ID_Global putsNm) : exp dtyp) = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) := by
    rw [putsNm_eq]
  refine ⟨e.1, x, np8 e.2.2.2.2.st, ⟨e, he, rfl⟩, hx, hL, ⟨mC, c, hc⟩,
    ⟨a, aidb, _, _, hev, hk, hrd, hmb⟩, ?_⟩
  by_cases h16 : (16 : Int) ∣ (nk8 e.2.2.2.2.st).toInt
  · refine Or.inr fun h => ?_
    obtain ⟨le, hle, -, hb⟩ := h x hx hL _ _ _ _ _ _ _ _ _ _ hc fv hf hlk hf0 _ hev 0 hpre hk hown
      _ _ _ hrd _ hmb rfl
    rw [hlog] at hle; cases hle
    change (nk8 e.2.2.2.2.st).toInt % 16 = 8 at hb
    omega
  · have h8 : (8 : Int) ∣ (nk8 e.2.2.2.2.st).toInt := RunHypF3frExamples.nk_dvd8 _
    have hr : RelocTestAA.relocR mut_putsP e.1 (np8 e.2.2.2.2.st) :=
      ⟨e.2.2.2.2, hy, hm, rfl, by change (nk8 e.2.2.2.2.st).toInt % 16 = 8; omega⟩
    exact Or.inl ⟨hr, relocLinkPuts_relocR_at inF6_mut_puts he x hx hL _ _ _ _ _ _ _ _ _ _ hc fv hf hlk
      hf0 _ hev 0 hpre hk hown _ _ _ hrd _ hmb hr⟩

/-- **Instance, decided**: on `mut_puts.ll`, at an entry's table `F`, the
reached `@puts(@buf)` head `x` is as in `relocLinkPuts_mut_puts`, and `%p`'s block `aid` is
relocated: its base is `72` at every entry (`MutPutsEntryKey.mut_puts_entry_nk8`), `72 % 16 = 8`,
so `aid ∈ relocR mut_putsP F`, and `relocLinkPuts_relocR_at` concludes `RelocAid x aid` at the head.
That is every premise of the link `RelocLinkPuts` at the non-empty `R := relocR mut_putsP F` (and at
`R := {aid}`), met at a reached head, with its conclusion. -/
theorem relocLinkPuts_mut_puts_inst : ∃ (F : FTab) (x : VPos) (aid : N),
    (∃ e, Entry6 mut_putsP e ∧ e.1 = F) ∧ Reach6 mut_putsP F x ∧
    AALogClosed.LogClosedAt (lower mut_putsP) x ∧ (∃ mC c, x.top.code = putsC mC :: c) ∧
    (∃ (a : Z) (aidb : N) (pp : ptr) (idx : N),
      EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
        (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
      (∃ d, RunsTo F (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x.st d x.st) ∧
      read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
        some (BYTE_Pointer pp idx, some aidb) ∧ aid ∈ GlueF4.mbAids (BYTE_Pointer pp idx) ∧
      pp.1.toInt = 72) ∧
    RelocTestAA.relocR mut_putsP F aid ∧ RelocAid x aid ∧
    PutsScanAA.RelocLinkPuts (RelocTestAA.relocR mut_putsP F) mut_putsP F := by
  obtain ⟨e, he⟩ := mut_puts_entry
  obtain ⟨x, mC, c, a, aidb, fv, hy, hm, hx, hc, hL, hf, hlk, hev, hk, hrd, -⟩ := mut_puts_head_at he
  have h72 : (nk8 e.2.2.2.2.st).toInt = 72 := by
    obtain ⟨F, fv, a, s0, x0⟩ := e
    exact MutPutsEntryKey.mut_puts_entry_nk8 he
  have hmb : np8 e.2.2.2.2.st ∈ GlueF4.mbAids
      (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0)) := by
    simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]
  have hown : ∀ mb aid', read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
      some (mb, aid') → aid'.isSome := fun mb a' h => by rw [hrd] at h; cases h; rfl
  have hpre : ∀ j < 0, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false :=
    fun j hj => absurd hj (Nat.not_lt_zero _)
  have hf0 : (EXP_Ident (ID_Global putsNm) : exp dtyp) = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) := by
    rw [putsNm_eq]
  have hr : RelocTestAA.relocR mut_putsP e.1 (np8 e.2.2.2.2.st) :=
    ⟨e.2.2.2.2, hy, hm, rfl, by change (nk8 e.2.2.2.2.st).toInt % 16 = 8; omega⟩
  have hlink := relocLinkPuts_relocR_at inF6_mut_puts he
  exact ⟨e.1, x, np8 e.2.2.2.2.st, ⟨e, he, rfl⟩, hx, hL, ⟨mC, c, hc⟩,
    ⟨a, aidb, _, _, hev, hk, hrd, hmb, h72⟩, hr,
    hlink x hx hL _ _ _ _ _ _ _ _ _ _ hc fv hf hlk hf0 _ hev 0 hpre hk hown _ _ _ hrd _ hmb hr, hlink⟩

/-- **No reached malloc's id is a global's**: at an entry `e`, the next id at a reached position `y`
(of `e.1`) has no global log entry at any reached `x` (`globalLogE_some_le` against `relocR_gt_s0`'s
counter bound, without `relocR`'s address test). -/
theorem notGlobal_np8 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e) {x y : VPos}
    (hx : Reach6 p e.1 x) (hy : Reach6 p e.1 y) :
    AARelocObsLogged.RNotGlobal (lower p) (fun a => a = np8 y.st) x := by
  intro aid h
  subst h
  cases hz : GlueF4.globalLogE (lower p) x (np8 y.st) with
  | none => rfl
  | some l =>
  exfalso
  have h0 := RelocTestAA.globalLogE_some_le hp he hx (by rw [hz]; exact Option.some_ne_none l)
  have h1 : Equiv.Whole.ProvGe2F6.pv e.2.2.2.2.st ≤ Equiv.Whole.ProvGe2F6.pv y.st :=
    Equiv.Whole.ProvGe2F6.vsteps6_mono (Equiv.Whole.ProvMonoF6.runProvMono e.1)
      (RelocTestAA.reach6_from_entry hp he hy)
  have h2 := Equiv.Ops.next_provenance_toNat_gt y.st.1.state_provenance
  have h3 := RelocTestAA.mainEntry_prov he.2.1
  unfold Equiv.Whole.ProvGe2F6.pv at h1
  change (Vellvm.Semantics.Interfaces.Provenance.next_provenance y.st.1.state_provenance).toNat ≤ _ at h0
  omega

/-- **`putsObs_logged_own` at the reached `@puts` head (rule 6, instance)**: on `mut_puts.ll`, at an
entry's table, every premise of `AARelocObsLogged.putsObs_logged_own` holds at the reached
`@puts(@buf)` head with `R := {aid}` for `%p`'s block (`LogClosedAt`, `RNotGlobal` by
`notGlobal_np8`, the argument `@buf` at `(a, some [aidb])`, byte `0` a pointer byte owned by
`aidb`), and its conclusion (`%p`'s block is logged at the head) is the one it gives. -/
theorem putsObs_logged_own_mut_puts : ∃ (F : FTab) (x : VPos) (aid : N),
    (∃ e, Entry6 mut_putsP e ∧ e.1 = F) ∧ Reach6 mut_putsP F x ∧
    AALogClosed.LogClosedAt (lower mut_putsP) x ∧
    AARelocObsLogged.RNotGlobal (lower mut_putsP) (fun a => a = aid) x ∧
    (∃ mC c, x.top.code = putsC mC :: c) ∧
    (∃ (a : Z) (aidb : N) (pp : ptr) (idx : N),
      EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
        (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
      read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
        some (BYTE_Pointer pp idx, some aidb) ∧ aid ∈ GlueF4.mbAids (BYTE_Pointer pp idx)) ∧
    ∃ le, x.log aid = some le := by
  obtain ⟨e, he⟩ := mut_puts_entry
  obtain ⟨x, mC, c, a, aidb, fv, hy, -, hx, hc, hL, -, -, hev, -, hrd, -⟩ := mut_puts_head_at he
  have hmb : np8 e.2.2.2.2.st ∈ GlueF4.mbAids
      (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0)) := by
    simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]
  have hNG := notGlobal_np8 inF6_mut_puts he hx hy
  exact ⟨e.1, x, np8 e.2.2.2.2.st, ⟨e, he, rfl⟩, hx, hL, hNG, ⟨mC, c, hc⟩,
    ⟨a, aidb, _, _, hev, hrd, hmb⟩,
    AARelocObsLogged.putsObs_logged_own inF6_mut_puts hx hL hNG hc hev rfl hrd hmb rfl⟩

/-! ## The mutation, decided: `mut_puts16.ll` -/

/-- `@main`'s entry of `mut_puts16.ll` exists. -/
theorem mut_puts16_entry : ∃ e, Entry6 MutPuts16.mut_puts16P e := by
  obtain ⟨hdf, hfind, hargs⟩ := MutPuts16.mut_puts16_facts
  obtain ⟨F, x, hR, -⟩ := reach6_main0_entry MutPuts16.mut_puts16P MutPuts16.mut_puts16M MutPuts16.mut_puts16Df
    MutPuts16.mut_puts16B0 MutPuts16.modF4_mut_puts16 (by rw [MutPuts16.lower_mut_puts16]; decide +kernel)
    (by rw [MutPuts16.lower_mut_puts16]; decide +kernel) (by rw [MutPuts16.lower_mut_puts16]; decide +kernel)
    (by rw [MutPuts16.lower_mut_puts16]; decide +kernel)
    (by rw [MutPuts16.lower_mut_puts16, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold MutPuts16.mut_puts16Df MutPuts16.mut_puts16V; rfl) hargs hfind
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

/-- **The reached `@puts` head of `mut_puts16.ll`, at every entry `e`** (`puts_head_at_gen`). -/
theorem mut_puts16_head_at {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 MutPuts16.mut_puts16P e) : ∃ (x : VPos) (mC : List (metadata dtyp)) (c : code dtyp) (a : Z)
    (aidb : N) (fv : dvalue),
    Reach6 MutPuts16.mut_puts16P e.1 e.2.2.2.2 ∧ (GlueF4.headMalloc e.2.2.2.2).isSome = true ∧
    Reach6 MutPuts16.mut_puts16P e.1 x ∧ x.top.code = putsC mC :: c ∧
    AALogClosed.LogClosedAt (lower MutPuts16.mut_puts16P) x ∧
    EvalTo e.1 none (EXP_Ident (ID_Global putsNm)) x.st fv ∧
    lookup_defn fv e.1 = some Vellvm.Semantics.Libraries.puts_denotation ∧
    EvalTo e.1 (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
      (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
    (∃ d, RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x.st d x.st) ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0), some aidb) ∧
    x.log (np8 e.2.2.2.2.st) = some (mLog (nk8 e.2.2.2.2.st)) := by
  obtain ⟨hdf, hfind, hargs⟩ := MutPuts16.mut_puts16_facts
  obtain ⟨m1, m2, mS, mC, c, hcode, hm1, hm2⟩ := MutPuts16.mut_puts16_code
  obtain ⟨hgm, hgi, hgs⟩ := MutPuts16.bufG16_facts
  obtain ⟨x, a, aidb, fv, h⟩ := puts_head_at_gen MutPuts16.mut_puts16P MutPuts16.mut_puts16M
    MutPuts16.mut_puts16Df MutPuts16.mut_puts16B0 MutPuts16.bufG16
    MutPuts16.inF6_mut_puts16 MutPuts16.corrP_mut_puts16 MutPuts16.modF4_mut_puts16
    (by rw [MutPuts16.lower_mut_puts16]; decide +kernel)
    (by rw [MutPuts16.lower_mut_puts16]; decide +kernel) (by rw [MutPuts16.lower_mut_puts16]; decide +kernel)
    (by rw [MutPuts16.lower_mut_puts16]; decide +kernel)
    (by rw [MutPuts16.lower_mut_puts16, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold MutPuts16.mut_puts16Df MutPuts16.mut_puts16V; rfl) hargs hfind
    m1 m2 mS mC c hcode hm1 hm2 hgm hgi (by rw [hgs]; decide) MutPuts16.hmemL16 he
  exact ⟨x, mC, c, a, aidb, fv, h⟩

/-- **Mutation, decided**: on `mut_puts16.ll` (`mut_puts.ll` with an 8-byte
`@buf`), at an entry's table `F`, the reached `@puts(@buf)` head `x` has `LogClosedAt`, its argument
`@buf` evaluates to `(a, some [aidb])`, byte `0`'s load runs, and byte `0` is a pointer byte
(owned by `aidb`) whose id `aid` is `%p`'s block, at base `64` at every entry
(`MutPuts16.mut_puts16_entry_nk8`). `64 % 16 = 0`, so `aid` is not relocated at the head
(`¬ RelocAid x aid`), `aid ∉ relocR mut_puts16P F` (else `relocLinkPuts_relocR_at` would give
`RelocAid x aid`), and the link fails at `R := {aid}`: every premise holds at that head, and the
conclusion `RelocAid x aid` does not. -/
theorem relocLinkPuts_mut_puts16_mut : ∃ (F : FTab) (x : VPos) (aid : N),
    (∃ e, Entry6 MutPuts16.mut_puts16P e ∧ e.1 = F) ∧ Reach6 MutPuts16.mut_puts16P F x ∧
    AALogClosed.LogClosedAt (lower MutPuts16.mut_puts16P) x ∧ (∃ mC c, x.top.code = putsC mC :: c) ∧
    (∃ (a : Z) (aidb : N) (pp : ptr) (idx : N),
      EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global bufId)) x.st
        (DVALUE_Base (DVALUE_Pointer (a, some [aidb]))) ∧
      (∃ d, RunsTo F (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat 0)) x.st d x.st) ∧
      read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
        some (BYTE_Pointer pp idx, some aidb) ∧ aid ∈ GlueF4.mbAids (BYTE_Pointer pp idx) ∧
      pp.1.toInt = 64) ∧
    x.log aid = some (mLog (Z.ofInt 64)) ∧ ¬ RelocAid x aid ∧
    ¬ RelocTestAA.relocR MutPuts16.mut_puts16P F aid ∧
    ¬ PutsScanAA.RelocLinkPuts (fun a => a = aid) MutPuts16.mut_puts16P F := by
  obtain ⟨e, he⟩ := mut_puts16_entry
  obtain ⟨x, mC, c, a, aidb, fv, hy, hm, hx, hc, hL, hf, hlk, hev, hk, hrd, hlog⟩ := mut_puts16_head_at he
  have h64 : (nk8 e.2.2.2.2.st).toInt = 64 := by
    obtain ⟨F, fv, a, s0, x0⟩ := e
    exact MutPuts16.mut_puts16_entry_nk8 he
  have hz : nk8 e.2.2.2.2.st = Z.ofInt 64 := by
    rw [← Equiv.Bridge.Num.Z_ofInt_toInt (nk8 e.2.2.2.2.st), h64]
  have hmb : np8 e.2.2.2.2.st ∈ GlueF4.mbAids
      (BYTE_Pointer (nk8 e.2.2.2.2.st, some [np8 e.2.2.2.2.st]) (N.ofNat 0)) := by
    simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]
  have hown : ∀ mb aid', read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + ((0 : Nat) : Int))) =
      some (mb, aid') → aid'.isSome := fun mb a' h => by rw [hrd] at h; cases h; rfl
  have hpre : ∀ j < 0, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo e.1 (GlueF4.strByteLoad (a, some [aidb]) (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false :=
    fun j hj => absurd hj (Nat.not_lt_zero _)
  have hf0 : (EXP_Ident (ID_Global putsNm) : exp dtyp) = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) := by
    rw [putsNm_eq]
  have hnr : ¬ RelocAid x (np8 e.2.2.2.2.st) := fun hra => by
    obtain ⟨le, hle, -, hb⟩ := hra
    rw [hlog] at hle; cases hle
    change (nk8 e.2.2.2.2.st).toInt % 16 = 8 at hb
    omega
  refine ⟨e.1, x, np8 e.2.2.2.2.st, ⟨e, he, rfl⟩, hx, hL, ⟨mC, c, hc⟩,
    ⟨a, aidb, _, _, hev, hk, hrd, hmb, h64⟩, by rw [hlog, hz], hnr, fun hr => hnr ?_, fun h => hnr ?_⟩
  · exact relocLinkPuts_relocR_at MutPuts16.inF6_mut_puts16 he x hx hL _ _ _ _ _ _ _ _ _ _ hc fv hf hlk
      hf0 _ hev 0 hpre hk hown _ _ _ hrd _ hmb hr
  · exact h x hx hL _ _ _ _ _ _ _ _ _ _ hc fv hf hlk hf0 _ hev 0 hpre hk hown _ _ _ hrd _ hmb rfl

end Equiv.Whole.AARelocSink.LinkPutsExamples
