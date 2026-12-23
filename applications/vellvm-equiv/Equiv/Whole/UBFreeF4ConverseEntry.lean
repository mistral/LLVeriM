import Equiv.Whole.UBFreeF4Converse4
import Equiv.Whole.UBFreeF4ConverseExact
import Equiv.Whole.EntryLogF4
import Equiv.Ops.HeapNotDeadInit
import Equiv.Ops.EntryFragHeapF4

/-!
# Layer 2: the three extra invariants at entry

`UBFreeF4Converse4.converse4_stmt` reads `MidBlockF4`'s invariant as
`InvF4 ∧ LogExact ∧ ConstExact ∧ HeapAlivePos`.
This file proves the last three at `@main`'s entry, after `initModule`.

At the entry Vellvm's alloca log is empty, so `logG` is `globalLogE`, the globals' overlay. Each
global `i` of `q` has LLVM2Lean block `i + 1` (`MemInvInitF4.GlobalsBlk`), of `Store_size` bytes
(`MemInvInitF4.globalsLog_of_blk`, `GlobalsNoTail`), with alignment `Global.blockAlign`
(`MemInvInitF4A.global_block`), which is `AlignLCand`'s global case
(`UBFreeF4.blockAlign_eq_alignLCand_global`, no `align` annotation). Its kind is `.const` exactly
when `isConst` (`global_block` again), and `Corr.GlobalRel` ties `isConst` to `g_constant`. No
heap block exists after `initModule` (`noHeap_initModule_run`), so `HeapAlivePos` is vacuous.

* `exact_entry` is the core: an empty-log position over memory related to the globals by
  `GlobalsBlk`, `GlobalsKind` and `NoHeap`.
* `exact_initModule` instantiates it at `initModule`'s end state.
* `exact_of_meta` and `globalsBlk_mono` carry it to the lock's entry, where `@main`'s frame is
  pushed (same block records) and the map is `main_varargs_F3`'s extension (`MemMap.Le`).
* `memF3_init_F4_main0_log4_exact` is `EntryLogF4.memF3_init_F4_main0_log4` with the three at the
  same `μ0`, for every empty-log position over `s0`'s globals, at every memory with `sL`'s block
  records. `mainPos0 … ` is one (`mainPos0_log`, `mainPos0_globals`).
* `memF3_init_F4_argc_log4_exact`/`exact3_argc_entry` are the same for `i32 @main(i32, ptr)`
  (`mainSetupL`, `mainPosArgc`, `lock_main_argc_F4`), and `intrUnbound_argc_entry` reads
  `intrUnbound_main_entry`'s conjunct at `mainPosArgc`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4ConverseEntry

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4
open Equiv.Ops.MemF3InitF4Live Equiv.Ops.MemF3InitF4Const
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (VPos ptrOf)
open Equiv.Whole.GlueF4 (logG globalLogE)
open Equiv.Whole.UBFreeF4Converse4 (LogExact ConstExact HeapAlivePos)

set_option autoImplicit false

/-- **Global `i`'s block has the global's kind**: block `i + 1` is `.const` exactly when the
global is (`MemInvInitF4A.global_block`'s `kind`). -/
def GlobalsKind (m : Module) (mem : Mem) : Prop :=
  ∀ (i : Nat) (gl : Global), m.globals.toList[i]? = some gl →
    ∃ k, mem.meta? (i + 1) = some k ∧ k.kind = (if gl.isConst then .const else .global)

/-- `initModule`'s chains give `GlobalsKind` (as `MemF3InitF4Live.globalsMeta_init`). -/
theorem globalsKind_init {m : Module} {ps : List Ptr} {mG mC mI : Mem}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain mC (m.globals.toList.zip ps) mI)) : GlobalsKind m mI := by
  intro i gl hgl
  obtain ⟨-, x, hx⟩ := global_block hG hF hgl
  exact ⟨_, by letI : Who := Who.main; rw [hI.meta?]; exact hx, rfl⟩

/-- `GlobalsBlk` survives a larger map (`MemMap.Le` keeps `blockOf` and `size`). -/
theorem globalsBlk_mono {μ μ' : MemMap} (hle : μ.Le μ') {q : mcfg dtyp} {m : Module}
    {genv : rmap dvalue} {mem : Mem} (h : GlobalsBlk μ q m genv mem) : GlobalsBlk μ' q m genv mem := by
  intro i g hg
  obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := h i g hg
  exact ⟨aid, base, k, gl, e, hle.ι _ _ hb, by rw [hle.size _ _ hb, hs], hgl, hk, ha, hks⟩

/-- A `globalLogE` hit names a global of `q`, its pointer and the entry. -/
theorem globalLogE_some {q : mcfg dtyp} {x : VPos} {aid : N} {le : Equiv.Whole.RunHypF3.LogE}
    (h : globalLogE q x aid = some le) :
    ∃ g ∈ q.m_globals, ∃ gv addr, Maps.lookup g.g_ident (Equiv.Sim.VInstr.globals x.st) = some gv ∧
      ptrOf gv = some (addr, aid) ∧
      le = ⟨addr, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ,
        Equiv.Whole.RunHypF3.declAlign g.g_typ []⟩ := by
  obtain ⟨g, hg, hf⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨g, hg, ?_⟩
  revert hf
  cases hl : Maps.lookup g.g_ident (Equiv.Sim.VInstr.globals x.st) with
  | none => intro hf; simp at hf
  | some gv =>
    intro hf
    simp only at hf
    cases hp : ptrOf gv with
    | none => rw [hp] at hf; simp at hf
    | some pa =>
      obtain ⟨addr, aid'⟩ := pa
      rw [hp] at hf
      by_cases ha : aid' = aid
      · subst ha
        simp only [ite_true, Option.some.injEq] at hf
        exact ⟨gv, addr, rfl, hp, hf.symm⟩
      · simp [ha] at hf

/-- **The core** (module docstring): at a position with an empty alloca log, over Vellvm globals
`genv`, the three extra invariants hold for any `μ`/`mem` related to the globals by `GlobalsBlk`,
with the globals' kinds (`GlobalsKind`) and no heap block (`NoHeap`). -/
theorem exact_entry {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q) {μ : MemMap} {genv : rmap dvalue} {mem : Mem}
    (hB : GlobalsBlk μ q m genv mem) (hK : GlobalsKind m mem) (hNH : NoHeap mem)
    {x : VPos} (hlog : ∀ aid, x.log aid = none) (hg : Equiv.Sim.VInstr.globals x.st = genv) :
    LogExact q μ x mem ∧ ConstExact q μ x mem ∧ HeapAlivePos mem := by
  have hL := globalsLog_of_blk hM hna hnt hB
  -- global `g` of `q` at index `i`: its block, record and `Global`
  have blk : ∀ (g : global dtyp) (gv : dvalue) (addr : Z) (aid : N), g ∈ q.m_globals →
      Maps.lookup g.g_ident (Equiv.Sim.VInstr.globals x.st) = some gv → ptrOf gv = some (addr, aid) →
      ∃ (i : Nat) (k : BlockMeta) (gl : Global), q.m_globals[i]? = some g ∧
        m.globals.toList[i]? = some gl ∧ μ.ι.blockOf aid = some (i + 1, addr) ∧
        mem.meta? (i + 1) = some k ∧ k.align = gl.blockAlign ∧
        k.size = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat ∧
        k.kind = (if gl.isConst then .const else .global) := by
    intro g gv addr aid hgm hl hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hgm
    obtain ⟨aid0, base, k, gl, e, hb, -, hgl, hk, ha, -⟩ := hB i g hi
    rw [hg, Equiv.Sim.rmap_lookup_eq, e] at hl
    cases hl
    simp only [ptrOf, VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨aid1, b1, k1, ha1, hb1, hk1, hs1, -, hks1⟩ := hL g hgm _ e
    simp only [VPtr.aid?, Option.some.injEq] at ha1
    subst ha1
    rw [hb] at hb1
    simp only [Option.some.injEq, Prod.mk.injEq] at hb1
    obtain ⟨rfl, -⟩ := hb1
    rw [hk] at hk1; cases hk1
    obtain ⟨k', hk', hkk⟩ := hK i gl hgl
    rw [hk] at hk'; cases hk'
    exact ⟨i, k, gl, hi, hgl, hb, hk, ha, by rw [hks1, hs1], hkk⟩
  refine ⟨?_, ?_, fun b k fam hk hh _ => absurd hh (hNH b k fam hk)⟩
  · intro aid le hle
    have hle' : globalLogE q x aid = some le := by
      simpa [logG, hlog aid] using hle
    obtain ⟨g, hgm, gv, addr, hl, hp, rfl⟩ := globalLogE_some hle'
    obtain ⟨i, k, gl, hi, hgl, hb, hk, ha, hs, -⟩ := blk g gv addr aid hgm hl hp
    have hR := forall2_getElem? hM.globals hi hgl
    obtain ⟨hty, hba⟩ := Equiv.Whole.UBFreeF4.blockAlign_eq_alignLCand_global m g gl hR (hna g hgm)
    refine ⟨i + 1, k, hb, hk, hs, Or.inr (Or.inl ⟨g, gv, addr, gl.ty, hgm, hl, hp, hty, ?_⟩)⟩
    rw [ha, hba]
  · intro g gv gaddr aid hgm hc hl hp
    obtain ⟨i, k, gl, hi, hgl, hb, hk, -, -, hkk⟩ := blk g gv gaddr aid hgm hl hp
    have hR := forall2_getElem? hM.globals hi hgl
    have hic : gl.isConst = true := by rw [hR.2.2.1]; exact hc
    exact ⟨i + 1, gaddr, k, hb, hk, by rw [hkk, hic]; rfl⟩

/-- **The three invariants survive a change of memory that keeps every block record** (`@main`'s
frame push, `enterSt`): they read `mem` only through `meta?`. -/
theorem exact_of_meta {q : mcfg dtyp} {μ : MemMap} {x : VPos} {mem mem' : Mem}
    (h : ∀ b, mem'.meta? b = mem.meta? b)
    (hE : LogExact q μ x mem ∧ ConstExact q μ x mem ∧ HeapAlivePos mem) :
    LogExact q μ x mem' ∧ ConstExact q μ x mem' ∧ HeapAlivePos mem' := by
  obtain ⟨hL, hC, hH⟩ := hE
  refine ⟨fun aid le hle => ?_, fun g gv gaddr aid h1 h2 h3 h4 => ?_, fun b k fam hk => ?_⟩
  · obtain ⟨b, k, h1, h2, h3⟩ := hL aid le hle
    exact ⟨b, k, h1, by rw [h]; exact h2, h3⟩
  · obtain ⟨b, r, k, h5, h6, h7⟩ := hC g gv gaddr aid h1 h2 h3 h4
    exact ⟨b, r, k, h5, by rw [h]; exact h6, h7⟩
  · rw [h] at hk; exact hH b k fam hk

/-- `pushFrame` keeps every block record. -/
theorem meta?_pushFrame (mem : Mem) (b : BlockId) : mem.pushFrame.meta? b = mem.meta? b := by
  simp [Mem.pushFrame, Mem.meta?]

/-- **After `initModule`**: for every map `μ` relating Vellvm's globals `genv` to `initModule`'s
blocks by `GlobalsBlk`, the three invariants hold at every empty-log position over `genv`. -/
theorem exact_initModule {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q) (o : Orc) (sL : St) {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    {μ : MemMap} {genv : rmap dvalue} (hB : GlobalsBlk μ q m genv sL.mem)
    {x : VPos} (hlog : ∀ aid, x.log aid = none) (hg : Equiv.Sim.VInstr.globals x.st = genv) :
    LogExact q μ x sL.mem ∧ ConstExact q μ x sL.mem ∧ HeapAlivePos sL.mem := by
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hNH : NoHeap sL.mem := (noHeap_initModule_run (w := Who.main) m hrun).2
  exact exact_entry hM hna hnt hB (globalsKind_init hG hF hI) hNH hlog hg

/-- **`i32 @main()`'s entry map with the three invariants**: `EntryLogF4.memF3_init_F4_main0_log4`'s
conclusion, at the same `μ0`, with `LogExact`/`ConstExact`/`HeapAlivePos` at every empty-log
position over `s0`'s globals and every memory with `sL`'s block records (`sL.mem.pushFrame`,
`enterSt`'s). -/
theorem memF3_init_F4_main0_log4_exact {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) (VState.push s0.1) = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 sL.mem.pushFrame ∧ sL.accessFree = true ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLiveE μ0 m s0.2.2 sL ∧
      μ0.pad = padF4 m ∧ GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧
      GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
        Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = sL.mem.meta? b) →
        LogExact q μ0 x mem ∧ ConstExact q μ0 x mem ∧ HeapAlivePos mem := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_main0_pad hM hba hV hlow o sL hrun
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv (heval_of hM) hrun
  have hL := globalsLive_of_blk hM h8 hB (globalsMeta_init hG hF hI) hP hnp
  have hK := constBlocksGlobal_of_init hM h1.rel.inj hB (const_init hG hF hI)
  have hLog : GlueF4.GlobalsLogInv μ q s0.2.2 sL.mem :=
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩
  obtain ⟨μ', hle, hι, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  have hP' : PadG μ' sL.mem := by
    intro b o' hp; rw [hle.pad] at hp; exact h7 b o' hp
  refine ⟨μ', ⟨i1, i2, NoCopy.push h3, i3, i4, (NoStack.push h6).nofrag, PadG.push h7 hle⟩,
    initModule_accessFree (heval_of hM) hrun, h6, hP', GlobalsRel.of_ι h8 hι,
    hL.of_ι_pad hι hle.pad, hle.pad.trans hP, GlueF4.globalsLogInv_mono hle hLog,
    EntryConjF4.constGlobals_of_cbgE (hK.of_ι hι), fun x mem hlog hg hmeta => ?_⟩
  exact exact_of_meta hmeta
    (exact_initModule hM hna hnt o sL hrun (globalsBlk_mono hle hB) hlog hg)

/-- `@main`'s entry position has an empty alloca log. -/
theorem mainPos0_log (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (σ2 va) (aid : N) : (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va).log aid = none := rfl

/-- `@main`'s entry position reads `s0`'s globals. -/
theorem mainPos0_globals (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (σ2 va) :
    Equiv.Sim.VInstr.globals (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va).st = s0.2.2 := rfl

/-- **`Exact3` at `@main`'s entry** (`UBFreeF4ConverseExact.Exact3`, the triple carried beside
`InvF4`): `memF3_init_F4_main0_log4_exact`'s last conjunct at `mainPos0 …` and `sL.mem.pushFrame`. -/
theorem exact3_main0_entry {q : mcfg dtyp} {μ : MemMap} {s0 : FusedS} {sL : St}
    (h : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = sL.mem.meta? b) →
      LogExact q μ x mem ∧ ConstExact q μ x mem ∧ HeapAlivePos mem)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (σ2 va) :
    Equiv.Whole.UBFreeF4Converse4.Exact3 q μ (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va)
      sL.mem.pushFrame :=
  h _ _ (mainPos0_log df b0 s0 σ2 va) (mainPos0_globals df b0 s0 σ2 va) (meta?_pushFrame sL.mem)

/-- `Exact3` at `@main`'s entry over `sL.mem` itself. -/
theorem exact3_main0_entry_sL {q : mcfg dtyp} {μ : MemMap} {s0 : FusedS} {sL : St}
    (h : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = sL.mem.meta? b) →
      LogExact q μ x mem ∧ ConstExact q μ x mem ∧ HeapAlivePos mem)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (σ2 va) :
    Equiv.Whole.UBFreeF4Converse4.Exact3 q μ (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va) sL.mem :=
  h _ _ (mainPos0_log df b0 s0 σ2 va) (mainPos0_globals df b0 s0 σ2 va) (fun _ => rfl)

/-- `exact_initModule` stated as `Exact3`. -/
theorem exact3_initModule {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q) (o : Orc) (sL : St) {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), sL))
    {μ : MemMap} {genv : rmap dvalue} (hB : GlobalsBlk μ q m genv sL.mem)
    {x : VPos} (hlog : ∀ aid, x.log aid = none) (hg : Equiv.Sim.VInstr.globals x.st = genv) :
    Equiv.Whole.UBFreeF4Converse4.Exact3 q μ x sL.mem :=
  exact_initModule hM hna hnt o sL hrun hB hlog hg

/-! ## `i32 @main(i32, ptr)`'s entry (`mainPosArgc`, `lock_main_argc_F4`)

Same core, after `mainSetupL` (`initModule`, then `argvSetupL`'s two global blocks). `argv_old`
keeps the globals' block records, so `GlobalsKind` carries over from `initModule`'s memory; no heap
block exists (`noHeap_mainSetupL_run`). The lock's argc entry memory is `sL.mem` itself, and
`mainPosArgc` has an empty log over `s0`'s globals (`callSt` keeps them). -/

/-- `mainSetupL`'s end memory gives `GlobalsKind` (`initModule`'s, kept by `argvSetupL`). -/
theorem globalsKind_mainSetupL {m : Module} (hM' : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    {f : FnId} {o : Orc} {pl : Ptr} {sL : St}
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    GlobalsKind m sL.mem := by
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv hM' hrun
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  intro i gl hgl
  obtain ⟨k, hk, hkk⟩ := globalsKind_init hG hF hI i gl hgl
  exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hkk⟩

/-- **After `mainSetupL`**: as `exact_initModule`, for `i32 @main(i32, ptr)`. -/
theorem exact3_mainSetupL {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q) (f : FnId) (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL))
    {μ : MemMap} {genv : rmap dvalue} (hB : GlobalsBlk μ q m genv sL.mem)
    {x : VPos} (hlog : ∀ aid, x.log aid = none) (hg : Equiv.Sim.VInstr.globals x.st = genv) :
    Equiv.Whole.UBFreeF4Converse4.Exact3 q μ x sL.mem :=
  exact_entry hM hna hnt hB (globalsKind_mainSetupL (heval_of hM) hrun)
    (noHeap_mainSetupL_run m hrun) hlog hg

/-- **`i32 @main(i32, ptr)`'s entry map with the three invariants**:
`EntryLogF4.memF3_init_F4_argc_log4`'s conclusion, at the same `μ0`, with `Exact3` at every
empty-log position over `s0`'s globals and every memory with `sL`'s block records. -/
theorem memF3_init_F4_argc_log4_exact {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hlow : GlobalsLow q s0.2.2) (hnp : NoInitPad m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemF3 μ0 s0.1 sL.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ NoStack sL.mem ∧ PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧
      GlobalsLiveE μ0 m s0.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = padF4 m ∧
      GlueF4.GlobalsLogInv μ0 q s0.2.2 sL.mem ∧ GlueF4.ConstGlobals μ0 q s0.2.2 sL.mem ∧
      ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
        Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = sL.mem.meta? b) →
        Equiv.Whole.UBFreeF4Converse4.Exact3 q μ0 x mem := by
  obtain ⟨μ, h1, h2, h3, hp, h4, h5, h6, h7, h8, hB, hP⟩ :=
    memInv_init_F4_argc_pad hM hba hV hlow f file hfile o pl sL hrun
  have haf := mainSetupL_accessFree (heval_of hM) hrun
  subst hfile
  have hE := fun {x : VPos} (hlog : ∀ aid, x.log aid = none)
      (hg : Equiv.Sim.VInstr.globals x.st = s0.2.2) =>
    exact3_mainSetupL hM hna hnt f o pl sL hrun hB hlog hg
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv (heval_of hM) hrun
  have hOld := fun {b : BlockId} (hb : b < mI.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  rw [← e3] at hOld
  have hKm : GlobalsMeta m sL.mem := by
    intro i gl hgl
    obtain ⟨k, hk, hr⟩ := globalsMeta_init hG hF hI i gl hgl
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hr⟩
  have hc := const_init hG hF hI
  have hconst : ∀ b k, sL.mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true := by
    intro b k hk hck hb0
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    have hk2 := allocGlobal_rw_const e2 b k hk hck
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk2
    exact hc b k (allocGlobal_rw_const e1 b k hk2 hck) hck hb0
  obtain ⟨hstr, hsz1, -, -⟩ := allocGlobal_eq e1
  obtain ⟨hpl, -, -, x, hx⟩ := allocGlobal_eq e2
  have hm : sL.mem.meta? pl.blk = some
      { size := 16, align := 8, addr := BitVec.ofNat 64 x, kind := .global, space := 0,
        region := .all, unnamed := false, label := false, copy := false, startsDead := false,
        live := .alive } := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hpl]; simpa using hx
  refine ⟨μ, memF3_of_initF4 h1 h2 h3 h4 h5 h6 h7, hp, haf, h6, h7, h8,
    globalsLive_of_blk hM h8 hB hKm hP hnp, by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_,
    by rw [hpl], fun o => by rw [hP]; exact padF4_false hnp _ o, hP,
    ⟨globalsLog_of_blk hM hna hnt hB, globalsAligned_of_vpre hM hba hV, globalsAidInj_of_blk hB⟩,
    EntryConjF4.constGlobals_of_cbgE (constBlocksGlobal_of_init hM h1.rel.inj hB hconst),
    fun x mem hlog hg hmeta => exact_of_meta hmeta (hE hlog hg)⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

/-- `@main(i32, ptr)`'s entry position has an empty alloca log. -/
theorem mainPosArgc_log (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (pv)
    (aid : N) : (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv).log aid = none := rfl

/-- `@main(i32, ptr)`'s entry position reads `s0`'s globals (`callSt` keeps them). -/
theorem mainPosArgc_globals (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS)
    (pv) :
    Equiv.Sim.VInstr.globals (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv).st = s0.2.2 := rfl

/-- **`Exact3` at the lock's argc entry** (`lock_main_argc_F4`: `mainPosArgc`, memory `sL.mem`),
from `memF3_init_F4_argc_log4_exact`'s last conjunct. -/
theorem exact3_argc_entry {q : mcfg dtyp} {μ : MemMap} {s0 : FusedS} {sL : St}
    (h : ∀ (x : VPos) (mem : Mem), (∀ aid, x.log aid = none) →
      Equiv.Sim.VInstr.globals x.st = s0.2.2 → (∀ b, mem.meta? b = sL.mem.meta? b) →
      Equiv.Whole.UBFreeF4Converse4.Exact3 q μ x mem)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pv) :
    Equiv.Whole.UBFreeF4Converse4.Exact3 q μ (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) sL.mem :=
  h _ _ (mainPosArgc_log df b0 s0 pv) (mainPosArgc_globals df b0 s0 pv) (fun _ => rfl)

/-- **`IntrUnbound` at the argc entry**: `intrUnbound_main_entry` (from
`interpreter_main_entry_F4_pre`, shared by both `@main` shapes) is about `s0.2.2`, which is
`mainPosArgc`'s globals. -/
theorem intrUnbound_argc_entry {q : mcfg dtyp} {s0 : FusedS}
    (h : Equiv.Whole.UBFreeF4Converse4.IntrUnbound q s0.2.2)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pv) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound q
      (Equiv.Sim.VInstr.globals (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv).st) := h

end Equiv.Whole.UBFreeF4ConverseEntry
