import Equiv.Whole.MemPtrsEntry6F6
import Equiv.Whole.GlueF6Unnamed
import Equiv.Whole.MemF6InitArgvHigh
import Equiv.Ops.MemF3InitF4LiveExamples
import Equiv.Whole.EntryF6Init
import Equiv.Ops.MemInvInitF6L
import Equiv.Ops.MemInvInitF4ModExamples
import Equiv.Whole.EntryF6PtrInit

/-!
# `GlobsLive6` from `GlobalsLiveE` and `CorrP`

`MemPtrsEntry6F6.memPtrsLive6_entry_va6`/`_argc6` take the map fact `GlobsLive6`: each global of the
Vellvm module bound to a pointer in `genv` names a `GlobalPtrE` block. The entry assembly
(`memF6_init_main0_ext`/`_argc_ext` and their F6 analogues) gives `GlobalsLiveE`, which states it
per LLVM2Lean global, at the name `string.ofString gl.name`. `Corr`'s `GlobalRel` relates the two
modules' globals positionally with `g.g_ident = Name (string.ofString gl.name)`, so the two agree.

* `globsLive6_of_liveE`: `Corr q m → GlobalsLiveE μ m genv s → GlobsLive6 q genv μ s.mem`.

Rule 6: `globsLive6_P` (instance on `entry_f4.ll`, `memF3_P_live` with `corr_qP`); for the
ports' premise `hR`, `hR_PB` (`entry_f4_ptrinit.ll`: `hR` holds, `ModF4` fails); `ownPtr8_PB_uncond`
(`MemPtrsEntry6F6.ownPtr8_PB` with `hgi` discharged by `globInitPtr6_of_F6`).

**`ModF4`-free entry consumers** (for the assembly `memF6InitMain0_of_F6'`/`memF6InitArgc_of_F6'`
without `NoPtrGlob6`). Three entry lemmas take `hM : ModF4 q m`,
which pointer-initialised globals break, but read only `hM.globals` (`Forall2 GlobalRel`) and
`heval_of hM` (every initialiser constant evaluates, through `initModule_run_inv`'s `IChain`). That
second fact is false for a pointer initialiser (`Const.eval (.global g _)` reads the address table),
so the ports go through `MemInvInitF6L`'s heval-free inversion instead (`initModule_run_inv6`,
`mainSetupL_run_inv6`, `IChain6`), whose premise `hfix`
(every initialiser keeps the memory) `initFixes_of_globals` discharges from `hR`. So each port takes
`hR` only:
* `unnamedOk6_of_init'`, `unnamedOk6_initModule'`, `unnamedOk6_mainSetupL'` (`GlueF6Unnamed`), with
  `unnamed_init6` (`unnamed_init` over `IChain6`);
* `argvBlocksHigh_of_run'` (`MemF6InitArgvHigh`), with `initModule_oracle6` (`RelF6Entry`'s
  `initModule_oracle` over `IChain6`) and `lowOcc_initModule6`.
The originals follow at `hM.globals` (`hR_of_modF4` below), and `ModF6` provides `hR` as
`ModF6.globals`.

**The entry assembly as a core lemma**: `memF6InitMain0_of_ext6` /
`memF6InitArgc_of_ext6` prove EntryF6's `MemF6InitMain0 p m` / `MemF6InitArgc p m` for an `InF6`
program without `NoPtrGlob6`, from `CorrP`, `hgi : GlobInitPtr6 (lower p)` and the named
premise `Ext6Main0 p m` / `Ext6Argc p m`. The latter is the conclusion of
`MemF6InitF6.memF6_init_main0_ext` / `memF6_init_argc_ext` at an `Entry6` witness, which is what
`memF6_init_{main0,argc}_ext6` proves without `ModF4`; with that lemma,
`memF6InitMain0_of_F6'` is this lemma composed with it. The proofs are `EntryF6Init`'s
`memF6InitMain0_of_F6`/`memF6InitArgc_of_F6` with `UnnamedOk6` from the primed consumers and
`MemPtrsLive6` from `memPtrsLive6_entry_va6`/`_argc6` at `globsLive6_of_liveE`.
-/

namespace Equiv.Whole.MemPtrsEntry6Init

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Equiv.Whole.MemPtrsEntry6F6 (GlobsLive6)
open Equiv.Ops.MemF3InitF4Live (GlobalsLiveE GlobalPtrE)

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`GlobsLive6` from `GlobalsLiveE`**: a Vellvm global is related by `Corr` to an LLVM2Lean
global of the same name, whose `genv` binding `GlobalsLiveE` makes a `GlobalPtrE`. -/
theorem globsLive6_of_liveE {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hc : Equiv.Corr.Corr q m)
    {μ : Equiv.Bridge.MemMap} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {s : LLVM2Lean.IR.St} (hL : GlobalsLiveE μ m genv s) :
    GlobsLive6 q genv μ s.mem := by
  intro g hg a ha
  obtain ⟨ws, hw⟩ := hc
  obtain ⟨gl, hgl, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hw.globals hg
  obtain ⟨i, hi⟩ := List.getElem_of_mem hgl
  have hgi : m.globals[i]? = some gl := by
    rw [← Array.getElem?_toList]; exact List.getElem?_eq_some_iff.2 hi
  obtain ⟨pv, pl, hlk, -, -, hE⟩ := hL i gl hgi
  rw [hr.1] at ha
  rw [ha] at hlk
  cases hlk
  exact hE

/-! ## Rule 6: a corpus instance -/

section Rule6

open Equiv.Ops.MemInvInitF4Examples (qP mP)

/-- `entry_f4.ll`'s Vellvm and LLVM2Lean modules correspond (`corr?`, by the checker). -/
theorem corr_qP : Equiv.Corr.Corr qP mP := by
  unfold qP; rw [Equiv.Ops.MainEntryF4Examples.conv_P]
  exact Equiv.Corr.corr?_sound' (by decide +kernel)

/-- **Instance**: `globsLive6_of_liveE`'s hypotheses hold together on a real entry, `entry_f4.ll`'s
zero-oracle `initModule` run (`MemF3InitF4LiveExamples.memF3_P_live` gives `GlobalsLiveE`, and
`corr_qP` gives `Corr`), so `GlobsLive6` holds at Vellvm's `VPre` state. -/
theorem globsLive6_P : ∃ (s0 : Vellvm.Semantics.InterpretationStack.FusedS) (sL : LLVM2Lean.IR.St)
    (μ0 : Equiv.Bridge.MemMap), Equiv.Ops.MemInvInitF4.VPre qP s0 ∧
    GlobsLive6 qP s0.2.2 μ0 sL.mem := by
  obtain ⟨s0, sL, -, μ0, hV, -, -, -, -, -, -, hL⟩ := Equiv.Ops.MemF3InitF4LiveExamples.memF3_P_live
  exact ⟨s0, sL, μ0, hV, globsLive6_of_liveE corr_qP hL⟩

end Rule6

/-! ## `ModF4`-free entry consumers -/

section Consumers

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Semantics.InterpretationStack
open Equiv.Bridge (MemMap)
open Equiv.Whole.GlueF6Step (UnnamedOk6)
open Equiv.Ops.MemInvInitF4 (GChain FChain GlobalsBlk ModF4 forall2_length forall2_getElem?
  allocGlobal_eq)
open Equiv.Ops.MemInvInitF6L (IChain6 initModule_run_inv6 mainSetupL_run_inv6 initFixes_of_globals)

/-- `GlueF6Unnamed.unnamedOk6_of_init` over the positional global relation `hR` (`ModF4.globals`,
`ModF6.globals`) in place of `ModF4`. -/
theorem unnamedOk6_of_init' {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {st : FusedS} {mem : Mem}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m st.2.2 mem)
    (hmapG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ j, j < q.m_globals.length ∧ b = j + 1)
    (hunn : ∀ (j : Nat) gl, m.globals.toList[j]? = some gl → mem.unnamedAt (j + 1) = true →
      gl.isConst = true ∧ gl.unnamedAddr = true) :
    UnnamedOk6 q μ st mem := by
  intro aid b base hb hu
  obtain ⟨j, hj, rfl⟩ := hmapG aid b base hb
  have hlen := forall2_length hR
  obtain ⟨aid', base', k, gl, hf, hb', -, hgl, -, -, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 _ _ _ _ _ hb hb'
  have hR' := forall2_getElem? hR (List.getElem?_eq_getElem hj) hgl
  obtain ⟨hc, hua⟩ := hunn j gl hgl hu
  refine ⟨q.m_globals[j].g_ident, _, base', Or.inl ⟨q.m_globals[j], List.getElem_mem hj, rfl,
    hR'.2.2.1 ▸ hc, ?_⟩, hf, rfl⟩
  have h10 := hR'.2.2.2.2.2.2.2.2.1
  rw [hua] at h10
  exact h10.symm

/-- `GlueF6Unnamed.unnamed_init` over `IChain6` (`MemInvInitF6L`, the initialiser loop with
pointer initialisers) in place of `IChain`: it reads the loop only through `meta?`. -/
theorem unnamed_init6 {m : Module} {ps : List Ptr} {mG mC mI : Mem} {A : Addrs}
    (hG : GChain Mem.empty m.globals.toList ps mG) (hF : FChain mG mC)
    (hI : (letI : Who := Who.main; IChain6 A mC (m.globals.toList.zip ps) mI)) :
    ∀ (j : Nat) gl, m.globals.toList[j]? = some gl → mI.unnamedAt (j + 1) = true →
      gl.isConst = true ∧ gl.unnamedAddr = true := by
  intro j gl hgl hu
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  have hj : j < m.globals.toList.length := (List.getElem?_eq_some_iff.1 hgl).1
  obtain ⟨-, x, -, hx⟩ := hi j hj
  have h1 : Mem.empty.blocks.size = 1 := rfl
  rw [h1, Nat.add_comm] at hx
  obtain ⟨-, hFo⟩ := hF.meta?_old
  have hlt : j + 1 < mG.blocks.size := by rw [hsz, h1]; omega
  have hk : mI.meta? (j + 1) = mG.meta? (j + 1) := by
    letI : Who := Who.main
    rw [hI.meta?, hFo _ hlt]
  have hgj : m.globals.toList[j] = gl := (List.getElem?_eq_some_iff.1 hgl).2
  simp only [Mem.unnamedAt, hk, hx, Option.map_some, Option.getD_some, Bool.and_eq_true, hgj] at hu
  exact hu

/-- `GlueF6Unnamed.unnamedOk6_initModule` over `hR` in place of `ModF4`, through
`initModule_run_inv6` (its `hfix` from `hR` by `initFixes_of_globals`). -/
theorem unnamedOk6_initModule' {q : mcfg dtyp} {m : Module}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))
    {μ : MemMap} {st : FusedS} (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m st.2.2 s1.mem)
    (hmapG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    UnnamedOk6 q μ st s1.mem := by
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := initModule_run_inv6 (initFixes_of_globals hR) hrun
  exact unnamedOk6_of_init' hR hinj hB hmapG (unnamed_init6 hG hF hI)

/-- `GlueF6Unnamed.unnamedOk6_mainSetupL` over `hR` in place of `ModF4`, through
`mainSetupL_run_inv6` (its `hfix` from `hR` by `initFixes_of_globals`). -/
theorem unnamedOk6_mainSetupL' {q : mcfg dtyp} {m : Module}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    {μ : MemMap} {st : FusedS} (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m st.2.2 s1.mem)
    (hmapG : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s1.mem.unnamedAt b = true →
      ∃ j, j < q.m_globals.length ∧ b = j + 1) :
    UnnamedOk6 q μ st s1.mem := by
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, e1, e2, e3⟩ :=
    mainSetupL_run_inv6 (initFixes_of_globals hR) hrun
  have hunI := unnamed_init6 hG hF hI
  obtain ⟨-, hsz1, hold1, -⟩ := allocGlobal_eq e1
  obtain ⟨-, -, hold2, -⟩ := allocGlobal_eq e2
  have hOld : ∀ b, b < mI.blocks.size → s1.mem.meta? b = mI.meta? b := by
    intro b hb
    rw [e3, Mem.meta?_writeBytes, hold2 b (by rw [Mem.blocks_writeBytes, hsz1]; omega),
      Mem.meta?_writeBytes, hold1 b hb]
  intro aid b base hb hu
  obtain ⟨j, hj, rfl⟩ := hmapG aid _ base hb hu
  have hlen := forall2_length hR
  obtain ⟨aid', base', k, gl, hf, hb', -, hgl, hk, -, -⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 _ _ _ _ _ hb hb'
  have hR' := forall2_getElem? hR (List.getElem?_eq_getElem hj) hgl
  have hlt : j + 1 < mI.blocks.size := by
    obtain ⟨-, hszG, -⟩ := hG.blocks
    obtain ⟨hFle, -⟩ := hF.meta?_old
    have : mI.blocks.size = mC.blocks.size := by
      letI : Who := Who.main; simp only [hI.blocks_eq]
    have h1 : Mem.empty.blocks.size = 1 := rfl
    have hjl : j < m.globals.toList.length := hlen ▸ hj
    omega
  have huI : mI.unnamedAt (j + 1) = true := by
    simp only [Mem.unnamedAt, ← hOld _ hlt] at hu ⊢; exact hu
  obtain ⟨hc, hua⟩ := hunI j gl hgl huI
  refine ⟨q.m_globals[j].g_ident, _, base', Or.inl ⟨q.m_globals[j], List.getElem_mem hj, rfl,
    hR'.2.2.1 ▸ hc, ?_⟩, hf, rfl⟩
  have h10 := hR'.2.2.2.2.2.2.2.2.1
  rw [hua] at h10
  exact h10.symm

/-- `ModF4` gives the premise `hR` of the primed lemmas (the originals' instance). -/
theorem hR_of_modF4 {q : mcfg dtyp} {m : Module} (hM : ModF4 q m) :
    Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList :=
  hM.globals

end Consumers

/-! ## `argvBlocksHigh_of_run` without `ModF4` -/

section ArgvHigh

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Ops.MemInvInitF4
open Equiv.Whole.RelF6Entry
open Equiv.Whole.F6OracleTick (initTicks argcTy)
open Equiv.Whole.F6 (argvLow initAns6 BadPlaceInit)
open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Whole.MemF6InitArgvHigh
open Vellvm.Semantics.InterpretationStack
open Equiv.Ops.MemInvInitF6L (IChain6 initFixes_of_globals)

/-- **`RelF6Entry.initModule_oracle` without `heval`**: `initModule` at oracle `o` is a `GChainO`
at the answers, then the code blocks, then the initialiser loop as `IChain6` at the final address
table. The loop step is `MemInvInitF6L.initModule_inv6`'s, under its premise `hfix`
(`initFixes_of_globals` for a related module). -/
theorem initModule_oracle6 [Who] {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → Fixes StG.mem (Const.eval c : M Val))
    (o : Orc) (s0 : St) :
    OKT o (fun s => s = s0) (IR.initModule m : M Unit) (fun _ s => ∃ ps mG mC,
      GChainO o.int (HasTicks.tick s0 .int) s0.mem m.globals.toList ps mG ∧ FChain mG mC ∧
      s.addrs.globals.toList = ps ∧ IChain6 s.addrs mC (m.globals.toList.zip ps) s.mem) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact OKT.of_KT (KT.unsupported _)
  let t0 := HasTicks.tick s0 .int
  -- the globals' blocks, at their answers
  refine OKT.bind (R := fun gs s => GChainO o.int t0 s0.mem m.globals.toList gs.toList s.mem) ?_
    fun gs => OKT.of_KT ?_
  · refine (OKT.forIn_prefix
      (fun pre gs s => GChainO o.int t0 s0.mem pre gs.toList s.mem ∧
        HasTicks.tick s .int = t0 + pre.length) (fun pre g gs => ?_)
      m.globals.toList [] #[]).conseq
      (fun s hs => by subst hs; exact ⟨.nil _ _, rfl⟩) fun _ _ h => by simpa using h.1
    refine OKT.chooseInt.bind fun c => ?_
    refine (OKT.of_KT (KT.liftMem (Q := fun p s => GChainO o.int t0 s0.mem (pre ++ [g])
        (gs.toList ++ [p]) s.mem ∧ HasTicks.tick s .int = t0 + (pre ++ [g]).length)
      fun s hs p mm e => ?_)).bind fun p => OKT.pure _ fun s h => ⟨_, rfl, by simpa using h⟩
    obtain ⟨s₀, ⟨h₀, ht⟩, rfl, rfl⟩ := hs
    refine ⟨?_, ?_⟩
    · rw [ht] at e
      exact h₀.snoc e
    · show HasTicks.tick (HasTicks.bump s₀ .int) .int = _
      rw [HasTicks.tick_bump_self, ht]; simp; omega
  -- the code blocks, as in `initModule_inv`
  let G : Mem → Prop := fun mG => GChainO o.int t0 s0.mem m.globals.toList gs.toList mG
  let J : St → Prop := fun s => ∃ mG, G mG ∧ FChain mG s.mem
  have hb : ∀ s k, J s → J (HasTicks.bump s k) := fun _ _ h => h
  have ha : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) :=
    fun _ _ _ _ _ _ ⟨mG, h1, h2⟩ e => ⟨mG, h1, h2.snoc e⟩
  refine (KT.conseq (P' := fun s => G s.mem) (kt_allocCode J hb ha _ _)
    (fun s h => ⟨s.mem, h, .refl _⟩) fun _ _ h => h).bind fun funcs => ?_
  refine (kt_allocCode J hb ha _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun _ => J) fun s hs a mm e => ?_).bind fun p =>
      KT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    exact ha _ _ _ _ _ _ (hb _ _ h₀) e
  -- the address table, kept by the initialisers (as in `initModule_inv6`)
  obtain ⟨A, hA⟩ : ∃ A : Addrs, A =
      { globals := gs, funcs := funcs, decls := decls, blocks := bl,
        named := m.namedBlocks gs funcs decls, allOptnone := m.allOptnone,
        errno := Start.errnoAddr m gs } := ⟨_, rfl⟩
  rw [← hA]
  let I : List (Global × Ptr) → PUnit → St → Prop := fun pre _ s => s.addrs = A ∧ ∃ mG mC,
    G mG ∧ FChain mG mC ∧ IChain6 A mC pre s.mem
  refine (KT.modify (Q := fun _ => I [] PUnit.unit)
    fun s ⟨mG, h1, h2⟩ => ⟨rfl, mG, s.mem, h1, h2, .nil _⟩).bind fun _ => ?_
  have hAg : A.globals = gs := by rw [hA]
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList) I
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ =>
      KT.pure () fun s ⟨h1, mG, mC, h2, h3, h4⟩ =>
        ⟨gs.toList, mG, mC, h2, h3, by rw [h1, hAg], by rw [h1]; exact h4⟩
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    refine (Equiv.Ops.MemInvInitF6L.kt_evalInit (hfix g hx c hc) (I pre PUnit.unit)).bind
      fun v => ?_
    refine (KT.memWrite (Q := fun _ => I (pre ++ [(g, p)]) PUnit.unit)
      fun s ⟨s₀, ⟨h1, mG, mC, h2, h3, h4⟩, hsA, hsM, o', s', s'', l, e1, e2, e3⟩ mm e =>
        ⟨hsA.trans h1, mG, mC, h2, h3, h4.snoc_some c v hc
          ⟨o', s', s'', l, by rw [e1, h1], e2, e3⟩ (by rw [← hsM]; exact e)⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩
  · -- `init = none`: the environment's bytes (LLVM2Lean `IR/Sem/Run.lean`)
    rename_i hc
    refine (Equiv.Ops.MemInvInitF4.KT.chooseEnvs' (fun _ h => h) g.ty.allocSize).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ => I (pre ++ [(g, p)]) PUnit.unit)
      fun s ⟨h1, mG, mC, h2, h3, h4⟩ mm e => ⟨h1, mG, mC, h2, h3, h4.snoc_none hc ks e⟩).bind
      fun _ => KT.pure _ fun s h => ⟨_, rfl, h⟩

/-- **`MemF6InitArgvHigh.lowOcc_initModule` without `heval`**: `initModule` at an `initAns6`
oracle ends in a `LowOcc` memory, through `initModule_oracle6` (`hfix` from `hR` by
`initFixes_of_globals`); the initialiser loop keeps the block records (`IChain6.blocks_eq`). -/
theorem lowOcc_initModule6 {q : mcfg dtyp} {m : Module} {env : FusedS} {o : Orc}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hbad : ¬ BadPlaceInit q env) (hG : Equiv.Whole.GlueF4.GenvPin q env)
    (ho : ∀ j (hj : j < (initAns6 m env).length), o.int j = (initAns6 m env)[j])
    {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret l (.ok (), s1)) :
    LowOcc s1.mem := by
  letI : Who := Who.main
  have hO := initModule_oracle6 (initFixes_of_globals hR) o St.init St.init rfl
  rw [hrun] at hO
  obtain ⟨ps, mG, mC, hgc, hfc, -, hic⟩ := hO
  have ht0 : HasTicks.tick St.init .int = 0 := rfl
  rw [ht0] at hgc
  have hlen := Equiv.Ops.MemInvInitF4.forall2_length hR
  -- as in `initModule_places`
  have hpin : ∀ i (hi : i < q.m_globals.length), ∃ (a : Z) (aid : N),
      Maps.lookup q.m_globals[i].g_ident env.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
      o.int (0 + i) = a.toInt.toNat := by
    intro i hi
    obtain ⟨a, aid, hlk, -, -⟩ := hG _ (List.getElem_mem hi)
    have hi' : i < m.globals.toList.length := hlen ▸ hi
    have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    have hA := initAns6_glob hr.1 (List.getElem?_eq_getElem hi') hlk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hA
    exact ⟨a, aid, hlk, by rw [Nat.zero_add, ho i hlt, heq]⟩
  have hadm := admissible_of_not_bad hR hbad (oi := o.int) (t := 0) hpin
  obtain ⟨-, hocc, -⟩ := hgc.placed Mem.Wf.empty hadm
  -- the globals end below `argvLow` (`¬ BadPlaceInit`'s second clause)
  have hG0 : LowOcc mG := by
    intro r hr
    rw [hocc, List.mem_append, show St.init.mem = Mem.empty from rfl, empty_occupied] at hr
    rcases hr with hr | hr
    · simp only [List.mem_singleton] at hr; subst hr; exact .inl rfl
    obtain ⟨i, hi, rfl⟩ := mem_globRanges hr
    right
    have hiq : i < q.m_globals.length := hlen ▸ hi
    obtain ⟨a, aid, hlk, hoa⟩ := hpin i hiq
    have hr := Equiv.Ops.MemInvInitF4.forall2_getElem? hR (List.getElem?_eq_getElem hiq)
      (List.getElem?_eq_getElem hi)
    have ht := Equiv.Bridge.toTy?_complete hr.2.1
    have hsplit : q.m_globals =
        q.m_globals.take i ++ q.m_globals[i] :: q.m_globals.drop (i + 1) := by simp
    refine Nat.le_of_not_lt fun hlt => hbad (.inl ⟨_, _, _, _, _, a, aid, hsplit, ht, hlk, by
      simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?], .inr (.inl ?_)⟩)
    dsimp only at hlt
    rw [hoa] at hlt
    omega
  have hC := lowOcc_fchain hfc hG0
  intro r hr
  exact hC r (by simpa only [Mem.occupied, hic.blocks_eq] using hr)

/-- `MemF6InitArgvHigh.argvBlocksHigh_of_run` over `hR` in place of `ModF4`: the original reads
`hM` only through `lowOcc_initModule hM.globals … (heval_of hM)`, here `lowOcc_initModule6 hR`. -/
theorem argvBlocksHigh_of_run' {q : mcfg dtyp} {m : Module}
    (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    (hbad : ¬ BadPlaceInit q s0) (hGP : Equiv.Whole.GlueF4.GenvPin q s0)
    {f : FnId} {fn : Func} (hmi : Equiv.Whole.mainIdx m = some f)
    (hf : m.funcs[f]? = some fn) (hty : fn.ty = argcTy) {o : Orc}
    (ho : ∀ j (hj : j < (initAns6 m s0).length), o.int j = (initAns6 m s0)[j])
    {pl : Ptr} {sL : St}
    (hrun : (Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    MemF6InitF6.ArgvBlocksHigh sL.mem := by
  letI : Who := Who.main
  obtain ⟨s1, hi1, ha1⟩ := MemF6InitF6.mainSetupL_split hrun
  have hlow := lowOcc_initModule6 hR hbad hGP ho hi1
  have ht : s1.ticks.int = 0 + initTicks m := by
    have := (F6OracleTick.kt_initModule_tick m 0).run (o := o) (s := St.init) rfl
    rw [hi1] at this; exact this
  rw [Nat.zero_add] at ht
  have hA := argvSetupL_oracle o s1 s1 rfl
  rw [ha1] at hA
  obtain ⟨str, pl', m1, mB, e1, e2, e3⟩ := hA
  obtain ⟨c0, c1⟩ := initAns6_argv hmi hf hty s0 ho
  rw [ht, c0] at e1
  rw [ht, c1] at e2
  have hL : argvLow = 2 ^ 46 := rfl
  have h4 : "todo".toUTF8.toList.length = 4 := by decide +kernel
  rw [h4] at e1
  obtain ⟨-, hs1, -, ⟨k1, hk1, ha1'⟩, ho1⟩ :=
    allocGlobal_at (admissible_high hlow (Nat.le_refl _) (by rw [hL] <;> omega) (by rw [hL] <;> omega)
      (by rw [hL] <;> omega)) e1
  have hlow1 : LowOccAt (argvLow + 2 ^ 33)
      (m1.writeBytes str.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes "todo")) :=
    lowOccAt_snoc hlow (by omega) (r := ⟨argvLow, 4 + 1⟩) (by simp only; omega)
      (by rw [occupied_writeBytes, ho1])
  obtain ⟨-, hs2, hold2, ⟨k2, hk2, ha2⟩, -⟩ :=
    allocGlobal_at (admissible_high hlow1 (Nat.le_refl _) (by rw [hL] <;> omega) (by rw [hL] <;> omega)
      (by rw [hL] <;> omega)) e2
  rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hs1] at hs2 hold2 hk2
  intro b k hb hk
  rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [e3, LLVM2Lean.IR.Mem.blocks_writeBytes, hs2] at hb
  have hlt := Equiv.Ops.MemInvInitF4.lt_of_meta hk
  rw [hs2] at hlt
  rcases Nat.lt_or_ge b (s1.mem.blocks.size + 1) with h | h
  · rw [hold2 b h, LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    obtain rfl : b = s1.mem.blocks.size := by omega
    rw [hk1] at hk; cases hk
    rw [ha1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega)]
    exact Nat.le_refl _
  · have hb' : b = s1.mem.blocks.size + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) h
    subst hb'
    rw [hk2] at hk; cases hk
    rw [ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hL] <;> omega)]
    omega

end ArgvHigh


/-! ## (C): `MemF6InitMain0` / `MemF6InitArgc` without `NoPtrGlob6`, over (A)'s conclusion -/

section Assembly

open ITree Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.F6 (Entry6 BadPlaceInit)
open Equiv.Whole.GlueF6 (StartsInit6)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Equiv.Whole.EntryF6 (MemF6InitMain0 MemF6InitArgc)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)

/-- `Corr`'s positional global relation (`CorrWith.globals`), the primed consumers' `hR`. -/
theorem hR_of_corr {q : mcfg dtyp} {m : Module} (hc : Equiv.Corr.Corr q m) :
    Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList := by
  obtain ⟨ws, hw⟩ := hc
  exact hw.globals

/-- **Rule 6 for the ports' premise `hR`**: on `entry_f4_ptrinit.ll` (`PB`, `@p = global ptr @g`)
`hR` holds (from `corrP_PB`) while `ModF4` fails (`not_modF4_PB`), so the primed consumers apply
where the originals do not. -/
theorem hR_PB : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel Equiv.Ops.MemInvInitF4ModExamples.mB)
      (lower Equiv.Ops.MemInvInitF4ModExamples.PB).m_globals
      Equiv.Ops.MemInvInitF4ModExamples.mB.globals.toList ∧
    ¬ Equiv.Ops.MemInvInitF4.ModF4 (lower Equiv.Ops.MemInvInitF4ModExamples.PB)
      Equiv.Ops.MemInvInitF4ModExamples.mB :=
  ⟨hR_of_corr Equiv.Ops.MemInvInitF4ModExamples.corrP_PB.1,
    Equiv.Ops.MemInvInitF4ModExamples.not_modF4_PB⟩

/-- **`MemPtrsEntry6F6.ownPtr8_PB` without `hgi`**: `GlobInitPtr6` on
`entry_f4_ptrinit.ll` is `EntryF6PtrInit.globInitPtr6_of_F6` at `inF6_PB`/`corrP_PB`. -/
theorem ownPtr8_PB_uncond :
    (∀ s0 : Vellvm.Semantics.InterpretationStack.FusedS,
      Equiv.Ops.MemInvInitF4.VPre (lower Equiv.Ops.MemInvInitF4ModExamples.PB) s0 →
      Equiv.Whole.MemPtrsEntry6F6.OwnPtr8
        (Equiv.Whole.EntryF6Ptr.InitPtr6 (lower Equiv.Ops.MemInvInitF4ModExamples.PB) s0.2.2)
        (Equiv.Ops.memV s0.1)) ∧
    ¬ Equiv.Ops.MemInvInitF4.ModF4 (lower Equiv.Ops.MemInvInitF4ModExamples.PB)
      Equiv.Ops.MemInvInitF4ModExamples.mB :=
  Equiv.Whole.MemPtrsEntry6F6.ownPtr8_PB
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 Equiv.Whole.EntryF6Examples.inF6_PB
      Equiv.Ops.MemInvInitF4ModExamples.corrP_PB)

/-- **(A)'s conclusion at `i32 @main()`'s entry**: `MemF6InitF6.memF6_init_main0_ext`'s conclusion
(conjunct for conjunct, at `q := lower p`) for every `Entry6` witness, `StartsInit6` oracle,
`initModule` run and varargs `alloca`/`store`, with `MemF6InitMain0`'s binders. (A)
`memF6_init_main0_ext6` proves it for `InF6` programs without `ModF4`; `memF6_init_main0_ext`
proves it under `ModF4`. -/
def Ext6Main0 (p : Equiv.Fragment.Prog) (m : Module)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ e, Entry6 p e → ¬ BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ sL : St, (letI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∀ (σ1 σ2 : state) (va : ptr),
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
          Ret (σ2, ()) →
      ∃ μ0, Equiv.Whole.RelF6.MemF6 μ0 σ2 sL.mem.pushFrame false Ad ∧ sL.accessFree = true ∧
        Equiv.Ops.MemInvInitMain.NoStack sL.mem ∧ Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
        Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
        GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
        μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
        Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
        Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
        μ0.ι.Injective ∧ Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (lower p) m e.2.2.2.1.2.2 sL.mem ∧
        (∀ aid b base, μ0.ι.blockOf aid = some (b, base) →
          ∃ j, j < (lower p).m_globals.length ∧ b = j + 1) ∧
        (∀ aid, Equiv.Whole.RelF6.ArgvAid aid → Equiv.Bridge.VOnly μ0.ι μ0.vo aid) ∧
        (∀ pv aid, DVALUE_Base (DVALUE_Pointer va) = Equiv.Ops.vptr pv →
          Equiv.Bridge.VPtr.aid? pv = some aid → Equiv.Bridge.VOnly μ0.ι μ0.vo aid)

/-- **(A)'s conclusion at `i32 @main(i32, ptr)`'s entry**: `MemF6InitF6.memF6_init_argc_ext`'s
conclusion (at `q := lower p`, file `"todo"`) for every `Entry6` witness, `StartsInit6` oracle and
`mainSetupL` run with `ArgvBlocksHigh` (its `hAH`), with `MemF6InitArgc`'s binders. -/
def Ext6Argc (p : Equiv.Fragment.Prog) (m : Module)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ e, Entry6 p e → ¬ BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ (f : FnId) (pl : Ptr) (sL : St), Equiv.Whole.mainIdx m = some f →
    ∀ fn : Func, m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    Equiv.Whole.MemF6InitF6.ArgvBlocksHigh sL.mem →
    ∃ μ0, Equiv.Whole.RelF6.MemF6 μ0 e.2.2.2.1.1 sL.mem false Ad ∧
      Equiv.Bridge.PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      sL.accessFree = true ∧ Equiv.Ops.MemInvInitMain.NoStack sL.mem ∧
      Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
      GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
      (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
      Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      (∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ sL.mem.meta? b = some k ∧
        (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
        ∀ o, μ0.pad b o = false) ∧
      μ0.ι.Injective ∧ Equiv.Ops.MemInvInitF4.GlobalsBlk μ0 (lower p) m e.2.2.2.1.2.2 sL.mem ∧
      (∀ aid b base, μ0.ι.blockOf aid = some (b, base) → sL.mem.unnamedAt b = true →
        ∃ j, j < (lower p).m_globals.length ∧ b = j + 1)

/-- **(C) for `i32 @main()`**: `MemF6InitMain0` without `NoPtrGlob6`, from (A)'s conclusion
`Ext6Main0`; `EntryF6Init.memF6InitMain0_of_F6`'s proof with `unnamedOk6_initModule'` (over
`Corr`'s `Forall2 GlobalRel`) and `memPtrsLive6_entry_va6` (at `hgi` and
`globsLive6_of_liveE`). -/
theorem memF6InitMain0_of_ext6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (hgi : GlobInitPtr6 (lower p)) {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hA : Ext6Main0 p m (Ad := Ad)) : MemF6InitMain0 p m (Ad := Ad) := by
  intro e he hbad o hstart sL hrun σ1 σ2 va hal hst
  have he' := he
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, hVE, -, hGP, -, hP4⟩ := he
  have hP4c := hP4
  obtain ⟨μ0, hMF, -, -, hPG, hGR, hGL, hpad, hLog, hCG, hinj, hB, hmapG, hargv, hvaV⟩ :=
    hA _ he' hbad o hstart sL hrun σ1 σ2 va hal hst
  have hva : ∀ va' aid, x0.top.va = some va' → Equiv.Bridge.VPtr.aid? va' = some aid →
      Equiv.Bridge.VOnly μ0.ι μ0.vo aid := by
    intro va' aid hx hid
    obtain ⟨df, b0, bs, vs, σ1', σ2', va0, -, -, -, -, -, hal', -, hx0⟩ := hVE
    have hx0' : x0 = _ := hx0
    rw [hx0'] at hx
    have e0 : va0 = va' := Option.some.inj hx
    subst e0
    obtain ⟨a1, h1⟩ := Equiv.Whole.EntryF6Init.alloca_aid (by cases vs <;> rfl)
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal')
    obtain ⟨a2, h2⟩ := Equiv.Whole.EntryF6Init.alloca_aid (by decide +kernel)
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at h1 h2
    subst h1 h2
    simp only [Equiv.Bridge.VPtr.aid?, Option.some.injEq] at hid
    subst hid
    exact hvaV _ _ rfl rfl
  exact ⟨μ0, hMF, hPG, hGR, hGL, hpad, hLog, hCG,
    unnamedOk6_initModule' (hR_of_corr hc.1) hrun hinj hB hmapG,
    Equiv.Whole.MemPtrsEntry6F6.memPtrsLive6_entry_va6 hp hgi F fv _ s0 x0 μ0 sL.mem
      (globsLive6_of_liveE hc.1 hGL) hVE hP4c (hargv _ (Or.inl rfl)) (hargv _ (Or.inr rfl)) hva⟩

/-- **(C) for `i32 @main(i32, ptr)`**: `MemF6InitArgc` without `NoPtrGlob6`, from (A)'s conclusion
`Ext6Argc`; `EntryF6Init.memF6InitArgc_of_F6`'s proof with `argvBlocksHigh_of_run'`,
`unnamedOk6_mainSetupL'` and `memPtrsLive6_entry_argc6` (at `hgi` and `globsLive6_of_liveE`). -/
theorem memF6InitArgc_of_ext6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (hgi : GlobInitPtr6 (lower p)) {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hA : Ext6Argc p m (Ad := Ad)) : MemF6InitArgc p m (Ad := Ad) := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun
  have he' := he
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, hVE, -, hGP, -, hP4⟩ := he
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hAH := argvBlocksHigh_of_run' (hR_of_corr hc.1) hbad hGP hmi hf hty hstart hrun
  obtain ⟨μ0, hMF, hpr, -, -, hPG, hGR, hGL, -, -, -, -, hpl, hpad, hLog, hCG, hA2, hinj, hB, hmapG⟩ :=
    hA _ he' hbad o hstart f pl sL hmi fn hf hty hrun hAH
  -- the entry position is `mainPosArgc` (`EntryF6.entry_argc_F6`'s argument)
  obtain ⟨df, f0, fn0, hdf, hmain, -, hn, -, -, -, -, hmi0, hf0, -, -, hcase⟩ :=
    Equiv.Whole.EntryF6.entry_shape_F6 p m hp hc
  rw [hmi] at hmi0
  cases hmi0
  rw [hf] at hf0
  cases hf0
  have hlen : df.df_args.length = 2 := by
    rcases hcase with ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [hty] at h; cases h
    · exact h
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', -, -, hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj
    (Equiv.Whole.EntryF6.defs_nodup_F6 (Equiv.Whole.EntryF6.nodup_of_F6 hp)) hmain' hmain
    (hn'.trans hn.symm)
  subst hdd
  rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _
    (by simp [Equiv.Sim.VInstr.mainArgs, hlen])] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans (Equiv.Sim.VInstr.alloca_ok _))
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans (Equiv.Sim.VInstr.store_ok _ _))
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  dsimp only at hx0
  subst hx0
  exact ⟨μ0, hMF, hpr, hPG, hGR, hGL, hpl, hpad, hLog, hCG,
    unnamedOk6_mainSetupL' (hR_of_corr hc.1) hrun hinj hB hmapG,
    Equiv.Whole.MemPtrsEntry6F6.memPtrsLive6_entry_argc6 hp hgi hV df' b0' _ μ0 sL.mem
      (globsLive6_of_liveE hc.1 hGL) hA2⟩

/-- **`Ext6Main0` under `NoPtrGlob6`**: `memF6_init_main0_ext` with `EntryF6Init.memF6InitMain0_of_F6`'s
premises proves (A)'s conclusion for the `ModF4` programs, so the named premise is the `_ext`
lemma's conclusion and is inhabited (`memF6InitMain0_of_ext6` then re-derives the `NoPtrGlob6`
result). -/
theorem ext6Main0_of_noPtrGlob6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (hn6 : Equiv.Whole.EntryF6.NoPtrGlob6 p = true) : Ext6Main0 p m := by
  intro e he hbad o hstart sL hrun σ1 σ2 va hal hst
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, hGP, -, hP4⟩ := he
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hM := Equiv.Whole.EntryF6.modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  exact Equiv.Whole.MemF6InitF6.memF6_init_main0_ext hM hba hV
    (Equiv.Whole.EntryF6.globalsLow_of_F6 hp hn6 hM hba hV) (Equiv.Whole.EntryF6.noPadF4_of_F6 hp hn6 hc)
    (Equiv.Whole.EntryF6.noAlign_of_F6 hp) (Equiv.Whole.EntryF6.globalsNoTail_of_F6 hp hn6) hbad hGP
    (Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp)
    (Equiv.Whole.EntryF6Init.hini_of_modF4 hM Equiv.Whole.MemF6InitF6.PtrOk) o hstart sL hrun
    _ _ _ (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    Equiv.Whole.EntryF6Init.leafP_mainVa (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)

/-- **`Ext6Argc` under `NoPtrGlob6`**: `memF6_init_argc_ext` with `EntryF6Init.memF6InitArgc_of_F6`'s
premises (the same instance as `ext6Main0_of_noPtrGlob6`). -/
theorem ext6Argc_of_noPtrGlob6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (hn6 : Equiv.Whole.EntryF6.NoPtrGlob6 p = true) : Ext6Argc p m := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun hAH
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, hGP, -, hP4⟩ := he
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hM := Equiv.Whole.EntryF6.modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  exact Equiv.Whole.MemF6InitF6.memF6_init_argc_ext hM hba hV
    (Equiv.Whole.EntryF6.globalsLow_of_F6 hp hn6 hM hba hV) (Equiv.Whole.EntryF6.noPadF4_of_F6 hp hn6 hc)
    (Equiv.Whole.EntryF6.noAlign_of_F6 hp) (Equiv.Whole.EntryF6.globalsNoTail_of_F6 hp hn6) hbad hGP
    (Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp)
    (Equiv.Whole.EntryF6Init.hini_of_modF4 hM Equiv.Whole.MemF6InitF6.PtrOk) f "todo" rfl o
    hstart pl sL hrun hAH

end Assembly

end Equiv.Whole.MemPtrsEntry6Init
