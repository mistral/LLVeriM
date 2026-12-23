import Equiv.Whole.ArgvStrSim
import Equiv.Whole.GlueF6Full
import Equiv.Whole.F6EntryF0
import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.ArgvStrChain
import Equiv.Whole.ArgvStrAccInstReached

/-!
# ChainStep case 1: the start configuration

Case 1 of the argc-drop chain (`ArgvStrChain`): at the start
configuration of the `"todo"` run, the configuration after `mainSetupG m f (argcArgsL "todo")`,
the LLVM2Lean side is related to Vellvm's entry of `main` at the base clause of `ChainF6`.

This file holds the part that does not depend on the `ChainF6` definitions:

- `mainSetupG_argc`: the generic set-up at `argcArgsL file` is `mainSetupL`, by `rfl`.
- `chainStart_R_F6_gen`: from the entry facts (`Entry6`, `StartsInit6`, `OracleFrom6`,
  `EntryArgcF6 … "todo"` and `TickSetup6Stmt`), a set-up run that returns gives the call target
  `main(1, pl)` with no events, and `R_F6` between Vellvm's `entryV` at `mainPosArgc` and
  `GlueF4.entryL4` at the returned state. The proof follows `GlueF6.e3_main_argc_F6_key_gen`.
- `chainStart_R_F6`: the same at `oracleOf6 p m "todo"`, from `InF6`, `CorrP` and `RunHypF6`
  only, with the leaves of `GlueF6GeneralAssembly` and `F0 p` as the function table.

Case 1 itself is §Case 1 below: `chainStart_at`, `ChainStart`'s conclusion (link `.base`,
`StackF6.bottom` at `rootStack`) at the entry's table `F6EntryF0.F0 p` and global environment, and
`chainStart_of_call : ChainStart`, which reads those two facts off `ChainSetting`'s entry tie. Both
take `StartCallStmt`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Equiv.Sim.VInstr
namespace Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL mainSetupG mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.F6 (Entry6 initAns6 OracleFrom6 VStep6 Req6)
open Equiv.Whole.GlueF6 (EntryArgcF6 StartsInit6 TickSetup6Stmt)
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole.GlueF1 (entryV)
open Equiv.Whole.RunHypF3 (FTab VPos)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The generic set-up at the argc arguments of `file` is `mainSetupL`. -/
theorem mainSetupG_argc (m : Module) (f : FnId) (file : String) :
    (mainSetupG m f (argcArgsL file) : M CallTarget) = Equiv.Sim.L.mainSetupL m f file := rfl

/-- The start of the `"todo"` run is related to Vellvm's entry, generic in `Rq`/`Ad`. -/
theorem chainStart_R_F6_gen {Rq : VPos → List Req6} {Ad Ad0 : PtrMap → Mem → Prop} {E : N → Prop}
    {New : N → Z → BlockMeta → Prop} [RelF6.AdCarry Ad E New]
    (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (hp : Equiv.Fragment.InF6 p)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hAd0 : ∀ ι mem, Ad0 ι mem → Ad ι mem)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (he : Entry6 p e) (o : Orc)
    (hstart : StartsInit6 m e.2.2.2.1 o)
    (hOF : OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq o e.2.2.2.2 (initAns6 m e.2.2.2.1).length)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hEnt : EntryArgcF6 p m "todo" (Ad := Ad0)) (hTick : TickSetup6Stmt)
    {l : List Event} {c : CallTarget} {s : St}
    (hs : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    ∃ (pl : Ptr) (μ0 : MemMap) (n : Nat),
      l = [] ∧ c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
      e.2.2.2.2 = mainPosArgc df b0 e.2.2.2.1 (Z.ofInt 8, some [N.ofNat 1]) ∧
      RelF6.R_F6 (Equiv.Corr.lower p) ws m e.1 e.2.2.2.1.2.2 o μ0 e.2.2.2.2
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs (Z.ofInt 8, some [N.ofNat 1]))
          e.2.2.2.1)
        (GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s n) (Rq := Rq) (Ad := Ad) ∧
      RelF6.MemF6 μ0 e.2.2.2.1.1 s.mem false Ad0 ∧
      Equiv.Bridge.PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) := by
  letI : Who := Who.main
  obtain ⟨F, fv, pa, s0, x0⟩ := e
  obtain ⟨pl, s1, μ0, hx0, hfv, hchk, hpa', hs1, hFT, hfs0, hls0, hh1, ha1, hac1, hm1, hkind, hlive, htg,
    hM, hAF, hNS, hNH, hPG, hpad, hpr, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt df b0 f fn hdf hf hmi rfl hb0 hlen hty _ he o hstart
  simp only at hx0 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0 hMP hUO hM ⊢
  have hT1 := hTick m f fn hmi hf hty "todo" s0 o s1 [] _ hs1
  rw [mainSetupG_argc, hs1] at hs
  cases hs
  rw [← hT1, hx0] at hOF
  obtain ⟨n0, hR0⟩ := RelF6EntryProof.R_F6_entry_argc (Rq := Rq) (Ad := Ad) p ws m hC hp df b0 f fn
    hdf hf hb0 hlen hty hn o F s0 _ pl s μ0 hFT hfs0 hls0 hh1 ha1 hac1 hm1 hkind hlive ⟨_, _, rfl⟩ htg
    (RelF6.MemF6.mapAd hM hAd0) hAF hNS hNH hPG hpad hpr hLT hGI hGL hLogI hMLG hCG hUO hBK hpadF hMP hOF
    (Equiv.Whole.RelF4.os_of_run (Equiv.Whole.RelF6EntryProof.keepsOs_mainSetupL _ _ _) hs1 rfl)
  exact ⟨pl, μ0, n0, rfl, rfl, hx0, hx0 ▸ hR0, hM, hpr⟩

open Equiv.Whole.GlueF6GeneralAssembly in
open Equiv.Whole.ArgvStrAccInstReached (AdHigh ext6Argc_high pl_blk) in
set_option maxHeartbeats 1000000 in
/-- **The entry of the `"todo"` run at `oracleOf6`**, from `InF6`, `CorrP` and `RunHypF6` only:
the set-up returns `main(1, pl)` with no events, Vellvm's entry at `mainPosArgc` is reached
(`R_F6R`, at `F0 p`), and at the same `μ0` the `argv` blocks are placed for `ChainCtx`: `μ0.ι`
is injective, `argv`'s string (id 2) is at `initModule`'s block count `s1.mem.blocks.size` and its
array (id 1) one above. The memory agreement is taken at `AdHigh` (`ext6Argc_high`)
and mapped back to `AddrAgreeNoArgv`, as in `as_strAcc_inst_reached`. -/
theorem chainStart_R_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (hrun : Equiv.Whole.F6.RunHypF6 p) {ws : List FnWit}
    (hcw : CorrWith ws (Equiv.Corr.lower p) m) {f : FnId} {fn : Func}
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) {l0 : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run (Equiv.Whole.F6.oracleOf6 p m "todo")
      St.init = .ret l0 (.ok (), s1))
    {l : List Event} {c : CallTarget} {s : St}
    (hs : (mainSetupG m f (argcArgsL "todo")).run (Equiv.Whole.F6.oracleOf6 p m "todo") St.init =
      .ret l (.ok c, s)) :
    ∃ (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos)
      (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pl : Ptr) (μ0 : MemMap) (n : Nat),
      Entry6 p e ∧ e.1 = F6EntryF0.F0 p ∧
      (Equiv.Corr.lower p).m_definitions[f]? = some df ∧
      l = [] ∧ c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
      e.2.2.2.2 = mainPosArgc df b0 e.2.2.2.1 (Z.ofInt 8, some [N.ofNat 1]) ∧
      GlueF6Step.R_F6R p ws m e.1 e.2.2.2.1.2.2 (Equiv.Whole.F6.oracleOf6 p m "todo") μ0
        e.2.2.2.2
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) e.2.2.2.1)
        (GlueF4.entryL4 m (Equiv.Whole.F6.oracleOf6 p m "todo") f fn
          [.int 32 (.val 1), .ptr (.val pl)] s n) ∧
      μ0.ι.Injective ∧ (∃ b2, μ0.ι.blockOf (N.ofNat 2) = some (s1.mem.blocks.size, b2)) ∧
      (∃ b1, μ0.ι.blockOf (N.ofNat 1) = some (s1.mem.blocks.size + 1, b1)) := by
  letI : Who := Who.main
  let hG := partsN lRet6_leaf
  obtain ⟨hE, df, f', fn', hdf, -, -, hn, -, -, -, -, hmi', hfn', -, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.EntryF6Ptr.entryOf_scopedP hG.vEntry p m trivial hp hc hrun.2.1
  rw [hmi] at hmi'; cases hmi'
  rw [hf] at hfn'; cases hfn'
  have hlen : (df_args df).length = 2 := by
    rcases hcase with ⟨-, hty', -⟩ | ⟨hlen, -⟩
    · rw [hty] at hty'; cases hty'
    · exact hlen
  obtain ⟨e, he, hF0, hstart, hOF⟩ := F6EntryF0.oracleFrom6_oracleOf6_F0 hp m "todo" hE
  have hEA := Equiv.Whole.GlueF6General.entryArgcF6_of_partsI hG p m "todo" hp hc hrun.2.1.1
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 p m hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Argc_high p m hp hc))
  obtain ⟨pl, μ0, n, hl, hc', hx, hR, hM, hpr⟩ := chainStart_R_F6_gen (Rq := Equiv.Whole.F6.Rq6)
    (Ad := RelF6.AddrAgreeNoArgv) (Ad0 := AdHigh) p ws m hp hcw (fun _ _ h => h.1) e he _
    hstart hOF df b0 f fn hdf hmi hf hb0 hn hlen hty hEA
    Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt hs
  have hReach : Equiv.Whole.F6.Reach6 p e.1 e.2.2.2.2 :=
    ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, he.1, he.2.1, .refl _, he.2.2.1, he.2.2.2.1,
      he.2.2.2.2.1, he.2.2.2.2.2⟩
  -- the `argv` blocks at `μ0`
  subst hl hc'
  rw [mainSetupG_argc] at hs
  obtain ⟨sI, hsI, hplb, hs1sz⟩ := pl_blk hs
  rw [hsI] at hi
  cases hi
  have hI : μ0.ι.Injective := hM.inv.rel.inj
  obtain ⟨-, hHigh, b2, r2, hb2⟩ := hM.addr
  have h1' : ∃ r1, μ0.ι.blockOf (N.ofNat 1) = some (s1.mem.blocks.size + 1, r1) := by
    cases hpr with
    | alloc _ _ b base hb => exact ⟨base, by rw [hb]; simp_all⟩
  obtain ⟨r1, h1⟩ := h1'
  have hb2lo : s.mem.blocks.size ≤ b2 + 2 := hHigh _ _ _ hb2 (Or.inr rfl)
  obtain ⟨k2, hk2⟩ := hM.inv.rel.mapped _ _ _ hb2
  have hb2hi := Equiv.Ops.MemInvInitF4.lt_of_meta hk2
  have hb2ne : b2 ≠ s1.mem.blocks.size + 1 := by
    intro he
    subst he
    have := hI.2 _ _ _ _ _ hb2 h1
    exact absurd this (by decide)
  have hb2e : b2 = s1.mem.blocks.size := by
    rw [hs1sz] at hb2lo hb2hi
    have u1 : (b2 : Nat) < s1.mem.blocks.size + 2 := hb2hi
    have u2 : s1.mem.blocks.size + 2 ≤ (b2 : Nat) + 2 := hb2lo
    have u3 : (b2 : Nat) ≠ s1.mem.blocks.size + 1 := hb2ne
    exact Nat.le_antisymm
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u1) u3))
      (Nat.le_of_add_le_add_right u2)
  subst hb2e
  exact ⟨e, df, b0, pl, μ0, n, he, hF0, hdf, rfl, rfl, hx, ⟨hR, hReach⟩, hI,
    ⟨r2, hb2⟩, ⟨r1, h1⟩⟩

open Equiv.Whole.GlueF6GeneralAssembly in
open Equiv.Whole.ArgvStrAccInstReached (AdHigh ext6Argc_high pl_blk) in
/-- **The start is reached** (`ChainStart`'s premises are met): for an F6 program with an `argc`
`@main`, `initModule` and the `"todo"` set-up both return at `oracleOf6`, and at the returned
start state `ChainCtx` holds at `initModule`'s block count, with Vellvm's entry related (`R_F6R`). -/
theorem chainStart_reached (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (hrun : Equiv.Whole.F6.RunHypF6 p) {ws : List FnWit}
    (hcw : CorrWith ws (Equiv.Corr.lower p) m) {f : FnId} {fn : Func}
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    ∃ (s1 : St) (pl : Ptr) (s : St) (μ0 : MemMap) (x0 : VPos),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (Equiv.Whole.F6.oracleOf6 p m "todo")
        St.init = .ret [] (.ok (), s1) ∧
      (mainSetupG m f (argcArgsL "todo")).run (Equiv.Whole.F6.oracleOf6 p m "todo") St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s) ∧
      ChainCtx p ws m μ0 s1.mem.blocks.size ∧ Equiv.Whole.F6.Reach6 p (F6EntryF0.F0 p) x0 := by
  letI : Who := Who.main
  let hG := partsN lRet6_leaf
  obtain ⟨hE, df, f', fn', hdf, -, -, -, -, -, -, -, hmi', hfn', -, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.EntryF6Ptr.entryOf_scopedP hG.vEntry p m trivial hp hc hrun.2.1
  rw [hmi] at hmi'; cases hmi'
  rw [hf] at hfn'; cases hfn'
  have hlen : (df_args df).length = 2 := by
    rcases hcase with ⟨-, hty', -⟩ | ⟨hlen, -⟩
    · rw [hty] at hty'; cases hty'
    · exact hlen
  obtain ⟨e, he, -, hstart, -⟩ := F6EntryF0.oracleFrom6_oracleOf6_F0 hp m "todo" hE
  have hEA := Equiv.Whole.GlueF6General.entryArgcF6_of_partsI hG p m "todo" hp hc hrun.2.1.1
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 p m hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Argc_high p m hp hc))
  obtain ⟨pl, s, -, -, -, -, -, hs, -⟩ := hEA df b0 f fn hdf hf hmi rfl hb0 hlen hty e he _ hstart
  obtain ⟨s1, hi, -, -⟩ := pl_blk hs
  rw [← mainSetupG_argc] at hs
  obtain ⟨e', df', b0', pl', μ0, n', he', hF0, hdf', hl', hc', hx', hRR, hI, h2, h1⟩ :=
    chainStart_R_F6 p m hp hc hrun hcw hmi hf hty hi hs
  have hReach : Equiv.Whole.F6.Reach6 p (F6EntryF0.F0 p) e'.2.2.2.2 := hF0 ▸ hRR.2
  exact ⟨s1, pl, s, μ0, _, hi, hs, ⟨hcw, hp, hrun, hI, h2, h1⟩, hReach⟩

/-- **`ChainCtx` pins the string block**: at a given map, `ChainCtx` holds at no other block than
the one `argv`'s string (id 2) is mapped to; in particular not one above it. -/
theorem chainCtx_sb_unique {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {μ : MemMap}
    {sb sb' : BlockId} (h : ChainCtx p ws m μ sb) (h' : ChainCtx p ws m μ sb') : sb = sb' := by
  obtain ⟨-, -, -, -, ⟨b2, hb2⟩, -⟩ := h
  obtain ⟨-, -, -, -, ⟨b2', hb2'⟩, -⟩ := h'
  rw [hb2] at hb2'
  exact (Prod.mk.inj (Option.some.inj hb2')).1

/-! ## Case 1 -/

/-- **The start call is related**: `CallF6` at
the start call `main(1, pl)` and state `s`, link `.base`, from Vellvm's reached entry of `main`
related to `entryL4` (`R_F6R`, at `mainPosArgc`). This is proved here from `R_F6R`'s `AtBlockF6` at
block 0 of `entryL4`. The entry is Vellvm's (`Entry6 p e`) at the table `F6EntryF0.F0 p`, the table
of `Reach6` (not at every table), and `CallF6` is taken at that entry's table `e.1`
and global environment `e.2.2.2.1.2.2`, the ones `R_F6R` relates at. -/
def StartCallStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (f : FnId) (fn : Func)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pl : Ptr) (μ0 : MemMap) (n : Nat) (s : St),
    Entry6 p e → e.1 = F6EntryF0.F0 p →
    mainIdx m = some f → m.funcs[f]? = some fn → (Equiv.Corr.lower p).m_definitions[f]? = some df →
    GlueF6Step.R_F6R p ws m e.1 e.2.2.2.1.2.2 (Equiv.Whole.F6.oracleOf6 p m "todo") μ0
      (mainPosArgc df b0 e.2.2.2.1 (Z.ofInt 8, some [N.ofNat 1]))
      (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) e.2.2.2.1)
      (GlueF4.entryL4 m (Equiv.Whole.F6.oracleOf6 p m "todo") f fn
        [.int 32 (.val 1), .ptr (.val pl)] s n) →
    CallF6 p ws m e.1 e.2.2.2.1.2.2 (Equiv.Whole.F6.oracleOf6 p m "todo") μ0
      (mainPosArgc df b0 e.2.2.2.1 (Z.ofInt 8, some [N.ofNat 1])) .base
      ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ s

/-- The start's stack `rootStack` is `StackF6`'s bottom (`EnvFrame.start.exit = some .main`), at
every position and link. -/
theorem stackF6_root (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation)
    (genv : rmap dvalue) (o : Orc) (μ : MemMap) (x : VPos) (lk : Link) :
    StackF6 p ws m F genv o μ x lk rootStack :=
  .bottom rfl

/-- **`ChainCtx` at the start**: in the setting `ChainSetting`, a returned set-up gives a map `μ0`
with `ChainCtx` at `initModule`'s block count, and Vellvm's entry related at `μ0`. -/
theorem chainCtx_start {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation} {genv : rmap dvalue} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (hS : ChainSetting p ws m F genv f fn l s1)
    {l' : List Event} {c : CallTarget} {s : St}
    (hs : (mainSetupG m f (argcArgsL "todo")).run (Equiv.Whole.F6.oracleOf6 p m "todo") St.init =
      .ret l' (.ok c, s)) :
    ∃ (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos)
      (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pl : Ptr) (μ0 : MemMap) (n : Nat),
      ChainCtx p ws m μ0 s1.mem.blocks.size ∧ Entry6 p e ∧ e.1 = F6EntryF0.F0 p ∧
      (Equiv.Corr.lower p).m_definitions[f]? = some df ∧
      l' = [] ∧ c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
      e.2.2.2.2 = mainPosArgc df b0 e.2.2.2.1 (Z.ofInt 8, some [N.ofNat 1]) ∧
      GlueF6Step.R_F6R p ws m e.1 e.2.2.2.1.2.2 (Equiv.Whole.F6.oracleOf6 p m "todo") μ0
        e.2.2.2.2
        (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) e.2.2.2.1)
        (GlueF4.entryL4 m (Equiv.Whole.F6.oracleOf6 p m "todo") f fn
          [.int 32 (.val 1), .ptr (.val pl)] s n) := by
  obtain ⟨⟨hp, hc, hrun, hmi, hf, hty, hi⟩, hC, -⟩ := hS
  obtain ⟨e, df, b0, pl, μ0, n, he, hF0, hdf, hl, hc', hx, hR, hI, h2, h1⟩ :=
    chainStart_R_F6 p m hp hc hrun hC hmi hf hty hi hs
  exact ⟨e, df, b0, pl, μ0, n, ⟨hC, hp, hrun, hI, h2, h1⟩, he, hF0, hdf, hl, hc', hx, hR⟩

/-- **Every entry has the same global environment**: `Entry6`'s `PinF4` gives `VPre` of the entry
state, which `GlueF4.vpre_det` makes unique. -/
theorem entry6_genv_eq {p : Equiv.Fragment.Prog}
    {e e' : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e)
    (he' : Entry6 p e') : e.2.2.2.1 = e'.2.2.2.1 :=
  GlueF4.vpre_det he.2.2.2.2.2.1 he'.2.2.2.2.2.1

/-- **Case 1 at the entry's table** (from `StartCallStmt`):
in the setting `ChainSetting` at the table `F6EntryF0.F0 p` and the entry's global environment, the
start configuration `(.call c rootStack, s)` is `ChainF6`-related at `μ0`, `x0 = mainPosArgc`, link
`.base`. `CallF6`'s planned pin (`AtF6R`, with `Reach6 p F x`) needs the entry's table, so these
two facts are premises here; `ChainSetting`'s entry tie supplies them (`chainStart_of_call`). -/
theorem chainStart_at (hCall : StartCallStmt) :
    ∀ p ws m F genv f fn l s1, ChainSetting p ws m F genv f fn l s1 → F = F6EntryF0.F0 p →
      (∃ e, Entry6 p e ∧ genv = e.2.2.2.1.2.2) →
      ∀ (l' : List Event) (c : CallTarget) (s : St),
        (mainSetupG m f (argcArgsL "todo")).run (Equiv.Whole.F6.oracleOf6 p m "todo") St.init =
          .ret l' (.ok c, s) →
        ChainF6 p ws m F genv (Equiv.Whole.F6.oracleOf6 p m "todo") s1.mem.blocks.size
          (.call c rootStack, s) := by
  intro p ws m F genv f fn l s1 hS hF ⟨e', he', hg⟩ l' c s hs
  have hS' := hS
  obtain ⟨⟨-, -, -, hmi, hf, -, -⟩, -, -⟩ := hS'
  obtain ⟨e, df, b0, pl, μ0, n, hCtx, he, hF0, hdf, -, rfl, hx, hR⟩ := chainCtx_start hS hs
  rw [hx] at hR
  have hge : genv = e.2.2.2.1.2.2 := by rw [hg, entry6_genv_eq he' he]
  subst hge
  rw [hF, ← hF0]
  exact ⟨μ0, _, .base, hCtx, hCall p ws m f fn e df b0 pl μ0 n s he hF0 hmi hf hdf hR,
    stackF6_root _ _ _ _ _ _ _ _ _⟩

/-- **Case 1** (`ChainStart`, from `StartCallStmt`): `ChainSetting`'s entry tie
gives `chainStart_at`'s two premises, `F = F6EntryF0.F0 p` and the
entry's global environment. -/
theorem chainStart_of_call (hCall : StartCallStmt) : ChainStart := by
  intro p ws m F genv f fn l s1 hS
  obtain ⟨e, he, hF0, hF, hg⟩ := hS.2.2.2
  exact chainStart_at hCall p ws m F genv f fn l s1 hS (hF.trans hF0) ⟨e, he, hg⟩

end Equiv.Whole.ArgvStrEq
