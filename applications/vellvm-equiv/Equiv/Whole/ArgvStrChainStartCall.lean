import Equiv.Whole.ArgvStrChainStart
import Equiv.Whole.ArgvStrChainCall

/-!
# ChainStep case 1 without a premise (`chainStart`)

`ArgvStrChainStart.chainStart_of_call` gives `ChainStart` from the named Prop `StartCallStmt`:
`CallF6` at the start call `main(1, pl)`, link `.base`. `CallF6`'s `.fn` arm
is a definition (`callF6_fn_intro`): the call's entry checks at the set-up state (`c.site = {}`,
`entryOKr`, `rootsNeeded … = false`, `ArgsOKrP6 … true`, `NorecOK`) and `AtF6R` at the callee's
entry, block `0` with the arguments as registers at `enterSt {} f (fn.attrs.meet {}) s`.

This file proves that call clause from the entry facts directly, so case 1 needs no premise:

- `chainStart_call_gen`: from the entry facts (`Entry6`, `StartsInit6`, `OracleFrom6`,
  `EntryArgcF6 … "todo"`, `TickSetup6Stmt`), a set-up run that returns gives `main(1, pl)` with no
  events and `CallF6 … μ0 x0 .base c s` at the entry's table and global environment. `AtF6R` is
  `ArgvStrChainCall.R_F6_callee_entry6W_at` (the callee entry at explicit witnesses, wild) at
  `@main`'s arguments, with `R_F6_entry_argc`'s argument facts; `GlobalsInv`, `GlobalsLogInv`,
  `LibTable` are `EntryArgcF6`'s and `Reach6` is `Entry6`'s.
- `chainStart_call`: the same at `oracleOf6 p m "todo"` from `InF6`, `CorrP` and `RunHypF6`, with
  `ChainCtx`'s `argv` block facts at the same `μ0` (`chainStart_R_F6`'s argument).
- `chainStart : ChainStart`, premise-free. It supersedes `StartCallStmt` (which stays stated, and
  `chainStart_of_call` with it, for the record).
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
open Equiv.Bridge (PtrMap MemMap TyRel ValRel PtrRel)
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.F6 (Entry6 initAns6 OracleFrom6 VStep6 Req6 Rq6)
open Equiv.Whole.GlueF6 (EntryArgcF6 StartsInit6 TickSetup6Stmt)
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole.GlueF1 (entryV)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4 (ArgsLiveF4 ArgvOnly4 LocalsInLogG)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxHeartbeats 1000000 in
/-- **The start call is `CallF6`-related**, generic in the entry's address agreement `Ad0`: from
the entry facts, a set-up run that returns gives the call `main(1, pl)` with no events, and
`CallF6` at link `.base`, the entry's table `e.1` and global environment, the position
`e.2.2.2.2` (`= mainPosArgc …`, `@main`'s entry) and the returned state, at the map `μ0` of
`EntryArgcF6` (whose `MemF6` and `argv` pointer relation are also returned). -/
theorem chainStart_call_gen {Ad0 : PtrMap → Mem → Prop}
    (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (hp : Equiv.Fragment.InF6 p)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hAd0 : ∀ ι mem, Ad0 ι mem → RelF6.AddrAgreeNoArgv ι mem)
    (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (he : Entry6 p e) (o : Orc)
    (hstart : StartsInit6 m e.2.2.2.1 o)
    (hOF : OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 o e.2.2.2.2 (initAns6 m e.2.2.2.1).length)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f)
    (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hpa : fn.paramAttrs.all (· == {}) = true)
    (hEnt : EntryArgcF6 p m "todo" (Ad := Ad0)) (hTick : TickSetup6Stmt)
    {l : List Event} {c : CallTarget} {s : St}
    (hs : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    ∃ (pl : Ptr) (μ0 : MemMap),
      l = [] ∧ c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
      RelF6.MemF6 μ0 e.2.2.2.1.1 s.mem false Ad0 ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      CallF6 p ws m e.1 e.2.2.2.1.2.2 o μ0 e.2.2.2.2 .base c s := by
  letI : Who := Who.main
  have hReach : Equiv.Whole.F6.Reach6 p e.1 e.2.2.2.2 :=
    ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, he.1, he.2.1, .refl _, he.2.2.1, he.2.2.2.1,
      he.2.2.2.2.1, he.2.2.2.2.2⟩
  obtain ⟨F, fv, pa, s0, x0⟩ := e
  obtain ⟨pl, s1, μ0, hx0, -, -, -, hs1, hFT, -, -, -, ha1, hac1, hm1, hkind, hlive, -,
    hM, hAF, hNS, hNH, hPG, hpad, hpr, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt df b0 f fn hdf hf hmi rfl hb0 hlen hty _ he o hstart
  simp only at hx0 hOF hFT hLT hGI hGL hLogI hMLG hCG hMP hUO hM hReach ⊢
  have hT1 := hTick m f fn hmi hf hty "todo" s0 o s1 [] _ hs1
  rw [mainSetupG_argc, hs1] at hs
  cases hs
  rw [← hT1] at hOF
  subst hx0
  -- `R_F6_entry_argc`'s argument facts at `pv = (8, some [1])`
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  have hA : ArgsRel μ0.ι (mainArgs (Z.ofInt 8, some [N.ofNat 1])) fn.ty.params
      [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨rfl, by rw [hty]; rfl, ?_⟩
    intro j x v t hx hv ht
    rw [hty] at hv
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.int 32, Equiv.Whole.RelInit.valRel_argc μ0.ι⟩
    | 1, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.ptr, .ptr _ _ hpr⟩
    | n+2, _, hv, _ => simp at hv
  have hWP : ∀ (j : Nat) (a : dtyp × dvalue) (w : Val),
      (mainArgs (Z.ofInt 8, some [N.ofNat 1]))[j]? = some a →
      [Val.int 32 (.val 1), .ptr (.val pl)][j]? = some w → WildPairsF6.WildPairV a.2 w := by
    intro j a w ha hw
    match j, ha, hw with
    | 0, ha, hw =>
      simp [mainArgs] at ha hw
      subst ha hw
      simp [WildPairsF6.WildPairV]
    | 1, ha, hw =>
      simp [mainArgs] at ha hw
      subst ha hw
      simp [WildPairsF6.WildPairV, WildPairsF6.WildPair]
    | n+2, _, hw => simp at hw
  have hgl : ∃ b r k, μ0.ι.blockOf (N.ofNat 1) = some (b, r) ∧ s.mem.meta? b = some k ∧
      k.kind = .global ∧ k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ0.pad b o = false := by
    cases hpr with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hm1
      obtain ⟨hl, hh⟩ := hlive k hk
      exact ⟨b, base, k, hb, hk, hkind k hk, hl, hh, hpad⟩
  have hAL : ArgsLiveF4 μ0 (mainPosArgc df b0 s0 (Z.ofInt 8, some [N.ofNat 1])) s.mem
      (mainArgs (Z.ofInt 8, some [N.ofNat 1])) [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨fun x hx p hp => ?_, fun w hw => ?_, fun x hx aid' ha => ?_⟩
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvPtrs] at hp
      · simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp; exact Or.inl ⟨_, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvAids] at ha
      · simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha
        obtain ⟨b, r, k, hb, hk, hg, hl, hh, hp⟩ := hgl
        exact ⟨fun _ => ⟨b, r, k, hb, hk, hl, hh, hp⟩, Or.inl ⟨b, r, k, hb, hk, Or.inl hg⟩⟩
  obtain ⟨y0, y1, hxs⟩ : ∃ y0 y1, df_args df = [y0, y1] := by
    match h : df_args df, hlen with
    | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
  have hex : Equiv.Corr.argvOf df = some y1 := by
    simp [Equiv.Corr.argvOf, hxs, hn, Equiv.Fragment.isMain]; decide +kernel
  have hAO : ArgvOnly4 μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 (Z.ofInt 8, some [N.ofNat 1]))
      s.mem := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [RelF3.dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  have hLG : LocalsInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 (Z.ofInt 8, some [N.ofNat 1]))
      (Equiv.Corr.argvOf df) := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [RelF3.dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  have hfa : Equiv.Corr.inertAttrsL fn.attrs = true :=
    EntryF1.attrs_inert hC (RelF6EntryProof.lower_attrs_inert_F6 p hp) fn (Array.mem_of_getElem? hf)
  -- the callee entry at explicit witnesses, wild
  obtain ⟨n, w, hw, hH, hSeg, hAt⟩ := R_F6_callee_entry6W_at (Ad := RelF6.AddrAgreeNoArgv)
    (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 hC hFT hf hdf hb0 _ hret _ _ hA hWP s0 rfl s
    (fun x hx => by rw [ha1] at hx; exact absurd hx List.not_mem_nil)
    (RelF6.MemF6.mapAd hM hAd0).weaken hfa hAF _ rfl rfl (fun _ _ h => by cases h)
    (CallRetWildF6.ArgsLiveW.weaken (CallArgsF6.ArgsLiveF6.of_F4 hAL))
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hpadF hLG hMLG hCG hUO
    (RelF6.actsF6_nil hac1) hBK hMP.weaken (Rq := Rq6) hOF
  refine ⟨pl, μ0, rfl, rfl, hM, hpr, ?_⟩
  refine callF6_fn_intro (g := f) (fng := fn) (cv := entryV df b0 (DTYPE_Base (DTYPE_I 32))
      (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0)
    (cl := GlueF4.entryL4 m o f fn [.int 32 (.val 1), .ptr (.val pl)] s n)
    rfl rfl hf ?_ (RelF3.rootsNeeded_F3 fn _ hfa hpa) ?_ (NorecOK.of_not_mem (by simp [ha1]))
    trivial rfl ⟨hSeg, df, w, hH, hGI, hLogI, hLT, hAt,
      by simpa [enterSt, StG.setMem, StG.setActive, StG.setActs] using
        Equiv.Whole.RelF4.os_of_run (Equiv.Whole.RelF6EntryProof.keepsOs_mainSetupL _ _ _) hs1 rfl,
      hReach⟩
  · simp [entryOKr, FnAttrs.unchecked, Equiv.Corr.inertAttrsL.meet_speculatable hfa, hty]
  · refine CallDefWildF6.argsOKrP6_aggPW hpa (fun v hv => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact .inl (.inl (.inl (.inl ⟨32, _, rfl⟩)))
    · exact .inl (.inl (.inl (.inr ⟨pl, rfl, hm1⟩)))

open Equiv.Whole.GlueF6GeneralAssembly in
open Equiv.Whole.ArgvStrAccInstReached (AdHigh ext6Argc_high pl_blk) in
set_option maxHeartbeats 1000000 in
/-- **The start call at `oracleOf6`**, from `ChainSetting`'s components (`InF6`, `CorrP`, `RunHypF6`,
`CorrWith`, `mainIdx`, `fn` and `fn.ty`) and the two returned runs: at an entry `e` of
`p`'s run at the table `F6EntryF0.F0 p`, a returned `"todo"` set-up gives a map `μ0` with
`ChainCtx` at `initModule`'s block count and `CallF6` at link `.base`, `@main`'s entry position
`e.2.2.2.2` and the returned call and state. The memory agreement is taken at `AdHigh`
(`ext6Argc_high`) and mapped to `AddrAgreeNoArgv`, as in `chainStart_R_F6`, whose `argv` block
argument is repeated here at the same `μ0`. -/
theorem chainStart_call (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (hrun : Equiv.Whole.F6.RunHypF6 p) {ws : List FnWit}
    (hcw : CorrWith ws (Equiv.Corr.lower p) m) {f : FnId} {fn : Func}
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) {l0 : List Event} {s1 : St}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run (Equiv.Whole.F6.oracleOf6 p m "todo")
      St.init = .ret l0 (.ok (), s1))
    {l : List Event} {c : CallTarget} {s : St}
    (hs : (mainSetupG m f (argcArgsL "todo")).run (Equiv.Whole.F6.oracleOf6 p m "todo") St.init =
      .ret l (.ok c, s)) :
    ∃ (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (μ0 : MemMap),
      Entry6 p e ∧ e.1 = F6EntryF0.F0 p ∧ ChainCtx p ws m μ0 s1.mem.blocks.size ∧
      CallF6 p ws m e.1 e.2.2.2.1.2.2 (Equiv.Whole.F6.oracleOf6 p m "todo") μ0 e.2.2.2.2 .base c s := by
  letI : Who := Who.main
  let hG := partsN lRet6_leaf
  obtain ⟨hE, df, f', fn', hdf, -, -, hn, -, -, -, -, hmi', hfn', -, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.EntryF6Ptr.entryOf_scopedP hG.vEntry p m trivial hp hc hrun.2.1
  rw [hmi] at hmi'; cases hmi'
  rw [hf] at hfn'; cases hfn'
  obtain ⟨hlen, hpa⟩ : (df_args df).length = 2 ∧ fn.paramAttrs.all (· == {}) = true := by
    rcases hcase with ⟨-, hty', -⟩ | ⟨hlen, -, hpa, -⟩
    · rw [hty] at hty'; cases hty'
    · exact ⟨hlen, hpa⟩
  obtain ⟨e, he, hF0, hstart, hOF⟩ := F6EntryF0.oracleFrom6_oracleOf6_F0 hp m "todo" hE
  have hEA := Equiv.Whole.GlueF6General.entryArgcF6_of_partsI hG p m "todo" hp hc hrun.2.1.1
    (Equiv.Whole.MemPtrsEntry6Init.memF6InitArgc_of_ext6 p m hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) (ext6Argc_high p m hp hc))
  obtain ⟨pl, μ0, hl, hc', hM, hpr, hCall⟩ := chainStart_call_gen (Ad0 := AdHigh) p ws m hp hcw
    (fun _ _ h => h.1) e he _ hstart hOF df b0 f fn hdf hmi hf hb0 hn hlen hty hpa hEA
    Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt hs
  -- the `argv` blocks at `μ0` (`chainStart_R_F6`'s argument)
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
  exact ⟨e, μ0, he, hF0, ⟨hcw, hp, hrun, hI, ⟨r2, hb2⟩, ⟨r1, h1⟩⟩, hCall⟩

/-- **Case 1, premise-free** (`ChainStart`): in the setting `ChainSetting`, the start configuration
`(.call c rootStack, s)` after the `"todo"` set-up is `ChainF6`-related at `μ0`, `@main`'s entry
position and link `.base`: `ChainCtx` and `CallF6` by `chainStart_call`, at the entry `e` it
chooses; `ChainSetting`'s entry tie gives `F = e.1` (both are `F6EntryF0.F0 p`) and its global
environment (`entry6_genv_eq`); the stack is `StackF6.bottom` (`stackF6_root`). This supersedes
`StartCallStmt` / `chainStart_of_call`. -/
theorem chainStart : ChainStart := by
  intro p ws m F genv f fn l s1 hS l' c s hs
  obtain ⟨⟨hp, hc, hrun, hmi, hf, hty, hi⟩, hC, -, e', he', hF0', hF, hg⟩ := hS
  obtain ⟨e, μ0, he, hF0, hCtx, hCall⟩ := chainStart_call p m hp hc hrun hC hmi hf hty hi hs
  have hge : genv = e.2.2.2.1.2.2 := by rw [hg, entry6_genv_eq he' he]
  have hFe : F = e.1 := by rw [hF, hF0', hF0]
  subst hge hFe
  exact ⟨μ0, _, .base, hCtx, hCall, stackF6_root _ _ _ _ _ _ _ _ _⟩

open Equiv.Whole.GlueF6GeneralAssembly in
/-- **`ChainSetting` is inhabited at every `StrCtx`** (with `CorrWith`): the entry tie is the chosen
entry at `F6EntryF0.F0 p` (`F0_entry`, from `entryOf_scopedP`'s `Entry6`), and `FunTable` is its
`PinF4`'s. So `ChainStart`'s and `ChainStepIn`'s setting premise is no stronger than `StrCtx`. -/
theorem chainSetting_of_strCtx {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {f : FnId}
    {fn : Func} {l : List Event} {s1 : St} (hS : StrCtx p m f fn l s1)
    (hcw : CorrWith ws (Equiv.Corr.lower p) m) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation)
      (genv : rmap dvalue), ChainSetting p ws m F genv f fn l s1 := by
  obtain ⟨hp, hc, hrun, -⟩ := id hS
  obtain ⟨hE, -⟩ := Equiv.Whole.EntryF6Ptr.entryOf_scopedP (partsN lRet6_leaf).vEntry p m trivial hp hc
    hrun.2.1
  obtain ⟨e, he, hF0⟩ := F6EntryF0.F0_entry hE
  exact ⟨e.1, e.2.2.2.1.2.2, hS, hcw, he.2.2.2.2.2.2.1, e, he, hF0, rfl, rfl⟩

end Equiv.Whole.ArgvStrEq
