import Equiv.Whole.StartLinkRoomUChainStart
import Equiv.Whole.LibOkExactF4Entry
import Equiv.Whole.ReachPinLock

/-!
# Shape B's start call from its entry facts

`StartCallB4` (StartLinkRoomUChainStart) splits as shape A does: `StartFactsB4` (the
set-up at `oU` gives the argc entry's facts `EntryFactsB4`) then `CallB4OfFacts`;
`startCallB4_of_parts` composes them. `callB4OfFacts` proves `CallB4OfFacts`: from the facts at the
set-up state `s`, `CallF4c`'s `.fn` arm at `main(i32 1, ptr pl)`:

* `AtF4R` at block 0 by `RelF4.R_F4_callee_entry_at`, with the argument facts of
  `LibOkExactF4Entry.pinF4_entry_argc` (`ArgsRel`, `ArgsLiveF4`, `ArgvOnly4`, `LocalsInLogG`,
  `NoFrag4`); `SegAt` from its `R_F4`; `Reach4` from the facts;
* the call checks as in `ArgvStrEq.chainStart_call_gen`: `entryOKr` (inert attributes), `rootsNeeded`
  (`RelF3.rootsNeeded_F3`), `ArgsOKrP` (`RelF3.argsOKrP_aggP`), `NorecOK` (`s.active = []`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (MemMap TyRel PtrRel)
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4 (ArgsLiveF4 ArgvOnly4 LocalsInLogG)
open Equiv.Whole (mainIdx)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Shape B's entry facts at the set-up state `s`** (the `EntryFactsA4` of `i32 main(i32, ptr)`):
Vellvm's `@main` entry (`df`, `b0`, the entry state `s0` with `genv = s0.2.2`, `argv`'s pointer `pv`),
LLVM2Lean's call `c = main(1, pl)` and a map `μ0`, with exactly the premises of
`LibOkExactF4Entry.pinF4_entry_argc` at `F`, `s0`, `pv`, `pl`, `s`, `μ0` that `R_F4_callee_entry_at`
reads (those not in `ChainSetting4`), and `Reach4` at the entry position `mainPosArgc df b0 s0 pv`. -/
def EntryFactsB4 (p : Equiv.Fragment.Prog) (m : Module) (F : FTab) (genv : rmap dvalue) (f : FnId)
    (c : CallTarget) (s : St) : Prop :=
  ∃ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (pv : ptr) (pl : Ptr)
    (μ0 : MemMap),
    (Equiv.Corr.lower p).m_definitions[f]? = some df ∧
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 ∧
    (df_args df).length = 2 ∧ dc_name (df_prototype df) = Name (string.ofString "main") ∧
    c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧
    genv = s0.2.2 ∧ Equiv.Whole.GlueF1.FunTable (Equiv.Corr.lower p) F s0.2.2 ∧
    Equiv.Whole.GlueF4.LibTable (Equiv.Corr.lower p) F s0.2.2 ∧
    s.active = [] ∧ s.acts = [] ∧ s.accessFree = true ∧ s.os.started = false ∧
    (s.mem.meta? pl.blk).isSome = true ∧
    (∀ k, s.mem.meta? pl.blk = some k → k.kind = .global) ∧
    (∀ k, s.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
    (∃ a aid, pv = (a, some [aid])) ∧
    Equiv.Ops.MemF3 μ0 s0.1 s.mem ∧ Equiv.Ops.MemInvInitMain.NoStack s.mem ∧ Equiv.Ops.NoHeap s.mem ∧
    Equiv.Whole.GlueF3.PadG μ0 s.mem ∧ (∀ o, μ0.pad pl.blk o = false) ∧ PtrRel μ0.ι pv (.val pl) ∧
    Equiv.Whole.GlueF4.GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s ∧
    Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s ∧
    Equiv.Whole.GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s.mem ∧
    Equiv.Whole.GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv) ∧
    Equiv.Whole.GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s.mem ∧
    Equiv.Whole.GlueF4.NoFragG s ∧ Equiv.Sim.BlockSane4.BlockSane4 μ0 s.mem ∧
    μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    Equiv.Whole.GlueF4.Reach4 p F (mainPosArgc df b0 s0 pv)

/-- **Shape B's entry facts from the set-up**: `ChainSetting4`'s `Reach4` entry is
`GlueF4.entry_main_argc_F4`'s at `oU` (`vpre_det`, the definitions' distinct names, `alloca_ok`/
`store_ok`, as in `ReachPinLock.reach4_entryLock`'s argv branch), and `mainSetupL`'s run at `oU` is its
run (so `c = main(1, pl)` and the state is its `s1`). -/
def StartFactsB4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (fn : Func) (l : List Event) (c : CallTarget) (s : St), mainIdx m = some f →
      m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ → file = "todo" →
      (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run oU St.init = .ret l (.ok c, s) →
      EntryFactsB4 p m F genv f c s

/-- **Shape B's call from the entry facts**: `CallF4c`'s `.fn` arm at `main(1, pl)`. -/
def CallB4OfFacts : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc) (fn : Func) (c : CallTarget) (s : St), mainIdx m = some f →
      m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
      EntryFactsB4 p m F genv f c s →
      ∃ (μ : MemMap) (x : VPos), CallF4c p ws m F genv oU μ x .base c s

theorem startCallB4_of_parts (h1 : StartFactsB4) (h2 : CallB4OfFacts) : StartCallB4 :=
  fun p ws m lm file f args o F genv hS oU hL fn l c s hmi hf hty hfile hr =>
    h2 p ws m lm file f args o F genv hS oU fn c s hmi hf hty
      (h1 p ws m lm file f args o F genv hS oU hL fn l c s hmi hf hty hfile hr)

set_option maxHeartbeats 1000000 in
/-- **Shape B's call from the entry facts** (module docstring). -/
theorem callB4OfFacts : CallB4OfFacts := by
  intro p ws m lm file f args o F genv hSet oU fn c s _hmi hf hty hE
  letI : Who := Who.main
  obtain ⟨df, b0, s0, pv, pl, μ0, hdf, hb0, hlen, hn, rfl, rfl, hT, hLib, hact, hacts, hAF, hos,
    hmeta, hkind, hlive, ⟨a, aid, hpv⟩, hM, hNS, hNH, hPG, hpad, hpr, hG, hGL, hGLog, hMLG, hCG,
    hNFG, hBK, hPd, hR4⟩ := hE
  have hC := hSet.2.2.1
  have hp := hSet.1.inF4
  have hD : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hp
  have hL : Equiv.Corr.InF4aL m :=
    Equiv.Corr.inF4aL_of_corrP hD hp (Equiv.Corr.aggParamsD_of_scalarParamsD hSet.1.sp) hSet.1.corr
  have hfa : Equiv.Corr.inertAttrsL fn.attrs = true := Equiv.Whole.RelF4.inF4L_attrs_a hL hf
  have hpa : fn.paramAttrs.all (· == {}) = true := (Equiv.Whole.RelF4.hM_of_InF4L_a hL f fn hf).1
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  have hA : ArgsRel μ0.ι (mainArgs pv) fn.ty.params [.int 32 (.val 1), .ptr (.val pl)] := by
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
  have hgl : ∃ b r k, μ0.ι.blockOf aid = some (b, r) ∧ s.mem.meta? b = some k ∧ k.kind = .global ∧
      k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ0.pad b o = false := by
    subst hpv
    cases hpr with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hmeta
      obtain ⟨hl, hh⟩ := hlive k hk
      exact ⟨b, base, k, hb, hk, hkind k hk, hl, hh, hpad⟩
  have hAL : ArgsLiveF4 μ0 (mainPosArgc df b0 s0 pv) s.mem (mainArgs pv)
      [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨fun x hx p hp => ?_, fun w hw => ?_, fun x hx aid' ha => ?_⟩
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvPtrs] at hp
      · simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp hpv; exact Or.inl ⟨aid, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [RelF3.dvAids] at ha
      · subst hpv
        simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha
        obtain ⟨b, r, k, hb, hk, hg, hl, hh, hp⟩ := hgl
        exact ⟨fun _ => ⟨b, r, k, hb, hk, hl, hh, hp⟩, Or.inl ⟨b, r, k, hb, hk, Or.inl hg⟩⟩
  obtain ⟨x0, x1, hxs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  have hex : Equiv.Corr.argvOf df = some x1 := by
    simp [Equiv.Corr.argvOf, hxs, hn, Equiv.Fragment.isMain]; decide +kernel
  have hAO : ArgvOnly4 μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) s.mem := by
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
  have hLG : LocalsInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pv) (Equiv.Corr.argvOf df) := by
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
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ0 s (Equiv.Corr.argvOf df)
      (locals (mainPosArgc df b0 s0 pv).st) := by
    refine fun b o q j as hfr => ⟨hNFG b o q j as hfr, fun i v hv hne p hp => ?_⟩
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; cases hp
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  obtain ⟨n, d, w, b, hH, -, hAt, hRF4⟩ :=
    Equiv.Whole.RelF4.R_F4_callee_entry_at (Equiv.Corr.lower p) ws m F s0.2.2 oU μ0 hC hT hf hdf hb0
    _ hret _ _ hA s0 rfl s
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    hfa hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩ hGL hPd hLG hMLG hCG hNF
    (Equiv.Whole.RelF4.actsF4_nil hacts) hBK hos
  refine ⟨μ0, mainPosArgc df b0 s0 pv, rfl, fn, hf, ?_, Equiv.Whole.RelF3.rootsNeeded_F3 fn _ hfa hpa,
    ?_, NorecOK.of_not_mem (by simp [hact]), _, _, trivial, rfl, hRF4.1, d, w, b, hH, hG, hGLog,
    hLib, hAt, by simpa [enterSt, StG.setMem, StG.setActive, StG.setActs] using hos, hR4⟩
  · simp [entryOKr, FnAttrs.unchecked, Equiv.Corr.inertAttrsL.meet_speculatable hfa, hty]
  · refine Equiv.Whole.RelF3.argsOKrP_aggP hpa (fun v hv => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact .inl (.inl (.inl ⟨32, _, rfl⟩))
    · exact .inl (.inl (.inr ⟨pl, rfl, hmeta⟩))

end Equiv.Whole.StartLinkRoomUChain
