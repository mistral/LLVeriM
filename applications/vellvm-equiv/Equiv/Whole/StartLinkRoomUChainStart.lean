import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.ReachPinLock

/-!
# case 1 of `ChainF4` (`ChainStart4`), split

`ChainStart4` (StartLinkRoomUChain.lean:305) splits into three named pieces and an assembly:

* `StartSetup4` (L side): the unlinked set-up at any oracle `oU`, inverted
  by `main`'s shape. Shape A (`i32 main()`): `initModule` returns the state and the call is
  `main()`. Shape B (`i32 main(i32, ptr)`): the file is `"todo"` (`ArgcFileOk`) and the run is
  `mainSetupL`'s (`unlinkedSetupA`/`args_of_tyB`).
* `StartCallA4` (shape A): `CallF4c` at link `.base` for the call `main()` after
  `initModule`'s run at `oU`. Route: `GlueF4.entry_main0_F4` at `oU` (determinism gives its `s1 = s`),
  `vpre_det` and `va_ok` to identify `ChainSetting4`'s `Reach4` entry with it (as
  `ReachPinLock.reach4_entryLock`), `RelF4.R_F4_main_entry0_at` for `AtF4R`, and the call checks.
* `StartCallB4` (shape B): `CallF4c` at link `.base` for the call
  returned by `mainSetupL`'s run at `oU`. Route: `GlueF4.entry_main_argc_F4` at `oU` (determinism
  gives `c = main(1, pl)`, `s1 = s`), the same identification, `RelF4.R_F4_callee_entry_at` with
  `pinF4_entry_argc`'s argument facts, and the call checks (`ArgvStrChainStartCall.chainStart_call_gen`).
* `chainStart4_of_parts`: the assembly (`ChainCtx4` from the setting, link `.base`, the stack's
  bottom `EnvFrame.start`).

The pieces' premises are `ChainStart4`'s (no new hypothesis).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole (ReachL mainSetupG mainIdx)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The unlinked set-up, inverted by `main`'s shape**. -/
def StartSetup4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (l : List Event) (c : CallTarget) (s : St),
      (mainSetupG m f args).run oU St.init = .ret l (.ok c, s) →
      ∃ fn : Func, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧
        ((fn.ty = ⟨[], .int 32, false⟩ ∧ c = ⟨.fn f, [], [], {}⟩ ∧
            (haveI : Who := Who.main; (initModule m : M Unit)).run oU { mem := Mem.empty } =
              .ret l (.ok (), s)) ∨
          (fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧ file = "todo" ∧
            (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run oU St.init = .ret l (.ok c, s)))

/-- **Shape A's start call is `CallF4c`-related**. -/
def StartCallA4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (fn : Func) (l : List Event) (s : St), mainIdx m = some f → m.funcs[f]? = some fn →
      fn.ty = ⟨[], .int 32, false⟩ →
      (haveI : Who := Who.main; (initModule m : M Unit)).run oU { mem := Mem.empty } =
        .ret l (.ok (), s) →
      ∃ (μ : MemMap) (x : VPos), CallF4c p ws m F genv oU μ x .base ⟨.fn f, [], [], {}⟩ s

/-! ### Shape A, split: the entry facts, then the call

`StartCallA4` = `startFactsA4` then `CallA4OfFacts`; `startCallA4_of_parts`. -/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr

/-- **Shape A's entry facts at the set-up state `s`**: Vellvm's `@main()` entry (`df`, `b0`, the
entry state `s0` with `genv = s0.2.2`, the varargs push `σ2`/`va`/`f'`) and a map `μ0`, with exactly
`RelF4.R_F4_main_entry0_at`'s premises at `F`, `s0`, `σ2`, `va`, `f'`, `s`, `μ0` (those not read
from `ChainSetting4`), and `Reach4` at the entry position `mainPos0 df b0 s0 σ2 va`. -/
def EntryFactsA4 (p : Equiv.Fragment.Prog) (m : Module) (F : FTab) (genv : rmap dvalue) (f : FnId)
    (s : St) : Prop :=
  ∃ (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (σ2 : state) (va : ptr)
    (f' : Vellvm.Semantics.Implementations.Memory.Frame) (μ0 : MemMap),
    (Equiv.Corr.lower p).m_definitions[f]? = some df ∧
    RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0 ∧ df_args df = [] ∧
    genv = s0.2.2 ∧ Equiv.Whole.GlueF1.FunTable (Equiv.Corr.lower p) F s0.2.2 ∧
    Equiv.Whole.GlueF4.LibTable (Equiv.Corr.lower p) F s0.2.2 ∧
    σ2.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' ∧
    Equiv.Ops.MemF3 μ0 σ2 s.mem.pushFrame ∧ Equiv.Whole.GlueF3.PadG μ0 s.mem ∧
    Equiv.Whole.GlueF4.GlobalsInv μ0 (Equiv.Corr.lower p) s0.2.2 s ∧
    Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s ∧
    Equiv.Whole.GlueF4.GlobalsLogInv μ0 (Equiv.Corr.lower p) s0.2.2 s.mem ∧
    Equiv.Whole.GlueF4.MemInLogG (Equiv.Corr.lower p) (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va) ∧
    Equiv.Whole.GlueF4.ConstGlobals μ0 (Equiv.Corr.lower p) s0.2.2 s.mem ∧
    Equiv.Sim.BlockSane4.BlockSane4 μ0 s.mem ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
    s.active = [] ∧ s.acts = [] ∧ s.accessFree = true ∧ s.os.started = false ∧
    Equiv.Ops.MemInvInitMain.NoStack s.mem ∧ Equiv.Ops.NoHeap s.mem ∧ Equiv.Whole.GlueF4.NoFragG s ∧
    Equiv.Whole.GlueF4.Reach4 p F (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va)

/-- **Shape A's entry facts from the set-up**: `ChainSetting4`'s `Reach4` entry is
`GlueF4.entry_main0_F4`'s at `oU` (`vpre_det`, the definitions' distinct names, `va_ok`, as in
`ReachPinLock.reach4_entryLock`), and `initModule`'s run at `oU` is its `s1`. -/
def StartFactsA4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (fn : Func) (l : List Event) (s : St), mainIdx m = some f → m.funcs[f]? = some fn →
      fn.ty = ⟨[], .int 32, false⟩ →
      (haveI : Who := Who.main; (initModule m : M Unit)).run oU { mem := Mem.empty } =
        .ret l (.ok (), s) →
      EntryFactsA4 p m F genv f s

/-- **Shape A's call from the entry facts**: `CallF4c`'s `.fn` arm at `main()`: the call
checks (`entryOKr`, `rootsNeeded`, `ArgsOKrP` at no argument, `NorecOK` from `s.active = []`) and
`AtF4R` at block 0 by `RelF4.R_F4_main_entry0_atBlock` (with `R_F4_main_entry0_at`'s glue), `Reach4`
from the facts. -/
def CallA4OfFacts : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc) (fn : Func) (s : St), mainIdx m = some f → m.funcs[f]? = some fn →
      fn.ty = ⟨[], .int 32, false⟩ → EntryFactsA4 p m F genv f s →
      ∃ (μ : MemMap) (x : VPos), CallF4c p ws m F genv oU μ x .base ⟨.fn f, [], [], {}⟩ s

theorem startCallA4_of_parts (h1 : StartFactsA4) (h2 : CallA4OfFacts) : StartCallA4 :=
  fun p ws m lm file f args o F genv hS oU hL fn l s hmi hf hty hi =>
    h2 p ws m lm file f args o F genv hS oU fn s hmi hf hty
      (h1 p ws m lm file f args o F genv hS oU hL fn l s hmi hf hty hi)

open Vellvm.Semantics.Implementations.Memory in
/-- **`StartFactsA4`, proved**: `ReachPinLock.reach4_entryLock`'s `i32 main()` branch at
`oU`, with `ChainSetting4`'s entry identified with `GlueF4.entry_main0_F4`'s. -/
theorem startFactsA4 : StartFactsA4 := by
  intro p ws m lm file f args o F genv hSet oU _ fn l s hmi hf hty hi
  letI : Who := Who.main
  obtain ⟨hH, -, -, fv, a, s0, x0, ht, he, hEP, hGP, hAP, hPin, hg⟩ := hSet
  have hPin' := hPin
  obtain ⟨hVP, hFT, hLT, ha⟩ := hPin'
  have he' := he
  have hp := hH.inF4
  have hc := hH.corr
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, f', fn', hdf, hmain, hnd, hn, hba, -, -, -, -, hmi', hfn', hk, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.entry_of_F4 p m hp hc hd
  rw [hmi] at hmi'; cases hmi'
  rw [hf] at hfn'; cases hfn'
  have hargs : df_args df = [] := by
    rcases hcase with ⟨hargs, -, -⟩ | ⟨-, hty', -⟩
    · exact hargs
    · rw [hty] at hty'; cases hty'
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  obtain ⟨F', fv', pa, s0', -, -, -, hVP', -, -, -, -, hpa8, -, -, s1, hi1, -, ha1, hac1, hAF, hNS,
    hmemE⟩ :=
    Equiv.Whole.GlueF4.entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn hmi hf hty
      hk oU
  -- the set-up at `oU` is `entry_main0_F4`'s `initModule` run
  have hls : l = [] ∧ s = s1 := by
    have h := hi.symm.trans hi1
    simp only [T.ret.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, h.2.2⟩
  obtain ⟨rfl, rfl⟩ := hls
  have hs0 := Equiv.Whole.GlueF4.vpre_det hVP hVP'
  subst hs0
  have hapa : a = mainArgs pa := by rw [ha, hpa8]
  subst hapa
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', -, hb0', hcomb, hal, hsto, hx0⟩ := he
  have hdd : df = df' :=
    (Equiv.Whole.RunHypF3.nodup_map_inj (Equiv.Whole.ReachPinLock.defs_nodup hnd) hmain' hmain
      (hn'.trans hn.symm)).symm
  subst hdd
  rw [hb0] at hb0'; cases hb0'
  have hcomb' : combine_lists_varargs (df_args df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
  rw [hcomb'] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  obtain ⟨σ1', va', hal', σ2', hst', f'', hf''⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans hal')
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hsto.symm.trans hst')
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨μ0, hM, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmemE σ1 σ2 va hal' hst'
  have hMLG : Equiv.Whole.GlueF4.MemInLogG (Equiv.Corr.lower p)
      (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va) := by
    have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
    exact Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM4 hba hVP
      (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hd) oU s hi1 mainVaT 1 none
      (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal') _
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst') df b0 va
  have hR4 : Equiv.Whole.GlueF4.Reach4 p F (Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va) := by
    subst hx0
    exact ⟨fv, mainArgs pa, s0, _, ht, he', .refl _, hEP, hGP, hAP, hPin⟩
  exact ⟨df, b0, s0, σ2, va, f'', μ0, hdf, hb0, hargs, hg, hFT, hLT, hf'', hM, hPG, hGI, hGL, hLogI,
    hMLG, hCG, Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi1 μ0, hpadF, ha1, hac1,
    hAF, by rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi1]; rfl, hNS,
    (Equiv.Ops.noHeap_initModule_run m hi1).2,
    fun b o' q' j as hb => absurd hb (Equiv.Whole.NoFrag4Call.noFrag_of_initModule
      (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc) hi1 b o' q' j as), hR4⟩

/-- **Shape B's start call is `CallF4c`-related**. -/
def StartCallB4 : Prop :=
  ∀ p ws m lm file f args o F genv, ChainSetting4 p ws m lm file f args o F genv →
    ∀ (oU : Orc), LibOk m file oU →
    ∀ (fn : Func) (l : List Event) (c : CallTarget) (s : St), mainIdx m = some f →
      m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ → file = "todo" →
      (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run oU St.init = .ret l (.ok c, s) →
      ∃ (μ : MemMap) (x : VPos), CallF4c p ws m F genv oU μ x .base c s

/-- **The bottom of the stack**: `rootStack` is `StackF4`'s bottom (`EnvFrame.start` has an exit). -/
theorem stackF4_root (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (lk : Equiv.Whole.ArgvStrEq.Link) :
    StackF4 p ws m F genv o μ x lk rootStack :=
  .bottom rfl

/-- **Case 1 from its pieces** (the assembly). -/
theorem chainStart4_of_parts (hS : StartSetup4) (hA : StartCallA4) (hB : StartCallB4) :
    ChainStart4 := by
  intro p ws m lm file f args o F genv hSet oU hL l c s hs
  have hCtx : ChainCtx4 p ws m := ⟨hSet.2.2.1, hSet.1.inF4, hSet.1.run⟩
  obtain ⟨fn, hmi, hf, ⟨hty, rfl, hi⟩ | ⟨hty, hfile, hr⟩⟩ :=
    hS p ws m lm file f args o F genv hSet oU hL l c s hs
  · obtain ⟨μ, x, hC⟩ := hA p ws m lm file f args o F genv hSet oU hL fn l s hmi hf hty hi
    exact ⟨μ, x, .base, hCtx, hC, stackF4_root p ws m F genv oU μ x .base⟩
  · obtain ⟨μ, x, hC⟩ := hB p ws m lm file f args o F genv hSet oU hL fn l c s hmi hf hty hfile hr
    exact ⟨μ, x, .base, hCtx, hC, stackF4_root p ws m F genv oU μ x .base⟩

end Equiv.Whole.StartLinkRoomUChain
