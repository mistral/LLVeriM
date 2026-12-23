import Equiv.Whole.StartLinkRoomUStartB

/-!
# Shape B's entry facts from the set-up

`startFactsB4 : StartFactsB4`: `ReachPinLock.reach4_entryLock`'s `i32 main(i32, ptr)`
branch at the oracle `oU`. `GlueF4.entry_main_argc_F4` at `oU` gives the set-up run, so the given
`mainSetupL` run is it (determinism: `l = []`, `c = main(1, pl)`, `s = s1`). `vpre_det`, the
definitions' distinct names, and `alloca_ok`/`store_ok` identify `ChainSetting4`'s entry with
`mainPosArgc df b0 s0 pa`; then `memInLogG_entry_argcL`, `blockSane4_entry_argc`,
`frag_of_mainSetupL`, `noHeap_mainSetupL_run` and `os_of_run` give the remaining facts.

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
open Equiv.Whole.GlueF3 (mainPosArgc)
open Equiv.Whole (mainIdx)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`StartFactsB4`, proved** (module docstring). -/
theorem startFactsB4 : StartFactsB4 := by
  intro p ws m lm file f args o F genv hSet oU _ fn l c s hmi hf hty hargv hr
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
  have hlen : (df_args df).length = 2 := by
    rcases hcase with ⟨-, hty', -⟩ | ⟨hlen, -⟩
    · rw [hty] at hty'; cases hty'
    · exact hlen
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  have hfile : Equiv.Whole.FileOk file := by
    subst hargv; show "todo".toUTF8.toList.length < 2 ^ 32; decide +kernel
  obtain ⟨F', fv', pa, s0', -, -, -, hVP', -, -, -, -, hpa8, -, -, hpp, pl, s1, hs1,
    -, ha1, hac1, hm1, hkind, hlive, -, hAF, hNS, μ0, hM, hPG, hpad, hpr, hGI, hGL, hpadF, hLogI,
    hCG⟩ :=
    Equiv.Whole.GlueF4.entry_main_argc_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn file
      hfile hargv hmi hf hty hk oU
  -- the set-up at `oU` is `entry_main_argc_F4`'s `mainSetupL` run
  have hls : l = [] ∧ c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧ s = s1 := by
    have h := hr.symm.trans hs1
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    exact h
  obtain ⟨rfl, rfl, rfl⟩ := hls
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
  rw [combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen])] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans (alloca_ok _))
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hsto.symm.trans (store_ok _ _))
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  have hM4 := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hMLG : Equiv.Whole.GlueF4.MemInLogG (Equiv.Corr.lower p) (mainPosArgc df b0 s0 pa) :=
    Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM4 hba hVP
      (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM4 hba hVP hd) f file hargv oU pl s hs1 df b0 pa
  have hos : s.os.started = false :=
    Equiv.Whole.RelF4.os_of_run (by
      unfold Equiv.Sim.L.mainSetupL Equiv.Sim.L.argvSetupL
      keepsOs
      exact keepsOs_initModule m : FVM.Fixes StG.os (Equiv.Sim.L.mainSetupL m f file : M CallTarget))
      hs1 rfl
  have hNFG : Equiv.Whole.GlueF4.NoFragG s := by
    subst hargv
    obtain ⟨hfr, hgl⟩ := Equiv.Whole.NoFrag4Call.frag_of_mainSetupL hM4 hs1
    intro b o' q' j as hf g pg hpg hb
    have h2 := hgl g pg hpg
    rw [hb, hfr b o' q' j as hf] at h2
    exact Nat.lt_irrefl _ h2
  have hR4 : Equiv.Whole.GlueF4.Reach4 p F (mainPosArgc df b0 s0 pa) := by
    subst hx0
    exact ⟨fv, mainArgs pa, s0, _, ht, he', .refl _, hEP, hGP, hAP, hPin⟩
  exact ⟨df, b0, s0, pa, pl, μ0, hdf, hb0, hlen, hn, rfl, hg, hFT, hLT, ha1, hac1, hAF, hos, hm1,
    hkind, hlive, hpp, hM, hNS, Equiv.Ops.noHeap_mainSetupL_run m hs1, hPG, hpad, hpr, hGI, hGL,
    hLogI, hMLG, hCG, hNFG, Equiv.Whole.BlockSane4Entry.blockSane4_entry_argc hp hc hargv hs1 μ0,
    hpadF, hR4⟩

/-- **Shape B's start call, closed**: `startFactsB4` then `callB4OfFacts`. -/
theorem startCallB4 : StartCallB4 := startCallB4_of_parts startFactsB4 callB4OfFacts

end Equiv.Whole.StartLinkRoomUChain
