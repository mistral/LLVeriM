import Equiv.Whole.EntryF6
import Equiv.Whole.MemF6InitF6
import Equiv.Whole.MemF6InitArgvHigh
import Equiv.Whole.GlueF6Unnamed
import Equiv.Whole.MemPtrsEntryF6

/-!
# `MemF6InitMain0`/`MemF6InitArgc` under `NoPtrGlob6`

`EntryF6.equiv_F6a_noPtrGlob_of_init` takes the entry memory invariant as two named parts,
`hMF0 : ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → MemF6InitMain0 p m` and `hMFA` (the same
for `MemF6InitArgc`). They are `MemF6InitF6.memF6_init_main0_ext`/`memF6_init_argc_ext` at an
`Entry6` witness; each premise comes from the existing entry chain:

| premise / conjunct | from |
|---|---|
| `hM : ModF4` | `EntryF6.modF4_of_F6` (`NoPtrGlob6`) |
| `hba`, `hV`, `hlow`, `hnp`, `hna`, `hnt` | `BaFX.mcfg_ba_F6`, `PinF4`, `EntryF6.globalsLow_of_F6`/`noPadF4_of_F6`/`noAlign_of_F6`/`globalsNoTail_of_F6` |
| `hbad`, `hGP`, `ho` | the parts' own premises (`¬ BadPlaceInit`, `Entry6`'s `GenvPin`, `StartsInit6`) |
| `hpos` | `FactsF6.globals_storeSize_pos_F6` |
| `hini` | `hini_of_modF4`: `ModF4`'s global types are pointer-free (`byteTy`/`memTyD5`), so the initialisers have no pointer leaf |
| `hleaf` | `leafP_mainVa`: `{i32 1, ptr argv}`'s pointer is `argv`'s array |
| `hAH` (argc) | `MemF6InitArgvHigh.argvBlocksHigh_of_run` |
| `UnnamedOk6` | `GlueF6Unnamed.unnamedOk6_initModule`/`unnamedOk6_mainSetupL` at the `_ext` map facts (injective, `GlobalsBlk`, globals-only blocks) |
| `MemPtrsLive6` | main0: `MemPtrsEntryF6.memPtrsLive6_entry_va` (`argv` and the varargs block Vellvm-only, `alloca_aid`); argc: `memPtrsLive6_entry_argc` at `mainPosArgc` (`hA` from `memF6_init_argc_ext`) |

With pointer-leaf globals, only `hM` and `hini` change: `hini` then
comes from `ginit6_leafP`.
-/

namespace Equiv.Whole.EntryF6Init

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Syntax.CFG
open Equiv.Bridge Equiv.Whole.PtrBytesInitF6 Equiv.Whole.MemF6InitF6
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Equiv.Whole.EntryF6
open LLVM2Lean.IR FVM

mutual
/-- `byteTy` types are pointer-free. -/
theorem ptrFreeD_of_byteTy : ∀ dt : dtyp, Equiv.Ops.LayoutMemTy.byteTy dt = true →
    Equiv.Corr.ptrFreeD dt = true
  | .DTYPE_Base b, h => by
    cases b <;> simp_all [Equiv.Ops.LayoutMemTy.byteTy, Equiv.Corr.ptrFreeD]
  | .DTYPE_Struct pk ts, h => by
    cases pk
    · simp only [Equiv.Ops.LayoutMemTy.byteTy] at h
      simp only [Equiv.Corr.ptrFreeD]; exact ptrFreeDL_of_byteTyL ts h
    · simp [Equiv.Ops.LayoutMemTy.byteTy] at h
  | .DTYPE_Array v n t, h => by
    cases v
    · simp only [Equiv.Ops.LayoutMemTy.byteTy] at h
      simp only [Equiv.Corr.ptrFreeD]; exact ptrFreeD_of_byteTy t h
    · simp only [Equiv.Corr.ptrFreeD]
      cases t with
      | DTYPE_Base b => cases b <;> simp_all [Equiv.Ops.LayoutMemTy.byteTy, Equiv.Corr.ptrFreeD]
      | _ => simp [Equiv.Ops.LayoutMemTy.byteTy] at h
theorem ptrFreeDL_of_byteTyL : ∀ ts : List dtyp, Equiv.Ops.LayoutMemTy.byteTyL ts = true →
    Equiv.Corr.ptrFreeDL ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Equiv.Ops.LayoutMemTy.byteTyL, Bool.and_eq_true] at h
    simp only [Equiv.Corr.ptrFreeDL, Bool.and_eq_true]
    exact ⟨ptrFreeD_of_byteTy t h.1, ptrFreeDL_of_byteTyL ts h.2⟩
end


section Vals
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

mutual
/-- **A value related at a pointer-free type has no pointer leaf**, so it has every `LeafP P`
(`ValRel` has no byte-value case). -/
theorem leafP_of_valRel {P : VPtr → Prop} {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue}
    {w : LLVM2Lean.IR.Val}, ValRel ι dt v w → Equiv.Corr.ptrFreeD dt = true → LeafP P v
  | _, _, _, .int _ _, _ => by simp [LeafP, BaseP]
  | _, _, _, .float _, _ => by simp [LeafP, BaseP]
  | _, _, _, .double _, _ => by simp [LeafP, BaseP]
  | _, _, _, .ptr _ _ _, h => by simp [Equiv.Corr.ptrFreeD] at h
  | _, _, _, .none, _ => by simp [LeafP, BaseP]
  | _, _, _, .poison _ _ _, _ => by simp [LeafP, BaseP]
  | _, _, _, .struct _ _ _ _ hf, h => by
    simp only [Equiv.Corr.ptrFreeD] at h
    simp only [LeafP]; exact leafPL_of_fields hf h
  | _, _, _, .arr _ _ _ _ _ _ _ he, h => by
    simp only [Equiv.Corr.ptrFreeD] at h
    simp only [LeafP]; exact leafPL_of_elts he h
  | _, _, _, .vec _ _ _ _ _ _ _ he, h => by
    simp only [Equiv.Corr.ptrFreeD] at h
    simp only [LeafP]; exact leafPL_of_elts he h
theorem leafPL_of_fields {P : VPtr → Prop} {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val}, ValRelFields ι dts vs ws → Equiv.Corr.ptrFreeDL dts = true →
    LeafPL P vs
  | _, _, _, .nil, _ => by simp [LeafPL]
  | _, _, _, .cons hv hr, h => by
    simp only [Equiv.Corr.ptrFreeDL, Bool.and_eq_true] at h
    exact ⟨leafP_of_valRel hv h.1, leafPL_of_fields hr h.2⟩
theorem leafPL_of_elts {P : VPtr → Prop} {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val}, ValRelElts ι dt vs ws → Equiv.Corr.ptrFreeD dt = true →
    LeafPL P vs
  | _, _, _, .nil _, _ => by simp [LeafPL]
  | _, _, _, .cons hv hr, h => ⟨leafP_of_valRel hv h, leafPL_of_elts hr h⟩
end

/-- **`hini` for every `ModF4` module**: `ModF4.ok`'s global types (`byteTy` or `memTyD5`) are
pointer-free, so each initialiser (`MemInvInitF4.global_init`'s `ValRel`) has no pointer leaf. -/
theorem hini_of_modF4 {q : mcfg dtyp} {m : Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (P : VPtr → Prop) : ∀ g ∈ q.m_globals, LeafP P (Equiv.Ops.GInitF4.iniOf g).1 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have hlen := Equiv.Ops.MemInvInitF4.forall2_length hM.globals
  obtain ⟨c, w, -, -, hvr, -, -⟩ := Equiv.Ops.MemInvInitF4.global_init hM PtrMap.empty
    (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (hlen ▸ hj))
  refine leafP_of_valRel hvr ?_
  rcases hM.ok _ hg with ⟨-, hb⟩ | ⟨-, hb⟩
  · exact ptrFreeD_of_byteTy _ hb
  · exact Equiv.Ops.GInitF5.ptrFreeD_of_memTyD5' _ hb

/-- **`hleaf` at `@main`'s varargs value**: `{i32 1, ptr argv}`'s only pointer is `argv`'s array
`(8, some [1])`, in range with a provenance. -/
theorem leafP_mainVa :
    LeafP PtrOk (canonicalize_agg Equiv.Sim.VInstr.mainVaT
      (List.map Prod.snd (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])))) := by
  have hp : PtrOk (Z.ofInt 8, some [N.ofNat 1]) := by
    refine ⟨⟨?_, ?_⟩, by simp⟩ <;> simp [Z.toInt_ofInt]
  unfold canonicalize_agg
  split
  · simp [LeafP, BaseP]
  · simp [Equiv.Sim.VInstr.mainVaT, Equiv.Sim.VInstr.mainArgs, LeafP, LeafPL, BaseP, hp]

end Vals

section Parts
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Equiv.Whole.F6 (Entry6 BadPlaceInit)
open Equiv.Whole.GlueF6 (StartsInit6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Vellvm's `alloca` names the next provenance**, whatever the type (`AllocaAux.alloca_run`). -/
theorem alloca_aid {dt : dtyp} {n : N} {al : Option N} {s s1 : VState} {v : dvalue}
    (hv : dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    (hr : Equiv.Ops.runMemE (Vellvm.Semantics.Implementations.Memory.handle_memoryM
      (Vellvm.Semantics.LLVMEvents.Alloca dt n al)) s = .raise_ret (s1, v)) :
    ∃ a, v = DVALUE_Base (DVALUE_Pointer
      (a, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance])) := by
  rw [Equiv.Ops.AllocaAux.alloca_run dt n al s hv] at hr
  cases hr
  exact ⟨_, rfl⟩

/-- **`MemF6InitMain0` under `NoPtrGlob6`** (`EntryF6.equiv_F6a_noPtrGlob_of_init`'s `hMF0`):
`memF6_init_main0_ext` with the premises of the module docstring's table; `UnnamedOk6` is
`GlueF6Unnamed.unnamedOk6_initModule` at its map facts, and `MemPtrsLive6` is
`MemPtrsEntryF6.memPtrsLive6_entry_va` (`argv`'s allocations and the varargs block are Vellvm-only:
`VMainEntry`'s varargs `alloca` and the part's both take the next provenance of the same state). -/
theorem memF6InitMain0_of_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hn6 : NoPtrGlob6 p = true) : MemF6InitMain0 p m := by
  intro e he hbad o hstart sL hrun σ1 σ2 va hal hst
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, hVE, -, hGP, -, hP4⟩ := he
  have hP4c := hP4
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hM := modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  obtain ⟨μ0, hMF, -, -, hPG, hGR, hGL, hpad, hLog, hCG, hinj, hB, hmapG, hargv, hvaV⟩ :=
    memF6_init_main0_ext hM hba hV (globalsLow_of_F6 hp hn6 hM hba hV) (noPadF4_of_F6 hp hn6 hc)
      (noAlign_of_F6 hp) (globalsNoTail_of_F6 hp hn6) hbad hGP
      (Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp) (hini_of_modF4 hM PtrOk) o hstart sL hrun
      _ _ _ (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _ leafP_mainVa
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
  have hva : ∀ va' aid, x0.top.va = some va' → VPtr.aid? va' = some aid → VOnly μ0.ι μ0.vo aid := by
    intro va' aid hx hid
    obtain ⟨df, b0, bs, vs, σ1', σ2', va0, -, -, -, -, -, hal', -, hx0⟩ := hVE
    have hx0' : x0 = _ := hx0
    rw [hx0'] at hx
    have e0 : va0 = va' := Option.some.inj hx
    subst e0
    obtain ⟨a1, h1⟩ := alloca_aid (by cases vs <;> rfl)
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal')
    obtain ⟨a2, h2⟩ := alloca_aid (by decide +kernel)
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at h1 h2
    subst h1 h2
    simp only [VPtr.aid?, Option.some.injEq] at hid
    subst hid
    exact hvaV _ _ rfl rfl
  exact ⟨μ0, hMF, hPG, hGR, hGL, hpad, hLog, hCG,
    Equiv.Whole.GlueF6Unnamed.unnamedOk6_initModule hM hrun hinj hB hmapG,
    Equiv.Whole.MemPtrsEntryF6.memPtrsLive6_entry_va _ m F fv _ s0 x0 μ0 sL.mem hM hba hVE hP4c
      (hargv _ (Or.inl rfl)) (hargv _ (Or.inr rfl)) hva⟩

/-- **`MemF6InitArgc` under `NoPtrGlob6`** (`EntryF6.equiv_F6a_noPtrGlob_of_init`'s `hMFA`):
`memF6_init_argc_ext` with the premises of the module docstring's table and `hAH` from
`MemF6InitArgvHigh.argvBlocksHigh_of_run`; `UnnamedOk6` is `GlueF6Unnamed.unnamedOk6_mainSetupL`,
and `MemPtrsLive6` is `MemPtrsEntryF6.memPtrsLive6_entry_argc` at `mainPosArgc` (the entry's
position, as in `EntryF6.entry_argc_F6`: `@main` has two parameters by `entry_shape_F6`). -/
theorem memF6InitArgc_of_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hn6 : NoPtrGlob6 p = true) : MemF6InitArgc p m := by
  intro e he hbad o hstart f pl sL hmi fn hf hty hrun
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, hVE, -, hGP, -, hP4⟩ := he
  obtain ⟨hV, -, -, rfl⟩ := hP4
  have hM := modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hAH := Equiv.Whole.MemF6InitArgvHigh.argvBlocksHigh_of_run hM hbad hGP hmi hf hty hstart hrun
  obtain ⟨μ0, hMF, hpr, -, -, hPG, hGR, hGL, -, -, -, -, hpl, hpad, hLog, hCG, hA, hinj, hB, hmapG⟩ :=
    memF6_init_argc_ext hM hba hV (globalsLow_of_F6 hp hn6 hM hba hV) (noPadF4_of_F6 hp hn6 hc)
      (noAlign_of_F6 hp) (globalsNoTail_of_F6 hp hn6) hbad hGP
      (Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp) (hini_of_modF4 hM PtrOk) f "todo" rfl o
      hstart pl sL hrun hAH
  -- the entry position is `mainPosArgc` (`EntryF6.entry_argc_F6`'s argument)
  obtain ⟨df, f0, fn0, hdf, hmain, -, hn, -, -, -, -, hmi0, hf0, -, -, hcase⟩ := entry_shape_F6 p m hp hc
  rw [hmi] at hmi0
  cases hmi0
  rw [hf] at hf0
  cases hf0
  have hlen : df.df_args.length = 2 := by
    rcases hcase with ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [hty] at h; cases h
    · exact h
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', -, -, hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj (defs_nodup_F6 (nodup_of_F6 hp))
    hmain' hmain (hn'.trans hn.symm)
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
    Equiv.Whole.GlueF6Unnamed.unnamedOk6_mainSetupL hM hrun hinj hB hmapG,
    Equiv.Whole.MemPtrsEntryF6.memPtrsLive6_entry_argc hM hba hV df' b0' _ μ0 sL.mem hA⟩

end Parts

/-- **`equiv_F6a` under `NoPtrGlob6`, entry memory discharged**: `equiv_F6a_noPtrGlob_of_init` at
`memF6InitMain0_of_F6`/`memF6InitArgc_of_F6`; what remains are the oracle and step parts. -/
theorem equiv_F6a_noPtrGlob_of_steps
    (hLib : Equiv.Whole.GlueF6.LibOk6Stmt) (hTI : Equiv.Whole.GlueF6.TickInit6Stmt)
    (hTS : Equiv.Whole.GlueF6.TickSetup6Stmt)
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Corr.CorrWith ws (lower p) m →
      Equiv.Whole.F6.RunHypF6 p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String),
      NoPtrGlob6 p = true → Equiv.Whole.F6.InF6a p → CorrP p m → FileOk file →
      Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧
          Agree (RetRel ι) oV (ObsL (runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  equiv_F6a_noPtrGlob_of_init (fun p m hn hp hc => memF6InitMain0_of_F6 p m hp hc hn)
    (fun p m hn hp hc => memF6InitArgc_of_F6 p m hp hc hn) hLib hTI hTS hS

end Equiv.Whole.EntryF6Init
