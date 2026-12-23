import Equiv.Whole.GlueF6OracleParts
import Equiv.Whole.EntryF6Ptr
import Equiv.Whole.MemPtrsEntry6Init
import Equiv.Whole.ArgvSealedF6Entry6

/-! # The general F6a headline

`equiv_F6a_of_general'` is `equiv_F6a` with **no** `NoPtrGlob6` scope (pointer-typed globals
allowed), assembled from parts, with every missing piece a **named premise**. It is a plug-in:
when the premises below are proved, the headline is one application.

The assembly is `GlueF6.equiv_F6a_of_parts_scoped` at `S := fun _ => True`, with
* the entry statements **narrowed** (`Entry6GluePartsN`, below): on the glue route the entry reads
  only `NoStack` after `initModule`, and `argv`'s five block facts and `NoStack` after `mainSetupL`;
  the `μ0`/`MemF3` relation is (C)'s `MemF6InitMain0`/`MemF6InitArgc`. `NoStack6Main0Stmt`/
  `Argc6BlocksStmt` state exactly what is read, and `entryMain0F6_of_partsN`/`entryArgcF6_of_partsN`
  are `EntryF6.entry_main0_F6`/`entry_argc_F6`'s proofs with them;
* the oracle parts closed by `GlueF6OracleParts.libOk6Stmt`/`tickInit6Stmt`/`tickSetup6Stmt`;
* `EntrySealedP p` (the `hS0` of `StepPartsF6.stepParts6_of_F6a`) from
  `ArgvSealedF6.entrySealedP_of_F6 hp (hgi p m hp hc)`.

**Residual premises** of `equiv_F6a_of_general'` (nothing else is assumed):
1. `hgi : ∀ p m, InF6 p → CorrP p m → GlobInitPtr6 (lower p)`
   (`EntryF6PtrInit.globInitPtr6_of_F6`). It takes `CorrP`: the form without it is false, since
   `@g = global i32 %x` is `InF6` and has no `GInit6`. For the same reason no premise here takes
   `GlobalsLow6Stmt`, `InitLeaves6Stmt` or `GlobalOkD6Stmt`; none of them is read on this route;
2. `hG : Entry6GluePartsN`: `VEntry6Stmt`, `LRet6Stmt`, `LQuiet6Stmt`, `AllSane6Stmt`,
   `MemInLogG6Stmt` (EntryF6Ptr) and the two narrowed statements here (proofs from `MemInvInitF6L`);
3. `hMF0`/`hMFA`: `MemF6InitMain0`/`MemF6InitArgc` at every `InF6` program under `GlobInitPtr6`
   (C);
4. `hS`, in `StepPartsF6.stepParts6_of_F6a`'s shape
   (`… → RunHypF6 p → EntrySealedP p → StepParts6 p ws m`), discharged by
   `fun _ _ _ => StepPartsF6.stepParts6_of_F6a` (the same shape as
   `equiv_F6a_noPtrGlob_of_stepPartsS`'s `hS`).

The form `equiv_F6a_of_general`, which took (C) through `memF6Init*_of_ext6` at a premise
`∀ p m, InF6 p → CorrP p m → HEval m`, has an unsatisfiable premise: `HEval` is false at
pointer-initialised programs (`not_heval_mB`).

Rule 6: the two statements are `Prop` definitions read by the assembly, with no new data
definition. `GlueF6GeneralExamples` gives each one an instance at the pointer-initialised probe
`PB`/`mB` (`entry_f4_ptrinit.ll`, outside `NoPtrGlob6`): `noStack6Main0_PB_o0` and
`argc6Blocks_PB_o0`, with the mutations `not_noStack_alloca` and `not_argc6Blocks_initOnly`.
The other instances are those of the cited theorems (`MemPtrsEntry6Init.Rule6`, `ArgvSealedF6Entry6Examples`). -/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc)

namespace Equiv.Whole.GlueF6General
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
open Equiv.Whole.EntryF6 (nodup_of_F6)
open Equiv.Whole.EntryF6Ptr (VEntry6Stmt LRet6Stmt LQuiet6Stmt AllSane6Stmt MemInLogG6Stmt)

/-! ## The narrowed entry statements -/

/-- **`NoStack` after `initModule`, `i32 main()`** (the part of the full
initial-memory statement the glue reads): `initModule`'s memory has no stack block. Its proof is
`MemInvInitF6L.initModule_run_inv6` with `side_L6`. -/
def NoStack6Main0Stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    ∀ (o : Orc) (s1 : St), (haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) →
    Equiv.Ops.MemInvInitMain.NoStack s1.mem

/-- **`argv`'s block after `mainSetupL`, `i32 main(i32, ptr)`** (the part of
the full initial-memory statement the glue reads): `argv`'s block exists, is a
live, visible global block, the pointer is untagged, and the memory has no stack block. Its proof
is `MemInvInitF6L.mainSetupL_run_inv6`'s `allocGlobal` tail (as `MemF3InitF4Const`'s argc case). -/
def Argc6BlocksStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), InF6 p → CorrP p m →
    ∀ (f : FnId) (o : Orc) (pl : Ptr) (s1 : St),
      (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) →
    (s1.mem.meta? pl.blk).isSome = true ∧
    (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) ∧
    (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
    pl.tags = [] ∧ Equiv.Ops.MemInvInitMain.NoStack s1.mem

/-- The entry statements the glue route reads: the five proved `EntryF6Ptr` statements and the two
narrowed ones above. -/
structure Entry6GluePartsN : Prop where
  vEntry : VEntry6Stmt
  lRet : LRet6Stmt
  lQuiet : LQuiet6Stmt
  noStack0 : NoStack6Main0Stmt
  argcBlocks : Argc6BlocksStmt
  allSane : AllSane6Stmt
  memLog : MemInLogG6Stmt

/-- A `VPre` state exists at every `InF6` program, from `VEntry6Stmt` at `@main`
(`EntryF6.entry_shape_F6`). -/
theorem vpre_of_vEntry (hV6 : VEntry6Stmt) {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hc : CorrP p m) : ∃ s0 : FusedS, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 := by
  obtain ⟨df, -, -, -, hmain, -, hn, -⟩ := Equiv.Whole.EntryF6.entry_shape_F6 p m hp hc
  obtain ⟨-, -, s0, -, -, -, -, -, hV, -⟩ := hV6 p m hp hc df hmain hn
  exact ⟨s0, hV⟩

/-! ## `EntryMain0F6` and `EntryArgcF6` from the narrowed parts -/

/-- **`AddrAdmissible`'s initialisation arm** (`F6.AddrAdmissible`'s first conjunct, which
`F6FullAA.AddrAdmissibleAA` shares word for word): every entry witness places the globals and
functions admissibly. The entry proofs below read only this arm. -/
def AddrAdmInit (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F fv a s0 x0, Equiv.Sim.VInstr.TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) Equiv.Sim.VInstr.mainK) →
    Equiv.Whole.RunHypF3.VMainEntry (lower p) F fv a s0 x0 → Equiv.Whole.GlueF4.PinF4 (lower p) F s0 a →
    ¬ Equiv.Whole.F6.BadPlaceInit (lower p) s0

/-- **`EntryMain0F6`, any globals, narrowed parts** (`EntryF6.entry_main0_F6` without
`NoPtrGlob6`): `NoStack` from `NoStack6Main0Stmt`, the map from (C)'s `MemF6InitMain0`. -/

theorem entryMain0F6_of_partsI (hG : Entry6GluePartsN) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF6 p) (hc : CorrP p m) (hadm : AddrAdmInit p) {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hMF : Equiv.Whole.EntryF6.MemF6InitMain0 p m (Ad := Ad)) :
    Equiv.Whole.GlueF6.EntryMain0F6 p m (Ad := Ad) := by
  letI : Who := Who.main
  intro df b0 f fn hdf hf hmi hb0 hargs hty e he o hstart
  rcases e with ⟨F, fv, a, s0, x0⟩
  have he0 := he
  obtain ⟨h1, hVE, -, -, -, hP4⟩ := he
  have hbad := hadm F fv a s0 x0 h1 hVE hP4
  obtain ⟨hV, hFT, hLT, rfl⟩ := hP4
  have hmain : df ∈ (lower p).m_definitions := List.mem_of_getElem? hdf
  have hn := Equiv.Whole.EntryF6.main_name_F6 hp hc hdf hmi
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', hfv, hb0', hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj
    (Equiv.Whole.EntryF6.defs_nodup_F6 (nodup_of_F6 hp)) hmain' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb0'
  cases hb0'
  have hcomb' : combine_lists_varargs (df_args df') (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [hcomb'] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  obtain ⟨hfs0, hls0⟩ := Equiv.Whole.EntryF6Ptr.entry_frames_F6p hG.vEntry hp hc df' hmain hn hV
  obtain ⟨σ1', va', hal', σ2', hst', f'', hf''⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans hal')
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans hst')
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨s1, hrun⟩ := (hG.lRet p m hp hc).1 o
  obtain ⟨hQ, hAF⟩ := (hG.lQuiet p m hp hc).1 o s1 hrun
  have hNS := hG.noStack0 p m hp hc o s1 hrun
  have hAS := (hG.allSane p m hp hc).1 o s1 hrun
  have hMLG := (hG.memLog p m hp hc s0 hV).1 o s1 hrun σ1 σ2 va hal hst df' b0
  obtain ⟨μ0, hMF6, hPG, hGR, hGL, hpadF, hLogI, hCG, hUO, hMP⟩ :=
    hMF _ he0 hbad o hstart s1 hrun σ1 σ2 va hal hst
  exact ⟨σ1, σ2, va, f'', s1, μ0, hx0, hfv,
    Equiv.Whole.CallGlue.check_callee_of_lookup hfv hFT.1, rfl, hal, hst, hrun, hFT, hfs0, hls0,
    hQ.2.1, hQ.1, hQ.2.2, hf'', hMF6, hAF, hNS, (Equiv.Ops.noHeap_initModule_run m hrun).2, hPG, hLT,
    hGR, hGL, hLogI, hMLG, hCG, hUO, hAS.blockSane4 μ0, hpadF,
    by simp only at hMP hx0; rw [hx0] at hMP; exact hMP⟩

/-- **`EntryArgcF6`, any globals, narrowed parts** (`EntryF6.entry_argc_F6` without
`NoPtrGlob6`): `argv`'s block facts and `NoStack` from `Argc6BlocksStmt`, the map from (C)'s
`MemF6InitArgc`. -/
theorem entryArgcF6_of_partsI (hG : Entry6GluePartsN) (p : Equiv.Fragment.Prog) (m : Module)
    (file : String) (hp : InF6 p) (hc : CorrP p m) (hadm : AddrAdmInit p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (hMF : Equiv.Whole.EntryF6.MemF6InitArgc p m (Ad := Ad)) :
    Equiv.Whole.GlueF6.EntryArgcF6 p m file (Ad := Ad) := by
  letI : Who := Who.main
  intro df b0 f fn hdf hf hmi hfile hb0 hlen hty e he o hstart
  subst hfile
  rcases e with ⟨F, fv, a, s0, x0⟩
  have he0 := he
  obtain ⟨h1, hVE, -, -, -, hP4⟩ := he
  have hbad := hadm F fv a s0 x0 h1 hVE hP4
  obtain ⟨hV, hFT, hLT, rfl⟩ := hP4
  have hmain : df ∈ (lower p).m_definitions := List.mem_of_getElem? hdf
  have hn := Equiv.Whole.EntryF6.main_name_F6 hp hc hdf hmi
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', hfv, hb0', hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj
    (Equiv.Whole.EntryF6.defs_nodup_F6 (nodup_of_F6 hp)) hmain' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb0'
  cases hb0'
  rw [combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen])] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans (alloca_ok _))
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans (store_ok _ _))
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨hfs0, hls0⟩ := Equiv.Whole.EntryF6Ptr.entry_frames_F6p hG.vEntry hp hc df' hmain hn hV
  obtain ⟨pl, s1, hrun⟩ := (hG.lRet p m hp hc).2 f o
  obtain ⟨hQ, hAF⟩ := (hG.lQuiet p m hp hc).2 f o _ s1 hrun
  obtain ⟨hsome, hkind, hlive, htg, hNS⟩ := hG.argcBlocks p m hp hc f o pl s1 hrun
  have hAS := (hG.allSane p m hp hc).2 f o pl s1 hrun
  have hMLG := (hG.memLog p m hp hc s0 hV).2 f o pl s1 hrun df' b0 (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨μ0, hMF6, hpr, hPG, hGR, hGL, hpad, hpadF, hLogI, hCG, hUO, hMP⟩ :=
    hMF _ he0 hbad o hstart f pl s1 hmi fn hf hty hrun
  exact ⟨pl, s1, μ0, hx0, hfv, Equiv.Whole.CallGlue.check_callee_of_lookup hfv hFT.1, rfl, hrun, hFT,
    hfs0, hls0, hQ.2.1, hQ.1, hQ.2.2, hsome, hkind, hlive, htg, hMF6, hAF, hNS,
    Equiv.Ops.noHeap_mainSetupL_run m hrun, hPG, hpad, hpr, hLT, hGR, hGL, hLogI, hMLG, hCG, hUO,
    hAS.blockSane4 μ0, hpadF, by simp only at hMP hx0; rw [hx0] at hMP; exact hMP⟩

/-- `EntryMain0F6` from the narrowed parts at `AddrAdmissible` (`entryMain0F6_of_partsI`). -/
theorem entryMain0F6_of_partsN (hG : Entry6GluePartsN) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF6 p) (hc : CorrP p m) (hadm : Equiv.Whole.F6.AddrAdmissible p)
    (hMF : Equiv.Whole.EntryF6.MemF6InitMain0 p m) : Equiv.Whole.GlueF6.EntryMain0F6 p m :=
  entryMain0F6_of_partsI hG p m hp hc hadm.1 hMF

/-- `EntryArgcF6` from the narrowed parts at `AddrAdmissible` (`entryArgcF6_of_partsI`). -/
theorem entryArgcF6_of_partsN (hG : Entry6GluePartsN) (p : Equiv.Fragment.Prog) (m : Module)
    (file : String) (hp : InF6 p) (hc : CorrP p m) (hadm : Equiv.Whole.F6.AddrAdmissible p)
    (hMF : Equiv.Whole.EntryF6.MemF6InitArgc p m) : Equiv.Whole.GlueF6.EntryArgcF6 p m file :=
  entryArgcF6_of_partsI hG p m file hp hc hadm.1 hMF

/-! ## The entry parts in `GlueF6.equiv_F6a_of_parts_scoped`'s shape at `S := fun _ => True`

The glue's three entry arguments switch from (C)'s `EntryF6.entryOf_scoped`/`entryMain0_scoped`/
`entryArgc_scoped` (at `S p := NoPtrGlob6 p = true`) to `EntryF6Ptr.entryOf_scopedP`/
`entryMain0_scopedN`/`entryArgc_scopedN` (at `S := fun _ => True`); nothing else in the glue changes. -/


/-- `hE0` of `GlueF6.equiv_F6a_of_parts_scoped` at `S := fun _ => True`, narrowed parts. -/
theorem entryMain0_scopedN (hG : Entry6GluePartsN)
    (hMF0 : ∀ p m, InF6 p → CorrP p m → Equiv.Whole.EntryF6.MemF6InitMain0 p m) :
    ∀ p m, (fun _ : Equiv.Fragment.Prog => True) p → InF6 p → CorrP p m →
      Equiv.Whole.F6.AddrAdmissible p → Equiv.Whole.GlueF6.EntryMain0F6 p m :=
  fun p m _ hp hc ha => entryMain0F6_of_partsN hG p m hp hc ha (hMF0 p m hp hc)

/-- `hEA` of `GlueF6.equiv_F6a_of_parts_scoped` at `S := fun _ => True`, narrowed parts. -/
theorem entryArgc_scopedN (hG : Entry6GluePartsN)
    (hMFA : ∀ p m, InF6 p → CorrP p m → Equiv.Whole.EntryF6.MemF6InitArgc p m) :
    ∀ p m file, (fun _ : Equiv.Fragment.Prog => True) p → InF6 p → CorrP p m →
      Equiv.Whole.F6.AddrAdmissible p → Equiv.Whole.FileOk file →
      Equiv.Whole.GlueF6.EntryArgcF6 p m file :=
  fun p m file _ hp hc ha _ => entryArgcF6_of_partsN hG p m file hp hc ha (hMFA p m hp hc)

/-! ## The headline -/

/-- **`equiv_F6a`, any globals**: `GlueF6.equiv_F6a_of_parts_scoped` at `S := fun _ => True` with
the narrowed entry parts, the oracle parts closed, (C) at `hgi`, and `EntrySealedP` from `hgi`. The
residual premises are listed in the module docstring. -/
theorem equiv_F6a_of_general'
    (hgi : ∀ p m, InF6 p → CorrP p m → GlobInitPtr6 (lower p))
    (hG : Entry6GluePartsN)
    (hMF0 : ∀ p m, InF6 p → CorrP p m → GlobInitPtr6 (lower p) →
      Equiv.Whole.EntryF6.MemF6InitMain0 p m)
    (hMFA : ∀ p m, InF6 p → CorrP p m → GlobInitPtr6 (lower p) →
      Equiv.Whole.EntryF6.MemF6InitArgc p m)
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Corr.CorrWith ws (lower p) m → Equiv.Whole.F6.RunHypF6 p →
      Equiv.Whole.ArgvSealedF6.EntrySealedP p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Whole.FileOk file → Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, Equiv.Whole.startL m file = some (f, args) ∧
        ∃ oV, Equiv.ObsV (Equiv.Whole.runV p) oV ∧
          Equiv.Agree (Equiv.Whole.RetRel ι) oV
            (Equiv.ObsL (Equiv.Whole.runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  fun ι p m file => Equiv.Whole.GlueF6.equiv_F6a_of_parts_scoped (fun _ => True)
    (Equiv.Whole.EntryF6Ptr.entryOf_scopedP hG.vEntry)
    (entryMain0_scopedN hG (fun p m hp hc => hMF0 p m hp hc (hgi p m hp hc)))
    (entryArgc_scopedN hG (fun p m hp hc => hMFA p m hp hc (hgi p m hp hc)))
    Equiv.Whole.GlueF6OracleParts.libOk6Stmt Equiv.Whole.GlueF6OracleParts.tickInit6Stmt
    Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt
    (fun p ws m hpa hc hC hr =>
      hS p ws m hpa hc hC hr (Equiv.Whole.ArgvSealedF6.entrySealedP_of_F6 hpa.1 (hgi p m hpa.1 hc)))
    ι p m file trivial

end Equiv.Whole.GlueF6General
