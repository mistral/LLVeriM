import Equiv.Whole.MemIntrSim6Dispatch
import Equiv.Whole.MemIntrBad6
import Equiv.Whole.WalkLibF6
import Equiv.Whole.InF5Facts
import Equiv.Whole.GepFactsF6

/-!
# `LibStep6` at the memory-intrinsic heads

The wrapper of the F6 memory-intrinsic dispatch: `memIntr_libStep6` gives `WalkLibF6.LibStep6` for
the class `memIntrName6`
(`llvm.memcpy.*`, `llvm.memmove.*`, `llvm.memset.*`) under `memIntrStep6`'s premises, from
`MemIntrSim6.memIntr_sim6E`. `MemIntrF6.memIntrStep6` is then `WalkLibF6.memIntrStep6_of_lib`
applied to it. It is declared at the end of this file, in namespace `Equiv.Whole.MemIntrF6`, with
the header it had in `MemIntrF6.lean` (`MemIntrBad6` imports `MemIntrF6`, so the wrapper cannot
sit in `MemIntrF6.lean` without a cycle).

Where `memIntr_sim6E`'s premises come from, at a `LibStep6` head (the F5 template is
`WalkLibF5.walk_step5_lib'`):

| `memIntr_sim6E` | source |
|---|---|
| `hE`, `hI` | `LibStep6`'s `EnvRel`, `InstRel` (masked by `RelF4.instRel_mask`) |
| `hok : memIntrCallOk` | `memIntrName6 n` and `callOkD5` (`CallStepF6.callOkD5_of_inF6`) |
| `hw` | `WalkSideF3.wf_walk3` |
| `hL0 : LocalsLive6` | `InvF6`'s `LiveF6` (`localsLive6_of_liveF6`) |
| `hLP` | `hlive : LivePtr4AccessMemF6` with `MemIntrRest6.mem_headAccessOps` and `¬ Bad6`'s `¬ BadDangling` |
| `hxa`, `hgo` | `InF6`'s `argvUnusedD` and `callOkD5`'s atoms (`RelF4.globalOpd_of_mem`) |
| `hM`, `hA`, `hfr`, `hpad`, `hG` | `LibStep6`'s `MemF6`, `ActsF4`/`FramesF3`, `padF4`, `GlobalsLive4` |
| `hBK` | `InvF6`'s `BlockSane4` |
| `hP` | `LibSide6` at a non-`malloc` head (`libSide6_same`) |

The excused alternative of `memIntr_sim6E` is refuted with `MemIntrBad6.memIntrExcusedI_bad6`:
it is `GlueF4.BadIntrAccess`, a summand of `Bad4 ⊂ Bad6`, which `LibStep6` excludes. The ok/UB
alternative is `CodeSim6A 0`, so `CodeSim6L` by `WalkLibF6.CodeSim6A.toL`, with
`(Rq6 x).length = 0` at a memory-intrinsic head (its callee is not `malloc`).

`localsLive6_of_liveF6` is `WalkSideF4.instrLive4_of_liveF4` at F6 (the stack disjunct is
`StackPtr6`, without liveness). The same lemma is in `Sim.InstrF6Mem`, which this branch does not
contain.

`memIntr_hdecl6` is `InF5Facts.memIntr_hdecl5` from `InF6` (for `memIntrCall_of_callOkD5`).
`hc` and `hrun` are unused by `memIntr_libStep6`'s proof; they are kept so that its premises are
`memIntrStep6`'s.

Axioms: `memIntr_libStep6`, `memIntr_hdecl6` and `localsLive6_of_liveF6` use only `propext`,
`Classical.choice` and `Quot.sound`, and so does `MemIntrF6.memIntrStep6` since `walk_lib_ok6`
is proved.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF6 (LiveF6 MemF6)
open Equiv.Whole.F6 (RunHypF6 Rq6)
open Equiv.Whole.WalkStepF6 (MemIntrStep6 memIntrName6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemIntrLib6

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6 {μ : MemMap} {ex : Option local_id} {x : VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} (h : LiveF6 μ ex x ρ mem) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (locals x.st) ρ :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6 h

/-- **The memory intrinsics a call of `lower p` may name are declared `libDecls`' intrinsics, for
`p` in F6** (`InF5Facts.memIntr_hdecl5` from `InF6`): `memIntr_hdecl_of` on the lowered
declarations (`declOkD`, `LowerF4.decl_ok4`) and on the definitions' names (none is an
intrinsic, `fxfr?`'s clause). -/
theorem memIntr_hdecl6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ∀ s, Name s ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p) →
      (Equiv.Corr.memIntr? s).isSome = true →
      (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Name s) = true ∧
        Equiv.FragX.memIntrinsic (Name s) = true := by
  have h := hp
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, hni⟩, -⟩ := h
  refine Equiv.Corr.memIntr_hdecl_of ?_ ?_
  · rw [List.all_eq_true, Equiv.Corr.LowerF4.lower_decls']
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
    exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p)
      (Equiv.Corr.LowerF4.groups_noNofree p) d (by simpa [Equiv.FragX.tleX, Equiv.Fragment.tleOk] using this)
  · rw [Equiv.Corr.Lower.defNamesD_lower, List.all_eq_true]
    intro n hn
    simpa using hni n hn

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`LibStep6` at the memory-intrinsic heads, at any `Ad`/`Bx`** (module docstring: where each
premise of `memIntr_sim6E` comes from). The run
hypothesis is `RunHypF6X Adm p`, the address agreement any `[AdCarry Ad E New]`, and the excuse any
`Bx`: `¬ BadDangling` is `RunHypF6X`'s clause 5 at the reached head and the excused
`BadIntrAccess` is refuted by its clause 0 (`RunHypF4At`), so `¬ Bx x` is not read. The accessed
operands' liveness is `RelF6.livePtr4_access` from `MemF6`'s `live`/`owned` (no `addr` read), so
the named `LivePtr4AccessMemF6` is not needed. -/
theorem memIntr_libStep6_ad (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) false Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL n
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hcode hnc
    hli hPi
  letI : Who := Who.main
  obtain ⟨n', hli', hmn⟩ := hPi
  simp only [hli, Option.some.injEq] at hli'
  subst hli'
  have hnm6 : n ≠ string.ofString "malloc" := by
    rintro rfl; exact absurd hmn (by decide +kernel)
  -- the head is a call of `@n`
  have hci := hli
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hci
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hci
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD y (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = false := by
    intro y hy
    have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
    have := h0.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call => exact ⟨_, rfl⟩
  have hxa : ∀ y, Equiv.Corr.argvOf d = some y →
      Equiv.Corr.instrMentionsD y (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = false :=
    fun y hy => Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy
      hbm him
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hbm him ⟨_, _, _, _, rfl⟩
  -- `memIntrCallOk`: `callOkD5` at a memory intrinsic
  have hm : Equiv.Corr.isMemIntrCall
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    simp only [Equiv.Corr.isMemIntrCall, Equiv.Corr.memIntr?]
    cases hk : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n with
    | none => simp [memIntrName6, hk] at hmn
    | some k => cases k <;> simp [memIntrName6, hk] at hmn ⊢
  have hok := Equiv.Whole.InF5Facts.memIntrCall_of_callOkD5 (memIntr_hdecl6 hp) hF hm
  -- the operands that name globals: `callOkD5`'s atoms
  have hgo : ∀ a ∈ Equiv.Corr.instrOpdsD
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs),
      Equiv.Sim.InstrF4Mem.GlobalOpd m a.2 := by
    intro a ha
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at ha
    obtain ⟨⟨⟨t', e'⟩, pa⟩, hp', rfl⟩ := ha
    have hA : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e' = true := by
      simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.all_eq_true] at hF
      have := hF.1.1.1.1.1.2 _ hp'
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this
      exact this.1.2
    cases e' with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        exact Equiv.Whole.RelF4.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using hA)
      | ID_Local _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    | _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  -- liveness of the locals and of the accessed local pointers
  have hL0 := localsLive6_of_liveF6 hinv.1
  rw [hst] at hL0
  have hMx : MemF6 μ x.st.1 s.mem false Ad := by rw [hst]; exact hMF
  have hnd : ¬ Equiv.Whole.F6.BadDangling F x := hrun.2.2.2.2.2.1 F x hR
  have hLP : ∀ a ∈ MemIntrRest6.intrOps (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs),
      ∀ (y : local_id) (q : Equiv.Bridge.VPtr), a.2 = EXP_Ident (ID_Local y) →
      Maps.lookup y (locals st) = some (DVALUE_Base (DVALUE_Pointer q)) →
      Equiv.Corr.argvOf d ≠ some y → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q :=
    fun a ha y q he hl hex => Equiv.Whole.RelF6.livePtr4_access hinv.1 hMx.live hMx.owned hnd (MemIntrRest6.mem_headAccessOps hcode ha) he
      (by rw [hst]; exact hl) hex
  have hA : s.accessFree = true := hFL.2.2.2.2.2.1
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  have hsim := Equiv.Whole.MemIntrSim6.memIntr_sim6E
    (Side := WalkLibF6.LibSide6 ((id, INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs), md)
      n μ s)
    {} cl.f cl.fn lb o genv rfl hE hIm hok hw hL0 hLP hxa hMF hA hfr (Equiv.Whole.RelF4.gsF4 m)
    (Equiv.Whole.RelF4.padOf_padF4 hPd) hGL hgo hinv.2.2.2.2
    (fun _ _ => WalkLibF6.libSide6_same hnm6 rfl)
  -- the count: a memory-intrinsic head reads no answer
  have hmal : GlueF4.isMallocExp (EXP_Ident (ID_Global (Name n)) : exp dtyp) = false := by
    unfold GlueF4.isMallocExp
    have he : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := hci
    rw [he]
    cases h : string.eqb n (string.ofString "malloc")
    · exact h
    · exact absurd (Equiv.Whole.RelF4.string_eqb_true' h) hnm6
  have hhm : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; rw [hcode]
    match args with
    | [] => rfl
    | [((_, _), _)] => simp [hmal]
    | _ :: _ :: _ => rfl
  have hRq : (Rq6 x).length = 0 := by
    unfold Rq6; rw [hcode]; cases id <;> simp [hhm]
  rw [hRqN x hhm, hRq]
  rcases hsim with hsim | hex
  · exact WalkLibF6.CodeSim6A.toL hsim
  -- the excused alternative is `BadIntrAccess`, a `Bad4` clause
  · exfalso
    obtain ⟨⟨-, -, -, -, h5, -⟩, -⟩ := hrun
    have hgx : globals x.st = genv := by rw [hst]; exact hFV.2.1
    rw [← hst] at hex
    exact h5 F x hR (MemIntrBad6.memIntrExcusedI_bad6 hcode hinv hgx
        (fun aid b r k fam hb hk hkind => (hinv.1.2.2.1 aid b r k fam hb hk hkind).1)
        (Equiv.Whole.RelF4.globalLoggedX_of hinv.1.1.2.2.2 hinv.1.2.2.2.2.2.1.2.1 hinv.1.2.2.2.2.2.1.2.2
          hGLog hinv.2.2.1 hgx)
        (MemIntrBad6.opdsInLogG_memIntr6 (mcfg_ctx F) (Equiv.Whole.RelF4.globPtrs_of_inv hG x hgx) hgx
          hLG hxa hF hex)
        (fun aid b r k hb hk hc => by
          obtain ⟨g, hg, pv, hf, ha, hgc⟩ := hCG aid b r k hb hk hc
          exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩) hex)

/-- **`LibStep6` at the memory-intrinsic heads** at the default `Ad`/`Bx` and `RunHypF6`
(`memIntr_libStep6_ad`; `hlive` is kept for the callers and is not read). -/
theorem memIntr_libStep6_rq (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (_hlive : MemIntrF6.LivePtr4AccessMemF6)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) false Rq :=
  memIntr_libStep6_ad p ws m F genv o hc hC hp hrun hRqN

/-- **`memIntr_libStep6` at `Rq6`** (`memIntr_libStep6_rq` at `F6.rqStd_rq6`). -/
theorem memIntr_libStep6 (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (hlive : MemIntrF6.LivePtr4AccessMemF6) :
    WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) :=
  memIntr_libStep6_rq p ws m F genv o hc hC hp hrun hlive Equiv.Whole.F6.rqStd_rq6

end

end Equiv.Whole.MemIntrLib6

namespace Equiv.Whole.MemIntrF6

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`MemIntrStep6`** (`MemIntrF6`'s module docstring: route and premises): at a `Reach6` head that
calls `llvm.memcpy`/`llvm.memmove`/`llvm.memset`, F6's code step goes to the next instruction with
`Mid6` (so `MemF6`: `LockF6`/`PtrFragCanon`, `AddrAgreeNoArgv`, `LiveAgree` kept), or is UB on both
sides, or is `ExcusedV6`. Declared here, not in `MemIntrF6.lean`, because `MemIntrBad6` imports
that file; the proof is `WalkLibF6.memIntrStep6_of_lib` applied to `MemIntrLib6.memIntr_libStep6`. -/
theorem memIntrStep6 (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (hlive : LivePtr4AccessMemF6)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F) :
    MemIntrStep6 p ws m F genv o := by
  exact WalkLibF6.memIntrStep6_of_lib p ws m F genv o hC hc hp hrun hMPS
    (MemIntrLib6.memIntr_libStep6 p ws m F genv o hc hC hp hrun hlive)

end

end Equiv.Whole.MemIntrF6
