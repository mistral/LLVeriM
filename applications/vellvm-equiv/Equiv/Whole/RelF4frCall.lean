import Equiv.Whole.RelF4frReseg

/-!
# A user call in F4fr (`call_step4_fr`)

The `call_step4_fr` sub-piece of `RelF4fr.blockLockF4fr_of_sim` (alongside the `freeze` arm
and `blk_walk4_fr`). `RelF4.call_step4` at `Orc.zero` concluding
`GlueF4fr.StepF4Fr`, from the walk's in-block state over `Good` runners (`RelF4frLock.MidBlockF4Fr`
with `SegAtFr`).

**Re-segmenting.** F4's call lemmas need `MidBlockF4`/`SegAt` (runners with call handler
`mcfg_ctx F`), but after a `freeze` the segment `cv` reaches the call only for `Good` runners. The
call lemmas are applied to `reseg cv x` (`RelF4frReseg`), the segment that starts at `x` itself:
it reaches `x`'s head
for every runner (by reflexivity), and agrees with `cv` everywhere but `seg`/`st`. Every alternative
of the result is then read back at `cv` by prefixing `SegAtFr`'s `TauTo` for `Good` runners
(`stepF3G_fr_reseg`, `stepF4Lib_fr_reseg`). The resumed segments (`{ cv with seg, st }`,
`jumpV`, `entryV`) do not read `cv.seg`/`cv.st`, so they are the same at `cv` and `reseg cv x`.

**The two arms.**
* A defined callee: `RelF4.call_step4_def_gen` over F4fr's machine (`VSteps4Fr`/`VStep4Fr`, through
  `vstep4_fr`), which is `StepF4Fr`'s first alternative after `stepF3G_fr_reseg`.
* `puts`/`putchar`: `RelF4.call_step4_lib`'s `StepF4Lib` (excused, library step, library failure,
  UB in the call). The library step is a `LibStepFr` (`vsteps4_fr`; `Good` runners answer calls with
  `mcfg_ctx F`), and the library failure `ExcusedL4` does not occur at `Orc.zero`
  (`GlueF4fr.not_excusedL4_zero`).
-/

namespace Equiv.Whole.RelF4frCall

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4frD InF4frL)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF4fr (StepF4Fr)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RunHypF3fr (SegAtFr)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (R_F4 InvF4 MidBlockF4)
open Equiv.Whole.RelF4frLock (MidBlockF4Fr)
open Equiv.Whole.RelF4frWalk (reseg segAt_reseg midBlock4_reseg)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`StepF3G` at a re-segmented `cv` is `StepF3FrG` at `cv`**: every Vellvm clause of `StepF3G`
(for runners with call handler `mcfg_ctx F`) holds for `Good` runners, prefixed by `hpre`. The
other clauses read `cv` only through fields `{ cv with seg, st }` keeps. -/
theorem stepF3G_fr_reseg {Ss S1 : VPos → VPos → Prop}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} {keepG : St → St → Prop}
    {logK : MemMap → VPos → Mem → Prop} {s : CFGtop (block_id ⊕ dvalue)} {t : FusedS}
    (hpre : ∀ {T O : Type} (r : Runner T O), Equiv.Whole.F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (ITree.bind s k) t))
    (h : Equiv.Whole.GlueF3.StepF3G Ss S1 F m o R μ x { cv with seg := s, st := t } cl κ keepG logK) :
    Equiv.Whole.GlueF3fr.StepF3FrG Ss S1 F m o R μ x cv cl κ keepG logK := by
  rcases h with ⟨v, w, st', s', μ', hV, hrest⟩ | ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', μ', hf, hV, hrest⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hrest⟩ | ⟨y, hy, hs, hb⟩
  · exact .inl ⟨v, w, st', s', μ', fun r hr k => (hpre r hr k).trans (hV r hr.1 k), hrest⟩
  · exact .inr (.inl ⟨msg, msg', s', fun r hr hM hI k => (hpre r hr k).trans (hV r hr.1 hM hI k), hL⟩)
  · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ', hf, fun r hr k => (hpre r hr k).trans (hV r hr.1 k),
      hrest⟩))
  · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
      fun r hr k => (hpre r hr k).trans (hV r hr.1 k), hrest⟩)))
  · exact .inr (.inr (.inr (.inr ⟨y, hy, ⟨hs.1, hs.2.1, fun r hr k => (hpre r hr k).trans (hs.2.2 r hr.1 k)⟩,
      hb⟩)))

/-- **`StepF4`'s library alternatives at a re-segmented `cv`, at `Orc.zero`, are a `StepF4Fr` at
`cv`**: an excused segment is an `ExcusedV4Fr` (`vsteps4_fr`), a library step a `LibStepFr`, UB in
the call a `CallUb4Fr` (each Vellvm clause prefixed by `hpre`), and `ExcusedL4` is refuted at
`Orc.zero` (`not_excusedL4_zero`). -/
theorem stepF4Lib_fr_reseg {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV}
    {cl : SegL} {s : CFGtop (block_id ⊕ dvalue)} {t : FusedS}
    (hpre : ∀ {T O : Type} (r : Runner T O), Equiv.Whole.F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (ITree.bind s k) t))
    (h : Equiv.Whole.RelF4.StepF4Lib F m Orc.zero q R μ x { cv with seg := s, st := t } cl) :
    StepF4Fr F m q R μ x cv cl := by
  rcases h with ⟨y, hy, hs, hb⟩ |
    ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, h2, h3, h4,
      h5, h6, h7, μ', x', hle, hxs, hrest⟩ | hx | ⟨msg, msg', s', hV, hL⟩
  · exact .inr (.inl ⟨y, Equiv.Whole.GlueF4fr.vsteps4_fr hy,
      ⟨hs.1, hs.2.1, fun r hr k => (hpre r hr k).trans (hs.2.2 r hr.1 k)⟩, hb⟩)
  · refine .inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2,
      kL, fun r hr hLC k => ?_, h2, h3, h4, h5, h6, h7, μ', x', hle, Equiv.Whole.GlueF4fr.vsteps4_fr hxs,
      hrest⟩))
    obtain ⟨h1, h1'⟩ := hV r hr.1 hLC k
    exact ⟨(hpre r hr k).trans h1, h1'⟩
  · exact absurd hx (Equiv.Whole.GlueF4fr.not_excusedL4_zero cl)
  · exact .inr (.inr (.inr ⟨msg, msg', s', fun r hr hM hI hC k => (hpre r hr k).trans (hV r hr.1 hM hI hC k),
      hL⟩))

/-- `call_step4_fr` over `Corr.sigL4a?` (aggregate parameters): the same
proof, with `hL` over `sigL4a?`. `call_step4_fr` is the case `sigL4a?_of_sigL4?`. -/
theorem call_step4_fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : Equiv.Corr.InF4afrL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    StepF4Fr F m q (R_F4 q ws m F genv Orc.zero) μ x cv cl := by
  have hS' : SegAt F (reseg cv x) x := segAt_reseg hS
  have hM' := midBlock4_reseg hS hM
  have hH' : HeadF1 q ws m F genv w d (reseg cv x) cl := hH
  have hpre : ∀ {T O : Type} (r : Runner T O), Equiv.Whole.F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (reseg cv x).seg k) (reseg cv x).st) :=
    fun r hr k => hS.2.2 r hr k
  have hM2 := hM'
  obtain ⟨lb, b, isp, isr, ρ, s, ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE,
    hV, hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, -⟩, -⟩ := hM2
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hH.2.1
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0, ← hpcode, hcode]; simp
  have hok := Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩
  match fe, hok with
  | .EXP_Ident (.ID_Global f), hok =>
    simp only [Equiv.Corr.callOkD4, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hok
    rcases hok.1.1.1.1.1.1.1.1 with hfd | hfl
    · exact .inl (stepF3G_fr_reseg hpre
        (Equiv.Whole.RelF4.call_step4_def_gen_a q ws m F genv Orc.zero
          (Ss := Equiv.Whole.GlueF4fr.VSteps4Fr q F) (S1 := Equiv.Whole.GlueF4fr.VStep4Fr q F)
          (fun h => Equiv.Whole.GlueF4fr.VSteps4Fr.single (Equiv.Whole.GlueF4fr.vstep4_fr h))
          Equiv.Whole.GlueF4fr.vstep4_fr Equiv.Whole.GlueF4fr.VSteps4Fr.genv_eq hC hD hL
          (cv := reseg cv x) hH' hS' hG hGLog hLib hM' id dt f args anns obs md rest' hcode hni hfd))
    · exact stepF4Lib_fr_reseg hpre
        (Equiv.Whole.RelF4.call_step4_lib_a q ws m F genv Orc.zero hC hD hL (cv := reseg cv x) hH' hS'
          hG hGLog hLib hM' id dt f args anns obs md rest' hcode hni hfl)

/-- **(c)+(d) A user call, F4fr** (`RelF4.call_step4` at `Orc.zero` concluding `StepF4Fr`, from the
walk's in-block state over `Good` runners). The head instruction calls a non-intrinsic callee `@f`
(`callOkD4`): a defined function (`RelF4.call_step4_def_gen` over F4fr's machine), or `puts`/
`putchar` (`RelF4.call_step4_lib`), both at `reseg cv x` (module docstring). -/
theorem call_step4_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF4frD q) (hL : InF4frL m)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAtFr F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    (hM : MidBlockF4Fr q μ F m Orc.zero genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x))
    (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp)
    (hcode : x.top.code = ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest')
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none) :
    StepF4Fr F m q (R_F4 q ws m F genv Orc.zero) μ x cv cl :=
  call_step4_fr_a (q := q) (ws := ws) (m := m) (F := F) (genv := genv) (hC := hC) (hD := hD)
    (hL := Equiv.Corr.inF4afrL_of_inF4frL hL) (μ := μ) (x := x) (w := w) (d := d) (cv := cv)
    (cl := cl) (hH := hH) (hS := hS) (hG := hG) (hGLog := hGLog) (hLib := hLib) (hM := hM)
    (id := id) (dt := dt) (fe := fe) (args := args) (anns := anns) (obs := obs) (md := md)
    (rest' := rest') (hcode := hcode) (hni := hni)

end Equiv.Whole.RelF4frCall
