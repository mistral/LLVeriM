import Equiv.Whole.RelF1
import Equiv.Sim.InstrF2
import Equiv.Corr.FragmentF2

/-!
# The relation `R_F2` closed under `StepF1`

**Status: proved in this file, with no `sorry` of its own**; the remaining
`sorry`s are upstream in `InstrF2` and `FragmentF2`. F2 adds aggregates and integer vectors in
registers, no memory, so there is no memory invariant; `R_F2` is `RelF1.R_F1` with F2's code
relation.

* `R_F2` reuses `RelF1`'s `HeadF1`, `MidBlockF1`, `FramesF1` and `FramesV` verbatim. Only the block
  entry changes: `AtBlockF1` reads the φ-values with F0's `phiVals` (`atomVal`), which has no case
  for an aggregate literal, so `AtBlockF2` is `AtBlockF1` with `InstrF2.phiVals2`. `MidBlockF1`
  (and `AtTermF1`) carry no evaluator, so they are F2's as they are.
* The step is GlueF1's `StepF1` unchanged: F2 adds no event and no control flow.
* `blockLockF2_of_sim` is `blockLockF1_of_sim` over `InF2D`/`InF2L`, its proof `mid_step`/
  `atTerm_step` with `InstrF2`'s `code_call_sim2`, `call_sim2`, `term_sim_edge2`, `phis_sim2`.
* `R_F2_callee_entry`, `R_F2_main_entry0` (entries; non-`main` parameters are F2 register types, `sigL2?`),
  and the locks `lock_main0_F2`, `lock_main_argc_F2`: the `hlock` premises of
  `GlueF1.e1_main0_F1`/`e1_main_argc_F1`, assembled from the entries and `blockLockF2_of_sim`.

Proofs: the entries are `RelF1`'s with `phiVals2`; `mid_step2`/`atTerm_step2`/`atBlock_mid2` are
`RelF1.mid_step`/`atTerm_step`/`atBlock_mid` with the F2 code step. The one new argument is
`call_args_ptrFree`: the callee's entry is `Sim.L.entryOKa_F2`, which needs pointer-free arguments
(`Sim.L.Val.ptrFreeTop`); an F2 argument has a `tyD2` type, so it is an integer, an aggregate or a
vector of integers.
-/

namespace Equiv.Whole.RelF2

open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock findBlock phiIds codeSlots InF2D InF2L)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.Scope (vblockOf)
open Equiv.Whole.RelF1 (HeadF1 MidBlockF1 AtTermF1 FramesF1 FramesV nCalls nCalls_call atTerm_ret
  termB_indep argsRel_len locals_callWrite nodup_mid_notMem framesF1_resume framesV_resume)
open Equiv.Sim.InstrF2 (phiVals2)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The relation -/

/-- **At a block's entry, F2**: `RelF1.AtBlockF1` with the φ-values read by `phiVals2`. -/
def AtBlockF2 (ι : PtrMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef)
    (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue))
      (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    phiVals2 (locals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel ι sc0 (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    FramesV genv cv.s0 cv.st ∧ FramesF1 m cl.f cl.s0 s ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s X) ∧
    nCalls vb.blk_code ≤ cl.fuel

/-- **The F2 block relation**: `RelF1.R_F1` with `AtBlockF2` for `AtBlockF1`. -/
def R_F2 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (cv : SegV) (cl : SegL) : Prop :=
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    (AtBlockF2 ι m o genv w d cv cl ∨ MidBlockF1 ι F m o genv w d cv cl)

/-! ## Entries -/

/-- **The callee's entries are related, F2** (`RelF1.R_F1_callee_entry` over `InF2D`/`InF2L`). -/
theorem R_F2_callee_entry (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF2D q) (hL : InF2L m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hlen : args.length = vs.length)
    (hpl : vs.length = fng.ty.params.length)
    (hargs : ∀ (j : Nat) (a : dtyp × dvalue) (v : Val) (t : Ty), args[j]? = some a →
      vs[j]? = some v → fng.ty.params[j]? = some t → TyRel a.1 t ∧ ValRel ι a.1 a.2 v)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1) :
    ∃ n, R_F2 ι q ws m F genv o (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) := by
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  have hA : Equiv.Whole.RelEntry.ArgsRel ι args fng.ty.params vs :=
    ⟨hlen, hpl.symm, fun j a t v ha ht hv => hargs j a v t ha hv ht⟩
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  -- Vellvm's graph entry block is `vb`
  have hfind : findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  refine ⟨nCalls vb.blk_code, dfg, w, ⟨hg, hd, hw, hR, rfl, hty, hT⟩, Or.inl ?_⟩
  refine ⟨0, b, vb, sc0, [], vs.toArray,
    (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1),
    hb, hvb, hid, rfl, hsc, by simp [hphi, phiVals2], ?_, ?_, ?_, fun _ => rfl, Nat.le_refl _⟩
  · simpa [addAll, entryL, entryV] using hE
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, enterSt_topFrameEmpty _ _ _ _, ?_⟩
    intro x hx
    simp only [enterSt_active, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (Array.getElem?_eq_some_iff.1 hg).1
    · exact ha x hx


/-! ## Facts of the fragments -/

open Equiv.Corr (defOkD2 blockOkD2 instrOkD2 defNamesD) in
theorem inF2D_def {q : mcfg dtyp} (hD : InF2D q) {d : VDef} (hd : d ∈ q.m_definitions) :
    defOkD2 false (defNamesD q) d = true := by
  unfold InF2D Equiv.Corr.f2frD? at hD
  simp only [Bool.and_eq_true, List.all_eq_true] at hD
  exact hD.1.2 d hd

open Equiv.Corr (defOkD2 blockOkD2 instrOkD2 defNamesD) in
theorem inF2D_hA {q : mcfg dtyp} (hD : InF2D q) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have h := inF2D_def hD hd
  simp only [defOkD2, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

open Equiv.Corr (defOkD2 blockOkD2 instrOkD2 defNamesD) in
theorem inF2D_block {q : mcfg dtyp} (hD : InF2D q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) : blockOkD2 false (defNamesD q) vb = true := by
  have h := inF2D_def hD hd
  simp only [defOkD2, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 vb hvb

open Equiv.Corr (defOkD2 blockOkD2 instrOkD2 defNamesD) in
theorem inF2D_code {q : mcfg dtyp} (hD : InF2D q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    vb.blk_code.all (fun p => instrOkD2 false (some (defNamesD q)) p.1) = true := by
  have h := inF2D_block hD hd hvb
  simp only [blockOkD2, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.2 x hx).1

theorem phis_of_blockOk2 {fr defs} {b : VBlock} (h : Equiv.Corr.blockOkD2 fr defs b = true) :
    b.blk_phis.all (fun ((_, ph), _) => Equiv.Corr.phiOkD2 ph) = true := by
  simp only [Equiv.Corr.blockOkD2, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.1 x hx).1

theorem inF2L_decls {m : Module} (hL : InF2L m) : m.decls.size = 0 := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF2L, Equiv.Corr.bodyL2?, Bool.and_eq_true, beq_iff_eq] at hb
  exact hb.1.1.1.1.2

theorem inF2L_func {m : Module} (hL : InF2L m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL2 false fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF2L, Equiv.Corr.bodyL2?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

theorem inF2L_attrs {m : Module} (hL : InF2L m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.inertAttrsL fn.attrs = true := by
  have := inF2L_func hL hg
  simp only [Equiv.Corr.funcL2, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1

theorem inF2L_norec {m : Module} (hL : InF2L m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [Equiv.Corr.inertAttrsL.norecurse (inF2L_attrs hL hg)]

theorem hM_of_InF2L {m : Module} (hL : InF2L m) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF2L_func hL hg
  simp only [Equiv.Corr.funcL2, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨-, hr⟩, hp⟩, -⟩ := this
  refine ⟨?_, hr⟩
  simpa using hp

theorem hcb_of_InF2L {m : Module} (hL : InF2L m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF2L hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

/-- The parameters of a function of an F2 module are F2 register types (`tyL2`), or `@main`'s
`ptr` (`sigL2?`). -/
theorem inF2L_params {m : Module} (hL : InF2L m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    ∀ t ∈ fn.ty.params, Equiv.Corr.tyL2 t = true ∨ t = .ptr 0 := by
  obtain ⟨-, hs⟩ := hL
  simp only [Equiv.Corr.sigF2L, Equiv.Corr.sigL2?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  intro t ht
  split at this
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] at ht <;> simp at ht
    rcases ht with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact .inl (this.1.2 t ht)

/-- The lanes of a vector of integers are integers. -/
theorem valRelElts_int_noPtr {ι : PtrMap} {sz : positive} :
    ∀ {vs : List dvalue} {ws : List Val}, Equiv.Bridge.ValRelElts ι (.DTYPE_Base (.DTYPE_I sz)) vs ws →
      ws.all (fun l => !(l matches .ptr _)) = true
  | _, _, .nil _ => rfl
  | _, _, .cons hv hs => by
    obtain ⟨p, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape hv
    simpa using valRelElts_int_noPtr hs

/-- Poison at a register type of F2 is pointer-free. -/
theorem poison_ptrFree {t : dtyp} {u : LLVM2Lean.IR.Ty} (hD2 : Equiv.Corr.tyD2 t = true)
    (hu : Equiv.Bridge.toTy? t = some u) : Equiv.Sim.L.Val.ptrFreeTop (Val.poisonOf u) = true := by
  match t, hD2, hu with
  | .DTYPE_Base (.DTYPE_I _), _, hu =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at hu; subst hu; rfl
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I _)), _, hu =>
    simp only [Equiv.Bridge.toTy?, Option.map_some, Option.some.injEq] at hu; subst hu
    simp [Equiv.Sim.L.Val.ptrFreeTop, LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill]
  | .DTYPE_Array false n et, _, hu =>
    simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at hu
    obtain ⟨_, -, rfl⟩ := hu; rfl
  | .DTYPE_Struct false ts, _, hu =>
    simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at hu
    obtain ⟨_, -, rfl⟩ := hu; rfl

/-- A value related at a register type of F2 (`tyD2`) has no pointer at the top level or among
its lanes (`Sim.L.Val.ptrFreeTop`). -/
theorem ptrFreeTop_of_tyD2 {ι : PtrMap} {t : dtyp} {v : dvalue} {w : Val} (hD2 : Equiv.Corr.tyD2 t = true)
    (hv : ValRel ι t v w) : Equiv.Sim.L.Val.ptrFreeTop w = true := by
  cases hv with
  | int => rfl
  | float => simp [Equiv.Corr.tyD2] at hD2
  | double => simp [Equiv.Corr.tyD2] at hD2
  | ptr => simp [Equiv.Corr.tyD2] at hD2
  | none => simp [Equiv.Corr.tyD2] at hD2
  | struct => rfl
  | arr => rfl
  | vec n dt u vs ws _ _ he =>
    match dt, hD2, he with
    | .DTYPE_Base (.DTYPE_I _), _, he => exact valRelElts_int_noPtr he
  | poison _ u hu => exact poison_ptrFree hD2 hu

/-- **The arguments of an F2 call are pointer-free** (`Sim.L.entryOKa`'s premise): every argument
has a register type of F2 (`tyD2`, `callOkD2`), which is neither a pointer nor a vector of
pointers (`ptrFreeTop_of_tyD2`). -/
theorem call_args_ptrFree {ι : PtrMap} {defs : List function_id} {id : instr_id} {dt : dtyp}
    {fe : exp dtyp} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {c : LLVM2Lean.IR.Call}
    {dvs : List dvalue} {vsL : List Val}
    (hcall : Equiv.Corr.callOkD2 defs id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hdl : dvs.length = args.length) (hwl : vsL.length = c.args.length)
    (hpw : ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
        (w : Val), args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → vsL[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel ι p.1.1 dv w)
    (hcl : c.args.length = args.length) :
    ∀ v ∈ vsL, Equiv.Sim.L.Val.ptrFreeTop v = true := by
  have hFa : ∀ p ∈ args, Equiv.Corr.tyD2 p.1.1 = true := by
    intro p hp
    cases fe <;> simp only [Equiv.Corr.callOkD2] at hcall
    rename_i fid
    cases fid <;> simp only [Bool.and_eq_true, List.all_eq_true] at hcall
    all_goals try contradiction
    have := hcall.1.1.2 p hp
    simp only [Equiv.Corr.tatomD2, Bool.and_eq_true] at this
    exact this.1.1
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  have hja : j < args.length := by omega
  have hjc : j < c.args.length := by omega
  have hjd : j < dvs.length := by omega
  obtain ⟨-, hval⟩ := hpw j _ _ _ _ (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjc)
    (List.getElem?_eq_getElem hjd) (List.getElem?_eq_getElem hj)
  exact ptrFreeTop_of_tyD2 (hFa _ (List.getElem_mem hja)) hval

/-! ## The step -/

/-- **At the terminator, F2** (`RelF1.atTerm_step` with `term_sim_edge2`). -/
theorem atTerm_step2 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF2D q) (hL : InF2L m) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF1 ι F m o genv w d cv cl) :
    StepF1 ι F m o (R_F2 ι q ws m F genv o) cv cl := by
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hrun⟩ := hA
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  -- F1's syntactic facts of `d`
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hdef' := inF2D_def hD hdm
  simp only [Equiv.Corr.defOkD2, Bool.and_eq_true] at hdef'
  have hok := inF2D_block hD hdm hmem
  have hokt : Equiv.Corr.termOkD2 vb.blk_term.1.2 = true := by
    simp only [Equiv.Corr.blockOkD2, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD2 p.1.2) = true := by
    intro v hv
    have h := phis_of_blockOk2 (inF2D_block hD hdm hv)
    rw [List.all_eq_true] at h ⊢
    intro x hx; exact h x hx
  have hva := hR.va
  have hra := hR.retAttrs_empty (List.isEmpty_iff.1 hdef'.1.1.1.1)
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hdef'.1.1.1.2
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hdef'.1.1.2)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, termB_indep (Y := Module.call {} m) hterm]
  rcases Equiv.Sim.InstrF2.term_sim_edge2 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) hE hterm hokt hφall hra hfacts.term o s with
    ⟨dt, v, x, hty, hv, hV', hL'⟩ | ⟨-, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hedge⟩
  · -- ret
    exact atTerm_ret ι hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl)) hFV hFL (fun X => (hLX X).trans hL')
  · -- ret void
    exact atTerm_ret ι hTy (hvoid ▸ TyRel.void) ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _)) hFV hFL (fun X => by rw [hrun X, ht]; rfl)
  · -- UB in the terminator
    exact .inr (.inl ⟨msg, why, s, fun r hr k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩)
  · -- jump
    obtain ⟨tt, htt, hne, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : vblockOf w d jj.target = some vbt := by simp [vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hp hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hp hdom
    have hEj := hEnv hpp hnd
    rw [Equiv.Whole.Scope.jump_ctx hW htb hp hdom] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : phiVals2 (locals st) cv.cur vbt.blk_phis = some vs' := by rw [← hcur]; exact hφ'
    refine .inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      nCalls vbt.blk_code, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, Or.inl ?_⟩))
    exact ⟨jj.target, tb, vbt, _, vs', ρ'', s, htb, hvbt, hid, rfl, hsc2, hφc, hEj, hFV, hFL,
      fun _ => rfl, Nat.le_refl _⟩


/-- **A block entry is the middle of the block with nothing before, F2** (`RelF1.atBlock_mid`). -/
theorem atBlock_mid2 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtBlockF2 ι m o genv w d cv cl) :
    MidBlockF1 ι F m o genv w d cv cl := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hrun, hfuel⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨lb, b, vb, sc0', [], vb.blk_code, [], b.insts, withLocals cv.st (addAll (locals cv.st) vs),
    ρ, s, hb, hvb, hcur, hsc, rfl, rfl, by simpa [codeSlots] using hcode, by simpa [codeSlots] using hE,
    fun r _ k => ?_, ?_, hFL, fun X => ?_, hfuel⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.InstrF2.VRun_phis2 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

/-- **In the middle of a block, one step, F2** (`RelF1.mid_step` with `InstrF2`'s code and call steps). -/
theorem mid_step2 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF2D q) (hL : InF2L m) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hM : MidBlockF1 ι F m o genv w d cv cl) :
    StepF1 ι F m o (R_F2 ι q ws m F genv o) cv cl := by
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hf, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode, hins, hCR, hE, hV,
    hFV, hFL, hrun, hfuel⟩ := hM
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ q.m_definitions := List.mem_of_getElem? hd
  have hall := inF2D_code hD hdm hmem
  rw [hcode, List.all_append, Bool.and_eq_true] at hall
  have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hN : (((sc0 ++ codeSlots pre) ++ codeSlots rest).filterMap id).Nodup := by
    rw [hcode] at hNall; simpa [codeSlots, List.append_assoc] using hNall
  have hw0 := hfacts.insts
  rw [hins] at hw0
  obtain ⟨-, hwr⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  rcases Equiv.Sim.InstrF2.code_first_call2 rest hall.2 with hnc |
    ⟨pre', rest', id, dt, fe, args, anns, obs, md, hrest, hpre', hcall, hrest'⟩
  · -- no call left
    rcases Equiv.Sim.InstrF2.prefix_sim2 {} cl.f cl.fn lb _ hE hCR hnc hN hwr with
      ⟨l', ρ', hcl, hE', hV', hL'⟩ | ⟨msg, why, -, hV', hL'⟩
    · refine atTerm_step2 ι q ws m F genv o hC hD hL hH
        ⟨lb, b, vb, sc0, withLocals st l', ρ', s, hb, hvb, hcur, hsc, ?_, ?_, ?_, hFL, fun X => ?_⟩
      · have hctx : cl.fn.endCtx lb = (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) ++
            (isr.map Inst.resultTy).toArray := by
          rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
          simp only [LLVM2Lean.IR.Block.ctx]
          rw [hins]
          simp [Array.append_assoc, List.take_of_length_le]
        rw [hctx, hcode]
        simpa [codeSlots, List.append_assoc] using hE'
      · intro T O r hr k
        refine (hV r hr k).trans ?_
        rw [bind_bind]
        exact hV' r cv.va _ st rfl
      · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
        exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
      · rw [hrun]
        have := hL' X b.term [] o s
        rw [List.append_nil] at this
        rw [this]; rfl
    · refine .inr (.inl ⟨msg, why, s, fun r hr k => ?_, fun X => ?_⟩)
      · refine (hV r hr k).trans ?_
        rw [bind_bind]
        exact hV' r cv.va _ st rfl
      · rw [hrun]
        have := hL' X b.term [] o s
        rw [List.append_nil] at this
        exact this
  · -- a call left: up to it
    subst hrest
    have hN' : ((sc0 ++ codeSlots pre ++ codeSlots pre').filterMap _root_.id).Nodup := by
      have := hN
      simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at this ⊢
      exact (List.nodup_append.1 (by simpa [List.append_assoc] using this)).1
    obtain ⟨isp2, ic, isr2, hisr, -, hI, hCR2, hwc, -, hcs⟩ :=
      Equiv.Sim.InstrF2.code_call_sim2 {} cl.f cl.fn lb _ hE hCR hpre' hN' hwr
    subst hisr
    rcases hcs with ⟨l', ρ', hcl, hE', hV', hL'⟩ | ⟨msg, why, -, hV', hL'⟩
    rotate_left
    · refine .inr (.inl ⟨msg, why, s, fun r hr k => ?_, fun X => ?_⟩)
      · refine (hV r hr k).trans ?_
        rw [bind_bind]
        exact hV' r cv.va _ st rfl
      · rw [hrun]; exact hL' X b.term o s
    have hI0 := hI
    cases hI0 with
    | @call _ _ _ _ _ _ _ c hCRel =>
    obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, hdvs, hdl, hwl, hfty, hpar,
      hva, hpw, hVev, hVpost, hLnt, hLt⟩ :=
      Equiv.Sim.InstrF2.call_sim2 hE' hI hcall hwc (hM_of_InF2L hL) (inF2L_decls hL)
    subst hfe; subst hobs
    obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
      Equiv.Whole.CallGlue.callee_defn hC hT hg (inF2D_hA hD)
    obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
    obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
    have hcl_len : c.args.length = args.length := argsRel_len hAR
    have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
      simp [Equiv.Sim.Call.callArgs, hdl]
    have hpf : ∀ v ∈ vsL, Equiv.Sim.L.Val.ptrFreeTop v = true :=
      call_args_ptrFree hcall hdl hwl hpw hcl_len
    have hfun := hFV
    obtain ⟨-, hgst, -⟩ := hfun
    obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
    obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
    obtain ⟨b0, hb0'⟩ := hb0 bg hbg
    -- LLVM2Lean: the call step, `tail` or not
    have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
        FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
        (blockStep (stepI {} m X cl.f cl.fn lb ρ'
          (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ'.push v) isr2) (.call c))).run o s =
          Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o s) kL ∧
        ∀ (v : dvalue) (w : Val) (s₂ : St), ValRel ι dt v w → FrameBack s s₂ →
          kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ'.push w) isr2)).run o s₂ := by
      intro X
      by_cases ht : c.tail = .tail
      · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
          (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ'.push v) isr2) o s
          (hcb_of_InF2L hL hf)
        rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hFL.2.2.2.2.1] at h1
        refine ⟨kL, h1, fun v w s₂ hv hfb => ?_⟩
        rw [h2 v w s₂ hv, (framesF1_resume hFL hfb).2.2]
      · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
          (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ'.push v) isr2) o s
        exact ⟨kL, h1, fun v w s₂ hv _ => h2 v w s₂ hv⟩
    refine .inr (.inr (.inr ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
      fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
        (fun _ => denote_terminator vb.blk_term)),
      withLocals st l', dfg, b0, g, fng, vsL, c.args.map (·.ty), s,
      fun X => Classical.choose (hLc X), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg, ?_, ?_, ?_,
      ?_, ?_⟩))
    · -- Vellvm up to the call event
      intro T O r hr k
      refine (hV r hr k).trans ?_
      rw [bind_bind]
      refine (hV' r cv.va _ st rfl).trans ?_
      rw [denote_code_cons, bind_bind]
      have hfv' : Maps.lookup (Name sN) (globals (withLocals st l')) = some fv := by
        show RM.find _ (globals st) = _
        rw [hgst, ← hnm]; exact hfv
      refine (hVev r cv.va _ (withLocals st l') fv rfl hfv').trans ?_
      simp only [bind_bind]
      exact TauTo.refl _
    · rw [hccs]; exact hccv
    · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
    · exact Equiv.Sim.L.entryOKa_F2 (inF2L_norec hL) rfl
        (Equiv.Corr.inertAttrsL.meet_speculatable (inF2L_attrs hL hg))
        (by rw [hwl, hfty, hpar, List.length_map]) hpf (hM_of_InF2L hL g fng hg).1
        (by rw [hfty]; exact hva)
    · exact NorecOK.of_module (inF2L_norec hL) hFL.2.2.2.2.2
    · intro X
      rw [hrun, hL' X b.term o s]
      exact (Classical.choose_spec (hLc X)).1
    · refine R_F2_callee_entry ι q ws m F genv o hC hD hL hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL
        (by rw [hca_len, hwl, hcl_len]) (by rw [hwl, hfty, hpar, List.length_map]) ?_
        (withLocals st l') hgst s hFL.2.2.2.2.2
      intro j a v t ha hv ht
      simp only [Equiv.Sim.Call.callArgs] at ha
      obtain ⟨ha1, ha2⟩ := List.getElem?_zip_eq_some.1 ha
      rw [List.getElem?_map] at ha1
      obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 ha1
      rw [hfty, hpar, List.getElem?_map] at ht
      obtain ⟨a', ha', hae⟩ := Option.map_eq_some_iff.1 ht
      have := hpw j p a' a.2 v hp ha' ha2 hv
      rw [← hpe, ← hae]; exact this
    · intro v wr st2 fm s2 hv hfr hls hgl hfb
      have hx : ∀ x, id = .IId x → x ∉ (sc0 ++ codeSlots pre ++ codeSlots pre').filterMap _root_.id := by
        intro x hid
        subst hid
        have h := hN
        simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
        exact nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
      have hfn := nCalls_call pre' rest' id dt (EXP_Ident (ID_Global (Name sN))) args anns [] md
      refine ⟨nCalls rest', by omega, d, w, hH, Or.inr ⟨lb, b, vb, sc0, pre ++ pre' ++
        [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name sN))) args anns []), md)], rest',
        isp ++ isp2 ++ [.call c], isr2,
        Equiv.Sim.Call.callWrite id v (retSt (withLocals st l') st2 fm), ρ'.push wr, s2,
        hb, hvb, hcur, hsc, by rw [hcode]; simp, by rw [hins]; simp, ?_, ?_, ?_, ?_,
        (framesF1_resume hFL hfb).1, fun X => (Classical.choose_spec (hLc X)).2 v wr s2 hv hfb,
        Nat.le_refl _⟩⟩
      · simpa [codeSlots, List.append_assoc] using hCR2
      · rw [locals_callWrite, locals_retSt, locals_withLocals]
        cases id with
        | IId x =>
          have := EnvRel.push hE' (hx x rfl) htyr hv
          simpa [codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf, Inst.resultTy]
            using this
        | IVoid n =>
          have := EnvRel.push_none (ι := ι) (t := c.fty.ret) (w := wr) hE'
          simpa [codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf, Inst.resultTy]
            using this
      · intro T O r hr k
        simp only [bind_bind]
        exact hVpost r _ _ v
      · exact (framesV_resume (s0 := cv.s0) (st1 := withLocals st l') hFV hgl id v).1


/-- **`R_F2` is closed under `StepF1`** (`RelF1.blockLockF1_of_sim` over `InF2D`/`InF2L`). -/
theorem blockLockF2_of_sim (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF2D q) (hL : InF2L m) :
    ∀ cv cl, R_F2 ι q ws m F genv o cv cl → StepF1 ι F m o (R_F2 ι q ws m F genv o) cv cl := by
  rintro cv cl ⟨d, w, hH, hA | hM⟩
  · exact mid_step2 ι q ws m F genv o hC hD hL hH (atBlock_mid2 ι q ws m F genv o hH hA)
  · exact mid_step2 ι q ws m F genv o hC hD hL hH hM

/-- **`@main`'s entry pair is in `R_F2`** (`RelF1.R_F1_main_entry0`). -/
theorem R_F2_main_entry0 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f') :
    ∃ n, R_F2 ι q ws m F s0.2.2 o (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n) := by
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hdf] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ :=
    Equiv.Whole.RelInit.R_init0 ι hR hW hargs (by rw [hty]) s0 σ2
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : findBlock df.df_instrs.init df.df_instrs.blks = some vb := by
    have h := hvb
    simp only [vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hty' : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by
    rw [hty]; exact TyRel.int 32
  refine ⟨nCalls vb.blk_code, df, w, ⟨hf, hdf, hw, hR, rfl, hty', hT⟩, Or.inl ?_⟩
  refine ⟨0, b, vb, sc0, [], (([] : List Val).toArray),
    (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1),
    hb, hvb, hid, rfl, hsc, by simp [hphi, phiVals2], ?_, ?_, ?_, fun _ => rfl, Nat.le_refl _⟩
  · simpa [addAll, entryMainV, entryL] using hE
  · exact ⟨⟨⟨f', hσ⟩, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, enterSt_topFrameEmpty _ _ _ _, ?_⟩
    intro x hx
    simp only [enterSt_active, List.mem_cons, hact] at hx
    rcases hx with rfl | hx
    · exact (Array.getElem?_eq_some_iff.1 hf).1
    · exact absurd hx List.not_mem_nil


/-! ## The locks -/

/-- **The lock for `i32 main()` in F2**: the `hlock` premise of `GlueF1.e1_main0_F1`
(`RelF1.lock_main0_F1` over `InF2D`/`InF2L`). -/
theorem lock_main0_F2 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF2D q) (hL : InF2L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : SegV → SegL → Prop,
        (∃ n, R (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1 ι F m o R cv cl := by
  intro o F s0 σ2 va f' s1 hT _ _ _ hact hσ
  exact ⟨R_F2 ι q ws m F s0.2.2 o,
    R_F2_main_entry0 ι q ws m hC df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 hT hact hσ,
    blockLockF2_of_sim ι q ws m F s0.2.2 o hC hD hL⟩

/-- **The lock for `i32 main(i32, ptr)` in F2** (`RelF1.lock_main_argc_F1` over `InF2D`/`InF2L`):
the `hlock` premise of `GlueF1.e1_main_argc_F1`. The proof is `lock_main_argc_F1`'s with
`R_F2_callee_entry` and `blockLockF2_of_sim`. -/
theorem lock_main_argc_F2 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF2D q) (hL : InF2L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (_hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ (ι' : PtrMap) (R : SegV → SegL → Prop),
        (∃ n, R (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ cv cl, R cv cl → StepF1 ι' F m o R cv cl := by
  intro o F s0 pv pl s1 hT _ _ _ hact _ ⟨a, aid, hpv⟩ hpl
  let ι' := Equiv.Whole.Rel.argvMap aid a pl
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  refine ⟨ι', R_F2 ι' q ws m F s0.2.2 o, ?_, blockLockF2_of_sim ι' q ws m F s0.2.2 o hC hD hL⟩
  refine R_F2_callee_entry ι' q ws m F s0.2.2 o hC hD hL hT hf hdf hb0 _ hret _ _ rfl
    (by rw [hty]; rfl) ?_ s0 rfl s1 ?_
  · intro j x v t hx hv ht
    rw [hty] at ht
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.int 32, Equiv.Whole.RelInit.valRel_argc ι'⟩
    | 1, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      refine ⟨TyRel.ptr, ?_⟩
      rw [hpv]; exact .ptr _ _ (Equiv.Whole.Rel.ptrRel_argv a aid pl hpl)
    | n+2, _, _, ht => simp at ht
  · intro x hx; rw [hact] at hx; exact absurd hx List.not_mem_nil

end Equiv.Whole.RelF2
