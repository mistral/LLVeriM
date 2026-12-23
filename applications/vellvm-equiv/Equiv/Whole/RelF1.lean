import Equiv.Whole.GlueF1
import Equiv.Whole.CallGlue
import Equiv.Whole.Rel
import Equiv.Whole.Scope
import Equiv.Sim.CodeCall
import Equiv.Sim.CodeCallFr
import Equiv.Whole.RelEntry

/-!
# The relation `R_F1` closed under `StepF1`

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound), including
`mid_step`, `lock_main0_F1`, `atTerm_step`, and the frame lemmas.

`GlueF1.e1_main0_F1` asks for a relation between Vellvm's and LLVM2Lean's block segments
(`SegV`, `SegL`) that relates `@main`'s entries and is closed under `StepF1`. This file states it.

**`R_F1`** relates `cv` and `cl` when, for the function `cl.f` (`cl.fn`) of `m`, related by
`FuncRel` to the definition `dfg` of `q` with witness `w` (the same index in `q.m_definitions`, `m.funcs`
and `ws`: `CorrWith`'s `Forall3`):
* Vellvm's block map is `dfg`'s, its return type is related to `cl.fn`'s, `F` is a function
  table of `q` at `genv` (`FunTable`) and `genv` is the caller's global environment;
* and either **at a block's entry** (`AtBlockF1`), as F0's `Rel.R`: Vellvm runs `denote_block vb`
  from `cv.fr`, the φ-values are defined and the environments agree on the entry scope
  `sc0` of the block, before its code (EnvRel at the φs' result, after Vellvm's `addAll`);
* or **in the middle of a block, after a call** (`MidBlockF1`): the block's code is `pre ++ rest`,
  LLVM2Lean's instructions `isp ++ isr`, `rest` and `isr` are related at the scope extended by
  `pre`, the environments agree there, Vellvm's segment reaches `denote_code rest; term` and
  LLVM2Lean's run is `instsB … isr`, at every call meaning `X`.
In both positions Vellvm's state is in the callee's frame (`RetFrame cv.s0`, the globals `genv`),
LLVM2Lean's has the function's frame, activation and active entry on top of `cl.s0`'s
(`FramesF1`, so that `leaveU` gives `FrameBack`), an innermost memory frame with no block
(`TopFrameEmpty`; F1 has no `alloca` and the `tail` hide is the identity), and every
active function is in `m` (`activeOK`, for `NorecOK` at the next call). `cl.fuel` bounds the calls
left in the block (`nCalls`), which `StepF1`'s resume clause decreases.

**`blockLockF1_of_sim`**: for `q` and `m` related by `CorrWith` and in F1 on both sides, every
`R_F1` pair makes a `StepF1` step. The cases:
1. no call left: `code_sim`, then `term_sim_edge` (ret, UB, jump), or `ret void` (F1 only,
   `VRun_term_ret_void`, `TermRel.retVoid`);
2. a call left: `code_call_sim` to the call, then `call_sim` (V to the event, L `blockStep_call_F1`,
   `_tail` with `hide_of_topFrameEmpty`), the callee through `CallGlue.callee_of_site` and its entry
   through `R_F1_callee_entry`; the resume through `call_resume_env` into `MidBlockF1`.

`R_F1_callee_entry` states that the callee's entries are `R_F1`-related.

**One spine for F1 and F1fr**: the code-step spine is stated once,
over a runner property `P` (the runners Vellvm's facts are asked of: `StepF1G P`, `AtTermF1G P`)
and the fragment flag `fr` (`f1frD? fr`, `bodyL? fr true`; at `fr = true` the oracle is
`Orc.zero` and `P`'s runners satisfy the draw law): `R_F1_callee_entryG`, `atTerm_retG`,
`atTerm_retVoidG`, `atTerm_stepG`, `mid_stepG` and `blockLockF1G_of_sim`, with the code prefix by
`CodeCallFr.prefix_simG`/`code_call_simG`. The theorems of this file are their instances at
`ctxEq` and `fr = false`, with their names and statements unchanged; `RelF1fr`'s are the instances
at `F1fr.goodP` and `fr = true`.
-/

namespace Equiv.Whole.RelF1

open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock findBlock phiIds codeSlots blockOkD CodeRel InF1D InF1L)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.Scope (vblockOf)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
open Equiv.Corr (defOkD defNamesD instrOkD)

/-! ## The relation -/

/-- A call instruction. -/
def isCallD : instr dtyp → Bool
  | .INSTR_Call .. => true
  | _ => false

/-- The number of calls in a code: the bound on `StepF1`'s resumes in a block. -/
def nCalls (c : code dtyp) : Nat := (c.filter (fun p => isCallD p.1.2)).length

/-- LLVM2Lean's frame invariants of function `g` called from `s0`: its memory frame, activation and
active entry on top of `s0`'s, the exit handlers unchanged; the innermost memory frame holds no
block (F1 has no `alloca`); every active function is in `m`. -/
def FramesF1 (m : Module) (g : FnId) (s0 s : St) : Prop :=
  (∃ fr, s.mem.frames = fr :: s0.mem.frames) ∧ s.active = g :: s0.active ∧
    (∃ x, s.acts = x :: s0.acts) ∧ s.atexit = s0.atexit ∧ TopFrameEmpty s.mem ∧ activeOK m s

/-- Vellvm's frame invariants of a function called from `s0`: `RetFrame` and the global
environment `genv`. -/
def FramesV (genv : rmap dvalue) (s0 st : FusedS) : Prop :=
  RetFrame s0 st ∧ globals st = genv ∧ globals s0 = genv

/-- **At a block's entry** (F0's `Rel.R`, on segments). -/
def AtBlockF1 (ι : PtrMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef)
    (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue))
      (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    phiVals (locals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel ι sc0 (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    FramesV genv cv.s0 cv.st ∧ FramesF1 m cl.f cl.s0 s ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s X) ∧
    nCalls vb.blk_code ≤ cl.fuel

/-- **In a block, after a call**: the rest `rest` of the code (`isr` on LLVM2Lean's side), then the
terminator. -/
def MidBlockF1 (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    CodeRel m (sc0 ++ codeSlots pre) rest isr ∧
    EnvRel ι (sc0 ++ codeSlots pre)
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    FramesV genv cv.s0 st ∧ FramesF1 m cl.f cl.s0 s ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m X cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    nCalls rest ≤ cl.fuel

/-- The function-level part of `R_F1`: `cl.f` is the function `cl.fn` of `m`, related by `FuncRel`
(witness `w`) to the definition `d` of `q`; Vellvm's block map is `d`'s, the return types are
related and `F` is a function table of `q` at `genv`. -/
def HeadF1 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (w : FnWit) (d : VDef)
    (cv : SegV) (cl : SegL) : Prop :=
  m.funcs[cl.f]? = some cl.fn ∧ q.m_definitions[cl.f]? = some d ∧ ws[cl.f]? = some w ∧
    FuncRel m w d cl.fn ∧ cv.bmap = ocfg_map d.df_instrs.blks ∧ TyRel cv.dt cl.fn.ty.ret ∧
    FunTable q F genv

/-- **The F1 block relation** (module docstring). -/
def R_F1 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (cv : SegV) (cl : SegL) : Prop :=
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    (AtBlockF1 ι m o genv w d cv cl ∨ MidBlockF1 ι F m o genv w d cv cl)

/-- **At a block's terminator** (not part of `R_F1`; the meeting point of the lemmas below): the
code is done, the environments agree at the block's full scope, Vellvm's segment reaches the
terminator and LLVM2Lean's run is `termB`. -/
def AtTermF1 (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    EnvRel ι (sc0 ++ codeSlots vb.blk_code) (cl.fn.endCtx lb) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    FramesV genv cv.s0 st ∧ FramesF1 m cl.f cl.s0 s ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ b.term)).run o s)

/-- **At a block's terminator, over a runner property `P`**: `AtTermF1` with
Vellvm's fact for the runners with `P F`. `AtTermF1` is it at `ctxEq`, `RelF1fr.AtTermF1Fr` at
`F1fr.goodP` (both definitionally: `atTermF1_iff`, `RelF1fr.atTermF1Fr_iff`). -/
def AtTermF1G (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    EnvRel ι (sc0 ++ codeSlots vb.blk_code) (cl.fn.endCtx lb) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), P F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    FramesV genv cv.s0 st ∧ FramesF1 m cl.f cl.s0 s ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ b.term)).run o s)

/-- `AtTermF1` is `AtTermF1G` at `ctxEq` (definitionally). -/
theorem atTermF1_iff (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    AtTermF1 ι F m o genv w d cv cl ↔ AtTermF1G (fun F => ctxEq F) ι F m o genv w d cv cl := Iff.rfl


/-! ## The callee's entry -/

/-- **The callee's entries are related**, with no fragment premise. One proof covers
`R_F1_callee_entry` and `RelF1fr.R_F1_callee_entry_fr`. The premise
`∃ n, R (entryV …) (entryL …)` of `StepF1`'s call alternative, for a callee `g` of `m`
(definition `dfg` of `q`) called at return type `dt` with Vellvm arguments `args` and LLVM2Lean
arguments `vs` (pointwise related), from caller states `st1` (globals `genv`) and `s1` (every active
function in `m`). -/
theorem R_F1_callee_entryG (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hlen : args.length = vs.length)
    (hpl : vs.length = fng.ty.params.length)
    (hargs : ∀ (j : Nat) (a : dtyp × dvalue) (v : Val) (t : Ty), args[j]? = some a →
      vs[j]? = some v → fng.ty.params[j]? = some t → TyRel a.1 t ∧ ValRel ι a.1 a.2 v)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1) :
    ∃ n, R_F1 ι q ws m F genv o (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) := by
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
    hb, hvb, hid, rfl, hsc, by simp [hphi, phiVals], ?_, ?_, ?_, fun _ => rfl, Nat.le_refl _⟩
  · simpa [addAll, entryL, entryV] using hE
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, enterSt_topFrameEmpty _ _ _ _, ?_⟩
    intro x hx
    simp only [enterSt_active, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (Array.getElem?_eq_some_iff.1 hg).1
    · exact ha x hx


/-- **The callee's entries are related**: the premise `∃ n, R (entryV …) (entryL …)` of
`StepF1`'s call alternative, for a callee `g` of `m` (definition `dfg` of `q`) called at return
type `dt` with Vellvm arguments `args` and LLVM2Lean arguments `vs` (pointwise related), from
caller states `st1` (globals `genv`) and `s1` (every active function in `m`). (`R_F1_callee_entryG`; `hD` and `hL` are not used) -/
theorem R_F1_callee_entry (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF1D q) (hL : InF1L m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hlen : args.length = vs.length)
    (hpl : vs.length = fng.ty.params.length)
    (hargs : ∀ (j : Nat) (a : dtyp × dvalue) (v : Val) (t : Ty), args[j]? = some a →
      vs[j]? = some v → fng.ty.params[j]? = some t → TyRel a.1 t ∧ ValRel ι a.1 a.2 v)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1) :
    ∃ n, R_F1 ι q ws m F genv o (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) :=
  R_F1_callee_entryG ι q ws m F genv o hC hT hg hd hb0 dt hty args vs hlen hpl hargs st1 hgl s1 ha

/-! ## The frame lemmas -/

/-- **Return**: leaving a function in F1 gives back the caller's frames (`StepF1`'s `FrameBack`). -/
theorem framesF1_leave [Who] {m : Module} {g : FnId} {fn : Func} {s0 s : St} (o : Orc)
    (hF : FramesF1 m g s0 s) (hva : fn.ty.varargs = false) (hnr : fn.attrs.noreturn = false)
    (hpa : fn.paramAttrs.all (· == {}) = true) (hra : fn.retAttrs = {}) (ρ : Env) (v : Val) :
    ∃ s', (leaveU fn ρ (Ret.ret v)).run o s = .ret [] (.ok (), s') ∧ FrameBack s0 s' := by
  obtain ⟨⟨fr, hfr⟩, hac, ⟨x, hxs⟩, hat, -, -⟩ := hF
  obtain ⟨s', hrun, -, h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := fn) (o := o) (ρ := ρ) (v := v) hva hnr hpa hra hfr hac hxs
  exact ⟨s', hrun, h2, h3, h4.trans hat, h1⟩

/-- **Resume, LLVM2Lean**: a callee that returned with the frames back keeps the caller's frame
invariants, and the `tail` hide/reveal is the identity. -/
theorem framesF1_resume {m : Module} {g : FnId} {s0 s s2 : St} (hF : FramesF1 m g s0 s)
    (hb : FrameBack s s2) :
    FramesF1 m g s0 s2 ∧ s.setMem (s.hideMem true) = s ∧ s2.setMem (s2.hideMem false) = s2 := by
  obtain ⟨⟨fr, hfr⟩, hac, ⟨x, hxs⟩, hat, ⟨tf, tfs, htf, hte⟩, hok⟩ := hF
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have ht2 : TopFrameEmpty s2.mem := ⟨tf, tfs, b4.trans htf, hte⟩
  refine ⟨⟨⟨fr, b4.trans hfr⟩, b1.trans hac, ⟨x, b2.trans hxs⟩, b3.trans hat, ht2, ?_⟩, ?_, ?_⟩
  · intro y hy; rw [b1] at hy; exact hok y hy
  · rw [St.hideMem_of_empty ⟨tf, tfs, htf, hte⟩]; rfl
  · rw [St.hideMem_of_empty ht2]; rfl

/-- **Resume, Vellvm**: after `retSt` (and the result's write), the caller's frame invariants. -/
theorem framesV_resume {genv : rmap dvalue} {s0 st1 st2 : FusedS}
    {fm : Vellvm.Semantics.Implementations.Memory.Frame} (hF : FramesV genv s0 st1)
    (hg : st2.2.2 = st1.2.2) (id : instr_id) (v : dvalue) :
    FramesV genv s0 (Equiv.Sim.Call.callWrite id v (retSt st1 st2 fm)) ∧
      locals (retSt st1 st2 fm) = locals st1 := by
  obtain ⟨hR, hg1, hg0⟩ := hF
  refine ⟨⟨?_, ?_, hg0⟩, rfl⟩
  · cases id <;> exact hR
  · cases id <;> exact hg.trans hg1

/-! ## The terminator (`ret` cases) -/

/-- `termB` reads the call meaning only in `invoke`, which has no Vellvm counterpart (`TermRel`). -/
theorem termB_indep [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {ρ : Env}
    {X Y : CallTarget → M Ret} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {src : block_id} {ret : Ty} {vt : terminator dtyp} {t : Term}
    (hT : Equiv.Corr.TermRel m bs w sc src ret vt t) :
    termB cfg m X f fn ρ t = termB cfg m Y f fn ρ t := by
  cases hT <;> rfl

/-- **`ret`**: a block that returns `x` on LLVM2Lean's side (`leaveB`) and `v` on
Vellvm's, related at a type of the function's return type, makes `StepF1G P`'s alternative 1, for every runner property `P`. -/
theorem atTerm_retG (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {genv : rmap dvalue} {R : SegV → SegL → Prop} {cv : SegV} {cl : SegL}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {x : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel ι dt v x)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), P F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF1 m cl.f cl.s0 s)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret x))).run o s) :
    StepF1G P ι F m o R cv cl := by
  letI : Who := Who.main
  obtain ⟨s', hlv, hfb⟩ := framesF1_leave o hFL hva hnr hpa hra ρ x
  have hdt : dt = cv.dt := TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl ⟨v, x, st, s', hV, hRF, ?_, fun X => ?_, hfb, hv⟩
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl

/-- **`ret`**: a block that returns `x` on LLVM2Lean's side (`leaveB`) and `v` on
Vellvm's, related at a type of the function's return type, makes `StepF1`'s alternative 1. (`atTerm_retG` at `ctxEq`) -/
theorem atTerm_ret (ι : PtrMap) {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {genv : rmap dvalue} {R : SegV → SegL → Prop} {cv : SegV} {cl : SegL}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {x : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel ι dt v x)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF1 m cl.f cl.s0 s)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret x))).run o s) :
    StepF1 ι F m o R cv cl :=
  atTerm_retG (fun F => ctxEq F) ι hTy hty hv hva hnr hpa hra hV hFV hFL hL

/-- **`ret void`**, F1 only: Vellvm's terminator `vt` is `ret void` and LLVM2Lean's
`ret` with no operand, in a function returning `void`; `StepF1G P`'s alternative 1 (`ValRel.none`). -/
theorem atTerm_retVoidG (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (ι : PtrMap) {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : SegV → SegL → Prop} {cv : SegV} {cl : SegL}
    {st : FusedS} {ρ : Env} {s : St} (vt : (instr_id × terminator dtyp) × List (metadata dtyp))
    (hvt : vt.1.2 = .TERM_Ret_void)
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hvoid : cl.fn.ty.ret = .void)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), P F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (ITree.bind (denote_terminator vt) k) st))
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF1 m cl.f cl.s0 s)
    (hL : ∀ X, cl.run X =
      (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ (.ret none))).run o s) :
    StepF1G P ι F m o R cv cl := by
  obtain ⟨⟨iid, t⟩, md⟩ := vt
  simp only at hvt; subst hvt
  refine atTerm_retG P ι hTy (hvoid ▸ TyRel.void) ValRel.none hva hnr hpa hra
    (fun r hr k => (hV r hr k).trans (by rw [VRun_term_ret_void]; exact .refl _)) hFV hFL
    (fun X => (hL X).trans rfl)

/-- **`ret void`**, F1 only: Vellvm's terminator `vt` is `ret void` and LLVM2Lean's
`ret` with no operand, in a function returning `void`; `StepF1`'s alternative 1 (`ValRel.none`). (`atTerm_retVoidG` at `ctxEq`) -/
theorem atTerm_retVoid (ι : PtrMap) {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : SegV → SegL → Prop} {cv : SegV} {cl : SegL}
    {st : FusedS} {ρ : Env} {s : St} (vt : (instr_id × terminator dtyp) × List (metadata dtyp))
    (hvt : vt.1.2 = .TERM_Ret_void)
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hvoid : cl.fn.ty.ret = .void)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (ITree.bind (denote_terminator vt) k) st))
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF1 m cl.f cl.s0 s)
    (hL : ∀ X, cl.run X =
      (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ (.ret none))).run o s) :
    StepF1 ι F m o R cv cl :=
  atTerm_retVoidG (fun F => ctxEq F) ι vt hvt hTy hvoid hva hnr hpa hra hV hFV hFL hL

/-- **At the terminator, one step**: `ret` (alternative 1, `term_sim_edge` then `atTerm_ret`),
`ret void` (alternative 1, F1 only: `atTerm_retVoid`), UB (alternative 2) or a jump (alternative 3,
to an `AtBlockF1` pair: `Edge.wf_ok`, `jump_scope`, `jump_nodup`, `jump_ctx`, fuel `nCalls` of the
target block), for the runner property `P` and either flag `fr` of `f1frD?`. The F1 analogue of F0's `Rel.blockLock_of_sim` after `code_sim`. -/
theorem atTerm_stepG (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (fr : Bool) (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : Equiv.Corr.f1frD? fr q = true) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF1G P ι F m o genv w d cv cl) :
    StepF1G P ι F m o (R_F1 ι q ws m F genv o) cv cl := by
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
  have hdef : Equiv.Corr.defOkD fr (some (Equiv.Corr.defNamesD q)) d = true := by
    have h := hD
    unfold Equiv.Corr.f1frD? at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.1.2 d (List.mem_of_getElem? hd)
  have hdef' := hdef
  simp only [Equiv.Corr.defOkD, Bool.and_eq_true] at hdef'
  have hblks : d.df_instrs.blks.all (blockOkD fr (some (Equiv.Corr.defNamesD q))) = true :=
    hdef'.2
  have hok := List.all_eq_true.1 hblks vb hmem
  have hokt : Equiv.Corr.termOkD true vb.blk_term.1.2 = true := by
    simp only [blockOkD, Bool.and_eq_true] at hok; simpa using hok.2.1
  have hφall : ∀ v ∈ d.df_instrs.blks,
      v.blk_phis.all (fun p => Equiv.Corr.phiOkD p.1.2) = true := by
    intro v hv
    have h := Equiv.Corr.phis_of_blockOk (List.all_eq_true.1 hblks v hv)
    rw [List.all_eq_true] at h ⊢
    intro x hx; exact h x hx
  have hva := hR.va
  have hra := hR.retAttrs_empty (List.isEmpty_iff.1 hdef'.1.1.1.1)
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hdef'.1.1.1.2
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hdef'.1.1.2)
  by_cases hvoid : vb.blk_term.1.2 = .TERM_Ret_void
  · -- `ret void`
    have hrv : b.term = .ret none ∧ cl.fn.ty.ret = .void := by
      generalize hbt : b.term = t at hterm
      rw [hvoid] at hterm
      cases hterm with
      | retVoid h => exact ⟨rfl, h⟩
    exact atTerm_retVoidG P ι vb.blk_term hvoid hTy hrv.2 hva hnr hpa' hra hV hFV hFL
      (fun X => by rw [hrun X, hrv.1])
  · have hokf : Equiv.Corr.termOkD false vb.blk_term.1.2 = true := by
      generalize vb.blk_term.1.2 = vt at hokt hvoid
      cases vt <;> simp_all [Equiv.Corr.termOkD]
    have hLX : ∀ X, cl.run X =
        (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
      fun X => by rw [hrun X, termB_indep (Y := Module.call {} m) hterm]
    rcases Equiv.Sim.Term.term_sim_edge (cfg := {}) (call := Module.call {} m) (f := cl.f)
        (iid := vb.blk_term.1.1) (md := vb.blk_term.2) hE hterm hokf hφall hra hfacts.term o s with
      ⟨dt, v, x, hty, hv, hV', hL'⟩ | ⟨msg, why, hV', hL'⟩ |
      ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hedge⟩
    · -- ret
      exact atTerm_retG P ι hTy hty hv hva hnr hpa' hra
        (fun r hr k => (hV r hr k).trans (hV' r k _ rfl)) hFV hFL (fun X => (hLX X).trans hL')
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
      have hφc : phiVals (locals st) cv.cur vbt.blk_phis = some vs' := by rw [← hcur]; exact hφ'
      refine .inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, hfind,
        fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
        nCalls vbt.blk_code, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, Or.inl ?_⟩))
      exact ⟨jj.target, tb, vbt, _, vs', ρ'', s, htb, hvbt, hid, rfl, hsc2, hφc, hEj, hFV, hFL,
        fun _ => rfl, Nat.le_refl _⟩

/-- **At the terminator, one step**: `ret` (alternative 1, `term_sim_edge` then `atTerm_ret`),
`ret void` (alternative 1, F1 only: `atTerm_retVoid`), UB (alternative 2) or a jump (alternative 3,
to an `AtBlockF1` pair: `Edge.wf_ok`, `jump_scope`, `jump_nodup`, `jump_ctx`, fuel `nCalls` of the
target block). The F1 analogue of F0's `Rel.blockLock_of_sim` after `code_sim`. (`atTerm_stepG` at `ctxEq`, `fr = false`) -/
theorem atTerm_step (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF1D q) (hL : InF1L m) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF1 ι F m o genv w d cv cl) :
    StepF1 ι F m o (R_F1 ι q ws m F genv o) cv cl :=
  atTerm_stepG (fun F => ctxEq F) false ι q ws m F genv o hC hD hH hA

/-! ## The code -/

/-- The number of calls of a code with a call. -/
theorem nCalls_call (pre rest : code dtyp) (id : instr_id) (dt : dtyp) (fe : exp dtyp)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) :
    nCalls (pre ++ ((id, .INSTR_Call (dt, fe) args anns obs), md) :: rest) =
      nCalls pre + nCalls rest + 1 := by
  simp [nCalls, List.filter_append, isCallD]; omega

/-- **A block's entry is the middle of the block with nothing before**: the φs run on Vellvm's side
(`VRun_phis`), LLVM2Lean's block is `instsB … b.insts` (`fnBody_insts`). -/
theorem atBlock_mid (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtBlockF1 ι m o genv w d cv cl) :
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
    refine (VRun_phis r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

/-! ### Facts of the fragments used at a call

Over the flag `fr` of `f1frD?`/`bodyL?`; the F1 facts below and `RelF1fr`'s F1fr
facts are their instances. -/

theorem f1frD_def {fr : Bool} {q : mcfg dtyp} (hD : Equiv.Corr.f1frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) : defOkD fr (some (defNamesD q)) d = true := by
  unfold Equiv.Corr.f1frD? at hD
  simp only [Bool.and_eq_true, List.all_eq_true] at hD
  exact hD.1.2 d hd

theorem f1frD_hA {fr : Bool} {q : mcfg dtyp} (hD : Equiv.Corr.f1frD? fr q = true) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have h := f1frD_def hD hd
  simp only [defOkD, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

theorem f1frD_block {fr : Bool} {q : mcfg dtyp} (hD : Equiv.Corr.f1frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    blockOkD fr (some (defNamesD q)) vb = true := by
  have h := f1frD_def hD hd
  simp only [defOkD, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 vb hvb

theorem f1frD_code {fr : Bool} {q : mcfg dtyp} (hD : Equiv.Corr.f1frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    vb.blk_code.all (fun p => instrOkD fr (some (defNamesD q)) p.1) = true := by
  have h := f1frD_block hD hd hvb
  simp only [blockOkD, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.2 x hx).1

theorem bodyL1_funcL {fr : Bool} {m : Module} (hL : Equiv.Corr.bodyL? fr true m = true) {g : FnId}
    {fn : Func} (hg : m.funcs[g]? = some fn) : Equiv.Corr.funcL fr true fn = true := by
  have := Array.all_eq_true.mp (Equiv.Corr.bodyL?_funcs hL) g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

theorem bodyL1_attrs {fr : Bool} {m : Module} (hL : Equiv.Corr.bodyL? fr true m = true) {g : FnId}
    {fn : Func} (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  have := bodyL1_funcL hL hg
  simp only [Equiv.Corr.funcL, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1

theorem bodyL1_norec {fr : Bool} {m : Module} (hL : Equiv.Corr.bodyL? fr true m = true) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.getElem_of_mem hfn
  have hg' : m.funcs[g]? = some fn := by
    rw [Array.getElem?_eq_some_iff]
    exact ⟨by simpa using hg.1, by simpa using hg.2⟩
  simp [Equiv.Corr.inertAttrsL.norecurse (bodyL1_attrs hL hg')]

theorem bodyL1_hM {fr : Bool} {m : Module} (hL : Equiv.Corr.bodyL? fr true m = true) :
    ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := bodyL1_funcL hL hg
  simp only [Equiv.Corr.funcL, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨-, hr⟩, hp⟩, -⟩ := this
  refine ⟨?_, hr⟩
  simpa using hp

theorem bodyL1_hcb {fr : Bool} {m : Module} (hL : Equiv.Corr.bodyL? fr true m = true) {f : FnId}
    {caller : Func} (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (bodyL1_hM hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

theorem inF1D_def {q : mcfg dtyp} (hD : InF1D q) {d : VDef} (hd : d ∈ q.m_definitions) :
    defOkD false (some (defNamesD q)) d = true := f1frD_def hD hd

theorem inF1D_hA {q : mcfg dtyp} (hD : InF1D q) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := f1frD_hA hD

theorem inF1D_block {q : mcfg dtyp} (hD : InF1D q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) : blockOkD false (some (defNamesD q)) vb = true :=
  f1frD_block hD hd hvb

theorem inF1D_code {q : mcfg dtyp} (hD : InF1D q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    vb.blk_code.all (fun p => instrOkD false (some (defNamesD q)) p.1) = true := f1frD_code hD hd hvb

theorem inF1L_decls {m : Module} (hL : InF1L m) : m.decls.size = 0 := Equiv.Corr.bodyL?_decls hL.1

theorem inF1L_norec {m : Module} (hL : InF1L m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := bodyL1_norec hL.1

theorem inF1L_attrs {m : Module} (hL : InF1L m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.inertAttrsL fn.attrs = true := bodyL1_attrs hL.1 hg

theorem argsRel_len {m : Module} {sc : Equiv.Corr.Scope} :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg}, Equiv.Corr.ArgsRel m sc cps args as → as.length = args.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ _ _ _ h => by simp [argsRel_len h]

theorem locals_callWrite (id : instr_id) (v : dvalue) (st : FusedS) :
    locals (Equiv.Sim.Call.callWrite id v st) =
      (match id with | .IId x => Maps.add x v (locals st) | .IVoid _ => locals st) := by
  cases id <;> rfl


theorem nodup_mid_notMem {α : Type} {A D : List α} {x : α} (h : (A ++ x :: D).Nodup) : x ∉ A := by
  intro hx
  exact (List.nodup_append.1 h).2.2 x hx x (List.mem_cons_self) rfl


/-- **In the middle of a block, one step**, for a runner property `P` that gives `ctxEq` and, with
`freeze` (`fr = true`, LLVM2Lean at `Orc.zero`), the draw law (`CodeCallFr.prefix_simG`; LLVM2Lean's
state after the code prefix is `s.setTicks tk`): with no call left, `code_sim` to `AtTermF1` (then
`atTerm_step`) or UB; with a call left, `code_call_sim` to it, then UB or `StepF1G P`'s alternative 4
(`call_sim`, `callee_of_site`, `R_F1_callee_entryG`, the resume into `MidBlockF1` by
`call_resume_env`, `framesF1_resume`, `framesV_resume` and `nCalls_call`). -/
theorem mid_stepG (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (fr : Bool)
    (hP : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T O : Type} (r : Runner T O), P F r →
      @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) ∧ (fr = true → Equiv.Sim.InstrFr.DrawLaw r))
    (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc) (ho : fr = true → o = Orc.zero)
    (hC : CorrWith ws q m) (hD : Equiv.Corr.f1frD? fr q = true) (hL : Equiv.Corr.bodyL? fr true m = true) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hM : MidBlockF1 ι F m o genv w d cv cl) :
    StepF1G P ι F m o (R_F1 ι q ws m F genv o) cv cl := by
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
  have hall := f1frD_code hD hdm hmem
  rw [hcode, List.all_append, Bool.and_eq_true] at hall
  have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
  have hN : (((sc0 ++ codeSlots pre) ++ codeSlots rest).filterMap id).Nodup := by
    rw [hcode] at hNall; simpa [codeSlots, List.append_assoc] using hNall
  have hw0 := hfacts.insts
  rw [hins] at hw0
  obtain ⟨-, hwr⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  rcases Equiv.Sim.CodeCallFr.code_first_callG fr rest hall.2 with hnc |
    ⟨pre', rest', id, dt, fe, args, anns, obs, md, hrest, hpre', hcall, hrest'⟩
  · -- no call left
    rcases Equiv.Sim.CodeCallFr.prefix_simG fr o ho {} cl.f cl.fn lb _ hE hCR hnc hN hwr s with
      ⟨l', ρ', tk, hE', hV', hL'⟩ | ⟨msg, why, tk, hV', hL'⟩
    · refine atTerm_stepG P fr ι q ws m F genv o hC hD hH
        ⟨lb, b, vb, sc0, withLocals st l', ρ', s.setTicks tk, hb, hvb, hcur, hsc, ?_, ?_, ?_, hFL, fun X => ?_⟩
      · have hctx : cl.fn.endCtx lb = (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) ++
            (isr.map Inst.resultTy).toArray := by
          rw [LLVM2Lean.IR.Func.endCtx_eq_ctx hb]
          simp only [LLVM2Lean.IR.Block.ctx]
          rw [hins]
          simp [Array.append_assoc, List.take_of_length_le]
        rw [hctx, hcode]
        simpa [codeSlots, List.append_assoc] using hE'
      · intro T O r hr k
        refine (hV r (hP F r hr).1 k).trans ?_
        rw [bind_bind]
        exact hV' r (hP F r hr).2 cv.va _ st rfl
      · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
        exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
      · rw [hrun]
        have := hL' X b.term []
        rw [List.append_nil] at this
        rw [this]; rfl
    · refine .inr (.inl ⟨msg, why, s.setTicks tk, fun r hr k => ?_, fun X => ?_⟩)
      · refine (hV r (hP F r hr).1 k).trans ?_
        rw [bind_bind]
        exact hV' r (hP F r hr).2 cv.va _ st rfl
      · rw [hrun]
        have := hL' X b.term []
        rw [List.append_nil] at this
        exact this
  · -- a call left: up to it
    subst hrest
    have hN' : ((sc0 ++ codeSlots pre ++ codeSlots pre').filterMap _root_.id).Nodup := by
      have := hN
      simp only [codeSlots, List.map_append, List.map_cons, List.filterMap_append] at this ⊢
      exact (List.nodup_append.1 (by simpa [List.append_assoc] using this)).1
    obtain ⟨isp2, ic, isr2, hisr, -, hI, hCR2, hwc, -, hcs⟩ :=
      Equiv.Sim.CodeCallFr.code_call_simG fr o ho {} cl.f cl.fn lb _ hE hCR hpre' hN' hwr s
    subst hisr
    rcases hcs with ⟨l', ρ', tk, hE', hV', hL'⟩ | ⟨msg, why, tk, hV', hL'⟩
    rotate_left
    · refine .inr (.inl ⟨msg, why, s.setTicks tk, fun r hr k => ?_, fun X => ?_⟩)
      · refine (hV r (hP F r hr).1 k).trans ?_
        rw [bind_bind]
        exact hV' r (hP F r hr).2 cv.va _ st rfl
      · rw [hrun]; exact hL' X b.term
    have hFL' : FramesF1 m cl.f cl.s0 (s.setTicks tk) := hFL
    have hI0 := hI
    cases hI0 with
    | @call _ _ _ _ _ _ _ c hCRel =>
    obtain ⟨sN, g, fng, dvs, vsL, post, hfe, hobs, hcal, hg, hnm, htyr, hnmt, hdvs, hdl, hwl, hfty, hpar,
      hva, hint, hpw, hVev, hVpost, hLnt, hLt⟩ :=
      Equiv.Sim.Call.call_sim hE' hI hcall hwc (bodyL1_hM hL) (Equiv.Corr.bodyL?_decls hL)
    subst hfe; subst hobs
    obtain ⟨dfg, wg, fv, hdg, hwg, hFRg, hdgm, hnmg, hfv, hlk, hccv, hpa1, hpa2, hfa, hargl, hb0⟩ :=
      Equiv.Whole.CallGlue.callee_defn hC hT hg (f1frD_hA hD)
    obtain ⟨-, -, -, -, -, -, hchk⟩ := Equiv.Whole.CallGlue.callee_of_site hC hT hg hnm (hnm ▸ hfv)
    obtain ⟨-, -, -, -, -, hAR, -, hccs, -⟩ := hCRel
    have hcl_len : c.args.length = args.length := argsRel_len hAR
    have hca_len : (Equiv.Sim.Call.callArgs args dvs).length = args.length := by
      simp [Equiv.Sim.Call.callArgs, hdl]
    have hfun := hFV
    obtain ⟨-, hgst, -⟩ := hfun
    obtain ⟨-, -, -, -, -, hWg⟩ := Equiv.Whole.Scope.of_corrWith hC hg
    obtain ⟨bg, hbg⟩ := Equiv.Whole.RelInit.entry_exists hWg
    obtain ⟨b0, hb0'⟩ := hb0 bg hbg
    -- LLVM2Lean: the call step, `tail` or not
    have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
        FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
        (blockStep (stepI {} m X cl.f cl.fn lb ρ'
          (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ'.push v) isr2) (.call c))).run o
            (s.setTicks tk) =
          Equiv.Sim.Call.thenK ((X ⟨.fn g, vsL, c.args.map (·.ty), {}⟩).run o (s.setTicks tk)) kL ∧
        ∀ (v : dvalue) (w : Val) (s₂ : St), ValRel ι dt v w → FrameBack s s₂ →
          kL (.ret w) s₂ = (blockStep (instsB {} m X cl.f cl.fn lb b.term (ρ'.push w) isr2)).run o s₂ := by
      intro X
      by_cases ht : c.tail = .tail
      · obtain ⟨kL, h1, h2⟩ := hLt ht {} X cl.f cl.fn lb
          (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ'.push v) isr2) o (s.setTicks tk)
          (bodyL1_hcb hL hf)
        rw [Equiv.Whole.CallGlue.hide_of_topFrameEmpty hFL'.2.2.2.2.1] at h1
        refine ⟨kL, h1, fun v w s₂ hv hfb => ?_⟩
        rw [h2 v w s₂ hv, (framesF1_resume hFL' hfb).2.2]
      · obtain ⟨kL, h1, h2⟩ := hLnt ht {} X cl.f cl.fn lb
          (fun v => instsB {} m X cl.f cl.fn lb b.term (ρ'.push v) isr2) o (s.setTicks tk)
        exact ⟨kL, h1, fun v w s₂ hv _ => h2 v w s₂ hv⟩
    refine .inr (.inr (.inr ⟨dt, anns_cconv anns, fv, Equiv.Sim.Call.callArgs args dvs,
      fun y => ITree.bind (post y) (fun _ => ITree.bind (denote_code rest' cv.va)
        (fun _ => denote_terminator vb.blk_term)),
      withLocals st l', dfg, b0, g, fng, vsL, c.args.map (·.ty), s.setTicks tk,
      fun X => Classical.choose (hLc X), ?_, hlk, hchk, ?_, hpa1, hpa2, hfa, ?_, hb0', hg, ?_, ?_, ?_,
      ?_, ?_⟩))
    · -- Vellvm up to the call event
      intro T O r hr k
      refine (hV r (hP F r hr).1 k).trans ?_
      rw [bind_bind]
      refine (hV' r (hP F r hr).2 cv.va _ st rfl).trans ?_
      rw [denote_code_cons, bind_bind]
      have hfv' : Maps.lookup (Name sN) (globals (withLocals st l')) = some fv := by
        show RM.find _ (globals st) = _
        rw [hgst, ← hnm]; exact hfv
      refine (hVev r cv.va _ (withLocals st l') fv rfl hfv').trans ?_
      simp only [bind_bind]
      exact TauTo.refl _
    · rw [hccs]; exact hccv
    · rw [hargl, hfty, hpar, List.length_map, hcl_len, hca_len]
    · refine Equiv.Sim.L.entryOKa_of_entryOK ?_
      exact Equiv.Sim.L.entryOK_F1 (bodyL1_norec hL) rfl (Equiv.Corr.inertAttrsL.meet_speculatable (bodyL1_attrs hL hg))
        (by rw [hwl, hfty, hpar, List.length_map]) hint (bodyL1_hM hL g fng hg).1
        (by rw [hfty]; exact hva)
    · exact NorecOK.of_module (bodyL1_norec hL) hFL'.2.2.2.2.2
    · intro X
      rw [hrun, hL' X b.term]
      exact (Classical.choose_spec (hLc X)).1
    · refine R_F1_callee_entryG ι q ws m F genv o hC hT hg hdg hb0' dt (hfty ▸ htyr) _ vsL
        (by rw [hca_len, hwl, hcl_len]) (by rw [hwl, hfty, hpar, List.length_map]) ?_
        (withLocals st l') hgst (s.setTicks tk) hFL'.2.2.2.2.2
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
        (framesF1_resume hFL' hfb).1, fun X => (Classical.choose_spec (hLc X)).2 v wr s2 hv hfb,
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

/-- **In the middle of a block, one step**: with no call left, `code_sim` to `AtTermF1` (then
`atTerm_step`) or UB; with a call left, `code_call_sim` to it, then UB or `StepF1`'s alternative 4
(`call_sim`, `callee_of_site`, `R_F1_callee_entry`, the resume into `MidBlockF1` by
`call_resume_env`, `framesF1_resume`, `framesV_resume` and `nCalls_call`). (`mid_stepG` at `ctxEq`, `fr = false`) -/
theorem mid_step (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF1D q) (hL : InF1L m) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hM : MidBlockF1 ι F m o genv w d cv cl) :
    StepF1 ι F m o (R_F1 ι q ws m F genv o) cv cl :=
  mid_stepG (fun F => ctxEq F) false (fun _ {_ _} _ hr => ⟨hr, by intro h; cases h⟩) ι q ws m F genv o (by intro h; cases h) hC hD hL.1 hH hM

/-! ## The lock -/

/-- **`R_F1` is closed under `StepF1G P`**, for a runner property `P` as in `mid_stepG` and either
flag `fr` of `f1frD?`/`bodyL?`: `blockLockF1_of_sim` (`P = ctxEq`, `fr = false`)
and `RelF1fr.blockLockF1fr_of_sim` (`P = goodP`, `fr = true`, `Orc.zero`). -/
theorem blockLockF1G_of_sim (P : Vellvm.Utils.IntMaps.IntMap function_denotation → RunP) (fr : Bool)
    (hP : ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T O : Type} (r : Runner T O), P F r →
      @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) ∧ (fr = true → Equiv.Sim.InstrFr.DrawLaw r))
    (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc) (ho : fr = true → o = Orc.zero)
    (hC : CorrWith ws q m) (hD : Equiv.Corr.f1frD? fr q = true) (hL : Equiv.Corr.bodyL? fr true m = true) :
    ∀ cv cl, R_F1 ι q ws m F genv o cv cl → StepF1G P ι F m o (R_F1 ι q ws m F genv o) cv cl := by
  rintro cv cl ⟨d, w, hH, hA | hM⟩
  · exact mid_stepG P fr hP ι q ws m F genv o ho hC hD hL hH (atBlock_mid ι q ws m F genv o hH hA)
  · exact mid_stepG P fr hP ι q ws m F genv o ho hC hD hL hH hM

/-- **`R_F1` is closed under `StepF1`** (module docstring). (`blockLockF1G_of_sim` at `ctxEq`, `fr = false`) -/
theorem blockLockF1_of_sim (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF1D q) (hL : InF1L m) :
    ∀ cv cl, R_F1 ι q ws m F genv o cv cl → StepF1 ι F m o (R_F1 ι q ws m F genv o) cv cl :=
  blockLockF1G_of_sim (fun F => ctxEq F) false (fun _ {_ _} _ hr => ⟨hr, by intro h; cases h⟩) ι q ws m F genv o (by intro h; cases h) hC hD hL.1

/-! ## `@main`'s entry -/

/-- **`@main`'s entry pair is in `R_F1`** (`i32 main()`): Vellvm's `entryMainV` and LLVM2Lean's
`entryL … []` at label `0`, from `R_init0` and `entry_block`. The fr locks reuse this
theorem. -/
theorem R_F1_main_entry0 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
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
    ∃ n, R_F1 ι q ws m F s0.2.2 o (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n) := by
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
    hb, hvb, hid, rfl, hsc, by simp [hphi, phiVals], ?_, ?_, ?_, fun _ => rfl, Nat.le_refl _⟩
  · simpa [addAll, entryMainV, entryL] using hE
  · exact ⟨⟨⟨f', hσ⟩, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, enterSt_topFrameEmpty _ _ _ _, ?_⟩
    intro x hx
    simp only [enterSt_active, List.mem_cons, hact] at hx
    rcases hx with rfl | hx
    · exact (Array.getElem?_eq_some_iff.1 hf).1
    · exact absurd hx List.not_mem_nil

/-- **The lock for `i32 main()` in F1**: the `hlock` premise of `GlueF1.e1_main0_F1`, for `q` and
`m` related by `CorrWith` and in F1, `@main` the definition `df` (index `f`) with no argument. -/
theorem lock_main0_F1 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF1D q) (hL : InF1L m)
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
  exact ⟨R_F1 ι q ws m F s0.2.2 o,
    R_F1_main_entry0 ι q ws m hC df b0 f fn hdf hf hb0 hargs hty o F s0 σ2 va f' s1 hT hact hσ,
    blockLockF1_of_sim ι q ws m F s0.2.2 o hC hD hL⟩

/-- **The lock for `i32 main(i32, ptr)` in F1**: the `hlock` premise of
`GlueF1.e1_main_argc_F1`, for `q` and `m` related by `CorrWith` and in F1, `@main` the definition
`df` (index `f`) with parameters `(i32, ptr)`. Vellvm's entry is an ordinary callee entry
(`entryV … (mainArgs pv)`), so this is `R_F1_callee_entry` at the map `ι' = Rel.argvMap aid a pl`,
which relates `argv` (`Rel.ptrRel_argv`, from `hpv`/`hpl`); `argc = 1` by `RelInit.valRel_argc`.
`R_F1` is then closed under `StepF1` at `ι'` (`blockLockF1_of_sim`). -/
theorem lock_main_argc_F1 (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF1D q) (hL : InF1L m)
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
  refine ⟨ι', R_F1 ι' q ws m F s0.2.2 o, ?_, blockLockF1_of_sim ι' q ws m F s0.2.2 o hC hD hL⟩
  refine R_F1_callee_entry ι' q ws m F s0.2.2 o hC hD hL hT hf hdf hb0 _ hret _ _ rfl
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

end Equiv.Whole.RelF1
