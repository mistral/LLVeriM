import Equiv.Whole.ArgvStrChainCallStartExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# argc-drop C: rule 6 for `CallF6`

`CallF6` (ArgvStrChain §2) is a def by the pending target's code. Here is one reached instance of
each arm, and mutations that make it false. Every run fact is checked by kernel evaluation.

**Instances**
* `ma_start_callF6` (the `.fn` arm at the start call, `lk := .base`). The program is corpus
  `stage0/fidelity/mainargs.ll` at `ArgvStrSimExamples.oM`. Its start configuration
  `.call ⟨.fn g, vs, tys, {}⟩ rootStack` is reached, and `CallF6`'s LLVM2Lean conjuncts hold there:
  `c.site = {}`, `entryOKr`, `rootsNeeded … = false`, `ArgsOKrP6 … true` and `NorecOK`
  (`ma_start_fn`). `LinkSeg .base` is `True`. So `CallF6` at `.base` follows
  from `AtF6R` at `@main`'s entry alone, which is what `StartCallStmt` gets
  from `R_F6R` at `mainPosArgc`.
* `ap_decl_callF6` (the `.decl` arm at a reached library call). The program is
  `argc_puts.ll`: `@main(argc, argv)` calls the declared `@puts(@s)`. At step 1 the frame `fr` of
  `@main` has head `call @puts`, an `.external d` callee. Its `beginCall` at `fr.env` and `s`
  returns a target `c` with `c.code = .decl d` and keeps the state.
  The machine step suspends `fr` as `fc` (same `fn`/`blk`/`pc`/`env`) at
  `.call c (.fn fc :: rootStack)` and the same `s`. Then the caller's `MidF6R` at `fc` gives
  `CallF6` at `lk := .decl c s cv.s0 cl.s0 cv.dt fc`.

**Mutations**
* `ap_decl_wrong_target` (the `beginCall` tie is load-bearing): at the same reached call, the
  target `c` with its arguments dropped (`{c with args := []}`, still `.decl d`) is not
  `CallF6`-related at any position or segment. Without the tie, the decl arm would admit it.
* `cs_site_not_callF6` (`c.site = {}` is load-bearing): in `argc_callsite.ll` the call of the
  defined `@get` carries the call-site attribute `nounwind`. The run reaches its pending call
  (step 2), whose `site ≠ {}`, and `CallF6` fails there at every link and oracle.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainPinExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrEq.ChainCallStartExamples (ma_start_fn)
open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow Rq6)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The `.fn` arm at mainargs.ll's start call -/

/-- **Instance** (`CallF6`'s `.fn` arm at the start call, link `.base`): mainargs.ll's argc start
configuration `.call ⟨.fn g, vs, tys, {}⟩ rootStack` is reached, and there `AtF6R` at `@main`'s
entry (block `0`, registers `vs.toArray`, `enterSt {} g (fng.attrs.meet {}) s`), at any segment
with `cl.f = g`, gives `CallF6` at `.base`. The LLVM2Lean conjuncts are discharged by evaluation. -/
theorem ma_start_callF6 : ∃ g vs tys s fng,
    start? mainargsM "todo" oM = some (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) ∧
    ReachL mainargsM 0 (argcArgsL "todo") oM (.call ⟨.fn g, vs, tys, {}⟩ rootStack, s) ∧
    mainargsM.funcs[g]? = some fng ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap dvalue) (o : Orc)
      (μ : MemMap) (x : VPos) (cv : SegV)
      (cl : SegL),
      cl.f = g →
      AtF6R p ws mainargsM F genv o Rq6 AddrAgreeNoArgv 0 vs.toArray
        (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s) μ x cv cl →
      CallF6 p ws mainargsM F genv o μ x .base ⟨.fn g, vs, tys, {}⟩ s := by
  obtain ⟨g, vs, tys, s, fng, hst, hR, -, hg, hok, hrn, hA, hnr, -⟩ := ma_start_fn
  exact ⟨g, vs, tys, s, fng, hst, hR, hg, fun p ws F genv o μ x cv cl hclf hAt =>
    callF6_fn_intro rfl rfl hg hok hrn hA hnr trivial hclf hAt⟩

/-! ## The `.decl` arm at argc_puts.ll's `call @puts` -/

/-- `argc_puts.ll`: `@main(i32 %argc, ptr %argv)` calls the declared `@puts(@s)` and returns
`%argc`. -/
def pM : Module := ll_file% "docs/hypotheses/argc-drop-chain-pin/argc_puts.ll"

/-- `argc_callsite.ll`: `@main` calls the defined `@get()` with the call-site attribute
`nounwind`. -/
def sM : Module := ll_file% "docs/hypotheses/argc-drop-chain-pin/argc_callsite.ll"

/-- `oracleOf6`'s shape at both modules: `initTicks = 4`, then `argv`'s two answers. -/
def oP : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

theorem initTicks_pM : Equiv.Whole.F6OracleTick.initTicks pM = 4 := by decide +kernel
theorem initTicks_sM : Equiv.Whole.F6OracleTick.initTicks sM = 4 := by decide +kernel

/-- At the `n`-th reached configuration, a function frame `fr` whose head is a call of an external
`d`: its `beginCall` returns a target `c` with `c.code = .decl d` (with at least one argument) and
keeps the state, and the machine step suspends `fr` (same `fn`, `blk`, `pc`, `env`) at
`.call c (.fn fc :: st)` and the same state. -/
def declSuspB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some (.exec (.fn fr) st, s) =>
    match headInst m fr, m.funcs[fr.fn]? with
    | some (.call c'), some fn =>
      match c'.callee with
      | .external d =>
        match (haveI : Who := Who.main; (beginCall {} m fn fr.env c' : M (CallTarget ⊕ Val)).run o s) with
        | .ret [] (.ok (.inl c), s') =>
          decide (st = rootStack) && decide (s' = s) && decide (c.code = .decl d) && !c.args.isEmpty &&
          match machineT {} m o (.exec (.fn fr) st, s) with
          | .ret _ (.inl (.call c2 (.fn fc :: st2), s2)) =>
            decide (c2 = c) && decide (st2 = st) && decide (s2 = s) && decide (fc.fn = fr.fn) &&
              decide (fc.blk = fr.blk) && decide (fc.pc = fr.pc) && decide (fc.env = fr.env)
          | _ => false
        | _ => false
      | _ => false
    | _, _ => false
  | _ => false

theorem ap_declSuspB : declSuspB pM oP 1 = true := by decide +kernel

/-- `headInst` reads only the frame's `fn`, `blk` and `pc`. -/
theorem headInst_congr {m : Module} {fr fc : FnFrame} (hf : fc.fn = fr.fn) (hb : fc.blk = fr.blk)
    (hp : fc.pc = fr.pc) : headInst m fc = headInst m fr := by
  unfold headInst; rw [hf, hb, hp]

/-- The reached library call of `argc_puts.ll`, as data: the frame `fr` at step 1, its head call
`c'` of the external `d`, `beginCall`'s target `c` at the kept state `s`, and the suspended frame
`fc`. -/
theorem ap_decl_susp : ∃ (fr : FnFrame) (s : St) (c' : Call) (d : DeclId) (fn : Func) (c : CallTarget)
    (fc : FnFrame) (l : List Event),
    at? pM "todo" oP 1 = some (.exec (.fn fr) rootStack, s) ∧
    headInst pM fr = some (.call c') ∧ c'.callee = .external d ∧ pM.funcs[fr.fn]? = some fn ∧
    (haveI : Who := Who.main; (beginCall {} pM fn fr.env c' : M (CallTarget ⊕ Val)).run oP s) =
      .ret [] (.ok (.inl c), s) ∧
    c.code = .decl d ∧ c.args ≠ [] ∧
    machineT {} pM oP (.exec (.fn fr) rootStack, s) = .ret l (.inl (.call c (.fn fc :: rootStack), s)) ∧
    fc.fn = fr.fn ∧ fc.blk = fr.blk ∧ fc.pc = fr.pc ∧ fc.env = fr.env := by
  have h := ap_declSuspB
  unfold declSuspB at h
  split at h
  · rename_i fr st s hat
    split at h
    · rename_i c' fn hhd hfn
      split at h
      · rename_i d hcal
        split at h
        · rename_i c s' hbc
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            List.isEmpty_eq_false_iff] at h
          obtain ⟨⟨⟨⟨hst, hs'⟩, hcd⟩, hne⟩, h⟩ := h
          subst hs' hst
          split at h
          · rename_i l c2 fc st2 s2 hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
            subst h1 h2 h3
            exact ⟨fr, s2, c', d, fn, c2, fc, l, hat, hhd, hcal, hfn, hbc, hcd, hne, hm, h4, h5, h6, h7⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Instance** (`CallF6`'s `.decl` arm at a reached library call): in `argc_puts.ll` the machine
reaches `.call c (.fn fc :: rootStack)` from `@main`'s frame at its `call @puts`, with
`c.code = .decl d`. There the caller's `MidF6R` at `fc` (`isp.length = fc.pc`, `cl.f = fc.fn`)
gives `CallF6` at `lk := .decl c s cv.s0 cl.s0 cv.dt fc`: the head-call, external-callee and
`beginCall` conjuncts are discharged by evaluation. -/
theorem ap_decl_callF6 : ∃ (c : CallTarget) (fc : FnFrame) (s : St) (d : DeclId),
    ReachL pM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s) ∧ c.code = .decl d ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (cv : SegV)
      (cl : SegL) (isp : List Inst),
      cl.f = fc.fn → isp.length = fc.pc →
      MidF6R p ws pM F genv oP Rq6 AddrAgreeNoArgv fc.blk isp fc.env s μ x cv cl →
      CallF6 p ws pM F genv oP μ x (.decl c s cv.s0 cl.s0 cv.dt fc) c s := by
  obtain ⟨fr, s, c', d, fn, c, fc, l, hat, hhd, hcal, hfn, hbc, hcd, -, hm, hf, hb, hp, he⟩ :=
    ap_decl_susp
  refine ⟨c, fc, s, d, .step (reach_at hat) hm, hcd, ?_⟩
  intro p ws F genv μ x cv cl isp hclf hisp hM
  have hM' := hM
  obtain ⟨-, -, -, ⟨hcl, -⟩, -⟩ := hM'
  rw [hclf, hf, hfn] at hcl
  cases hcl
  refine callF6_decl_intro hcd hclf hisp ((headInst_congr hf hb hp).trans hhd) hcal ?_ hM
  rw [he]; exact hbc

/-- **Mutation** (`CallF6`'s `beginCall` tie is load-bearing): at the same reached call, the target
with its arguments dropped (`{c with args := []}`, still a `.decl d` target) is `CallF6`-related at
no position, map or segment, at the suspended frame's link. -/
theorem ap_decl_wrong_target : ∃ (c : CallTarget) (fc : FnFrame) (s : St) (d : DeclId),
    ReachL pM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s) ∧ c.code = .decl d ∧
    ({ c with args := [] } : CallTarget) ≠ c ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap dvalue)
      (μ : MemMap) (x : VPos)
      (sv : FusedS) (sl : St) (dt : dtyp),
      ¬ CallF6 p ws pM F genv oP μ x (.decl { c with args := [] } s sv sl dt fc) { c with args := [] } s := by
  obtain ⟨fr, s, c', d, fn, c, fc, l, hat, hhd, hcal, hfn, hbc, hcd, hne, hm, hf, hb, hp, he⟩ :=
    ap_decl_susp
  have hne' : ({ c with args := [] } : CallTarget) ≠ c := fun h =>
    hne (congrArg CallTarget.args h).symm
  refine ⟨c, fc, s, d, .step (reach_at hat) hm, hcd, hne', ?_⟩
  intro p ws F genv μ x sv sl dt h
  obtain ⟨sv', sl', dt', fc', hlk, cv, cl, isp, c'', -, -, -, hclf, -, hhead, -, hbc', hM⟩ :=
    (callF6_decl_iff (c := { c with args := [] }) hcd).1 h
  cases hlk
  rw [(headInst_congr hf hb hp).trans hhd] at hhead
  cases hhead
  obtain ⟨-, -, -, ⟨hcl, -⟩, -⟩ := hM
  rw [hclf, hf, hfn] at hcl
  cases hcl
  rw [he, hbc] at hbc'
  simp only [FVM.T.ret.injEq, Except.ok.injEq, Prod.mk.injEq, Sum.inl.injEq] at hbc'
  exact hne' hbc'.2.1.symm

/-! ## Mutation: a call-site attribute (argc_callsite.ll) -/

/-- At the `n`-th reached configuration, a pending call of a defined function whose site is not
empty. -/
def siteB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some (.call c _, _) => (match c.code with | .fn _ => true | _ => false) && decide (c.site ≠ {})
  | _ => false

theorem cs_siteB : siteB sM oP 2 = true := by decide +kernel

/-- **Mutation** (`CallF6`'s `c.site = {}` is load-bearing): in `argc_callsite.ll` the run reaches
the pending call of the defined `@get` (step 2), whose call-site attributes (`nounwind`) are not
empty, and `CallF6` fails there at every map, position, link and oracle. -/
theorem cs_site_not_callF6 : ∃ (c : CallTarget) (st : List CallFrame) (s : St) (g : FnId),
    ReachL sM 0 (argcArgsL "todo") oP (.call c st, s) ∧ c.code = .fn g ∧ c.site ≠ {} ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : rmap dvalue) (o : Orc)
      (μ : MemMap) (x : VPos) (lk : Link),
      ¬ CallF6 p ws sM F genv o μ x lk c s := by
  have h := cs_siteB
  unfold siteB at h
  split at h
  · rename_i c st s hat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hcode, hsite⟩ := h
    split at hcode
    · rename_i g hg
      exact ⟨c, st, s, g, reach_at hat, hg, hsite, fun p ws F genv o μ x lk hC =>
        hsite ((callF6_fn_iff hg).1 hC).1⟩
    · cases hcode
  · cases h

end Equiv.Whole.ArgvStrEq.ChainPinExamples
