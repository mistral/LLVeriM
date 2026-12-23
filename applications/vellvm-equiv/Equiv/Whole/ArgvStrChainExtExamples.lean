import Equiv.Whole.ArgvStrChainPinExamples
import Equiv.Whole.ArgvStrChainCall

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# argc-drop C: rule 6 for `ExtSuspend4`

`ExtSuspend4` (ArgvStrChainCall §5) is case 4's `.external` suspend leaf. At a running frame `fr`
related by `FrameF6At` whose head calls an external `d`, a continuing machine step leaves
`.call c (.fn fc :: st)` at the same state `s`, and `CallF6` holds there at the link
`.decl c s cv.s0 cl.s0 cv.dt fc`. Here is one reached instance and one mutation. Every run fact is
checked by kernel evaluation.

**Instance**
* `ap_extSuspend4`: `argc_puts.ll` (`@main(argc, argv)` calls the declared `@puts(@s)`) at the
  stand-in oracle `oP` of `oracleOf6`'s shape. Step 1 is `@main`'s frame `fr` at `call @puts`.
  Every LLVM2Lean premise of `ExtSuspend4` is reached there:
  - `s.accessFree = true`;
  - `headInst pM fr = some (.call c')` with `c'.callee = .external d`;
  - the continuing step `machineT … = .ret l' (.inl y')`.
  Under the Vellvm-side premise `FrameF6At … μ x lk fr s` (any `p ws F genv μ x lk`), the
  conclusion holds: `y' = (.call c (.fn fc :: rootStack), s)`, `c.code = .decl d`, a segment
  `cv`/`cl` meeting `LinkSeg lk`, and `CallF6` at `.decl c s cv.s0 cl.s0 cv.dt fc`. The proof is
  direct: `callF6_decl_intro` at the frame's own segment, with `fc`'s `fn`/`blk`/`pc`/`env` equal to
  `fr`'s. It does not use `extSuspend4`, so it also checks the statement independently.
  `ChainCtx` is a premise that the instance does not need.

**Mutation**
* `ap_ext_wrong_frame` (the suspended frame in the link is load-bearing): at the same reached call,
  the link with the suspended frame advanced past the call (`{fc with pc := fc.pc + 1}`) admits no
  `CallF6`, at any `μ x sv sl dt`. Its head is not a call (`headInst` is `none` there), so the
  decl arm's head-call conjunct fails. Without the frame in `Link.decl`, case 5 could resume at the
  wrong instruction.

The Vellvm side (`FrameF6At`/`MidF6R` at the reached frame) is a premise, as in
`ArgvStrChainPinExamples`. A fully reached chain position comes from `chainF6_reached`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainExtExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrEq.ChainPinExamples (pM oP ap_decl_susp headInst_congr)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (Rq6)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- At the `n`-th reached configuration, a function frame `fr` whose state is access-free and whose
next position (`pc + 1`) has no instruction. -/
def extB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some (.exec (.fn fr) _, s) =>
    s.accessFree && (headInst m { fr with pc := fr.pc + 1 }).isNone
  | _ => false

theorem ap_extB : extB pM oP 1 = true := by decide +kernel

/-- The reached frame of `argc_puts.ll` at step 1 is access-free, and its position after the call
has no instruction. -/
theorem ap_ext_facts : ∃ (fr : FnFrame) (st : List CallFrame) (s : St),
    at? pM "todo" oP 1 = some (.exec (.fn fr) st, s) ∧ s.accessFree = true ∧
    headInst pM { fr with pc := fr.pc + 1 } = none := by
  have h := ap_extB
  unfold extB at h
  split at h
  · rename_i fr st s hat
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨fr, st, s, hat, h.1, h.2⟩
  · cases h

/-- **Instance** (`ExtSuspend4` at a reached `.external` suspend): at step 1 of `argc_puts.ll` all
of `ExtSuspend4`'s LLVM2Lean premises hold (access-free state, head call of an external `d`, a
continuing machine step to `y'`). Under `FrameF6At` at the frame, its conclusion holds. -/
theorem ap_extSuspend4 : ∃ (fr : FnFrame) (s : St) (c' : Call) (d : DeclId) (l' : List Event)
    (y' : MCfg),
    ReachL pM 0 (argcArgsL "todo") oP (.exec (.fn fr) rootStack, s) ∧ s.accessFree = true ∧
    headInst pM fr = some (.call c') ∧ c'.callee = .external d ∧
    machineT {} pM oP (.exec (.fn fr) rootStack, s) = .ret l' (.inl y') ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (lk : Link),
      FrameF6At p ws pM F genv oP μ x lk fr s →
      ∃ (c : CallTarget) (fc : FnFrame) (cv : SegV) (cl : SegL),
        y' = (.call c (.fn fc :: rootStack), s) ∧ c.code = .decl d ∧ LinkSeg lk cv cl ∧
        CallF6 p ws pM F genv oP μ x (.decl c s cv.s0 cl.s0 cv.dt fc) c s := by
  obtain ⟨fr, s, c', d, fn, c, fc, l, hat, hhd, hcal, hfn, hbc, hcd, -, hm, hf, hb, hp, he⟩ :=
    ap_decl_susp
  obtain ⟨fr2, st2, s2, hat2, hAF, -⟩ := ap_ext_facts
  rw [hat] at hat2
  cases hat2
  refine ⟨fr, s, c', d, l, _, reach_at hat, hAF, hhd, hcal, hm, ?_⟩
  intro p ws F genv μ x lk hFr
  obtain ⟨cv, cl, isp, hlk, hclf, hisp, hM⟩ := hFr
  refine ⟨c, fc, cv, cl, rfl, hcd, hlk, ?_⟩
  have hM' := hM
  obtain ⟨-, -, -, ⟨hcl, -⟩, -⟩ := hM'
  rw [hclf, hfn] at hcl
  cases hcl
  rw [← hb, ← he] at hM
  refine callF6_decl_intro hcd (hclf.trans hf.symm) (hisp.trans hp.symm)
    ((headInst_congr hf hb hp).trans hhd) hcal ?_ hM
  rw [he]; exact hbc

/-- **Mutation** (the suspended frame in the decl link is load-bearing): at the same reached call,
the link whose frame is advanced past the call (`{fc with pc := fc.pc + 1}`) admits no `CallF6`, at
any position, map or segment. -/
theorem ap_ext_wrong_frame : ∃ (c : CallTarget) (fc : FnFrame) (s : St) (d : DeclId),
    ReachL pM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s) ∧ c.code = .decl d ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (sv : FusedS) (sl : St) (dt : dtyp),
      ¬ CallF6 p ws pM F genv oP μ x (.decl c s sv sl dt { fc with pc := fc.pc + 1 }) c s := by
  obtain ⟨fr, s, c', d, fn, c, fc, l, hat, hhd, hcal, hfn, hbc, hcd, -, hm, hf, hb, hp, he⟩ :=
    ap_decl_susp
  obtain ⟨fr2, st2, s2, hat2, -, hnone⟩ := ap_ext_facts
  rw [hat] at hat2
  cases hat2
  refine ⟨c, fc, s, d, .step (reach_at hat) hm, hcd, ?_⟩
  intro p ws F genv μ x sv sl dt h
  obtain ⟨sv', sl', dt', fc', hlk, cv, cl, isp, c'', -, -, -, -, -, hhead, -⟩ :=
    (callF6_decl_iff hcd).1 h
  cases hlk
  have hcg : headInst pM { fc with pc := fc.pc + 1 } = headInst pM { fr with pc := fr.pc + 1 } :=
    headInst_congr hf hb (by simp only [hp])
  rw [hcg, hnone] at hhead
  cases hhead

end Equiv.Whole.ArgvStrEq.ChainExtExamples
