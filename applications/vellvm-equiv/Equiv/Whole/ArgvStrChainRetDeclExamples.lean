import Equiv.Whole.ArgvStrChainPinDeclExamples
import Equiv.Whole.ArgvStrChainRetResumeDecl
import Equiv.Whole.ArgvStrChainRetProofExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule 6 for `RetResumeDecl`, case 5's `decl` arm

Case 5's `decl` arm (`RetResumeDecl`, ArgvStrChainRetArms) resumes the suspended caller `fc` after a
declaration returned `w`: the machine step `.ret (.ret w) (.fn fc :: st) → .exec (.fn (resumeFr fc w)) st`
at the same state, and the successor's head `FrameF6At … lkc (resumeFr fc w)` read off `RetF6Decl`
(the caller's `MidF6R` at `fc.blk`, `isp ++ [.call c']`, `fc.env.push w`) and `CallerF6`'s `decl` arm
(`fr = fc` and the `lkc` tie at `sv`/`sl`/`dt`). Here are reached instances of that step and that
shape match, and mutations.

The program is `argc_malloc_free.ll` at `oP`, the fixture of ArgvStrChainPinDeclExamples, in
its fixed form (`align 4` on the store; without it the store fails
`FragmentX.accessAnnOk`, D-0003, and the program is not `InF6`). It is in F6 and in `CorrP`:
`inF6_PMF`, `corrP_PMF` (ArgvStrAccEnvExamples). `@main` calls the declared `@malloc(i64 16)`
(steps 1, 2), which returns at step 4, and the declared `@free` (steps 6, 7), which returns at step 9. These are the configurations of that file's
`mf_malloc_ret`/`mf_free_ret` (`declRetB mfM oP 1 4 .malloc`, `declRetB mfM oP 6 9 .free`).
(`malloc0_free.ll` is not used: `free(malloc(0))` is D-0004.)

**Instances** (`declResume_inst`, at `mf_malloc_resume` and `mf_free_resume`): at the reached
`n`-th configuration, `@main`'s frame steps to the pending declaration call `.call c (.fn fc :: rootStack)`
(`c.code = .decl d`, `fc` not `tail`); the reached `k`-th configuration is its return
`.ret (.ret w) (.fn fc :: rootStack)` at `s'`, and the machine's next step from it is
`.exec (.fn (resumeFr fc w)) rootStack` at the same `s'`, reached. `resumeFr fc w` keeps `fc.fn` and
`fc.blk`, is at `fc.pc + 1` and binds `fc.env.push w`. At that return, for every `p ws F genv μ x`,
`RetF6` at the link `decl c s sv sl dt fc` and the caller's `LinkSeg lkc` tie give
`FrameF6At … μ x lkc (resumeFr fc w) s'` (`ChainRet.frameF6At_resume_of_retF6Decl`, in
ArgvStrChainRetResumeDecl): `RetResumeDecl`'s conclusion at `μ' = μ`, `x' = x`.

**Tail instance** (`tp_tail_resume`, `DeclResumeInst tpM oTP true`): `argc_tail_puts.ll`, where
`@main` (no `alloca`, no `byval`) does `tail call i32 @puts(ptr @s)`. F4 admits that `tail`: `callX`
allows it in an `alloca`-free function, and `heapNoTail`/`memIntrNoTail` exclude only `malloc`/`free`
and the memory intrinsics, so no `malloc`/`free` fixture can reach a `tail` declaration frame. `@main`
is suspended with `tail = true` (step 2), `@puts` returns at step 4 with `TopFrameEmpty` (gap (b),
`DeclRetTail`), and the machine resumes `resumeFr fc w` at the same state (the reveal is the identity).

**Mutations** (they fire on the resume):
* `mf_malloc_not_stale` (`pc + 1`, i.e. `RetF6Decl`'s `isp ++ [.call c']`): at the reached `@malloc`
  return, `fc` resumed at the suspended `pc` is not the machine's successor.
* `mf_malloc_not_unpushed` (`fc.env.push w`): `fc` resumed with the result not bound (`env := fc.env`)
  is not the machine's successor, so `RetF6Decl` at `fc.env` would relate the wrong frame.
* `mf_malloc_not_plain` (`RetF6Decl`'s `PlainVS s w`): at the reached `@malloc` return's
  `fc` and state, a returned pointer without an address (`wNP`, into the unallocated block `1000`) is
  not resumed as `resumeFr fc wNP` at the same state: `callResult`'s empty metadata check makes it poison.
* `ta_tail_reveal` (`DeclRetTail`'s `TopFrameEmpty`): `argc_tail_puts_alloca.ll` adds `%p = alloca i32`
  to `@main` (outside F6, D-0021). At the reached `@puts` return into the `tail` frame, the memory frame
  owns a block, and the machine resumes `resumeFr fc w` at a **different** state, so the same-state
  resume fails there.

The Vellvm-side `MidF6R` is a premise, as in ArgvStrChainPinDeclExamples: the instances exercise the
link and the LLVM2Lean step at reached configurations. `oP` and `oTP` are not
`oracleOf6 p m "todo"`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainRetDeclExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrEq.ChainPinDeclExamples (mfM oP)
open Equiv.Whole.ArgvStrEq.ChainRet (resumeFr frameF6At_resume_of_retF6Decl)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (Rq6)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.ArgvStrEq.ChainRetProofExamples (topEmptyB topFrameEmpty_of_B not_topFrameEmpty_of_B)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Instances -/

/-- At the `n`-th reached configuration, a running frame of `@main` at the root steps to a pending
declaration call `.call c (.fn fc :: rootStack)` with `fc.tail = tl`; the `k`-th reached configuration
is `.ret (.ret w) (.fn fc :: rootStack)` (at a `tail` frame, with an innermost memory frame without
blocks), and the machine's step from it resumes `resumeFr fc w` at the same state. -/
def declResumeB (m : Module) (o : Orc) (tl : Bool) (n k : Nat) : Bool :=
  match at? m "todo" o n, at? m "todo" o k with
  | some (.exec (.fn fr) st, s), some (.ret (.ret w) (.fn fc :: st2), s2) =>
    decide (st = rootStack) && decide (st2 = rootStack) && fc.tail == tl && (!tl || topEmptyB s2) &&
    (match machineT {} m o (.exec (.fn fr) st, s) with
     | .ret _ (.inl (.call c (.fn fc' :: st3), s3)) =>
       decide (fc' = fc) && decide (st3 = st) && decide (s3 = s) &&
       (match c.code with
        | .decl _ => true
        | _ => false)
     | _ => false) &&
    (match step? m o (.ret (.ret w) (.fn fc :: st2), s2) with
     | some (_, y) => decide (y = (.exec (.fn (resumeFr fc w)) st2, s2))
     | none => false)
  | _, _ => false

/-- **A reached declaration return and its resume**, with `RetResumeDecl`'s head at the successor. -/
def DeclResumeInst (m : Module) (o : Orc) (tl : Bool) : Prop :=
  ∃ (fc : FnFrame) (c : CallTarget) (d : DeclId) (w : Val) (s s' : St) (l : List Event),
    ReachL m 0 (argcArgsL "todo") o (.call c (.fn fc :: rootStack), s) ∧ c.code = .decl d ∧
    fc.tail = tl ∧ (tl = true → TopFrameEmpty s'.mem) ∧
    ReachL m 0 (argcArgsL "todo") o (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    machineT {} m o (.ret (.ret w) (.fn fc :: rootStack), s') =
      .ret l (.inl (.exec (.fn (resumeFr fc w)) rootStack, s')) ∧
    ReachL m 0 (argcArgsL "todo") o (.exec (.fn (resumeFr fc w)) rootStack, s') ∧
    (resumeFr fc w).fn = fc.fn ∧ (resumeFr fc w).blk = fc.blk ∧ (resumeFr fc w).pc = fc.pc + 1 ∧
    (resumeFr fc w).env = fc.env.push w ∧
    ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit)
      (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (sv : FusedS) (sl : St) (dt : dtyp) (lkc : Link),
      RetF6 p ws m F genv o μ x (.decl c s sv sl dt fc) (.ret w) s' →
      (∀ (cv : SegV) (cl : SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt → LinkSeg lkc cv cl) →
      FrameF6At p ws m F genv o μ x lkc (resumeFr fc w) s'

/-- `declResumeB` gives `DeclResumeInst`. -/
theorem declResume_inst {m : Module} {o : Orc} {tl : Bool} {n k : Nat}
    (h : declResumeB m o tl n k = true) : DeclResumeInst m o tl := by
  unfold declResumeB at h
  split at h
  · rename_i fr st s w fc st2 s2 hat hat2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hst, hst2⟩, htl⟩, hT⟩, hc⟩, hy⟩ := h
    subst hst hst2
    split at hc
    · rename_i l0 c fc' st3 s3 hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcd⟩ := hc
      split at hcd
      · rename_i d hd
        split at hy
        · rename_i l y hs
          simp only [decide_eq_true_eq] at hy
          subst hy
          have hM := step?_eq hs
          have hr := reach_at hat2
          refine ⟨fc', c, d, w, s3, s2, l, .step (reach_at hat) hm, hd, htl, fun h1 => ?_, hr, hM,
            .step hr hM,
            rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ _ hR hL => frameF6At_resume_of_retF6Decl hR hL⟩
          rcases hT with hT | hT
          · rw [h1] at hT; cases hT
          · exact topFrameEmpty_of_B hT
        · cases hy
      · cases hcd
    · cases hc
  · cases h

theorem mf_malloc_resumeB : declResumeB mfM oP false 1 4 = true := by decide +kernel
theorem mf_free_resumeB : declResumeB mfM oP false 6 9 = true := by decide +kernel

/-- **Instance, `malloc`**: `@main`'s `call ptr @malloc(i64 16)` (steps 1, 2) returns the heap pointer
at step 4, and `@main` resumes at `pc + 1` with it bound, at the same state. -/
theorem mf_malloc_resume : DeclResumeInst mfM oP false := declResume_inst mf_malloc_resumeB

/-- **Instance, `free`**: `@main`'s `call void @free(ptr %p)` (steps 6, 7) returns at step 9, and
`@main` resumes at `pc + 1` with `.unit` bound, at the same state. -/
theorem mf_free_resume : DeclResumeInst mfM oP false := declResume_inst mf_free_resumeB

/-- `argc_tail_puts.ll`: `@main` (no `alloca`, no `byval`) `tail` calls the declared `@puts` on a
global string. `initTicks = 4`, then `argv`'s two answers, as `oP`. -/
def tpM : Module := ll_file% "docs/hypotheses/argc-drop-chain-pin-decl/argc_tail_puts.ll"

/-- `oracleOf6`'s shape at `tpM` (and at `taM`, whose `initTicks` is also 4). -/
def oTP : Orc :=
  ⟨fun n => if n = 4 then Equiv.Whole.F6.argvLow else if n = 5 then Equiv.Whole.F6.argvLow + 2^33
    else 0, fun _ => 0⟩

theorem initTicks_tpM : Equiv.Whole.F6OracleTick.initTicks tpM = 4 := by decide +kernel

theorem tp_resumeB : declResumeB tpM oTP true 1 4 = true := by decide +kernel

/-- **Instance, a declaration return into a `tail` frame**: `@main`'s `tail call i32 @puts(ptr @s)`
(steps 1, 2) suspends `@main` with `tail = true`; `@puts` returns at step 4, the innermost memory frame
owns no block (`TopFrameEmpty`, as `DeclRetTail` states), and `@main` resumes at `pc + 1` with the
result bound, at the same state: the reveal is the identity. -/
theorem tp_tail_resume : DeclResumeInst tpM oTP true := declResume_inst tp_resumeB

/-! ## Mutations -/

/-- **Mutation** (`pc + 1` is load-bearing): at the reached `@malloc` return, the caller resumed at the
suspended `pc` is not the machine's successor. -/
theorem mf_malloc_not_stale : ∃ (fc : FnFrame) (w : Val) (s' : St),
    ReachL mfM 0 (argcArgsL "todo") oP (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    ∀ l, machineT {} mfM oP (.ret (.ret w) (.fn fc :: rootStack), s') ≠
      .ret l (.inl (.exec (.fn { resumeFr fc w with pc := fc.pc }) rootStack, s')) := by
  obtain ⟨fc, -, -, w, -, s', l, -, -, -, -, hr, hM, -⟩ := mf_malloc_resume
  refine ⟨fc, w, s', hr, fun l' h => ?_⟩
  rw [hM] at h
  simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq, MState.exec.injEq,
    CallFrame.fn.injEq] at h
  have hpc := congrArg FnFrame.pc h.2.1.1
  simp [resumeFr] at hpc

/-- **Mutation** (`fc.env.push w` is load-bearing): at the reached `@malloc` return, the caller
resumed without the result bound is not the machine's successor. -/
theorem mf_malloc_not_unpushed : ∃ (fc : FnFrame) (w : Val) (s' : St),
    ReachL mfM 0 (argcArgsL "todo") oP (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    ∀ l, machineT {} mfM oP (.ret (.ret w) (.fn fc :: rootStack), s') ≠
      .ret l (.inl (.exec (.fn { resumeFr fc w with env := fc.env }) rootStack, s')) := by
  obtain ⟨fc, -, -, w, -, s', l, -, -, -, -, hr, hM, -⟩ := mf_malloc_resume
  refine ⟨fc, w, s', hr, fun l' h => ?_⟩
  rw [hM] at h
  simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq, MState.exec.injEq,
    CallFrame.fn.injEq] at h
  have he := congrArg FnFrame.env h.2.1.1
  simp [resumeFr] at he

/-- A pointer into block `1000`, which `mfM`'s run at `oP` never allocates: it has no address, so it
is not plain (`PlainVS`), and the empty metadata check of `callResult` makes it poison. -/
def wNP : Val := .ptr (.val ⟨1000, 0, []⟩)

/-- At the `k`-th reached configuration, a declaration returns `w` into `fc` (block `1000` unallocated
there); returning `wNP` instead, the machine's step from it is not `resumeFr fc wNP` at the same
state. -/
def declNotPlainB (m : Module) (o : Orc) (k : Nat) : Bool :=
  match at? m "todo" o k with
  | some (.ret (.ret _) (.fn fc :: st), s) =>
    (s.mem.meta? 1000).isNone &&
    (match step? m o (.ret (.ret wNP) (.fn fc :: st), s) with
     | some (_, y) => !decide (y = (.exec (.fn (resumeFr fc wNP)) st, s))
     | none => true)
  | _ => false

theorem mf_malloc_notPlainB : declNotPlainB mfM oP 4 = true := by decide +kernel

/-- **Mutation** (`RetF6Decl`'s `PlainVS s w`, gap (a), is load-bearing): at the reached `@malloc`
return's frame and state, a returned pointer without an address (`wNP`, block `1000` unallocated) is
not the caller's resumed value: the machine's step does not resume `resumeFr fc wNP` at `s'` (the
call result's check binds poison instead), so `RetResumeDecl`'s same-state resume needs the plain
result. -/
theorem mf_malloc_not_plain : ∃ (fc : FnFrame) (w : Val) (s' : St),
    ReachL mfM 0 (argcArgsL "todo") oP (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    s'.mem.meta? 1000 = none ∧
    ∀ l, machineT {} mfM oP (.ret (.ret wNP) (.fn fc :: rootStack), s') ≠
      .ret l (.inl (.exec (.fn (resumeFr fc wNP)) rootStack, s')) := by
  have h := mf_malloc_notPlainB
  unfold declNotPlainB at h
  split at h
  · rename_i w fc st s hat
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨hb, hs⟩ := h
    have hst : st = rootStack := by
      have := mf_malloc_resumeB
      unfold declResumeB at this
      rw [hat] at this
      split at this
      · rename_i heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨heq, -⟩ := heq
        simp only [MState.ret.injEq, List.cons.injEq] at heq
        obtain ⟨-, -, rfl⟩ := heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1.1.1.1.2
      · cases this
    subst hst
    refine ⟨fc, w, s, reach_at hat, hb, fun l h' => ?_⟩
    unfold step? at hs
    rw [h'] at hs
    simp at hs
  · cases h

/-- `argc_tail_puts_alloca.ll`: `argc_tail_puts.ll` with `%p = alloca i32` in `@main` (outside F6,
D-0021). -/
def taM : Module := ll_file% "docs/hypotheses/argc-drop-chain-pin-decl/argc_tail_puts_alloca.ll"

theorem initTicks_taM : Equiv.Whole.F6OracleTick.initTicks taM = 4 := by decide +kernel

/-- At the `k`-th reached configuration, a declaration returns into a `tail` frame whose memory frame
owns a block, and the machine resumes `resumeFr fc w` in the same frame stack but at another state. -/
def declTailRevealB (m : Module) (o : Orc) (k : Nat) : Bool :=
  match at? m "todo" o k with
  | some (.ret (.ret w) (.fn fc :: st), s) =>
    fc.tail && !topEmptyB s &&
    (match step? m o (.ret (.ret w) (.fn fc :: st), s) with
     | some (_, (.exec (.fn fr') st', s')) =>
       decide (fr' = resumeFr fc w) && decide (st' = st) && !decide (s' = s)
     | _ => false)
  | _ => false

theorem ta_tailRevealB : declTailRevealB taM oTP 5 = true := by decide +kernel

/-- **Mutation** (`DeclRetTail`, gap (b): `fc.tail = true → TopFrameEmpty`, is load-bearing): with an
`alloca` in `@main`, the reached `@puts` return into its `tail` frame finds a memory frame that owns a
block, and the machine's resume moves the state, so the resumed caller is not at `s` and
`RetResumeDecl`'s `μ' = μ`, `x' = x` shape at the same `s` fails. -/
theorem ta_tail_reveal : ∃ (fc : FnFrame) (w : Val) (st : List CallFrame) (s : St),
    ReachL taM 0 (argcArgsL "todo") oTP (.ret (.ret w) (.fn fc :: st), s) ∧ fc.tail = true ∧
    ¬ TopFrameEmpty s.mem ∧
    (∃ l s', machineT {} taM oTP (.ret (.ret w) (.fn fc :: st), s) =
      .ret l (.inl (.exec (.fn (resumeFr fc w)) st, s')) ∧ s' ≠ s) ∧
    ∀ l, machineT {} taM oTP (.ret (.ret w) (.fn fc :: st), s) ≠
      .ret l (.inl (.exec (.fn (resumeFr fc w)) st, s)) := by
  have h := ta_tailRevealB
  unfold declTailRevealB at h
  split at h
  · rename_i w fc st s hat
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨ht, hT⟩, hs⟩ := h
    split at hs
    · rename_i l fr' st' s' hstep
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hs
      obtain ⟨⟨rfl, rfl⟩, hne⟩ := hs
      have hM := step?_eq hstep
      refine ⟨fc, w, st', s, reach_at hat, ht, not_topFrameEmpty_of_B hT, ⟨l, s', hM, hne⟩,
        fun l' h' => ?_⟩
      rw [hM] at h'
      simp only [T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq] at h'
      exact hne h'.2.2
    · cases hs
  · cases h

end Equiv.Whole.ArgvStrEq.ChainRetDeclExamples
