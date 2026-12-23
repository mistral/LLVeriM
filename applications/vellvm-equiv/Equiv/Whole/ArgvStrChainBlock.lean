import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.WalkOkF6
import Equiv.Whole.RelF6Lock
import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.ArgvStrChain

/-!
# argc-drop C, case 2: one non-call instruction of a function frame

The chain invariant `ChainF6` (`ArgvStrChain`) relates each ReachL function frame
`fr` at state `s` to an F6 block position at L-side witnesses `fr.blk`, `fr.env`, `s`
(`ArgvStrAccInst.MidBlockF6At` / `AtBlockF6At`). Case 2 is the step of every non-terminator head
`b.insts[fr.pc]? = some iL` other than an L `.call` of a `.defined`/`.external` callee: a non-call
instruction (`∀ c, iL ≠ .call c`) or a memory-intrinsic call (`c.callee = .intrinsic i`).

## 1. The L bridge

`machineT_of_instsB_eq` turns a per-instruction block equation (`CodeOk6A`'s
`instsB … ρ ([i] ++ rest) = instsB … ρ' rest`) into the machine's step to
`.exec (.fn {fr with pc := fr.pc + 1, env := ρ'}) st` at the same `s'`; `machineT_of_instsB_ub` is
the UB arm. They go through `fnStep_noncall` / `stepI_noncall` and the shared pre-update
computation `instPre`.

At an intrinsic call, `beginCall` returns `.inr v` (the call runs inline): `machineT_call_ok` /
`machineT_call_ub` are the same step through `stepI_call_ok` and `beginCall_of_instsB_eq`.

## 2. Shared with case 3

`atBlockF6At_mid` (an `AtBlockF6At` entry is `MidBlockF6At` with an empty prefix, same label,
registers and state) joins case 3's conclusion (`ArgvStrChainTerm`) to case 2's premise.

## 3. Case 2

- `walk_ok6W_at` / `walk_lib_ok6_at`: `WalkOkF6.walk_ok6W` / `WalkLibF6.walk_lib_ok6` concluding
  `MidBlockF6At` at the machine's `ρ'`/`s'`.
- `chainBlock_class` (one `CodeStep6` class) and `chainBlock_intr_class` (a memory-intrinsic call).
- At full F6 (defaults `Rq6`, `AddrAgreeNoArgv`, `Bad6`, `wild := true`): `chainBlock_F6` (non-call),
  `chainBlock_intr_F6` (intrinsic call) and **`chainBlock2_F6`**, every case-2 head, with premise
  `hcL : ∀ c, iL = .call c → ∃ i, c.callee = .intrinsic i`.

## 4. Against `ChainStep2`

`chainStep2_of_stackMove (hSM : ∀ p m, StackMove p m (oracleOf6 p m "todo")) : ChainStep2` is
`chainBlock2_F6` at `ChainF6`'s frame clause `FrameF6At`. Its only premise is
`StackMove` (the stack across the step, to be proved with `CallerF6`'s pinning).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3 VAddrBound PtrBytesOk FragsIn PtrBytesFrag)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
open Equiv.Whole.RelF4
open Equiv.Whole.RelF6
open Equiv.Whole.RelF1 (HeadF1)

section
variable [Who]

/-- The computation of a non-call, non-`alloca` frame step before its frame update (`fnStep`'s
third branch). -/
def instPre (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) (ρ : Env) : Inst → M Val
  | .alloca t cw count al sd => allocaStep cfg ρ (allocaStatic l count) sd t cw count al
  | i => do
    let (ur, pz) ← checkInstEffect ρ i
    let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
    checkCasWrite ρ i v
    poisonInits pz
    nosyncLate m i
    pure v

theorem fnStep_noncall {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c) :
    fnStep cfg m fr = (fun v => .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) <$>
      instPre cfg m fn fr.blk fr.env i := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => simp [fnStep, func?_of hf, block?_of hb, hi, instPre]
  | _ => simp [fnStep, func?_of hf, block?_of hb, hi, instPre]

theorem stepI_noncall {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {l : Label} {ρ : Env} {k : Val → BMl Ret} {i : Inst} (hc : ∀ c, i ≠ .call c) :
    blockStep (stepI cfg m call f fn l ρ k i) = instPre cfg m fn l ρ i >>= fun v => blockStep (k v) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => simp [stepI, instPre]
  | load | store | atomicrmw | fence =>
    simp [stepI, instPre, execMemK, checkCasWrite, Inst.i2pSlice]
  | cmpxchg => simp [stepI, instPre, execCasK, Inst.i2pSlice]
  | _ => simp [stepI, instPre, IR.execK, checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?,
      Inst.i2pSlice]

/-- The jump `br lb []` at the end of a block returns at once. -/
theorem instsB_br_nil {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {lb : Label} {b : Block} (hb : fn.blocks[lb]? = some b) (E : Env) (o : Orc) (S : St) :
    (blockStep (instsB cfg m call f fn lb (.br ⟨lb, []⟩) E [])).run o S =
      .ret [] (.ok (.inl (lb, Env.jump E b.inherit [])), S) := by
  simp [instsB, termB, jumpB, blockStep_jump, Func.block?, hb, Opd.evalList]

/-- **A non-call step's block equation is its prefix computation** (ok case): the instruction's
computation returns `v` with no event and the state `s'`, and `ρ' = ρ.push v`. -/
theorem instPre_of_instsB_eq {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {iL : Inst} {o : Orc} {s s' : St}
    (hc : ∀ c, iL ≠ .call c) (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB cfg m call f fn lb t ρ' rest)).run o s') :
    ∃ v, (instPre cfg m fn lb ρ iL).run o s = .ret [] (.ok v, s') ∧ ρ' = ρ.push v := by
  have hstep : ∀ (call : CallTarget → M Ret) (t : Term),
      (blockStep (instsB cfg m call f fn lb t ρ [iL])).run o s =
        ((instPre cfg m fn lb ρ iL) >>= fun v =>
          blockStep (instsB cfg m call f fn lb t (ρ.push v) [])).run o s := by
    intro call t
    simp only [instsB]
    rw [stepI_noncall hc]
  have e0 := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  rw [List.append_nil, hstep, instsB_br_nil hb] at e0
  generalize hP : (instPre cfg m fn lb ρ iL).run o s = r at e0
  rcases r with ⟨l1, ⟨e | v, s1⟩⟩ | d
  · rw [SemM.run_bind_error hP] at e0; cases e0
  · rw [SemM.run_bind_ok hP, instsB_br_nil hb] at e0
    simp only [T.prepend] at e0
    injection e0 with hl hr
    simp only [List.append_nil] at hl
    subst hl
    injection hr with _ hs; subst hs
    refine ⟨v, rfl, ?_⟩
    have hE : ∀ (call : CallTarget → M Ret) (t : Term),
        (blockStep (instsB cfg m call f fn lb t (ρ.push v) [])).run o s1 =
          (blockStep (instsB cfg m call f fn lb t ρ' [])).run o s1 := by
      intro call t
      have := h call t []
      rw [List.append_nil, hstep, SemM.run_bind_ok hP, T.prepend_nil] at this
      exact this
    apply Array.ext_getElem?; intro k
    cases h1 : ρ'[k]? with
    | some w =>
      exact (Equiv.Whole.RelF4.env_read_of_instsB_nil (fun _ => ub "") hb (fun tm => hE _ tm) h1).symm
    | none =>
      cases h2 : (ρ.push v)[k]? with
      | none => rfl
      | some w =>
        rw [Equiv.Whole.RelF4.env_read_of_instsB_nil (fun _ => ub "") hb
          (fun tm => (hE _ tm).symm) h2] at h1
        cases h1
  · rw [SemM.run_bind_div hP] at e0; cases e0

/-- **A non-call step's block equation is its prefix computation** (UB case). -/
theorem instPre_of_instsB_ub {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ : Env} {iL : Inst} {o : Orc} {s s' : St} {why : String}
    (hc : ∀ c, iL ≠ .call c) (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m call f fn lb t ρ ([iL] ++ rest))).run o s =
        .ret [] (.error (.ub why), s')) :
    (instPre cfg m fn lb ρ iL).run o s = .ret [] (.error (.ub why), s') := by
  have e0 := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  simp only [List.append_nil, instsB] at e0
  rw [stepI_noncall hc] at e0
  generalize hP : (instPre cfg m fn lb ρ iL).run o s = r at e0
  rcases r with ⟨l1, ⟨e | v, s1⟩⟩ | d
  · rw [SemM.run_bind_error hP] at e0
    simp only [T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at e0
    obtain ⟨rfl, rfl, rfl⟩ := e0; rfl
  · rw [SemM.run_bind_ok hP] at e0
    have := instsB_br_nil (cfg := cfg) (m := m) (call := fun _ => ub "") (f := f) hb (ρ.push v) o s1
    simp only [instsB] at this
    rw [this] at e0
    simp [T.prepend] at e0
  · rw [SemM.run_bind_div hP] at e0; cases e0


end

/-- **One continuing machine step at a non-call instruction.** -/
theorem machineT_noncall_ok {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    {st : List CallFrame} {s s' : St} {v : Val}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (hP : (haveI : Who := Who.main; instPre {} m fn fr.blk fr.env i).run o s = .ret [] (.ok v, s')) :
    machineT {} m o (.exec (.fn fr) st, s) =
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) st, s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  rw [fnStep_noncall hf hb hi hc, SemM.run_map, hP]
  rfl

/-- **The machine step at a non-call instruction that is UB ends the run with that UB.** -/
theorem machineT_noncall_ub {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    {st : List CallFrame} {s s' : St} {why : String}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (hP : (haveI : Who := Who.main; instPre {} m fn fr.blk fr.env i).run o s =
      .ret [] (.error (.ub why), s')) :
    machineT {} m o (.exec (.fn fr) st, s) = .ret [] (.inr (.error (.ub why), s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  rw [fnStep_noncall hf hb hi hc, SemM.run_map, hP]
  rfl


/-- **The L bridge, ok case**: a per-instruction block equation (`CodeOk6A`'s) at the frame's
instruction is the machine's step to the next instruction, with registers `ρ'` and state `s'`. -/
theorem machineT_of_instsB_eq {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block}
    {i : Inst} {st : List CallFrame} {s s' : St} {ρ' : Env}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (h : haveI : Who := Who.main; ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB {} m call fr.fn fn fr.blk t fr.env ([i] ++ rest))).run o s =
        (blockStep (instsB {} m call fr.fn fn fr.blk t ρ' rest)).run o s') :
    machineT {} m o (.exec (.fn fr) st, s) =
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s')) := by
  letI : Who := Who.main
  obtain ⟨v, hP, rfl⟩ := instPre_of_instsB_eq hc hb h
  exact machineT_noncall_ok hf hb hi hc hP

/-- **The L bridge, UB case.** -/
theorem machineT_of_instsB_ub {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block}
    {i : Inst} {st : List CallFrame} {s s' : St} {why : String}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (h : haveI : Who := Who.main; ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB {} m call fr.fn fn fr.blk t fr.env ([i] ++ rest))).run o s =
        .ret [] (.error (.ub why), s')) :
    machineT {} m o (.exec (.fn fr) st, s) = .ret [] (.inr (.error (.ub why), s')) := by
  letI : Who := Who.main
  exact machineT_noncall_ub hf hb hi hc (instPre_of_instsB_ub hc hb h)



/-! ## The L bridge at an intrinsic call

An L `.call c` with `c.callee = .intrinsic i` runs inline (`beginCall … = .inr v`): one machine step to
`pc + 1` with `fr.env.push v`, as a non-call instruction. -/

section
variable [Who]
theorem rets_beginCall_intr {cfg : SemCfg} {m : Module} {fn : Func} {ρ : Env} {c : Call} {i : Intrinsic}
    (hci : c.callee = .intrinsic i) :
    Rets (fun r : CallTarget ⊕ Val => ∃ v, r = .inr v) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only at hci; subst hci
  simp only [beginCall]
  repeat' first
    | (refine Rets.bind fun _ => ?_)
    | split
    | (exact Rets.pure ⟨_, rfl⟩)
    | (unfold unsupported; exact Rets.throw _)

theorem stepI_call_ok {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {l : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call} {o : Orc} {s s1 : St} {l1 : List Event} {v : Val}
    (h : (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = .ret l1 (.ok (.inr v), s1)) :
    (blockStep (stepI cfg m call f fn l ρ k (.call c))).run o s = T.prepend l1 ((blockStep (k v)).run o s1) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [stepI, blockStep_lift_bind]
  rw [SemM.run_bind_ok h]

theorem stepI_call_err {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {l : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call} {o : Orc} {s s1 : St} {l1 : List Event} {e : Outcome}
    (h : (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = .ret l1 (.error e, s1)) :
    (blockStep (stepI cfg m call f fn l ρ k (.call c))).run o s = .ret l1 (.error e, s1) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [stepI, blockStep_lift_bind]
  rw [SemM.run_bind_error h]

theorem stepI_call_div {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {l : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call} {o : Orc} {s : St} {d : Str Event}
    (h : (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = .div d) :
    (blockStep (stepI cfg m call f fn l ρ k (.call c))).run o s = .div d := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [stepI, blockStep_lift_bind]
  rw [SemM.run_bind_div h]

/-- **An intrinsic call's block equation is its `beginCall` run** (ok case). -/
theorem beginCall_of_instsB_eq {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ ρ' : Env} {c : Call} {i : Intrinsic} {o : Orc} {s s' : St}
    (hci : c.callee = .intrinsic i) (hb : fn.blocks[lb]? = some b)
    (h : ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m (Module.call {} m) f fn lb t ρ ([.call c] ++ rest))).run o s =
        (blockStep (instsB cfg m (Module.call {} m) f fn lb t ρ' rest)).run o s') :
    ∃ v, (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = .ret [] (.ok (.inr v), s') ∧
      ρ' = ρ.push v := by
  have e0 := h (.br ⟨lb, []⟩) []
  simp only [List.append_nil] at e0
  rw [instsB_br_nil hb] at e0
  simp only [instsB] at e0
  generalize hP : (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = r at e0
  rcases r with ⟨l1, ⟨e | r, s1⟩⟩ | d
  · rw [stepI_call_err hP] at e0; cases e0
  · obtain ⟨v, rfl⟩ := rets_beginCall_intr hci o s l1 r s1 hP
    have hbr := instsB_br_nil (cfg := cfg) (m := m) (call := Module.call {} m) (f := f) hb (ρ.push v) o s1
    simp only [instsB] at hbr
    rw [stepI_call_ok hP, hbr] at e0
    simp only [T.prepend] at e0
    injection e0 with hl hr
    simp only [List.append_nil] at hl
    subst hl
    injection hr with _ hs; subst hs
    refine ⟨v, rfl, ?_⟩
    have hE : ∀ (t : Term),
        (blockStep (instsB cfg m (Module.call {} m) f fn lb t (ρ.push v) [])).run o s1 =
          (blockStep (instsB cfg m (Module.call {} m) f fn lb t ρ' [])).run o s1 := by
      intro t
      have := h t []
      simp only [List.append_nil, instsB] at this
      rw [stepI_call_ok hP, T.prepend_nil] at this
      exact this
    apply Array.ext_getElem?; intro k
    cases h1 : ρ'[k]? with
    | some w =>
      exact (Equiv.Whole.RelF4.env_read_of_instsB_nil _ hb (fun tm => hE tm) h1).symm
    | none =>
      cases h2 : (ρ.push v)[k]? with
      | none => rfl
      | some w =>
        rw [Equiv.Whole.RelF4.env_read_of_instsB_nil _ hb (fun tm => (hE tm).symm) h2] at h1
        cases h1
  · rw [stepI_call_div hP] at e0; cases e0

/-- **An intrinsic call's block equation is its `beginCall` run** (UB case). -/
theorem beginCall_of_instsB_ub {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {b : Block} {ρ : Env} {c : Call} {i : Intrinsic} {o : Orc} {s s' : St} {why : String}
    (hci : c.callee = .intrinsic i) (hb : fn.blocks[lb]? = some b)
    (h : ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB cfg m (Module.call {} m) f fn lb t ρ ([.call c] ++ rest))).run o s =
        .ret [] (.error (.ub why), s')) :
    (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = .ret [] (.error (.ub why), s') := by
  have e0 := h (.br ⟨lb, []⟩) []
  simp only [List.append_nil, instsB] at e0
  generalize hP : (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)).run o s = r at e0
  rcases r with ⟨l1, ⟨e | r, s1⟩⟩ | d
  · rw [stepI_call_err hP] at e0
    simp only [T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at e0
    obtain ⟨rfl, rfl, rfl⟩ := e0; rfl
  · obtain ⟨v, rfl⟩ := rets_beginCall_intr hci o s l1 r s1 hP
    have hbr := instsB_br_nil (cfg := cfg) (m := m) (call := Module.call {} m) (f := f) hb (ρ.push v) o s1
    simp only [instsB] at hbr
    rw [stepI_call_ok hP, hbr] at e0
    simp [T.prepend] at e0
  · rw [stepI_call_div hP] at e0; cases e0
end

theorem machineT_call_ok {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block} {c : Call}
    {st : List CallFrame} {s s' : St} {v : Val}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c))
    (hP : (haveI : Who := Who.main; (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o s =
      .ret [] (.ok (.inr v), s')) :
    machineT {} m o (.exec (.fn fr) st, s) =
      .ret [] (.inl (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) st, s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rw [SemM.run_bind_ok hP]
  rfl

theorem machineT_call_ub {m : Module} {o : Orc} {fr : FnFrame} {fn : Func} {b : Block} {c : Call}
    {st : List CallFrame} {s s' : St} {why : String}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c))
    (hP : (haveI : Who := Who.main; (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o s =
      .ret [] (.error (.ub why), s')) :
    machineT {} m o (.exec (.fn fr) st, s) = .ret [] (.inr (.error (.ub why), s')) := by
  letI : Who := Who.main
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  change route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$>
    (fnStep {} m fr : M StepRes).run o s = _
  simp only [fnStep, func?_of hf, block?_of hb, hi, pure_bind]
  rw [SemM.run_bind_error hP]
  rfl

/-- **A block entry is the middle of the block, at given L-side witnesses**
(`RelF6Lock.atBlock_mid6` with the label, registers and state exposed): the executed prefix is
empty and the label, registers and state are unchanged. Shared with case 3
(`ArgvStrChainTerm`, which ends at `AtBlockF6At`). -/
theorem atBlockF6At_mid {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x? : Option VPos} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV}
    {cl : SegL} {Tr : Nat → Prop} {inv : Env → Mem → Prop} {wild : Bool} {lb : Label} {ρ : Env}
    {s : St}
    (hH : HeadF1 q ws m F genv w d cv cl)
    (hA : AtBlockF6At q μ m o genv w d dead cv cl Tr inv x? wild lb ρ s) :
    MidBlockF6At q μ F m o genv w d dead cv cl Tr inv x? wild lb [] ρ s := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨b, vb, sc0, vs, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hMF, hGL, hAd, hPd, hinv,
    hrun, hfuel, hpos, hRt, hAc, hLG, hCG, hT⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨b, vb, sc0', [], vb.blk_code, b.insts, withLocals cv.st (addAll (locals cv.st) vs),
    hb, hvb, hcur, hsc, rfl, rfl, by simpa [Equiv.Corr.codeSlots] using hcode,
    by simpa [Equiv.Corr.codeSlots] using hE, fun r _ k => ?_, ?_, hFL, hMF, hGL, hAd, hPd, hinv,
    fun X => ?_, hfuel, hpos, by simpa [Equiv.Corr.codeSlots] using hRt, hAc, hLG, hCG, hT⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.TermF5.VRun_phis5 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

section WalkAt
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG maskSc LeafConcl4)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (ExcusedV6 Bad6 CodeKeep6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6)
open Equiv.Whole.WalkStepF6
open Equiv.Sim.InstrF3 (PtrIn NoNoprov)
open Equiv.Sim.LocalsLive4 (HeapPtr GlobalPtr GlobalsLive4)

open Equiv.Whole.WalkOkF6
open Equiv.Whole.RelF4 (InvF4)
open Equiv.Sim.LocalsLive4 (HeapPtr GlobalPtr GlobalsLive4)
open Equiv.Whole.GlueF6Step (RecKeep6)

/-- **`walk_ok6W` at the machine's witnesses** (case 2 of chain invariant C): the same premises
at the default address agreement, concluding `MidBlockF6At` at the label `lb`, the extended prefix
`isp ++ [iL]` and `CodeOk6A`'s registers `ρ'` and state `s'`, instead of `Mid6`'s existential
witnesses. The proof is `walk_ok6W`'s. -/
theorem walk_ok6W_at {wild : Bool} {Rq : VPos → List Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hR : Reach6 p F x) (hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF6 μ st.1 s.mem wild) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : Equiv.Whole.RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hAc : RelF6.ActsF6 m s)
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hCG : GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem)
    (hT : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int))
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false)
    (hli : GlueF4.libIntr? ((id, ins), md) = none)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk6A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s' wild RelF6.AddrAgreeNoArgv)
    (htk : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (Rq x).length)
    (hside : StepSide6 (Equiv.Corr.lower p) F x ((id, ins), md) (Equiv.Corr.argvOf d) d
      (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) μ' l' ρ' σ' s') :
    ∃ x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem wild) (some x') wild lb (isp ++ [iL]) ρ' s' := by
  letI : Who := Who.main
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [Equiv.Whole.RelF4.isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hi : Equiv.Whole.RunHypF3.isCall i = false := by
    cases ins with
    | INSTR_Call fv args anns obs => obtain ⟨dt, f⟩ := fv; exact absurd rfl (hnc' dt f args anns obs)
    | _ => rfl
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | call => exact absurd rfl (hnc' _ _ _ _ _)
    | op hx => cases hx
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL', hCF⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      anns.all Equiv.Corr.allocaAnnD = true := hside.1
  have hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none :=
    fun y t anns h => Equiv.Corr.count_none_of_allocaAnnD (hann y t anns h)
  obtain ⟨log', hlog⟩ := Equiv.Whole.RelF3.logAfter_exists F i x.top.va x.st st' x.log hrun hcnt
  obtain ⟨-, hSeg, hPos⟩ := Equiv.Whole.RelF3.prefix_pos3 (Equiv.Corr.lower p) F x i c st' log' hcode hi
    hrun hlog
  have hMFx : MemF6 μ x.st.1 s.mem wild := by rw [hst]; exact hMF
  have hmeta : Equiv.Whole.GlueF6Step.RecKeep6 s.mem s'.mem := hK.2.1
  obtain ⟨hLive, hSK, hFK, hCK0, hBK0⟩ := hinv
  have hex : ∀ y, Equiv.Corr.argvOf d = some y →
      Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
    intro y hy
    have := hside.2.1 y hy
    simpa [st'] using this
  have hside3 : ∀ log'', Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log'' →
      LeafConcl4 (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) st' log'' := by
    intro log'' h
    have := hside.2.2.1 log''
    rw [hst] at this h
    exact this h
  obtain ⟨hLM', hLL'', hSL', hHL'⟩ := logMatch_step6 F μ μ' x i c st' log' s.mem s'.mem ρ ρ'
    (Equiv.Corr.argvOf d) hle hrun hlog hMFx hLive.2.1 hLive.2.2.1 hcnt hex hLive.1 hLL' hnew hmeta
  have hAI' := alignInv_step6 F μ μ' x i c st' log' s.mem s'.mem hle hrun hlog hMFx hann hnew
    hmeta hLive.2.2.2.2.2.1
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := Equiv.Ops.AddrsKeep.addrs_of_instsB_eq' hcI hb hrunL'
  have hGL' : GlobalsLive4 μ' m genv s' :=
    globalsLive4_rec6 hGL hle hmeta (congrArg (·.globals) hAs')
  have hNI : GlueF4.NoLibHead (Equiv.Corr.lower p) x := by
    intro i' c' h; rw [hcode] at h; cases h
    refine ⟨hli, ?_⟩
    unfold GlueF4.libIO?; split
    · rename_i dt _ args anns obs heq; exact absurd heq (hnc' dt _ args anns obs)
    · rfl
  have hVS1 : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' log') :=
    ⟨.inl ⟨Equiv.Whole.RunHypF3.VStep.instr x.top i c x.callers x.st st' x.log log' hcode hi hrun hlog,
      hNI, Equiv.Whole.RunHypF3.callPin_of_not_call fun i' c' h => by rw [hcode] at h; cases h; exact hi⟩,
      by simp only [Equiv.Whole.RelF3.nextPos, st', hst]; rfl⟩
  have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
    Equiv.Whole.RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog
  refine ⟨Equiv.Whole.RelF3.nextPos x c st' log', hle, .step hVS1 (.refl _), rfl, hext, rfl,
    hSeg cv hS, ?_⟩
  refine ⟨b, vb, sc0, pre ++ [i], c, isr, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_, hMF', hGL',
    by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_,
    by simpa [Equiv.Whole.RelF3.nextPos, st', i] using hside.2.2.2,
    ⟨actsF4_rec6 hAc.1 hLF.2.2.1 hmeta, RelF6.NofreeDefs.of_acts_eq hAc.2 hLF.2.2.1⟩, ?_, ?_, ?_⟩
  · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR'
  · have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) hE'
    rw [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_maskSc] at hE2
    simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st']
      using hE2
  · intro T O r hr k
    have h := (hSeg cv hS).2.2 r hr k
    simpa [Equiv.Whole.RelF3.nextPos, hLx, hpt] using h
  · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
    obtain ⟨f', hf'⟩ := hVF _ _ hf0
    exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
      by simpa [st', withLocals, globals] using h2, h3⟩
  · obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, her⟩ := hLF
    obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
    rw [h0] at e; cases e
    refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
    · intro g hg; rw [ha] at hg; exact h4 g hg
    · simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
      rw [hacts, htg, her]; exact h5
    · intro fn hfn hna
      obtain ⟨fr1, frs1, e1, hbl⟩ := h6 fn hfn hna
      have hfe : cl.fn = fn := by rw [hH.1] at hfn; exact Option.some.inj hfn
      subst hfe
      have hnaI : Equiv.Corr.isAllocaL iL = false := by
        cases hx : Equiv.Corr.isAllocaL iL
        · rfl
        · exfalso
          have : Equiv.Corr.hasAllocaL cl.fn = true :=
            List.any_eq_true.2 ⟨b, Array.mem_toList_iff.2 (Array.mem_of_getElem? hb),
              List.any_eq_true.2 ⟨iL, by rw [hins]; simp, hx⟩⟩
          rw [this] at hna; cases hna
      have hfr := Equiv.Whole.RelF3.frames_of_instsB_eq hcI hnaI hb hrunL'
      exact ⟨fr1, frs1, hfr.trans e1, hbl⟩
  · refine ⟨⟨hLL'', hSL', hHL', ?_, hMF'.padG, hAI',
      hMPS hR hVS1 hSB hLive.1 hLive.2.2.2.1 ?_ ?_ hle
        (fun b k hk => (rec6_get hmeta hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (globsKept_rec6 hmeta) hext hLive.2.2.2.2.2.2⟩, stackKept_rec6 hSK hmeta,
      hFK.trans hmeta.fixedKept, ⟨?_, hCK0.2.1.trans (globsKept_rec6 hmeta),
        hCK0.2.2.trans hFK (stackVisKept_rec6 hmeta)⟩,
      blockSane4_ok6 hMF.inv.rel.mapped hBK0 hle hnew hmeta⟩
    · intro j v hv hej aid ha hgc
      have hv' : Maps.lookup j l' = some v := by simpa [Equiv.Whole.RelF3.nextPos, st'] using hv
      obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      obtain ⟨b', r, k', hb', hk', hg⟩ := hgc
      rcases LivePtr6.cases (hLL'.1 j v hv' hej p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)) with
        ⟨addr, aid', b0, base, k, rfl, hb0, hk, hs, -⟩ |
        ⟨addr, aid', b0, base, k, fam, rfl, hb0, hk, hs, -⟩ |
        ⟨addr, aid', b0, base, k, rfl, hb0, hk, -, hlive, hhid, hpad⟩ | h0
      · simp at hpa; subst hpa
        rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
      · simp at hpa; subst hpa
        rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
      · simp at hpa; subst hpa
        exact ⟨b0, base, k, hb0, hk, hlive, hhid, hpad⟩
      · exact absurd (show NullOrWild6 wild ((p.1, some [aid]) : Equiv.Bridge.VPtr) by
          rw [← hpa]; exact h0) NullOrWild6.not_aid
    · intro i hi
      exact ⟨d, List.mem_of_getElem? hH.2.1, hS.1.symm.trans hH.2.2.2.2.1, hi⟩
    · intro g hg gv hgv
      obtain ⟨pv, hpv, hGP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hg
      rw [hst, hFV.2.1, hpv] at hgv
      exact ⟨pv, (Option.some.inj hgv).symm, hGP⟩
    · first | rfl | exact hCK0.1 | simp [StG.setMem]
  · intro X; rw [hrunL X]; exact hrunL' (GlueF4.declFix m X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · intro y hy; cases hy
    obtain ⟨hleaf, hbyte⟩ := hside3 log' hlog
    exact Equiv.Whole.RelF4.localsInLogG_step4 x c st' log' (by rw [hst]; first | rfl | simp [st', withLocals, globals]) hext
      (localsInLogG_fresh6 F x i st' log' hrun hlog hMFx) hleaf hbyte hLG.1 hLG.2
  · refine constGlobals_rec6 hCG hle hMF.inv.rel.mapped hmeta ?_
    intro aid b' r hn hb'
    obtain ⟨-, -, -, -, k, -, -, hk, hks, -⟩ := hnew aid b' r hn hb'
    exact ⟨k, hk, by rw [hks]; decide⟩
  · refine ⟨fun x' hx' => ?_, by rw [htk]; exact Equiv.Whole.F6.oracleFrom6_step hT hVS1⟩
    cases hx'
    have hUO' := RelF6Unnamed.UnnamedOk6.step hUO hMF.inv.rel.mapped hle hmeta.fixedKept
      (unnamed_new_step6 hI (fun y t anns h => hcnt y t anns h) hb
        (fun call t rest => by simpa using hrunL' call t rest) hE'.toEnvRel hnew)
    exact RelF6Unnamed.UnnamedOk6.of_genv hUO'
      (by simp only [Equiv.Whole.RelF3.nextPos, st', withLocals, hst])


/-- **Two class simulations give their union's.** -/
theorem codeStep6_or {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop} {P Q : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (h1 : CodeStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (h2 : CodeStep6 p ws m F genv o Q wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    CodeStep6 p ws m F genv o (fun i => P i ∨ Q i) wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode
    hnc hli hP
  rcases hP with h | h
  · exact h1 hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt
      hAc hLG hMIL hCG hUO hT hst hcode hnc hli h
  · exact h2 hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt
      hAc hLG hMIL hCG hUO hT hst hcode hnc hli h

/-- The five non-call classes of a related instruction. -/
def NonCall6 (i : Equiv.Whole.RunHypF3.VInstrT) : Prop :=
  cls6 i.1.2 = .op ∨ cls6 i.1.2 = .ptrOp ∨ cls6 i.1.2 = .alloca ∨ cls6 i.1.2 = .load ∨
    cls6 i.1.2 = .store

/-- **A related non-call instruction is in one of the five classes.** -/
theorem nonCall6_of_instRel {sc : Equiv.Corr.Scope} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {iL : Inst} (hI : InstRel m sc id ins md iL) (hcL : ∀ c, iL ≠ .call c) :
    NonCall6 ((id, ins), md) := by
  cases hI with
  | op _ =>
    rename_i e _
    simp only [NonCall6]
    unfold cls6; split <;> simp_all
  | call => exact absurd rfl (hcL _)
  | alloca => simp [NonCall6, cls6]
  | load => simp [NonCall6, cls6]
  | store => simp [NonCall6, cls6]

/-- **Case 2 at one class** (chain invariant C): at a reached, non-excused position `x` whose block
position is `MidBlockF6At … fr.blk isp fr.env s` (`isp.length = fr.pc`, `cl.f = fr.fn`), if the
frame's instruction is not a call and the Vellvm head is in a class `P` with a `CodeStep6 … P wild`
simulation, then a machine step `machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)` is the
frame's step to `{fr with pc := fr.pc + 1, env := ρ'}` at `s'` with no events, and Vellvm reaches
`x'` by `VSteps6` (same callers, log extended, the rest of the code) with `MidBlockF6At` at
`fr.blk (isp ++ [iL]) ρ' s'` and some `μ' ≥ μ`. The UB arm of `CodeSim6A` contradicts `.inl`. -/
theorem chainBlock_class {wild : Bool} {Rq : VPos → List Req6} {Bx : VPos → Prop}
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq))
    (hCS : CodeStep6 p ws m F genv o P wild (Rq := Rq) (Bx := Bx))
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x) (hB : ¬ Bx x)
    {fr : FnFrame} {st : List CallFrame} {isp : List Inst} {s : St} {iL : Inst}
    (hM : ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild fr.blk isp fr.env s)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hiL : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some iL)
    (hcL : ∀ c, iL ≠ .call c)
    (hPi : ∀ sc id ins md, InstRel m sc id ins md iL → P ((id, ins), md))
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)) (hos : s.os.started = false) :
    ∃ μ' x' ρ' s', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s') ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem wild) (some x') wild fr.blk
        (isp ++ [iL]) ρ' s' ∧ s'.os.started = false := by
  letI : Who := Who.main
  have hM0 := hM
  have hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x :=
    hSBR ⟨hS, d, w, hH, hG, hGLog, hLib, .inr ⟨_, _, _, _, hM0, hos⟩⟩
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hiL' := hiL b hb
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c iL' isr'
  have e : iL' = iL := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c := hcx
  have hnc : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false ∧
      GlueF4.libIntr? ((id, ins), md) = none := by
    cases hI with
    | call => exact absurd rfl (hcL _)
    | _ => exact ⟨rfl, rfl⟩
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some iL' := by rw [hins, ← hlen]; simp
  rcases hCS hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV (by rw [hins]) hI hE hFV hFL hMF hGL hAd hPd
      hinv hRt hAc.1 (hLG x rfl).1 (hLG x rfl).2 hCG (hUO x rfl) hT hst hcode hnc.1 hnc.2
      (hPi _ _ _ _ hI) with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', -, hLub⟩
  · have hEq := machineT_of_instsB_eq (st := st) hf hb hi hcL (hfn ▸ hok.2.2.2.2.2.2.2.2.2.2.1)
    rw [hEq] at hstep
    injection hstep with hl hy
    injection hy with hy
    obtain ⟨x', hμ, hVS, hcal, hlog, -, hS', hM'⟩ := walk_ok6W_at p ws m F genv o hC hMPS hH hS hR hSB
      hb hvb hcur hsc hcodeV (by rw [hins]) hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel
      hpos hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc.1 hnc.2 hok htk hside
    have hos' : s'.os.started = false :=
      Equiv.Whole.WalkOkF6.os_of_runNoOs (isp := [_])
        (fun c' hc' => absurd (List.mem_singleton.1 hc').symm (hcL c')) hok.2.2.2.2.2.2.2.2.2.2.1 hos
    exact ⟨μ', x', ρ', s', hμ, hVS, hcal, hlog, hS', hl.symm, hy.symm, hM', hos'⟩
  · have hU := machineT_of_instsB_ub (st := st) hf hb hi hcL (hfn ▸ hLub)
    rw [hU] at hstep
    cases hstep

/-- **`WalkLibF6.walk_lib_ok6` at the machine's witnesses** (case 2 at an intrinsic call): the
same premises at the default address agreement, concluding `MidBlockF6At` at `lb`, `isp ++ [iL]` and
`CodeOk6L`'s `ρ'`/`s'`. The proof is `walk_lib_ok6`'s. -/
theorem walk_lib_ok6_at {wild : Bool} {Rq : VPos → List Req6}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
        {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF6 μ st.1 s.mem wild) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : Equiv.Whole.RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : Equiv.Whole.RelF6.ActsF6 m s)
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hCG : GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem)
    (hT : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int))
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false)
    {n : string} (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (hok : haveI : Who := Who.main;
      Equiv.Whole.WalkLibF6.CodeOk6L {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s' wild RelF6.AddrAgreeNoArgv)
    (htk : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (Rq x).length)
    (hside : Equiv.Whole.WalkLibF6.LibSide6 ((id, ins), md) n μ s μ' l' ρ' σ' s') :
    ∃ x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem wild) (some x') wild lb (isp ++ [iL]) ρ' s' := by
  letI : Who := Who.main
  -- `¬ BadWild` from `RunHypF6`'s clause 4 (`NoWildAccess`) at `hR`; the excuse `Bx` is generic here
  have hNW : ¬ Equiv.Whole.F6.BadWild F x := hrun.2.2.2.1 F x hR
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hok0 := hok
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL', -⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  obtain ⟨hLive, hSK, hFK, hCK0, hBK0⟩ := hinv
  have hmeta : Equiv.Whole.GlueF6Step.RecKeep6 s.mem s'.mem := hK.2.1
  have hia : ∀ y t anns md', ((IId y, INSTR_Alloca t anns), md') ∉ [i] := by
    intro y t anns md' hm
    simp only [List.mem_singleton, i, Prod.mk.injEq] at hm
    obtain ⟨⟨-, rfl⟩, -⟩ := hm
    simp [GlueF4.libIntr?] at hli
  -- (W7a) the call keeps `argv` (a parameter, so not `id`: SSA), as in `walk_lib_ok5`
  have hex : ∀ y, Equiv.Corr.argvOf d = some y →
      Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
    intro y hy
    obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
    obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
    rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
    have hargs : ∃ a0, d.df_args = [a0, y] := by
      unfold Equiv.Corr.argvOf at hy
      split at hy
      · split at hy
        · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
        · cases hy
      · cases hy
    obtain ⟨a0, hargs⟩ := hargs
    obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
    rw [hvb] at hvb'; cases hvb'
    obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
      (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
    rw [hsc] at hsc'
    have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
    subst hsc0
    have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
    have hy' : some y ∉ Equiv.Corr.codeSlots [i] := by
      intro hm
      rw [hcodeV] at hNd
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd hm
      have hm' : y ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1) (i :: c)).filterMap _root_.id := by
        simp only [List.map_cons, List.filterMap_cons]
        simp only [List.map_nil, List.mem_singleton] at hm
        rw [← hm]; simp
      have hy0 : y ∈ sc0'.filterMap _root_.id :=
        List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
      exact (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
    rw [hst]; exact hK.1 y hy'
  have hMFx : MemF6 μ x.st.1 s.mem wild := by rw [hst]; exact hMF
  have hshape := Equiv.Whole.WalkLibF6.mallocShape6 hC hF6 hH hb hvb hcodeV hins hI hli
  have hg : st'.2.2 = x.st.2.2 := by simp only [st', hst]; rfl
  -- `MemPtrsLive6` at the next position: the named premise `hMPS` over the one `VStep6`; a library
  -- head is a `call`, so `StoreNoBVAt` holds vacuously
  have hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x := by
    intro id' t ev pa anns' md' c' v h
    rw [hcode] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := Prod.mk.inj (List.cons.inj h).1
    simp [GlueF4.libIntr?] at hli
  have hMPn : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st st' x.log log' →
      Equiv.Whole.RunHypF3.LogExt x.log log' →
      Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ' (Equiv.Whole.RelF3.nextPos x c st' log') s'.mem wild := by
    intro log' hlog hext
    have hVS1 : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' log') := by
      obtain ⟨xtop, xcs, xst, xlog⟩ := x
      exact ⟨.inr ⟨GlueF4.LibCallStep.intr xtop i c xcs xst st' xlog log' n hcode hli hrun hlog,
        GlueF4.LibHeadOK.of_intr hcode hli⟩, hg⟩
    refine hMPS hR hVS1 hSB hLive.1 hLive.2.2.2.1 ?_ ?_ hle
      (fun b k hk => (Equiv.Whole.WalkOkF6.rec6_get hmeta hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      (Equiv.Whole.WalkOkF6.globsKept_rec6 hmeta) hext hLive.2.2.2.2.2.2
    · intro i hi
      exact ⟨d, List.mem_of_getElem? hH.2.1, hS.1.symm.trans hH.2.2.2.2.1, hi⟩
    · intro g hg gv hgv
      obtain ⟨pv, hpv, hGP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hg
      rw [hst, hFV.2.1, hpv] at hgv
      exact ⟨pv, (Option.some.inj hgv).symm, hGP⟩
  obtain ⟨log', hlog, hext, hLive'⟩ := Equiv.Whole.WalkLibF6.libLive6 F μ μ' x id ins md st' s s' ρ ρ'
    (Equiv.Corr.argvOf d) n hli hrun hMFx hLive hle hMF' hLL' hnew hmeta
    hside.2.1 hside.2.2.1 hshape hex c hMPn
  obtain ⟨-, hSeg, hPos⟩ := Equiv.Whole.RelF4.lib_pos4 (Equiv.Corr.lower p) F x i c st' log' n
    hcode hli hrun hlog hg
  have hVS1 : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' log') := by
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    exact ⟨.inr ⟨GlueF4.LibCallStep.intr xtop i c xcs xst st' xlog log' n hcode hli hrun hlog,
      GlueF4.LibHeadOK.of_intr hcode hli⟩, hg⟩
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := hside.1
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Whole.WalkOkF6.globalsLive4_rec6 hGL hle hmeta (congrArg (·.globals) hAs')
  refine ⟨Equiv.Whole.RelF3.nextPos x c st' log', hle, .step hVS1 (.refl _), rfl, hext, rfl,
    hSeg cv hS, ?_⟩
  refine ⟨b, vb, sc0, pre ++ [i], c, isr, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_, hMF', hGL',
    by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_, ?_,
    ⟨Equiv.Whole.WalkOkF6.actsF4_rec6 hAc.1 hLF.2.2.1 hmeta,
      Equiv.Whole.RelF6.NofreeDefs.of_acts_eq hAc.2 hLF.2.2.1⟩, ?_, ?_, ?_⟩
  · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR'
  · have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) hE'
    rw [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_maskSc] at hE2
    simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st']
      using hE2
  · intro T O r hr k
    have h := (hSeg cv hS).2.2 r hr k
    simpa [Equiv.Whole.RelF3.nextPos, hLx, hpt] using h
  · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
    obtain ⟨f', hf'⟩ := hVF _ _ hf0
    exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
      by simpa [st', withLocals, globals] using h2, h3⟩
  · obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, her⟩ := hLF
    obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
    rw [h0] at e; cases e
    refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
    · intro g hg; rw [ha] at hg; exact h4 g hg
    · simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
      rw [hacts, htg, her]; exact h5
    · intro fn hfn hna
      obtain ⟨fr1, frs1, e1, hbl⟩ := h6 fn hfn hna
      rw [h0] at e1
      obtain ⟨rfl, rfl⟩ := List.cons.inj e1
      refine ⟨fr', cl.s0.mem.frames, e', List.eq_nil_iff_forall_not_mem.2 fun bk hbk => ?_⟩
      obtain ⟨fr2, hfr2, hb2⟩ := hK.2.2.2 hia fr' (by rw [e']; rfl) bk hbk
      rw [h0] at hfr2
      cases hfr2
      rw [hbl] at hb2; cases hb2
  · refine ⟨hLive', Equiv.Whole.WalkOkF6.stackKept_rec6 hSK hmeta, hFK.trans hmeta.fixedKept,
      ⟨?_, hCK0.2.1.trans (Equiv.Whole.WalkOkF6.globsKept_rec6 hmeta),
        hCK0.2.2.trans hFK (Equiv.Whole.WalkOkF6.stackVisKept_rec6 hmeta)⟩, ?_⟩
    · first | rfl | exact hCK0.1 | simp [StG.setMem]
    · -- `BlockSane4`: kept records by `RecKeep6`; a new block is `malloc`'s (`HeapLogged` after)
      intro aid b' base k hb' hk
      cases h0 : μ.ι.blockOf aid with
      | none =>
        rcases hnew aid b' base h0 hb' with ⟨y, dt, anns, md', k', hm, -⟩ | ⟨-, k', hk', hkind⟩
        · exact absurd hm (hia y dt anns md')
        · rw [hk] at hk'; cases hk'
          obtain ⟨-, hh, ha, -⟩ := hLive'.2.2.1 aid b' base k _ hb' hk hkind
          exact ⟨ha, fun _ _ => hh, fun _ hf => by rw [hkind] at hf; injection hf with hf; exact hf.symm⟩
      | some e =>
        have he := hle.ι _ _ h0; rw [hb'] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b' base h0
        obtain ⟨hf, hh, -⟩ := Equiv.Whole.WalkOkF6.rec6_back hmeta hk0 hk
        obtain ⟨ha, hhp, hml⟩ := hBK0 aid b' base k0 h0 hk0
        exact ⟨by rw [Equiv.Whole.WalkOkF6.align_eq hf]; exact ha,
          fun fam hfam => by
            rw [hh]; exact hhp fam (by rw [← Equiv.Whole.WalkOkF6.kind_eq hf]; exact hfam),
          fun fam hfam => hml fam (by rw [← Equiv.Whole.WalkOkF6.kind_eq hf]; exact hfam)⟩
  · intro X; rw [hrunL X]
    exact hrunL' (GlueF4.declFix m X) (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · simpa [st'] using
      Equiv.Whole.WalkLibF6.rootsF6_lib6 (Equiv.Corr.lower p) ws m F genv o hC hH hb hvb hsc hcodeV n hli hRt hAc.1 hok0
        hside.2.1 hshape
  · intro y hy; cases hy
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    exact Equiv.Whole.WalkLibF6.localsInLogG_lib6 F x i c st' log' n hli hrun hlog hLG.1 hLG.2
      (fun y hy => Equiv.Corr.instr_not_mentions_argv
        (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hF6 hdm) hy hbm him)
      hF6 ⟨d, vb, hdm, hbm, him⟩ hMFx hLive.1.1 hcode
      hNW
      (Equiv.Whole.RelF4.globalsProv_of_log hG hGLog (by rw [hst]; exact hFV.2.1)) hext
  · refine Equiv.Whole.WalkOkF6.constGlobals_rec6 hCG hle hMF.inv.rel.mapped hmeta ?_
    intro aid b' r h0 h1
    rcases hnew aid b' r h0 h1 with ⟨y, dt, anns, md', k, hm, -⟩ | ⟨-, k', hk', hkind⟩
    · exact absurd hm (hia y dt anns md')
    · exact ⟨k', hk', by rw [hkind]; decide⟩
  · refine ⟨fun x' hx' => ?_, by rw [htk]; exact Equiv.Whole.F6.oracleFrom6_step hT hVS1⟩
    cases hx'
    exact Equiv.Whole.RelF6Unnamed.UnnamedOk6.of_genv
      (Equiv.Whole.RelF6Unnamed.UnnamedOk6.step hUO hMF.inv.rel.mapped hle hmeta.fixedKept hside.2.2.2) hg

/-- A memory-intrinsic callee of Corr is one of Vellvm's memory intrinsics. -/
theorem memIntr_name {s : string} {i : Intrinsic} (h : Equiv.Corr.memIntr? s = some i) :
    (Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s).isSome = true ∧ memIntrName6 s = true := by
  unfold Equiv.Corr.memIntr? at h
  unfold memIntrName6
  split at h <;> rename_i heq <;> simp_all

/-- **Case 2 at an intrinsic call** (`chainBlock_class` for an L `.call c` whose callee is
`.intrinsic i`, i.e. `llvm.memcpy`/`memmove`/`memset`): `beginCall` runs the intrinsic inline, so
the machine steps to `pc + 1` with the registers and state of `LibStep6`'s ok branch, and the UB
branch contradicts the `.inl` step. -/
theorem chainBlock_intr_class {wild : Bool} {Rq : VPos → List Req6} {Bx : VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hLS : Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) wild Rq
      RelF6.AddrAgreeNoArgv Bx)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x) (hB : ¬ Bx x)
    {fr : FnFrame} {st : List CallFrame} {isp : List Inst} {s : St} {c : Call} {i : Intrinsic}
    (hM : ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild fr.blk isp fr.env s)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hiL : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some (.call c))
    (hci : c.callee = .intrinsic i)
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)) (hos : s.os.started = false) :
    ∃ μ' x' ρ' s', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s') ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem wild) (some x') wild fr.blk
        (isp ++ [.call c]) ρ' s' ∧ s'.os.started = false := by
  letI : Who := Who.main
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hiL' := hiL b hb
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c' iL' isr'
  have e : iL' = .call c := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c' := hcx
  -- the Vellvm head is a call of the memory intrinsic `s0` that Corr relates to `i`
  have hnm : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false ∧
      ∃ n, GlueF4.libIntr? ((id, ins), md) = some n ∧ memIntrName6 n = true := by
    cases hI with
    | op h => cases h
    | call hCl =>
      obtain ⟨s0, hf0, -, hCe, -⟩ := hCl
      rw [hci] at hCe
      cases hCe with
      | intrinsic hmi =>
        obtain ⟨hl, hn⟩ := memIntr_name hmi
        subst hf0
        refine ⟨?_, s0, ?_, hn⟩
        · simp only [Equiv.Whole.RelF4.isUCall, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
          cases h : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 with
          | none => rw [h] at hl; cases hl
          | some _ => rfl
        · simp only [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp]
          cases h : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 with
          | none => rw [h] at hl; cases hl
          | some _ => rfl
  obtain ⟨hnc, n, hli, hmn⟩ := hnm
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c) := by rw [hins, ← hlen]; simp
  rcases hLS hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV (by rw [hins]) hI hE hFV hFL hMF hGL hAd hPd
      hinv hRt hAc (hLG x rfl).1 (hLG x rfl).2 hCG hT hst hcode hnc hli ⟨n, hli, hmn⟩ with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', -, hLub⟩
  · have hblk := hok.2.2.2.2.2.2.2.2.2.2.1 (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m o)
    obtain ⟨v, hBC, rfl⟩ := beginCall_of_instsB_eq (f := cl.f) hci hb hblk
    have hEq := machineT_call_ok (st := st) hf hb hi hBC
    rw [hEq] at hstep
    injection hstep with hl hy
    injection hy with hy
    obtain ⟨x', hμ, hVS, hcal, hlog, -, hS', hM'⟩ := walk_lib_ok6_at p ws m F genv o hC hP hF6 hrun hMPS
      hH hS hG hGLog hLib hR hb hvb hcur hsc hcodeV (by rw [hins]) hI hCR' hrunV hFV hFL hMF hGL hAd hPd
      hinv hrunL hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside
    have hos' : s'.os.started = false :=
      Equiv.Whole.WalkOkF6.os_of_runNoOsM
        (Equiv.Whole.WalkOkF6.noOsCalls_of_corrWith hC
          (Equiv.Corr.declsBuiltin_of_corr5 hP.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hF6)))
        (isp := [_])
        (fun c' hc' => Equiv.Whole.WalkOkF6.callsOs_of_instRel hI c' (List.mem_singleton.1 hc').symm)
        (hok.2.2.2.2.2.2.2.2.2.2.1 _ (Equiv.Sim.CodeSim4.declCallOk_self m o)) hos
    exact ⟨μ', x', _, s', hμ, hVS, hcal, hlog, hS', hl.symm, hy.symm, hM', hos'⟩
  · have hBC := beginCall_of_instsB_ub (f := cl.f) hci hb
      (hLub (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m o))
    rw [machineT_call_ub (st := st) hf hb hi hBC] at hstep
    cases hstep

/-! ## Case 2 at full F6 (default `Rq6`, `AddrAgreeNoArgv`, `Bad6`) -/

section Full


/-- **The five non-call classes at `wild := true`**: `opSim6W` (gep arm `gepSimW6_of_F6`),
`ptrOpSimW6`, `allocaSim6W`, `loadSim6W` and `storeSim6W`, joined by `codeStep6_or`, from the
premises `stepParts6F_of_F6W` takes. -/
theorem nonCallSim6W (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o NonCall6 true := by
  have hS0 := Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc
  have hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F :=
    Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp hS0 hrun.2.2.2.1
  have h1 : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op) true :=
    Equiv.Whole.OpStepWildF6.opSim6W p ws m F genv o hC hc hp hrun
    (Equiv.Whole.GepSimWildF6.gepSimW6_of_F6 p ws m F genv o hC hc hp hrun)
  have h2 : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) true :=
    Equiv.Whole.PtrOpI2PSimF6.ptrOpSimW6 p ws m F genv o hC hc hp hrun
    (Equiv.Whole.PtrOpStepF6.ptrToIntRange6_of_runHyp hrun) hAS
  have h3 : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) true :=
    Equiv.Whole.OpStepWildF6.allocaSim6W p ws m F genv o hC hc hp hrun
  have h4 : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .load) true :=
    Equiv.Sim.LdStW6.loadSim6W p ws m F genv o hC hc hp hrun
      (Equiv.Whole.ArgvSealedMemF6.argvSealed_mem hC hp hS0 hrun.2.2.2.1)
  have h5 : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .store) true :=
    Equiv.Sim.StoreW6.storeSim6W p ws m F genv o hC hc hp hrun hAS
  have h45 : CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .load ∨ cls6 i.1.2 = .store) true :=
    codeStep6_or p ws m F genv o @h4 @h5
  have h345 : CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .alloca ∨ (cls6 i.1.2 = .load ∨ cls6 i.1.2 = .store)) true :=
    codeStep6_or p ws m F genv o @h3 @h45
  have h2345 : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp ∨
      (cls6 i.1.2 = .alloca ∨ (cls6 i.1.2 = .load ∨ cls6 i.1.2 = .store))) true :=
    codeStep6_or p ws m F genv o @h2 @h345
  have hU : CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op ∨ (cls6 i.1.2 = .ptrOp ∨
      (cls6 i.1.2 = .alloca ∨ (cls6 i.1.2 = .load ∨ cls6 i.1.2 = .store)))) true :=
    codeStep6_or p ws m F genv o @h1 @h2345
  exact @hU

/-- **Case 2 of chain invariant C at full F6** (`chainBlock_class` at `nonCallSim6W`, `wild := true`,
the defaults): the reached frame's non-call instruction steps both sides to `MidBlockF6At` at the
machine's registers and state. `Bad6` is refuted by `runHypF6_not_bad6`. -/
theorem chainBlock_F6 (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hrun : Equiv.Whole.F6.RunHypF6 p)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    {fr : FnFrame} {st : List CallFrame} {isp : List Inst} {s : St} {iL : Inst}
    (hM : ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true fr.blk isp fr.env s)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hiL : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some iL)
    (hcL : ∀ c, iL ≠ .call c)
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)) (hos : s.os.started = false) :
    ∃ μ' x' ρ' s', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s') ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem true) (some x') true fr.blk
        (isp ++ [iL]) ρ' s' ∧ s'.os.started = false :=
  chainBlock_class p ws m F genv o hC
    (Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W hp hrun F)
    (Equiv.Whole.StoreNoBVF6W.storeNoBVR6_true_of_inF6 hC hp F genv o)
    (nonCallSim6W p ws m F genv o hp hc hC hrun) hH hS hG hGLog hLib hR
    (Equiv.Whole.GlueF6Step.runHypF6_not_bad6 hrun hR) hM hfn hlen hiL hcL
    (fun _ _ _ _ hI => nonCall6_of_instRel m hI hcL) hstep hos

/-- **Case 2 at an intrinsic call, full F6** (`chainBlock_intr_class` at
`MemIntrLib6.memIntr_libStep6W`, `wild := true`, the defaults). -/
theorem chainBlock_intr_F6 (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hrun : Equiv.Whole.F6.RunHypF6 p)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    {fr : FnFrame} {st : List CallFrame} {isp : List Inst} {s : St} {c : Call} {i : Intrinsic}
    (hM : ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true fr.blk isp fr.env s)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hiL : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some (.call c))
    (hci : c.callee = .intrinsic i)
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)) (hos : s.os.started = false) :
    ∃ μ' x' ρ' s', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s') ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem true) (some x') true fr.blk
        (isp ++ [.call c]) ρ' s' ∧ s'.os.started = false :=
  chainBlock_intr_class p ws m F genv o hC hc hp hrun
    (Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W hp hrun F)
    (Equiv.Whole.MemIntrLib6.memIntr_libStep6W p ws m F genv o hc hC hp hrun) hH hS hG hGLog hLib hR
    (Equiv.Whole.GlueF6Step.runHypF6_not_bad6 hrun hR) hM hfn hlen hiL hci hstep hos

/-- **Case 2 of chain invariant C at full F6, every class** (the split: every
non-terminator head except an L `.call` of a `.defined`/`.external` callee): `chainBlock_F6` at a
non-call instruction, `chainBlock_intr_F6` at an intrinsic call. `hcL`'s `.intrinsic` is a memory
intrinsic under `CorrWith`: `CalleeRel.intrinsic` relates only `memIntr? s = some i`. -/
theorem chainBlock2_F6 (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hrun : Equiv.Whole.F6.RunHypF6 p)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    {fr : FnFrame} {st : List CallFrame} {isp : List Inst} {s : St} {iL : Inst}
    (hM : ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true fr.blk isp fr.env s)
    (hfn : cl.f = fr.fn) (hlen : isp.length = fr.pc)
    (hiL : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some iL)
    (hcL : ∀ c, iL = .call c → ∃ i, c.callee = .intrinsic i)
    {l : List Event} {y : MCfg}
    (hstep : machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl y)) (hos : s.os.started = false) :
    ∃ μ' x' ρ' s', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ SegAt F cv x' ∧
      l = [] ∧ y = (.exec (.fn { fr with pc := fr.pc + 1, env := ρ' }) st, s') ∧
      ArgvStrEq.MidBlockF6At (Equiv.Corr.lower p) μ' F m o genv w d
        (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x')
        (fun ρ mem => InvF6 μ' (Equiv.Corr.argvOf d) x' cl ρ mem true) (some x') true fr.blk
        (isp ++ [iL]) ρ' s' ∧ s'.os.started = false := by
  by_cases hk : ∃ c, iL = .call c
  · obtain ⟨c, rfl⟩ := hk
    obtain ⟨i, hci⟩ := hcL c rfl
    exact chainBlock_intr_F6 p ws m F genv o hp hc hC hrun hH hS hG hGLog hLib hR hM hfn hlen hiL hci hstep hos
  · exact chainBlock_F6 p ws m F genv o hp hc hC hrun hH hS hG hGLog hLib hR hM hfn hlen hiL
      (fun c h => hk ⟨c, h⟩) hstep hos

end Full

end WalkAt

/-! ## Case 2 against `ChainStep2` (`ArgvStrChain`) -/

section Step2
open Equiv.Whole.F6 (oracleOf6)

/-- `MidBlockF6At`'s `MemF6` keeps `μ.ι` injective. -/
theorem midBlockF6At_inj {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos} {wild : Bool} {lb : Label}
    {isp : List Inst} {ρ : Env} {s : St} {Ad : PtrMap → Mem → Prop}
    (h : MidBlockF6At q μ F m o genv w d dead cv cl Tr inv x? wild lb isp ρ s Ad) :
    μ.ι.Injective := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hMF, -⟩ := h
  exact hMF.inv.rel.inj

/-- **Case 2 of chain invariant C, as `ChainStep2`**: `chainBlock2_F6` at `ChainF6`'s frame clause
(`FrameF6At`). The head `i` (`headInst`) is the block's instruction at `fr.pc` through `HeadF1`'s
`m.funcs[cl.f]?`, and `ChainCase2`'s call clause is `hcL` (an `.intrinsic` callee, which under
`CorrWith` is a memory intrinsic: `CalleeRel.intrinsic` relates only `memIntr? s = some i`). The new
position keeps `ChainCtx` (`MemMap.Le` keeps `blockOf`; injectivity from the new `MemF6`),
`GlobalsInv`/`GlobalsLogInv` (monotone in `μ`), `LibTable` and `Reach6` (`VSteps6`). The stack is
moved by `StackMove` (the named `Prop`, to be proved with `CallerF6`'s pinning),
across the step's `μ.Le μ'`, equal callers and `LogExt`. -/
theorem chainStep2_of_stackMove
    (hSM : ∀ p m, StackMove p m (oracleOf6 p m "todo")) : ChainStep2 := by
  intro p ws m F genv f fn l s1 hSet y y' l' _hReach hChain _hAF hK hstep
  obtain ⟨fr, st, i, hy1, hhd, hcL⟩ := hK
  obtain ⟨μ, x, lk, hCtx, hAt⟩ := hChain
  obtain ⟨y1, s⟩ := y
  simp only at hy1
  subst hy1
  obtain ⟨⟨cv, cl, isp, hLS, hfn, hlen, hS, d, w, hH, hG, hGL, hLib, hM, hos, hR⟩, hSt⟩ := hAt
  obtain ⟨hCW, hp, hrun, -, ⟨b2, hb2⟩, ⟨b1, hb1⟩⟩ := hCtx
  have hiL : ∀ b, cl.fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i := by
    intro b hb
    simpa [headInst, ← hfn, hH.1, hb] using hhd
  obtain ⟨μ', x', ρ', s', hle, hVS, hcal, hlog, hS', -, hy', hM', hos'⟩ :=
    chainBlock2_F6 p ws m F genv _ hp hSet.1.2.1 hSet.2.1 hrun hH hS hG hGL hLib hR hM hfn hlen
      hiL hcL hstep hos
  subst hy'
  refine ⟨μ', x', lk, ⟨hCW, hp, hrun, midBlockF6At_inj hM', ⟨b2, hle.ι _ _ hb2⟩,
    ⟨b1, hle.ι _ _ hb1⟩⟩, ⟨cv, cl, isp ++ [i], hLS, hfn, by simp [hlen], hS', d, w, hH,
    RelF4.globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGL, hLib, hM', hos',
    Equiv.Whole.F6Mutations.Reach6.steps hR hVS⟩,
    hSM p m ws F genv μ μ' x x' lk st hSt hle hVS hcal hlog⟩

end Step2

end Equiv.Whole.ArgvStrEq
