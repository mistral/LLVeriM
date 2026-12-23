import Equiv.Whole.OutTickAt
import Equiv.Whole.LibOkExactLockGlueExamples
import Equiv.Whole.ExamplesRunF4

/-!
# `libStepOk_putchar` / `libStepOk_puts` at reached corpus frames (rule 6)

`OutTickAtExamples`'
`putchar` frame is on the hand-built `m1`, and `PutsFrame` (with its `cStr` premise) has no instance.
The instances and mutations below use environment frames that `llvm2lean-run` reaches on corpus
files.

## `data/p3d-programs/F4/putchar.ll` (`putchar` with 79, 75, 10, then `ret i32 3`)

The frame is `LibOkExactLockGlueExamples.E11`, the third `putchar(i32 10)` frame, at the
configuration `y o2 11 = (.exec (.env E11) stk11, s9)`. It is reached in the kernel from `startCfg`
through 11 `machineT` steps (`reach_C_o2`), and the same configuration is reached at `oC`
(`y11_oC`, `reach_C_oC`).

* **Instance** (`putchar_frameC`, `outOkAt_C`): every premise of `PutcharFrame` holds at the
  frame (`declC`, plain attributes, `i32 10`), and `LibStepOk` there is `LibOk'`'s conjunct at
  `o2` (`libStepOk_C`, from `libOk'_cM`), so `libStepOk_putchar` gives `OutOkAt` at the frame.
* **Mutation** (`not_libStepOk_C`): at `oC` (environment answer `3` from tick `4`, the frame's
  first answer: `outAct = abort`), `LibStepOk` is false at the same reached frame. The proof goes
  through `libStepOk_putchar`, so the frame's premises really are met there.

## `data/p3d-programs/F4/puts.ll` (`puts(@msg)` with `@msg = c"hi\00"`, then `ret i32 0`)

The frame `EP` is `yP o2 3`, the `puts` environment frame three `machineT` steps after `startCfg`
(`yP3_o2`, `reach_P_o2`). The same configuration is reached at `oA` (`yP3_oA`, `reach_P_oA`).

* **Instance** (`puts_frameP`, `outOkAt_P`): `PutsFrame` holds at the frame, including its `cStr`
  premise. The string read from `@msg`'s address returns at the state the built-in runs from and
  keeps the `env` counter (`cStrOk_o2`, kernel-evaluated). `LibStepOk` is `LibOk'`'s conjunct at
  `o2` (`libOk'_puts`, kernel `checkStart`), so `libStepOk_puts` gives `OutOkAt`.
* **Mutations**:
  - `not_libStepOk_P_oA`: at `oA` (answers `3`, `abort`), `PutsFrame` still holds (`cStrOk_oA`),
    and `LibStepOk` is false at the same reached frame, so `LibOk'` fails on `puts.ll` at `oA`
    (`not_libOk'_puts_oA`).
  - `not_puts_frame_end`: the `cStr` premise is not vacuous. A `puts` frame on the same state whose
    argument is `@msg + 3` (past the NUL, still an address in the block, `puts_frame_end_rest`)
    fails `PutsFrame`, because the string read errs there (`cStrIsOk_end`).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.OutTickAtCorpusExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibIOEnvAt
open Equiv.Whole.OutTickAt
open Equiv.Whole.LibOkExactF4StmtExamples (o2 oA mk0 reach_of_stepL)
open Equiv.Whole.LibOkExactLockGlueExamples
open Equiv.Whole.ExamplesRunF4 (F4_putsM start_F4_puts)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## `putchar.ll`: the third `putchar` frame -/

theorem y11_oC : y oC 11 = y o2 11 := by decide +kernel

theorem reach_y11 (o : Orc) (h0 : startCfg cM 0 (pure []) o = some (y o 0))
    (hs : ∀ i, i < 11 → stepL cM o (y o i) = some (y o (i + 1))) :
    ReachL cM 0 (pure []) o (y o 11) := reach_y o h0 11 hs

theorem declC : cM.decls[0]? = some (cM.decls[0]!) := by
  have h : cM.decls.size = 1 := by decide +kernel
  rw [getElem!_pos cM.decls 0 (by omega), getElem?_pos cM.decls 0 (by omega)]

theorem putchar_frameC : PutcharFrame cM E11 (cM.decls[0]!) s9 := by
  rw [E11_eq]
  exact ⟨declC, by decide +kernel, by decide +kernel, rfl, rfl,
    Equiv.Whole.LibIOPlainF4.PlainAttrs.meet_empty ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨10#32, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem reach_C_o2 : ReachL cM 0 (pure []) o2 (.exec (.env E11) stk11, s9) := by
  rw [← y11_o2]
  exact reach_y11 o2 (by decide +kernel) (by decide +kernel)

/-- `LibOk'`'s conjunct at the reached frame. -/
theorem libStepOk_C : LibStepOk cM o2 (.exec (.env E11) stk11, s9) :=
  libOk'_cM 0 (pure []) start_cM _ reach_C_o2

theorem outOkAt_C : OutOkAt E11.attrs o2 s9 := libStepOk_putchar putchar_frameC libStepOk_C

theorem not_libStepOk_C : ¬ LibStepOk cM oC (.exec (.env E11) stk11, s9) := fun h => by
  have := (libStepOk_putchar putchar_frameC h).noAbort
  rw [E11_eq] at this
  exact this abort_oC

theorem reach_C_oC : ReachL cM 0 (pure []) oC (.exec (.env E11) stk11, s9) := by
  rw [← y11_o2, ← y11_oC]
  exact reach_y11 oC (by decide +kernel) (by decide +kernel)

/-! ## `puts.ll`: the `puts(@msg)` frame -/

def yP (o : Orc) : Nat → MCfg
  | 0 => (startCfg F4_putsM 0 (pure []) o).getD mk0
  | n + 1 => (stepL F4_putsM o (yP o n)).getD mk0

theorem reach_yP (o : Orc) (h0 : startCfg F4_putsM 0 (pure []) o = some (yP o 0)) :
    ∀ n, (∀ i, i < n → stepL F4_putsM o (yP o i) = some (yP o (i + 1))) →
      ReachL F4_putsM 0 (pure []) o (yP o n)
  | 0, _ => LibOkExact.reachL_start h0
  | n + 1, h => reach_of_stepL (reach_yP o h0 n (fun i hi => h i (by omega))) (h n (by omega))

theorem libOk'_puts : LibOk' F4_putsM "puts.ll" o2 :=
  LibOkExact.libOk'_of_checkStart start_F4_puts 64 (by decide +kernel)

def EP : EnvFrame := match (yP o2 3).1 with | .exec (.env e) _ => e | _ => default
def stkP : List CallFrame := match (yP o2 3).1 with | .exec _ st => st | _ => []
def sP : St := (yP o2 3).2
def putsD : Decl := F4_putsM.decls[0]!

theorem yP3_o2 : yP o2 3 = (.exec (.env EP) stkP, sP) := by decide +kernel
theorem yP3_oA : yP oA 3 = yP o2 3 := by decide +kernel

theorem reach_P (o : Orc) (h0 : startCfg F4_putsM 0 (pure []) o = some (yP o 0))
    (hs : ∀ i, i < 3 → stepL F4_putsM o (yP o i) = some (yP o (i + 1))) (hx : yP o 3 = yP o2 3) :
    ReachL F4_putsM 0 (pure []) o (.exec (.env EP) stkP, sP) := by
  rw [← yP3_o2, ← hx]; exact reach_yP o h0 3 hs

theorem reach_P_o2 : ReachL F4_putsM 0 (pure []) o2 (.exec (.env EP) stkP, sP) :=
  reach_P o2 (by decide +kernel) (by decide +kernel) rfl
theorem reach_P_oA : ReachL F4_putsM 0 (pure []) oA (.exec (.env EP) stkP, sP) :=
  reach_P oA (by decide +kernel) (by decide +kernel) yP3_oA

theorem declP : F4_putsM.decls[0]? = some putsD := by
  show F4_putsM.decls[0]? = some F4_putsM.decls[0]!
  have h : F4_putsM.decls.size = 1 := by decide +kernel
  rw [getElem!_pos F4_putsM.decls 0 (by omega), getElem?_pos F4_putsM.decls 0 (by omega)]

def qP : Ptr := match EP.args with | [.ptr (.val q)] => q | _ => default
def aP : BitVec 64 := ((PPtr.val qP).addr? sP.mem).getD 0
def cStrR (o : Orc) : T Event (Except Outcome (List UInt8) × St) :=
  haveI : Who := Who.main
  (Libc.cStr (.val qP) : M (List UInt8)).run o (sP.setActs (EP.attrs.envAct sP.mem.blocks.size :: sP.acts))
def cStrOk (o : Orc) : Bool :=
  match cStrR o with
  | .ret _ (.ok _, s1) => decide (HasTicks.tick s1 .env = HasTicks.tick sP .env)
  | _ => false

theorem cStrOk_o2 : cStrOk o2 = true := by decide +kernel
theorem EP_args : EP.args = [.ptr (.val qP)] := by decide +kernel
theorem addr_P : (PPtr.val qP).addr? sP.mem = some aP := by decide +kernel

theorem putsArgP (o : Orc) (hc : cStrOk o = true) : ∃ (q : Ptr) (a : BitVec 64), EP.args = [.ptr (.val q)] ∧
    (PPtr.val q).addr? sP.mem = some a ∧
    ∃ l0 bs s1, (haveI : Who := Who.main; (Libc.cStr (.val q) : M (List UInt8)).run o
        (sP.setActs (EP.attrs.envAct sP.mem.blocks.size :: sP.acts))) = .ret l0 (.ok bs, s1) ∧
      HasTicks.tick s1 .env = HasTicks.tick sP .env := by
  refine ⟨qP, aP, EP_args, addr_P, ?_⟩
  unfold cStrOk at hc
  unfold cStrR at hc
  split at hc
  · next l0 bs s1 heq => exact ⟨l0, bs, s1, heq, of_decide_eq_true hc⟩
  · simp at hc

theorem cStrOk_oA : cStrOk oA = true := by decide +kernel

theorem puts_frameP (o : Orc) (hc : cStrOk o = true) : PutsFrame F4_putsM EP putsD o sP :=
  ⟨by rw [show EP.decl = 0 by decide +kernel]; exact declP, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    putsArgP o hc, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem libStepOk_P : LibStepOk F4_putsM o2 (.exec (.env EP) stkP, sP) :=
  libOk'_puts 0 (pure []) start_F4_puts _ reach_P_o2

theorem outOkAt_P : OutOkAt EP.attrs o2 sP := libStepOk_puts (puts_frameP o2 cStrOk_o2) libStepOk_P


theorem abort_P_oA : Libc.outAct EP.attrs (oA.env (HasTicks.tick sP .env)) = .abort := by decide +kernel

theorem not_libStepOk_P_oA : ¬ LibStepOk F4_putsM oA (.exec (.env EP) stkP, sP) := fun h =>
  (libStepOk_puts (puts_frameP oA cStrOk_oA) h).noAbort abort_P_oA

theorem not_libOk'_puts_oA : ¬ LibOk' F4_putsM "puts.ll" oA := fun h =>
  not_libStepOk_P_oA (h 0 (pure []) start_F4_puts _ reach_P_oA)

def qEnd : Ptr := { qP with off := qP.off + 3 }
def EPend : EnvFrame := { EP with args := [.ptr (.val qEnd)] }
def cStrIsOk (q : Ptr) : Bool :=
  match (haveI : Who := Who.main; (Libc.cStr (.val q) : M (List UInt8)).run o2
      (sP.setActs (EPend.attrs.envAct sP.mem.blocks.size :: sP.acts))) with
  | .ret _ (.ok _, _) => true
  | _ => false

theorem cStrIsOk_end : cStrIsOk qEnd = false := by decide +kernel

theorem not_puts_frame_end : ¬ PutsFrame F4_putsM EPend putsD o2 sP := fun h => by
  obtain ⟨q, _, hargs, _, l0, bs, s1, hrun, _⟩ := h.arg
  have hq : q = qEnd := by
    have : [Val.ptr (.val qEnd)] = [Val.ptr (.val q)] := hargs
    cases this; rfl
  subst hq
  have hb := cStrIsOk_end
  unfold cStrIsOk at hb
  rw [hrun] at hb
  cases hb

theorem puts_frame_end_rest : F4_putsM.decls[EPend.decl]? = some putsD ∧ EPend.started = false ∧
    EPend.exit = none ∧ (PPtr.val qEnd).addr? sP.mem = some (aP + 3) := by
  refine ⟨by rw [show EPend.decl = 0 by decide +kernel]; exact declP, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Equiv.Whole.OutTickAtCorpusExamples
