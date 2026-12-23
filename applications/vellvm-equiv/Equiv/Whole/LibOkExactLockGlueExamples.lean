import Equiv.Whole.LibOkExactLockGlue
import Equiv.Whole.LibOkExactF4StmtExamples

/-!
# Rule 6 for `CurOk`

On `LibOkExactF4StmtExamples.pM` (`main` runs `call i32 @putchar(i32 65)`, then `ret i32 0`):

* **Instance**: at `o2` (`LibOk'`, not `LibOk`), `curOk_of_libOk'` gives `CurOk pM 0 (pure []) o2`,
  and so `LibCallOkAt` at the reached cursor `cur_o2` (`curOk_o2_at`).
* **Mutation**: at `oA` (environment answers `3`, `abort` at `putchar`), `CurOk` is false
  (`not_curOk_oA`): the same cursor is reached (`cur_oA`) and `LibCallOkAt` fails there
  (`not_libCallOkAt_oA`).

The same pair on the corpus file `data/p3d-programs/F4/putchar.ll` (three `putchar` calls), at the
third call's cursor, reached in the kernel through two library calls and their resumes:
`curOk_cM`/`curOk_cM_at` (instance at `o2`) and `not_curOk_cM`/`not_libCallOkAt_cM` (mutation at
`oC`, which aborts at the fifth environment answer).
-/

namespace Equiv.Whole.LibOkExactLockGlueExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExactF4StmtExamples
open Equiv.Whole.LibOkExactLockGlue (CurOk curOk_of_libOk')
open Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactF4Stmt


theorem fn0_at : pM.funcs[cl0.f]? = some cl0.fn := by
  show pM.funcs[0]? = some pM.funcs[0]!
  have h : pM.funcs.size = 1 := by decide +kernel
  rw [getElem!_pos pM.funcs 0 (by omega), getElem?_pos pM.funcs 0 (by omega)]

/-- **Instance**: `CurOk` at `o2`, from `LibOk'`. -/
theorem curOk_o2 : CurOk pM 0 (pure []) o2 := curOk_of_libOk' libOk'_o2 start_pM

/-- The instance read at the reached `putchar` cursor. -/
theorem curOk_o2_at : LibOkExactF4Stmt.LibCallOkAt pM o2 fn0 #[] b0.insts s1 :=
  curOk_o2 cl0 0 b0 #[] b0.insts s1 fn0_at cur_o2

/-- **Mutation**: `CurOk` fails at `oA`. -/
theorem not_curOk_oA : ¬ CurOk pM 0 (pure []) oA :=
  fun h => not_libCallOkAt_oA (h cl0 0 b0 #[] b0.insts s1 fn0_at cur_oA)

/-! ## On a corpus program: `data/p3d-programs/F4/putchar.ll`

`main` calls `putchar` three times (79, 75, 10), then returns `3`. Each `putchar` reads two
environment answers. The cursor `curC` is the third call (block 0, `pc = 2`, two locals bound):
it is reached through two `putchar` environment steps and two resumes (`y o 9`).

* **Instance**: at `o2`, `LibOk'` holds on the corpus file (`libOk'_cM`), so `CurOk` holds
  (`curOk_cM`), read at `curC` (`curOk_cM_at`).
* **Mutation**: at `oC` (environment answers `2` below tick `4`, then `3`: `abort`), the same
  cursor is reached (`curC_oC`: the first two calls behave as under `o2`), and `LibCallOkAt` fails
  there (`not_libCallOkAt_cM`), so `CurOk` fails (`not_curOk_cM`).
-/

def cM : Module := ll_file% "data/p3d-programs/F4/putchar.ll"

/-- Environment answers `2` below tick `4`, then `3` (`outAct 3 = abort`). -/
def oC : Orc := ⟨fun _ => 0, fun n => if n < 4 then 2 else 3⟩

theorem start_cM : startL cM "putchar.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := cM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem libOk'_cM : LibOk' cM "putchar.ll" o2 :=
  LibOkExact.libOk'_of_checkStart start_cM 64 (by decide +kernel)

theorem not_libOk'_cM_oC : ¬ LibOk' cM "putchar.ll" oC :=
  LibOkExact.not_libOk'_of_failStart start_cM 64 (by decide +kernel)

/-- The `n`-th configuration of the run from `main`'s start. -/
def y (o : Orc) : Nat → MCfg
  | 0 => (startCfg cM 0 (pure []) o).getD mk0
  | n + 1 => (stepL cM o (y o n)).getD mk0

theorem reach_y (o : Orc) (h0 : startCfg cM 0 (pure []) o = some (y o 0)) :
    ∀ n, (∀ i, i < n → stepL cM o (y o i) = some (y o (i + 1))) → ReachL cM 0 (pure []) o (y o n)
  | 0, _ => LibOkExact.reachL_start h0
  | n + 1, h => reach_of_stepL (reach_y o h0 n (fun i hi => h i (by omega))) (h n (by omega))

def fnC : Func := cM.funcs[0]!
def bC : Block := fnC.blocks[0]!
def fr9 : FnFrame := match (y o2 9).1 with | .exec (.fn fr) _ => fr | _ => default
def stk9 : List CallFrame := match (y o2 9).1 with | .exec _ st => st | _ => []
def s9 : St := (y o2 9).2
def ρ9 : Env := fr9.env
def isr9 : List Inst := bC.insts.drop 2

theorem y9_o2 : y o2 9 = (.exec (.fn fr9) stk9, s9) := by decide +kernel
theorem y9_oC : y oC 9 = y o2 9 := by decide +kernel
theorem fr9_at : fr9.fn = 0 ∧ fr9.blk = 0 ∧ fr9.pc = 2 ∧ ρ9.size = 2 := by decide +kernel

def clC : GlueF1.SegL := ⟨0, fnC, fun _ => default, 0, s9⟩

theorem fnC_at : cM.funcs[clC.f]? = some clC.fn := by
  show cM.funcs[0]? = some cM.funcs[0]!
  have h : cM.funcs.size = 1 := by decide +kernel
  rw [getElem!_pos cM.funcs 0 (by omega), getElem?_pos cM.funcs 0 (by omega)]

theorem curC (o : Orc) (h0 : startCfg cM 0 (pure []) o = some (y o 0))
    (hs : ∀ i, i < 9 → stepL cM o (y o i) = some (y o (i + 1))) (hx : y o 9 = y o2 9) :
    CurL cM 0 (pure []) o clC 0 bC ρ9 isr9 s9 := by
  refine ⟨rfl, fr9, stk9, fr9_at.1, fr9_at.2.1, rfl, by rw [fr9_at.2.2.1]; rfl, ?_⟩
  have h := reach_y o h0 9 hs
  rw [hx, y9_o2] at h
  exact h

theorem curC_o2 : CurL cM 0 (pure []) o2 clC 0 bC ρ9 isr9 s9 :=
  curC o2 (by decide +kernel) (by decide +kernel) rfl

theorem curC_oC : CurL cM 0 (pure []) oC clC 0 bC ρ9 isr9 s9 :=
  curC oC (by decide +kernel) (by decide +kernel) y9_oC

/-- **Instance**: `CurOk` on the corpus file at `o2`, from `LibOk'`. -/
theorem curOk_cM : CurOk cM 0 (pure []) o2 := curOk_of_libOk' libOk'_cM start_cM

/-- The instance read at the third `putchar` call. -/
theorem curOk_cM_at : LibOkExactF4Stmt.LibCallOkAt cM o2 fnC ρ9 isr9 s9 :=
  curOk_cM clC 0 bC ρ9 isr9 s9 fnC_at curC_o2

def cC : Call := match isr9 with | [.call c] => c | _ => default
def E11 : EnvFrame := match (y o2 11).1 with | .exec (.env e) _ => e | _ => default
def stk11 : List CallFrame := match (y o2 11).1 with | .exec _ st => st | _ => []

theorem isr9_eq : isr9 = [.call ⟨.external 0, cC.fty, cC.args, {}, {}, .none, {}, cC.cc⟩] := by rfl
theorem cC_args : cC.args.length = 1 := by decide +kernel
theorem y11_o2 : y o2 11 = (.exec (.env E11) stk11, s9) := by decide +kernel
def atC : FnAttrs := (cM.decls[0]!).attrs.meet {}
def tysC : List Ty := cC.args.map (fun a => a.ty)
theorem E11_eq :
    E11 = ({ decl := 0, args := [Val.int 32 (.val 10)], argTys := tysC, attrs := atC } : EnvFrame) := by
  decide +kernel
theorem eval_aC (o : Orc) : (haveI : Who := Who.main; ((cC.args[0]!).val.eval ρ9 : M Val).run o s9)
    = .ret [] (.ok (.int 32 (.val 10)), s9) := by rfl

/-- `putchar`'s environment step at `oC` from the cursor's state. -/
def envRC : T Event (Except Outcome StepRes × St) :=
  haveI : Who := Who.main; (envStep {} cM E11 : M StepRes).run oC s9

def envChkC : Bool :=
  match envRC with
  | .ret _ (.error _, s') => decide (HasTicks.tick s9 .env < HasTicks.tick s' .env)
  | _ => false

theorem envChkC_true : envChkC = true := by decide +kernel
theorem abort_oC : Libc.outAct atC (oC.env (HasTicks.tick s9 .env)) = .abort := by decide +kernel

theorem machineT_E11 (st : List CallFrame) :
    machineT {} cM oC (.exec (.env E11) st, s9) =
      route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$> envRC := by
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  rfl

/-- **Mutation**: at `oC`, `LibCallOkAt` is false at the reached third call (`abort` at its first
environment answer). -/
theorem not_libCallOkAt_cM : ¬ LibOkExactF4Stmt.LibCallOkAt cM oC fnC ρ9 isr9 s9 := by
  intro h
  obtain ⟨st, hst⟩ := h 0 (cM.decls[0]!) cC.fty cC.args .none cC.cc [] [.int 32 (.val 10)] isr9_eq
    (fun h => by cases h) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [cC_args]; rfl)
    (by
      intro p hp
      have hz : cC.args.zip [Val.int 32 (.val 10)] = [(cC.args[0]!, .int 32 (.val 10))] := by
        decide +kernel
      rw [hz, List.mem_singleton] at hp
      subst hp
      exact ⟨eval_aC oC, fun what pend => by rfl⟩)
    [] s9 (LibOkExactF4Stmt.hideIf_false _ _ _ _)
  replace hst : LibStepOk cM oC (.exec (.env E11) st, s9) := by rw [E11_eq]; exact hst
  have hm := machineT_E11 st
  have hc := envChkC_true
  unfold envChkC at hc
  generalize envRC = r at hm hc
  rcases r with ⟨l, ⟨_ | _, s'⟩⟩ | _
  · rw [T.map_ret, T.map_ret] at hm
    have hok := hst (by rw [E11_eq]) (by rw [E11_eq]) _ (by rw [E11_eq]; rfl) _ _ hm
    have hlt : HasTicks.tick s9 .env < HasTicks.tick s' .env := of_decide_eq_true hc
    rw [E11_eq] at hok
    simp only [LibChoiceOk, postSt, route, Except.map] at hok
    exact (hok.1 hlt).1 abort_oC
  · simp at hc
  · simp at hc

/-- **Mutation**: `CurOk` fails on the corpus file at `oC`. -/
theorem not_curOk_cM : ¬ CurOk cM 0 (pure []) oC :=
  fun h => not_libCallOkAt_cM (h clC 0 bC ρ9 isr9 s9 fnC_at curC_oC)

end Equiv.Whole.LibOkExactLockGlueExamples
