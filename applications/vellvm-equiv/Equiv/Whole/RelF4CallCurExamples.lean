import Equiv.Whole.RelF4CallCur
import Equiv.Whole.RelF4EnvAtExamples

/-!
# `OutOkCur` is met beyond `LibOk`, rejects bad answers, and its guard is needed (rule 6)

`RelF4CallCur.OutOkCur` (the premise of `call_step4_*_cur` and, through `CallOkCur`, of
`callAt4_cur`) at concrete oracles and cursors:

* **Instance**: at `orcEnv2` (every environment answer `2`, `LibOk`'s `∀ n, o.env n = 0` fails)
  `OutOkCur` holds at every module, segment and state (`outOkCur_env2`).
* **Mutation**: a one-block function whose block is `putchar(i32 65)`, run from `St.init`
  (`clP`): the call reads the environment (`readsEnv1`), so at the oracle whose answers are all `3`
  (`abort` at plain attributes) `OutOkCur` fails (`not_outOkCur_env3`).
* **The guard is needed**: the same block at `putchar(i32 poison)` reads no answer
  (`not_readsEnv_poison`), while the unguarded premise fails there at that bad oracle
  (`not_unguarded_poison`).
-/

namespace Equiv.Whole.RelF4CallCurExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.LibIOEnvAt Equiv.Whole.RelF4CallCur
open Equiv.Whole.RelF4EnvAtExamples (orcEnv2 outOkAt_env2 not_outOkAt_env3)

/-- **Instance**: `OutOkCur` at `orcEnv2`, everywhere. -/
theorem outOkCur_env2 (m : Module) (cl : Equiv.Whole.GlueF1.SegL) (s : St) :
    OutOkCur m orcEnv2 cl s :=
  fun _ _ _ _ _ => outOkAt_env2 _ s

/-- Every environment answer `3`. -/
def orc3 : Orc := ⟨fun _ => 0, fun _ => 3⟩

/-- `putchar`'s declaration, at its built-in prototype. -/
def putcharD : Decl := { name := "putchar", ty := Libc.Fn.putchar.ty }

/-- The module declaring only `putchar`. -/
def m1 : Module := { decls := #[putcharD] }

/-- `putchar(a)` at declaration `0`. -/
def callP (a : Opd) : Call :=
  { callee := .external 0, fty := Libc.Fn.putchar.ty, args := [{ ty := .int 32, val := a }] }

/-- One block: `putchar(a); ret void`. -/
def blkP (a : Opd) : Block :=
  { idom := none, inherit := 0, params := [], insts := [.call (callP a)], term := .ret none }

/-- A function whose only block is `blkP a`. -/
def fnP (a : Opd) : Func :=
  { name := "f", ty := { ret := .void, params := [] }, blocks := #[blkP a] }

/-- The segment at the start of `blkP a`, from state `s`, under `o`. -/
def clP (o : Orc) (s : St) (a : Opd) : Equiv.Whole.GlueF1.SegL where
  f := 0
  fn := fnP a
  run X := (haveI : Who := Who.main;
    blockStep (instsB {} m1 (GlueF4.declFix m1 X) 0 (fnP a) 0 (.ret none) #[]
      [.call (callP a)])).run o s
  fuel := 0
  s0 := St.init

theorem putcharD_builtin : putcharD.builtin? = some .putchar := by decide

theorem outCallCur_P (o : Orc) (s : St) (a : Opd) :
    OutCallCur m1 o (clP o s a) s #[] putcharD (callP a) :=
  ⟨0, blkP a, 0, [], rfl, rfl, rfl, fun _ => rfl⟩

/-- The `putchar(i32 65)` cursor reads the environment. -/
theorem readsEnv1 (o : Orc) (s : St) :
    ReadsEnv o s #[] putcharD (callP (.const (.int 32 65))) :=
  ⟨_, _, rfl, rfl, .inl ⟨putcharD_builtin, _, rfl⟩⟩

/-- **Mutation**: at answer `3`, `OutOkCur` fails at the `putchar(i32 65)` cursor. -/
theorem not_outOkCur_env3 :
    ¬ OutOkCur m1 orc3 (clP orc3 St.init (.const (.int 32 65))) St.init := fun h =>
  not_outOkAt_env3 St.init (h _ _ _ (outCallCur_P _ _ _) (readsEnv1 _ _))

/-- `putchar(i32 poison)` reads no environment answer: its argument is not an `i32` value. -/
theorem not_readsEnv_poison (o : Orc) (s : St) (ρ : Env) :
    ¬ ReadsEnv o s ρ putcharD (callP (.const (.poison (.int 32)))) := by
  rintro ⟨a0, v, ha, hv, ⟨-, x, rfl⟩ | ⟨hb, -⟩⟩
  · simp only [callP, List.cons.injEq, and_true] at ha
    subst ha
    simp [Opd.eval_const, Const.eval_poison, Val.poisonOf] at hv
    simp [Val.fill] at hv
  · rw [putcharD_builtin] at hb; cases hb

/-- **The guard is needed**: the unguarded premise (every `putchar` call of the run reads good
answers) fails at answer `3` at the `putchar(i32 poison)` cursor, a call that reads no answer
(`not_readsEnv_poison`, UB inside `putchar` on both sides) and where `call_step4_putchar_bs_cur`
uses no premise. -/
theorem not_unguarded_poison (s : St) :
    ¬ ∀ ρ dc c, OutCallCur m1 orc3 (clP orc3 s (.const (.poison (.int 32)))) s ρ dc c →
      OutOkAt (dc.attrs.meet c.attrs) orc3 s := fun h =>
  not_outOkAt_env3 s (h _ _ _ (outCallCur_P _ _ _))

end Equiv.Whole.RelF4CallCurExamples
