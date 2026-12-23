import Equiv.Whole.ArgvStrAccessFree
import Equiv.Whole.ArgvStrAccessFreeOpd
import Equiv.Whole.F6Corpus
import Equiv.Ops.MemInvInitF4Free

/-!
# `AccessFreeStmt`: the `alloca` arm and the generic arm's tail

Two pieces of `FreeArms.fnStep` (`ArgvStrAccessFree`):

* **`alloca`** (`freeFnStep_alloca`): at an `alloca` of an F6 module, `fnStep` is `allocaStep`
  then a continuing frame. `allocaStep` evaluates its count, a plain operand under `CorrP`
  (`allocaPlainM_of_corrP`), so the evaluation keeps the state (`keepsFree_opdEval`); the rest,
  `asInt`, `getDefined`, `chooseInt`, the stack charge and `Mem.alloca` (`LHeap.access`), writes only
  the heap and the counters (`Fixes StG.nonHeap`), hence neither `tagged` nor the activations
  (`Fixes afProj`). What it returns is a function frame, so `StepResOk` holds.
* **the generic arm's tail**, after `Inst.exec`, each premise-free:
  * `keepsFree_checkCasWrite`: a `cmpxchg` that wrote reads the state and, on the fast path
    (`accessFree`), does nothing; every other instruction is `pure ()`;
  * `keepsFree_poisonInits`: `pure ()` or `ub`;
  * `keepsFree_nosyncLate`: reads the state, throws (`cut`, `unsupported`) or notes a deferred
    refusal (`StG.deferNote`, which writes only `deferWhy`).

The assembly (`freeFnStep_of_ctx`) cases `fnStep` on `insts[pc]?` and uses these with
its `checkInstEffect`/`Inst.exec` lemmas.

**Rule 6.** *Instance*: `dangle_stack.ll` (F6 corpus) starts `@f` with `alloca i32`;
`freeFnStep_alloca` holds at every frame of `@f` at that instruction (`fnStep_alloca_dangle_stack`).
*Mutation*: an `alloca` whose count is a constant `getelementptr ... inrange` (not `OpdPlain`: no
`ConstPlain` constructor is a `gep`) leaves the fast path: from `St.init`, on it, `allocaStep`'s run
sets `tagged` (`allocaStep_inrange_off`, kernel evaluation), so `keepsFree_allocaStep`'s premise
`OpdPlain count`, discharged at F6 by `allocaPlainM_of_corrP`, is load-bearing
(`not_keepsFree_allocaStep_inrange`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops (KeepsFree afProj)

/-! ## The generic arm's tail -/

section Tail
variable [Who]

/-- **`checkCasWrite` keeps the fast path**: off a `cmpxchg` it is `pure ()`, and a `cmpxchg`'s
write check is skipped on the fast path. -/
theorem keepsFree_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    KeepsFree (checkCasWrite ρ i v : M Unit) := by
  cases i <;> try exact FixesFrom.of_fixes (Fixes.pure' _)
  rename_i t p _ _ al _ vol _ _ _ _
  simp only [checkCasWrite]
  split
  · refine FixesFrom.get_bind fun s hs => ?_
    simp only [hs, ↓reduceIte]
    exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

omit [Who] in
/-- **`poisonInits` keeps the fast path**: it writes nothing. -/
theorem keepsFree_poisonInits (z : Option InitPz) : KeepsFree (poisonInits z : M Unit) := by
  unfold poisonInits
  refine KeepsFree.of_afProj ?_
  af_fixes

omit [Who] in
/-- **`nosyncLate` keeps the fast path**: it reads the state, throws, or notes a deferred refusal
(`deferWhy` only). -/
theorem keepsFree_nosyncLate (m : Module) (i : Inst) : KeepsFree (nosyncLate m i : M Unit) := by
  unfold nosyncLate
  refine KeepsFree.of_afProj ?_
  af_fixes

end Tail

/-! ## The `alloca` arm -/

/-- `fnStep` at an `alloca`: `allocaStep`, then the next instruction. -/
theorem fnStep_alloca_free {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {t : Ty} {cw : Nat}
    {count : Opd} {al : Nat} {sd : Bool}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.alloca t cw count al sd)) :
    (letI : Who := Who.main; (IR.fnStep (H := Mem) {} m fr : M StepRes)) =
      (letI : Who := Who.main; (do
        let v ← IR.allocaStep {} fr.env (allocaStatic fr.blk count) sd t cw count al
        return .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : M StepRes)) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]

/-- **`allocaStep` keeps the fast path** at a plain count. -/
theorem keepsFree_allocaStep [Who] (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat) {count : Opd}
    (hcount : OpdPlain count) (al : Nat) :
    KeepsFree (IR.allocaStep {} ρ static sd t cw count al : M Val) := by
  unfold IR.allocaStep
  refine FixesFrom.bind (keepsFree_opdEval ρ hcount) fun _ => KeepsFree.of_afProj ?_
  af_fixes
  all_goals unfold PVal.getDefined
  all_goals af_fixes

/-- **The `alloca` arm of `FreeArms.fnStep`**: at an `alloca` of an F6 module, `fnStep` keeps
the fast path and returns a function frame. -/
theorem freeFnStep_alloca {p : Equiv.Fragment.Prog} {m : Module} (_hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    {t : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    (hi : b.insts[fr.pc]? = some (.alloca t cw count al sd)) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  have hP : OpdPlain count := allocaPlainM_of_corrP hc fr.fn fn fr.blk b fr.pc t cw count al sd hfn hb hi
  rw [fnStep_alloca_free hfn hb hi]
  exact ⟨FixesFrom.bind (keepsFree_allocaStep _ _ _ _ _ hP _) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _),
    Rets.bind fun _ => Rets.pure trivial⟩

/-! ## Rule 6 -/

open Equiv.Whole.F6Corpus (dangle_stackM inF6_dangle_stack corrP_dangle_stack)

/-- `dangle_stack.ll`'s `@f` (function 0) starts with an `alloca`. -/
theorem dangle_stack_alloca : ∃ fn b t cw count al sd,
    dangle_stackM.funcs[0]? = some fn ∧ fn.blocks[0]? = some b ∧
    b.insts[0]? = some (.alloca t cw count al sd) :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl⟩

/-- **Instance**: every frame of `dangle_stack.ll`'s `@f` at its `alloca` keeps the fast path. -/
theorem fnStep_alloca_dangle_stack (fr : FnFrame) (h0 : fr.fn = 0) (h1 : fr.blk = 0)
    (h2 : fr.pc = 0) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} dangle_stackM fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} dangle_stackM fr : M StepRes)) := by
  obtain ⟨fn, b, t, cw, count, al, sd, hfn, hb, hi⟩ := dangle_stack_alloca
  exact freeFnStep_alloca inF6_dangle_stack corrP_dangle_stack (fr := fr) (by rw [h0]; exact hfn)
    (by rw [h1]; exact hb) (by rw [h2]; exact hi)

/-- A constant `getelementptr inrange(0, 1) i8, ptr null`: not a plain operand. -/
def inrangeCount : Opd := .const (.gep { inrange := some (0, 1) } (.int 8) (.null 0) [])

theorem not_opdPlain_inrangeCount : ¬ OpdPlain inrangeCount := by
  rintro (⟨l, h⟩ | ⟨c, h, hc⟩)
  · cases h
  · cases h; cases hc

/-- The fast-path flag after `allocaStep` at the `inrange` count, from `St.init`. -/
def allocaInrangeFree : Option Bool :=
  match (letI : Who := Who.main;
      (IR.allocaStep {} #[] false false (.int 8) 64 inrangeCount 1 : M Val)).run Orc.zero St.init with
  | .ret _ (_, s) => some s.accessFree
  | _ => none

/-- **Mutation**: the `inrange` count's evaluation sets `tagged`; the run ends off the fast path. -/
theorem allocaStep_inrange_off : allocaInrangeFree = some false := by decide +kernel

theorem not_keepsFree_allocaStep_inrange :
    ¬ (letI : Who := Who.main;
      KeepsFree (IR.allocaStep {} #[] false false (.int 8) 64 inrangeCount 1 : M Val)) := by
  intro h
  have e := allocaStep_inrange_off
  unfold allocaInrangeFree at e
  split at e
  · rename_i l r s hr
    have := h _ _ _ _ _ Equiv.Ops.MemInvInitF4.init_accessFree hr
    simp only at this
    rw [this] at e
    cases e
  · cases e

end Equiv.Whole.ArgvStrEq
