import Equiv.Whole.UBFreeOracleIndepAStepOps
import Equiv.Whole.UBFreeOracleIndepAStepTriv
import Equiv.Examples.P3dF3

/-!
# Oracle independence (A): `TermCase` of `StepSimAOn .ops`

It proves `UBFreeOracleIndepAStepOps.TermCase`: at an `.ops` frame with no instruction at `pc` and a
terminator of kind `.ops` (`br`/`condBr`/`switch`/`unreachable`), the two runs of `fnStep {} m fr`
are related by `FnSim`.

* `selfT_fnStep_term`: at such a frame of an `instL4` block, `fnStep {} m fr` is
  `SelfR (fun _ => True)`. The operand goes through `selfT_opdEval` (`RS.eval` for constants, the
  frame environment for locals), the condition through `selfT_asCond`, the jump through
  `selfT_takeJump` (`phi` arguments by `SelfR.mapM_mem`), and `unreachable` is `ub`.
* `termCase : TermCase`: `RSI.toRS` of that fact, with `LibOk` making the environment answers
  those of `Orc.zero` and `InF4L` (from `Setting`) giving `blockL4`.

`selfT_opdEval` and `SelfR.mapM_mem` restate the helpers of `UBFreeOracleIndepAStepCall`, which is not
in this file's base.

`@main` of `data/p3d-programs/F3/loop_sum.ll` at block 0 pc 2 (`br label`)
and block 1 pc 5 (`br i1`) meets `TermCase`'s premise; block 2 pc 1 (`ret`) and block 0 pc 1
(a `store`) do not.

**Status: statements and proofs**, with no `sorry`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepOpsTerm
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAStepKind Equiv.Whole.UBFreeOracleIndepAStepOps
set_option autoImplicit false

section
variable [Who]

theorem selfT_opdEval (ρ : Env) : ∀ o : Opd, Equiv.Corr.opdL4 o = true →
    SelfR (fun _ => True) (o.eval ρ : M Val)
  | .loc lvl, _ => by
    cases hv : ρ[lvl]? with
    | some v => rw [Opd.eval_loc hv]; exact SelfR.pure' _
    | none => simp only [Opd.eval, hv]; exact SelfR.throw' _
  | .const c, h => by
    rw [Opd.eval_const]
    exact RSI.of_RS (RS.eval c (cblind_of_constL4 c h)) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)

omit [Who] in
theorem selfT_asCond (w : Nat) (why : String) (v : Val) :
    SelfR (fun _ => True) (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond
  refine SelfR.bind ?_ fun x => ?_
  · unfold Val.asInt
    split
    · split
      · exact SelfR.pure' _
      · exact SelfR.throwIllFormed' _
    · exact SelfR.throwIllFormed' _
  · unfold PVal.getDefined
    split
    · exact SelfR.pure' _
    · exact SelfR.throw' _

omit [Who] in
theorem opdL4_of_opdL : ∀ o : Opd, Equiv.Corr.opdL o = true → Equiv.Corr.opdL4 o = true
  | .loc _, _ => rfl
  | .const (.int _ _), _ => rfl
  | .const (.undef (.int _)), _ => rfl
  | .const (.poison (.int _)), _ => rfl
  | .const (.undef (.ptr _)), h | .const (.undef (.void)), h | .const (.undef (.byte _)), h
  | .const (.undef (.fp _)), h | .const (.undef (.vec _ _)), h | .const (.undef (.arr _ _)), h
  | .const (.undef (.struct _ _)), h => by simp [Equiv.Corr.opdL] at h
  | .const (.poison (.ptr _)), h | .const (.poison (.void)), h | .const (.poison (.byte _)), h
  | .const (.poison (.fp _)), h | .const (.poison (.vec _ _)), h | .const (.poison (.arr _ _)), h
  | .const (.poison (.struct _ _)), h => by simp [Equiv.Corr.opdL] at h
  | .const (.null _), h | .const (.zero _), h | .const (.global _ _), h | .const (.vec _ _), h
  | .const (.arr _ _), h | .const (.struct _ _), h | .const (.func _), h | .const (.extern _), h
  | .const (.blockaddr _ _), h | .const (.bin ..), h | .const (.cast ..), h
  | .const (.gep ..), h => by simp [Equiv.Corr.opdL] at h

omit [Who] in
theorem SelfR.mapM_mem {α β : Type} {J : Mem → Prop} {g : α → M β} :
    ∀ (xs : List α), (∀ a ∈ xs, SelfR J (g a)) → SelfR J (xs.mapM g)
  | [], _ => by rw [List.mapM_nil]; exact SelfR.pure' _
  | a :: as, h => by
    rw [List.mapM_cons]
    exact SelfR.bind (h a List.mem_cons_self) fun b =>
      SelfR.bind (SelfR.mapM_mem as fun x hx => h x (List.mem_cons_of_mem _ hx)) fun _ =>
        SelfR.pure' _

theorem selfT_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (j : Jump)
    (hj : Equiv.Corr.jumpL4 j = true) :
    SelfR (fun _ => True) (takeJump fn fr ρ [] [] j : M CallFrame) := by
  unfold takeJump
  refine SelfR.bind ?_ fun tgt => SelfR.bind ?_ fun args => SelfR.pure' _
  · unfold Func.block?
    split
    · exact SelfR.pure' _
    · exact SelfR.throwIllFormed' _
  · unfold Opd.evalList
    refine SelfR.mapM_mem _ fun o ho => selfT_opdEval _ o ?_
    exact List.all_eq_true.mp hj o ho

/-- **`fnStep` at a terminator of kind `.ops`** of an F4 block is blind (no memory invariant). -/
theorem selfT_fnStep_term (cfg : SemCfg) (m : Module) (fr : FnFrame) (fn : Func) (b : Block)
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hk : termKind b.term = .ops)
    (hterm : Equiv.Corr.termL4 b.term = true) :
    SelfR (fun _ => True) (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  cases ht : b.term with
  | br j =>
    rw [ht] at hterm
    exact SelfR.bind (selfT_takeJump fn fr _ j hterm) fun _ => SelfR.pure' _
  | condBr c t e =>
    rw [ht] at hterm
    simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
    obtain ⟨⟨hc, h1⟩, h2⟩ := hterm
    refine SelfR.bind (selfT_opdEval _ c (opdL4_of_opdL c hc)) fun v => ?_
    refine SelfR.bind (selfT_asCond _ _ v) fun cv => ?_
    refine SelfR.bind ?_ fun _ => SelfR.pure' _
    split
    · exact selfT_takeJump fn fr _ t h1
    · exact selfT_takeJump fn fr _ e h2
  | switch w c dflt cases =>
    rw [ht] at hterm
    simp only [Equiv.Corr.termL4, Bool.and_eq_true, List.all_eq_true] at hterm
    obtain ⟨⟨hc, hd⟩, hcs⟩ := hterm
    refine SelfR.bind (selfT_opdEval _ c (opdL4_of_opdL c hc)) fun v => ?_
    refine SelfR.bind (selfT_asCond _ _ v) fun cv => ?_
    refine SelfR.bind ?_ fun _ => SelfR.pure' _
    apply selfT_takeJump
    cases hf : cases.find? (·.1 == cv) with
    | none => exact hd
    | some q => exact hcs q (List.mem_of_find?_eq_some hf)
  | unreachable => exact SelfR.ub' _
  | _ => rw [ht] at hk; simp [termKind] at hk

end

/-- **`TermCase`**: at an `.ops` frame whose terminator runs (`br`/`condBr`/`switch`/
`unreachable`), the two runs of `fnStep` agree: the step is blind with no memory invariant
(`selfT_fnStep_term`), and `LibOk` makes the environment answers those of `Orc.zero`. -/
theorem termCase : TermCase := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b hfn hb hP
  obtain ⟨hin, htk⟩ := hP
  obtain ⟨hp, hsc, hc, -, -⟩ := hs
  have hm : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hp) hp hsc hc
  have hbm := UBFreeOracleIndepAStepTriv.blockL4_of hm (Array.mem_of_getElem? hfn)
    (Array.mem_of_getElem? hb)
  have hS := @selfT_fnStep_term Who.main {} m fr fn b hfn hb hin htk hbm.2
  have he : o.env = Orc.zero.env := funext fun n => by rw [hl.2 n]; rfl
  intro l r t hrun
  exact RSI.toRS hS o Orc.zero s s' l r t he trivial trivial hr hrun

/-! ## Rule 6

`@main` (function 0) of `data/p3d-programs/F3/loop_sum.ll` (`P3dF3.F3_loop_sumM`): block 0 has
2 instructions and `br label %loop`, block 1 has 5 and `br i1 %c`, block 2 has 1 and `ret`. -/

section Rule6
open Equiv.Examples.P3dF3 (F3_loop_sumM)

/-- `TermCase`'s premise on the block and `pc`. -/
abbrev TermAt (b : Block) (pc : Nat) : Prop := b.insts[pc]? = none ∧ termKind b.term = .ops

/-- Instance: the `br label` frame (block 0, pc 2) is of kind `.ops`. -/
theorem kind_br : stepKind F3_loop_sumM
    (.exec (.fn { fn := 0, blk := 0, pc := 2, env := #[] }) []) = .ops := by decide +kernel

/-- Instance: block 0 at pc 2 meets `TermCase`'s premise (`br label`). -/
theorem termAt_br : ∃ fn b, F3_loop_sumM.funcs[0]? = some fn ∧ fn.blocks[0]? = some b ∧
    TermAt b 2 := ⟨_, _, rfl, rfl, by decide +kernel⟩

/-- Instance: block 1 at pc 5 meets `TermCase`'s premise (`br i1`). -/
theorem termAt_condBr : ∃ fn b, F3_loop_sumM.funcs[0]? = some fn ∧ fn.blocks[1]? = some b ∧
    TermAt b 5 := ⟨_, _, rfl, rfl, by decide +kernel⟩

/-- Mutation: block 2 at pc 1 is a `ret`, of kind `.call`, outside `TermCase`. -/
theorem not_termAt_ret : ∀ fn b, F3_loop_sumM.funcs[0]? = some fn → fn.blocks[2]? = some b →
    ¬ TermAt b 1 := by
  intro fn b h1 h2; cases h1; cases h2; decide +kernel

/-- Mutation: block 0 at pc 1 has an instruction (the `store`), outside `TermCase`. -/
theorem not_termAt_inst : ∀ fn b, F3_loop_sumM.funcs[0]? = some fn → fn.blocks[0]? = some b →
    ¬ TermAt b 1 := by
  intro fn b h1 h2; cases h1; cases h2; decide +kernel

end Rule6

end Equiv.Whole.UBFreeOracleIndepAStepOpsTerm
