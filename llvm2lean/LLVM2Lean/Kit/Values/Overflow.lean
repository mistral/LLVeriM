import LLVM2Lean.IR.Spec
import FVM.Core.Memory.VCGen
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# Values: the `*.with.overflow` intrinsics, their `{iN, i1}` result and `extractvalue`

What a prover gets: the specifications of a call of `llvm.{s,u}{add,sub,mul}.with.overflow.iN` on
scalars, of the boundary check of its two-field result, and of the `extractvalue`s that read the
fields. `llvm_lvcgen` takes the ones on defined operands, `extractvalue` and the boundary check
against `plain` attribute sources (`Spec.checkAttrsAll_agg2_plain`) as `@[lspec_pres]` (the last
section): importing this module is enough for it to step through such a call with no hand-written
spec.

* `exec_withOverflow_eq`: the intrinsic on scalars of any width is `pure` of the aggregate
  `{(f.eval x y).1, (f.eval x y).2}` (`OvfIntr.eval`, poison-propagating).
* `Spec.exec_<op>WithOverflow` (six specs) for any operands, and `Spec.exec_<op>WithOverflow_val`
  on defined operands, whose result reads as the C builtins do: the wrapped value `x * y` (or
  `x + y`, `x - y`) and the flag `BitVec.ofBool (x.smulOverflow y)` (or the five other overflow
  flags of `BitVec`'s addition, subtraction and multiplication). `ProofKit.Values` relates each
  flag to the exact integer result.
* `Spec.checkAttrsAll_agg2`: the boundary check of an attribute-free `{iN, i1}` result is the
  identity (the intrinsic's call has no return attributes).
* `Spec.exec_extractValue`, `Spec.extractValue_agg2_0`, `Spec.extractValue_agg2_1`,
  `Spec.extractValue_agg_nil`: `extractvalue` on a register, then the projection of a literal
  two-field aggregate.
* `OvfIntr.eval_val` (`@[simp]`) and `OvfIntr.eval_poison_left`/`_right`: the fields on defined and
  poison operands, for goals stated with the general specs.

Source: `LLVM2Lean/IR/Sem/Intrinsic.lean` (`Intrinsic.exec`, the `with.overflow` case),
`LLVM2Lean/IR/Value/Intrinsic.lean` (`OvfIntr`), `LangRef c46feed:19152-19156` and the five sections
after it.
-/

open Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace LLVMKit.Values

variable {who : Who}

/-! ## The value layer -/

/-- The `with.overflow` intrinsic an `OvfIntr` is (the inverse of `OvfIntr.ofIntrinsic`). -/
def ovfIntrinsic : OvfIntr → Intrinsic
  | .sadd => .saddWithOverflow
  | .uadd => .uaddWithOverflow
  | .ssub => .ssubWithOverflow
  | .usub => .usubWithOverflow
  | .smul => .smulWithOverflow
  | .umul => .umulWithOverflow

theorem ofIntrinsic_ovfIntrinsic (f : OvfIntr) : OvfIntr.ofIntrinsic (ovfIntrinsic f) = some f := by
  cases f <;> rfl

/-- On defined operands, both fields are defined: the wrapped value and the flag. -/
@[simp] theorem OvfIntr.eval_val {w : Nat} (f : OvfIntr) (x y : BitVec w) :
    f.eval (.val x) (.val y) = (.val (f.bits x y).1, .val (BitVec.ofBool (f.bits x y).2)) := rfl

/-- A poison left operand makes both fields poison. -/
@[simp] theorem OvfIntr.eval_poison_left {w : Nat} (f : OvfIntr) (y : PVal w) :
    f.eval .poison y = (.poison, .poison) := by
  cases y <;> rfl

/-- A poison right operand makes both fields poison. -/
@[simp] theorem OvfIntr.eval_poison_right {w : Nat} (f : OvfIntr) (x : PVal w) :
    f.eval x .poison = (.poison, .poison) := by
  cases x <;> rfl

/-! ## The intrinsic on scalars -/

section Exec
variable (f : OvfIntr) (w : Nat) (ps : List Ty) (pk va : Bool) (cfg : SemCfg)

/-- **A `with.overflow` intrinsic on two scalars of width `w`**: the aggregate of its two fields,
whatever the operands (poison propagates field-wise, `OvfIntr.eval`). -/
theorem exec_withOverflow_eq (x y : PVal w) :
    Intrinsic.exec (ovfIntrinsic f) [.int w x, .int w y] ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg =
      pure (.agg [.int w (f.eval x y).1, .int 1 (f.eval x y).2]) := by
  cases f <;> simp [ovfIntrinsic, Intrinsic.exec, intLanes, ofLanes, OvfIntr.ofIntrinsic]

/-- `exec_withOverflow_eq` on defined operands. -/
theorem exec_withOverflow_val_eq (x y : BitVec w) :
    Intrinsic.exec (ovfIntrinsic f) [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg =
      pure (.agg [.int w (.val (f.bits x y).1), .int 1 (.val (BitVec.ofBool (f.bits x y).2))]) :=
  exec_withOverflow_eq f w ps pk va cfg (.val x) (.val y)

end Exec

section Specs
variable {w : Nat} {ps : List Ty} {pk va : Bool} {cfg : SemCfg}
  {Q : Val → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}

/-- **`llvm.sadd.with.overflow.iN`**, any operands. -/
theorem Spec.exec_saddWithOverflow {x y : PVal w} :
    Triple (Intrinsic.exec .saddWithOverflow [.int w x, .int w y]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (OvfIntr.sadd.eval x y).1, .int 1 (OvfIntr.sadd.eval x y).2])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_eq .sadd w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.uadd.with.overflow.iN`**, any operands. -/
theorem Spec.exec_uaddWithOverflow {x y : PVal w} :
    Triple (Intrinsic.exec .uaddWithOverflow [.int w x, .int w y]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (OvfIntr.uadd.eval x y).1, .int 1 (OvfIntr.uadd.eval x y).2])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_eq .uadd w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.ssub.with.overflow.iN`**, any operands. -/
theorem Spec.exec_ssubWithOverflow {x y : PVal w} :
    Triple (Intrinsic.exec .ssubWithOverflow [.int w x, .int w y]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (OvfIntr.ssub.eval x y).1, .int 1 (OvfIntr.ssub.eval x y).2])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_eq .ssub w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.usub.with.overflow.iN`**, any operands. -/
theorem Spec.exec_usubWithOverflow {x y : PVal w} :
    Triple (Intrinsic.exec .usubWithOverflow [.int w x, .int w y]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (OvfIntr.usub.eval x y).1, .int 1 (OvfIntr.usub.eval x y).2])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_eq .usub w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.smul.with.overflow.iN`**, any operands. -/
theorem Spec.exec_smulWithOverflow {x y : PVal w} :
    Triple (Intrinsic.exec .smulWithOverflow [.int w x, .int w y]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (OvfIntr.smul.eval x y).1, .int 1 (OvfIntr.smul.eval x y).2])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_eq .smul w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.umul.with.overflow.iN`**, any operands. -/
theorem Spec.exec_umulWithOverflow {x y : PVal w} :
    Triple (Intrinsic.exec .umulWithOverflow [.int w x, .int w y]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (OvfIntr.umul.eval x y).1, .int 1 (OvfIntr.umul.eval x y).2])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_eq .umul w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.sadd.with.overflow.iN`** on defined operands: `{x + y, saddOverflow}`. -/
theorem Spec.exec_saddWithOverflow_val {x y : BitVec w} :
    Triple (Intrinsic.exec .saddWithOverflow [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (.val (x + y)), .int 1 (.val (BitVec.ofBool (x.saddOverflow y)))])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_val_eq .sadd w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.uadd.with.overflow.iN`** on defined operands: `{x + y, uaddOverflow}`. -/
theorem Spec.exec_uaddWithOverflow_val {x y : BitVec w} :
    Triple (Intrinsic.exec .uaddWithOverflow [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (.val (x + y)), .int 1 (.val (BitVec.ofBool (x.uaddOverflow y)))])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_val_eq .uadd w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.ssub.with.overflow.iN`** on defined operands: `{x - y, ssubOverflow}`. -/
theorem Spec.exec_ssubWithOverflow_val {x y : BitVec w} :
    Triple (Intrinsic.exec .ssubWithOverflow [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (.val (x - y)), .int 1 (.val (BitVec.ofBool (x.ssubOverflow y)))])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_val_eq .ssub w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.usub.with.overflow.iN`** on defined operands: `{x - y, usubOverflow}`. -/
theorem Spec.exec_usubWithOverflow_val {x y : BitVec w} :
    Triple (Intrinsic.exec .usubWithOverflow [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (.val (x - y)), .int 1 (.val (BitVec.ofBool (x.usubOverflow y)))])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_val_eq .usub w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.smul.with.overflow.iN`** on defined operands: `{x * y, smulOverflow}` (the product
modulo `2^w` and the signed overflow flag, as `__builtin_mul_overflow` on `int`). -/
theorem Spec.exec_smulWithOverflow_val {x y : BitVec w} :
    Triple (Intrinsic.exec .smulWithOverflow [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (.val (x * y)), .int 1 (.val (BitVec.ofBool (x.smulOverflow y)))])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_val_eq .smul w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`llvm.umul.with.overflow.iN`** on defined operands: `{x * y, umulOverflow}`. -/
theorem Spec.exec_umulWithOverflow_val {x y : BitVec w} :
    Triple (Intrinsic.exec .umulWithOverflow [.int w (.val x), .int w (.val y)]
        ⟨ps, .struct pk [.int w, .int 1], va⟩ cfg)
      (Q (.agg [.int w (.val (x * y)), .int 1 (.val (BitVec.ofBool (x.umulOverflow y)))])) Q E :=
  IR.triple_of_eq_wp (exec_withOverflow_val_eq .umul w ps pk va cfg x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

end Specs

/-! ## The boundary check of the result and `extractvalue` -/

section Agg
variable {Q : Val → SemM.Assn St Event} {E : SemM.EPost Outcome St Event}

/-- The boundary check of an attribute-free `{iN, i1}` value is the identity, poison included
(no `noundef` source; `Spec.checkAttrsAll_int` covers scalars only). -/
theorem checkAttrsAll_agg2_eq (what : String) {w : Nat} (x : PVal w) (y : PVal 1) {pend : Bool} :
    checkAttrsAll what [{}, {}] {} (.agg [.int w x, .int 1 y]) pend =
      (pure (.agg [.int w x, .int 1 y]) : M Val) := by
  cases x <;> cases y <;>
    simp [checkAttrsAll, ValMd.applyPoison, ValMd.applyLeaf, checkDeref, Val.noFPClass,
      ParamAttrs.unchecked, ParamAttrs.derefBytes]

/-- **The boundary check of a `with.overflow` call's result** (the call site and the declaration
carry no return attribute): the value, unchanged. -/
theorem Spec.checkAttrsAll_agg2 (what : String) {w : Nat} (x : PVal w) (y : PVal 1)
    {pend : Bool} : Triple (checkAttrsAll what [{}, {}] {} (.agg [.int w x, .int 1 y]) pend)
      (Q (.agg [.int w x, .int 1 y])) Q E :=
  IR.triple_of_eq_wp (checkAttrsAll_agg2_eq what x y) fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`extractvalue`**: the operand, then the projection (as `Spec.exec_icmp`). -/
theorem Spec.exec_extractValue {tgt : Target} {ρ : Env} {fp : FpCfg} (t : Ty) (a : Opd)
    (is : List Nat) :
    Triple (Inst.exec ρ (.extractValue t a is) [] fp (tgt := tgt))
      (wp (do Val.extractValue (← a.eval ρ) is) Q E) Q E :=
  IR.triple_of_eq rfl Q E

/-- The empty index path: the value itself. -/
theorem Spec.extractValue_agg_nil (v : Val) :
    Triple (Val.extractValue v [] : M Val) (Q v) Q E :=
  IR.triple_of_eq_wp (y := (pure v : M Val)) rfl fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- Field `0` of a two-field aggregate. -/
theorem Spec.extractValue_agg2_0 (x y : Val) :
    Triple (Val.extractValue (.agg [x, y]) [0] : M Val) (Q x) Q E :=
  IR.triple_of_eq_wp (y := (pure x : M Val)) (by simp [Val.extractValue, Val.asAgg])
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- Field `1` of a two-field aggregate. -/
theorem Spec.extractValue_agg2_1 (x y : Val) :
    Triple (Val.extractValue (.agg [x, y]) [1] : M Val) (Q y) Q E :=
  IR.triple_of_eq_wp (y := (pure y : M Val)) (by simp [Val.extractValue, Val.asAgg])
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-! ## For the walk over owned memory

The step specifications above touch no memory, so `llvm_lvcgen` takes them as whole-state step
specifications (`@[lspec_pres]`): the six intrinsics on defined operands, `extractvalue` and its
projections. The boundary check of the result is taken for any attribute sources that are
`plain` (no attribute that changes the value and none that checks it but `noundef`, which a
defined value passes; as on the intrinsic's call site), which the walk decides on the literal
attribute records. -/

/-- **The attribute fold of `checkAttrsAll` under `plain` sources**: the value `v`, unchanged,
whenever the metadata of a `plain` source (no range, no `nonnull`, no alignment) leaves it as it is
(`hv`). `IR.foldlM_poison_plain` (an integer) and `IR.foldlM_poison_plain_unit` (`void`) are the
same fold on one value each; the aggregate below is an instance. -/
theorem foldlM_poison_plain_of (v : Val)
    (hv : (({ range := none, nonnull := false, align := none } : ValMd).applyPoison v : M Val) =
      pure v) : ∀ (as : List ParamAttrs), as.all (·.plain) = true →
    (as.foldlM (init := v) fun u a =>
      ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        ((if a.rangeEmpty then u.poisonInts else u).noFPClass a.nofpclass) : M Val) = pure v
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, -, hr, hre, hnn, hal⟩ := ParamAttrs.of_plain h.1
    rw [List.foldlM_cons]
    simp only [hr, hre, hnn, hal, ParamAttrs.nofpclass_of_plain h.1, Val.noFPClass_none,
      Option.map_none, Bool.false_eq_true, ↓reduceIte, hv, pure_bind]
    exact foldlM_poison_plain_of v hv as h.2

/-- The attribute fold of `checkAttrsAll` on a defined `{iN, i1}` aggregate, `plain` sources: the
value, unchanged (`foldlM_poison_plain_of`). -/
theorem foldlM_poison_plain_agg2 {w : Nat} (x : BitVec w) (y : BitVec 1) :
    ∀ (as : List ParamAttrs), as.all (·.plain) = true →
    (as.foldlM (init := Val.agg [.int w (.val x), .int 1 (.val y)]) fun v a =>
      ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass) : M Val) =
      pure (.agg [.int w (.val x), .int 1 (.val y)]) :=
  foldlM_poison_plain_of _ (by simp [ValMd.applyPoison, ValMd.applyLeaf])

/-- The boundary check of a defined `{iN, i1}` value against `plain` attribute sources: the value,
unchanged. -/
theorem checkAttrsAll_agg2_plain_eq (what : String) {as : List ParamAttrs}
    (ha : as.all (·.plain) = true) {w : Nat} (x : BitVec w) (y : BitVec 1) {pend : Bool} :
    checkAttrsAll what as {} (.agg [.int w (.val x), .int 1 (.val y)]) pend =
      (pure (.agg [.int w (.val x), .int 1 (.val y)]) : M Val) := by
  obtain ⟨hd, hn⟩ := foldl_deref_plain as 0 ha
  unfold checkAttrsAll
  rw [forIn_plain_yield _ (fun a h => by simp [(ParamAttrs.of_plain h).1]) as ha]
  have : (({} : ValMd).applyPoison (Val.agg [.int w (.val x), .int 1 (.val y)]) : M Val) =
      pure (.agg [.int w (.val x), .int 1 (.val y)]) := by
    simp [ValMd.applyPoison, ValMd.applyLeaf]
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [ParamAttrs.byval_of_plain (List.all_eq_true.mp ha a h)]
  simp only [foldlM_poison_plain_agg2 x y as ha, this, hd, hn, pure_bind]
  cases h1 : as.any (·.noundef) <;> simp [checkDeref, hb, Val.hasPoison, Val.hasPoisonList]

/-- **The boundary check of a `with.overflow` call's defined result** against `plain` attribute
sources: the value, unchanged. -/
theorem Spec.checkAttrsAll_agg2_plain (what : String) (as : List ParamAttrs)
    (ha : as.all (·.plain) = true) {w : Nat} (x : BitVec w) (y : BitVec 1) {pend : Bool} :
    Triple (checkAttrsAll what as {} (.agg [.int w (.val x), .int 1 (.val y)]) pend)
      (Q (.agg [.int w (.val x), .int 1 (.val y)])) Q E :=
  IR.triple_of_eq_wp (checkAttrsAll_agg2_plain_eq what ha x y)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

attribute [lspec_pres] Spec.exec_saddWithOverflow_val Spec.exec_uaddWithOverflow_val
  Spec.exec_ssubWithOverflow_val Spec.exec_usubWithOverflow_val Spec.exec_smulWithOverflow_val
  Spec.exec_umulWithOverflow_val Spec.checkAttrsAll_agg2_plain Spec.exec_extractValue
  Spec.extractValue_agg_nil Spec.extractValue_agg2_0 Spec.extractValue_agg2_1

end Agg

end LLVMKit.Values
