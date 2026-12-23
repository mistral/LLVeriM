import LLVM2Lean.IR.Value.Dyn

/-!
# Vector element and aggregate operations (LangRef "Vector Operations", "Aggregate Operations")

`extractelement`, `insertelement`, `shufflevector` on vectors and `extractvalue`, `insertvalue` on
aggregates, on dynamic `Val`s. None has immediate UB; poison arises from an out-of-range or poison
index:

* `extractelement` with an index `≥ n` gives a poison element (`LangRef c46feed:12074-12076`); a
  poison index may be any index, out-of-range ones included, so it gives poison too (llubi agrees);
* `insertelement` with an index `≥ n` gives a poison *vector* (`LangRef c46feed:12115-12116`: "the
  result is a poison value"), and so does a poison index;
* `shufflevector`: a poison mask element gives a poison lane (`LangRef c46feed:12160-12161`); the
  mask is a constant, so its elements are `Option Nat` (`none` = poison) in the syntax;
* `extractvalue`/`insertvalue` take constant, in-bounds indices (`LangRef c46feed:12216-12217`, a
  checker condition); an out-of-bounds index is `illFormed`.

Indices are read as unsigned (`LangRef c46feed:12069`, `:12108-12109`), at any width.

Each operation is monotone in the operands (`Val.Refines`): proved below for `extractelement` and
`insertelement` (`Val.extractLane_mono`, `Val.insertLane_mono`); not stated for `shufflevector`,
`extractvalue` and `insertvalue`, which only move values.
-/

namespace LLVM2Lean.IR
open FVM

open PVal

section ops

variable {m : Type → Type} [Monad m] [MonadExceptOf Outcome m] {w : Nat}

/-- Read an aggregate operand's elements. -/
def Val.asAgg : Val → m (List Val)
  | .agg vs => pure vs
  | _ => throwIllFormed "aggregate: not an aggregate"

/-- `extractelement` on lanes with an index already read: the lane, or poison of the element
type `t` when the index is poison or out of range. -/
def Val.extractLane (t : Ty) (vs : List Val) : PVal w → Val
  | .val i => vs[i.toNat]?.getD (Val.poisonOf t)
  | .poison => Val.poisonOf t

/-- `insertelement` on lanes with an index already read: the lanes with `e` at the index, or a
poison vector of type `t` when the index is poison or out of range. -/
def Val.insertLane (t : Ty) (vs : List Val) (e : Val) : PVal w → Val
  | .val i => if i.toNat < vs.length then .vec (vs.set i.toNat e) else Val.poisonOf t
  | .poison => Val.poisonOf t

/-- `extractelement <n x t> v, iW idx` (`LangRef c46feed:12073-12078`). `vt` is the vector type. -/
def Val.extractElement (vt : Ty) (w : Nat) (v idx : Val) : m Val := do
  return Val.extractLane vt.elt (← v.asVec) (← idx.asInt w)

/-- `insertelement <n x t> v, t e, iW idx` (`LangRef c46feed:12113-12118`). -/
def Val.insertElement (vt : Ty) (w : Nat) (v e idx : Val) : m Val := do
  return Val.insertLane vt (← v.asVec) e (← idx.asInt w)

/-- `shufflevector v1, v2, mask` (`LangRef c46feed:12154-12166`): lane `j` of the result is lane
`mask[j]` of the concatenation `v1 ++ v2`, or poison of the element type `t` for a poison mask
element. The checker guarantees the mask elements are in range. -/
def Val.shuffle (t : Ty) (v₁ v₂ : Val) (mask : List (Option Nat)) : m Val := do
  let vs := (← v₁.asVec) ++ (← v₂.asVec)
  let lanes ← mask.mapM fun
    | none => pure (Val.poisonOf t)
    | some i => match vs[i]? with
      | some l => pure l
      | none => throwIllFormed "shufflevector: mask index out of range"
  return .vec lanes

/-- `extractvalue agg, idx...` (`LangRef c46feed:12221-12222`): the element at the index path. -/
def Val.extractValue : Val → List Nat → m Val
  | v, [] => pure v
  | v, i :: is => do
    match (← v.asAgg)[i]? with
    | some e => Val.extractValue e is
    | none => throwIllFormed "extractvalue: index out of range"

/-- `insertvalue agg, elt, idx...` (`LangRef c46feed:12257-12259`): `agg` with the element at the
index path replaced by `elt`. -/
def Val.insertValue : Val → Val → List Nat → m Val
  | _, e, [] => pure e
  | v, e, i :: is => do
    let vs ← v.asAgg
    match vs[i]? with
    | some c => return .agg (vs.set i (← Val.insertValue c e is))
    | none => throwIllFormed "insertvalue: index out of range"

end ops

/-! ## Monotonicity of the lane operations -/

namespace Val

variable {w : Nat}

/-- `extractelement` is monotone in the vector and the index, given that the target's lanes have
the element type `t` (needed when the source index is poison). -/
theorem extractLane_mono (t : Ty) {vs vs' : List Val} {i i' : PVal w} (hv : ListRel Val.Refines vs vs')
    (hi : i ⊑ i') (ht : ∀ v ∈ vs', v.hasTy t = true) :
    Val.extractLane t vs i ⊑ Val.extractLane t vs' i' := by
  rcases hi with rfl | rfl
  · cases i' with
    | poison => exact Refines.refl _
    | val j =>
      simp only [Val.extractLane]
      cases h : vs'[j.toNat]? with
      | none => exact Refines.refl _
      | some l => exact poisonOf_refines l t (ht l (List.mem_of_getElem? h))
  · cases i with
    | poison => exact Refines.refl _
    | val j =>
      simp only [Val.extractLane]
      exact go hv j.toNat
where
  go {vs vs' : List Val} (hv : ListRel Val.Refines vs vs') (n : Nat) :
      (vs[n]?.getD (Val.poisonOf t)) ⊑ (vs'[n]?.getD (Val.poisonOf t)) := by
    induction hv generalizing n with
    | nil => exact Refines.refl _
    | cons h _ ih =>
      cases n with
      | zero => exact h
      | succ n => exact ih n

/-- `insertelement` is monotone in the vector, the element and the index, given that the target's
vector has type `t` (needed when the source index is poison). -/
theorem insertLane_mono (t : Ty) {vs vs' : List Val} {e e' : Val} {i i' : PVal w}
    (hv : ListRel Val.Refines vs vs') (he : e ⊑ e') (hi : i ⊑ i')
    (ht : (Val.insertLane t vs' e' i').hasTy t = true) :
    Val.insertLane t vs e i ⊑ Val.insertLane t vs' e' i' := by
  rcases hi with rfl | rfl
  · exact poisonOf_refines _ t ht
  · cases i with
    | poison => exact Refines.refl _
    | val j =>
      simp only [Val.insertLane, hv.length_eq]
      split
      · exact .vec (go hv he j.toNat)
      · exact Refines.refl _
where
  go {vs vs' : List Val} {e e' : Val} (hv : ListRel Val.Refines vs vs') (he : e ⊑ e') (n : Nat) :
      ListRel Val.Refines (vs.set n e) (vs'.set n e') := by
    induction hv generalizing n with
    | nil => exact .nil
    | cons h _ ih =>
      cases n with
      | zero => exact .cons he ‹_›
      | succ n => exact .cons h (ih n)

end Val

end LLVM2Lean.IR
