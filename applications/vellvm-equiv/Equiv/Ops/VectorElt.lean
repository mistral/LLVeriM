import Equiv.Ops.Agg

/-!
# `extractelement`, `insertelement` and `shufflevector` (op level)

* Vellvm: `OP_ExtractElement`, `OP_InsertElement`, `OP_ShuffleVector`
  (`Vellvm/Semantics/Denotation.lean:336-354`) run `extract_element`, `insert_element` and
  `shuffle_vector` (`Vellvm/Semantics/DynamicValues.lean:1230`, `:1251`, `:1281`) in `EOU`. An index
  is read by `vector_index` as an unsigned integer. An out-of-range index, a poison index or a
  poison vector gives poison (for `insertelement`, the whole vector is poison). In `shufflevector`, a mask lane
  that is not an integer, or is out of range, is a poison lane. A wholly poison mask is the poison
  vector. The result goes through `canonicalize_agg`.
* LLVM2Lean: `.extractElement`/`.insertElement`/`.shuffleVector`
  (`LLVM2Lean/IR/Sem/Inst.lean:486-489`) run `Val.extractElement`, `Val.insertElement` and
  `Val.shuffle` (`LLVM2Lean/IR/Value/Aggregate.lean:53-70`). The index is read with `asInt` and
  `extractLane`/`insertLane` read it as unsigned; an out-of-range or poison index gives poison (the
  whole vector for `insertelement`). The `shufflevector` mask is a constant list of lanes, `none`
  for a poison lane. A lane out of range of `v₁ ++ v₂` is `illFormed`; the checker excludes it
  (`Syntax/Wf.lean:521-523`: every lane `< 2 * n`).

## Statements

* `extractElement_agree`, `insertElement_agree`: on related operands (`ValRel`) at `<n x d>` and
  `iN`, poison included, `ResultRel.Strict` at the element type (at the vector type for
  `insertelement`). So out-of-range and poison indices agree: both sides give poison.
* `shuffle_agree`: on related vectors and a mask related lane by lane (`MaskV`), in range as the
  checker requires: `ResultRel.Strict` at `<len mask x d>`. `MaskV` relates Vellvm's mask value to
  LLVM2Lean's lane list: a vector whose lanes are an integer (its unsigned value) or not (`none`), or
  the poison mask with only `none` lanes. Corr's `MaskRel` gives it at the instruction level
  (`Sim.InstrF2.maskV_of_maskRel`; undef/poison lanes via `maskV_poison_of_dtyp`).
* `extractElement_MG`, `insertElement_MG`, `shuffle_MG`: in `MG H` (what `Inst.exec` runs), the
  operations are their `Except Outcome` versions lifted (`liftExcept`), as `extractValue_MG`.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base extract_element insert_element
  shuffle_vector vector_index vector_elts split_acc split_acc_go)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome MG HeapView liftExcept PVal)
attribute [local instance] IPZ IPZTheory

/-! ## Helpers -/

theorem split_acc_go_eq {A : Type} : ∀ (l : List A) (rev_pre : List A) (z : Z) (i : Nat),
    z.toInt = i →
    split_acc_go rev_pre z l = (l[i]?).map (fun a => ((rev_pre.reverse ++ l.take i, a), l.drop (i + 1)))
  | [], _, _, _, _ => by simp [split_acc_go]
  | h :: tl, rev_pre, z, i, hz => by
    unfold split_acc_go
    cases i with
    | zero =>
      have : Z.eqb z 0 = true := by rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp [hz]
      simp [this, List.reverseAux_eq]
    | succ i =>
      have : Z.eqb z 0 = false := by rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp [hz]; omega
      simp only [this, Bool.false_eq_true, ite_false]
      rw [split_acc_go_eq tl (h :: rev_pre) (z - 1) i (by simp [hz])]
      simp

theorem split_acc_eq {A : Type} (l : List A) (z : Z) (i : Nat) (hz : z.toInt = i) :
    split_acc z l = (l[i]?).map (fun a => ((l.take i, a), l.drop (i + 1))) := by
  unfold split_acc
  have : Z.ltb z 0 = false := by rw [Equiv.Bridge.Num.Z_ltb_toInt]; simp [hz]
  simp [this, split_acc_go_eq l [] z i hz]

/-- The unsigned value of a Vellvm integer, as a natural number, is LLVM2Lean's index. -/
theorem unsigned_idx (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) :
    (Vellvm.Semantics.VellvmIntegers.unsigned x).toInt = ((Equiv.Bridge.Int.toBV sz x).toNat : Int) :=
  Equiv.Bridge.Int.unsigned_toInt sz x

theorem poisonOf_vec' (k : Nat) (t : LLVM2Lean.IR.Ty) :
    Val.poisonOf (.vec k t) = .vec (List.replicate k (Val.poisonOf t)) := by
  simp [Val.poisonOf, Val.fill]

/-- Related elements read at any position, with poison past the end on both sides. -/
theorem elts_getD {ι : PtrMap} {d : dtyp} {t : LLVM2Lean.IR.Ty} (hd : TyRel d t) :
    ∀ {vs : List dvalue} {ws : List Val} (k : Nat), ValRelElts ι d vs ws →
    ValRel ι d (vs[k]?.getD (.DVALUE_Base .DVALUE_Poison)) (ws[k]?.getD (Val.poisonOf t))
  | _, _, _, .nil _ => by simpa using ValRel.poison d t (toTy?_complete hd)
  | _, _, 0, .cons h _ => by simpa using h
  | _, _, k + 1, .cons _ hs => by simpa using elts_getD hd k hs

theorem elts_append {ι : PtrMap} {d : dtyp} : ∀ {vs ws vs' ws'},
    ValRelElts ι d vs ws → ValRelElts ι d vs' ws' → ValRelElts ι d (vs ++ vs') (ws ++ ws')
  | _, _, _, _, .nil _, h => h
  | _, _, _, _, .cons h hs, h' => .cons h (elts_append hs h')

/-- A related vector operand, normalised: Vellvm's lanes (`vector_elts`) and LLVM2Lean's lanes. -/
theorem vec_view {ι : PtrMap} {n : N} {d : dtyp} {t : LLVM2Lean.IR.Ty} (hd : TyRel d t)
    {v : dvalue} {w : Val} (h : ValRel ι (.DTYPE_Array true n d) v w) :
    ∃ vs ws, vector_elts n v = some vs ∧ w = .vec ws ∧ ValRelElts ι d vs ws ∧ vs.length = n.toNat ∧
      ws.length = n.toNat := by
  cases h with
  | poison _ t' ht =>
    rw [toTy?_complete (.vec n d t hd), Option.some.injEq] at ht; subst ht
    refine ⟨_, _, rfl, poisonOf_vec' _ _, ?_, ?_, ?_⟩
    · rw [Equiv.Bridge.Num.N_to_nat_eq]; exact eltsRepl (ValRel.poison d t (toTy?_complete hd)) _
    · simp [Equiv.Bridge.Num.N_to_nat_eq]
    · simp
  | vec _ _ t' vs ws _ hl he =>
    exact ⟨vs, ws, rfl, rfl, he, hl, by rw [elts_len he, hl]⟩

/-! ## `extractelement` -/

/-- **`extractelement`**: on a related vector of type `<n x d>` and a related `iN` index, poison
included, both sides agree at the element type. An out-of-range index is poison on both sides. -/
theorem extractElement_agree (ι : PtrMap) {n : N} {d : dtyp} {t : LLVM2Lean.IR.Ty} {isz : positive}
    {v i : dvalue} {w j : Val} (hd : TyRel d t) (hv : ValRel ι (.DTYPE_Array true n d) v w)
    (hi : ValRel ι (.DTYPE_Base (.DTYPE_I isz)) i j) :
    ResultRel.Strict ι d (extract_element v i)
      (Val.extractElement (m := Except Outcome) (.vec n.toNat t) isz.toNat w j) := by
  have hP : ValRel ι d (.DVALUE_Base .DVALUE_Poison) (Val.poisonOf t) :=
    .poison d t (toTy?_complete hd)
  cases hi with
  | int _ x =>
    cases hv with
    | poison _ t' ht =>
      rw [toTy?_complete (.vec n d t hd), Option.some.injEq] at ht; subst ht
      simp only [extract_element, Val.extractElement, poisonOf_vec', Val.asVec, Val.asInt_int,
        LLVM2Lean.IR.Ty.elt, Val.extractLane, List.getElem?_replicate, pure, Except.pure, bind,
        Except.bind]
      split <;> exact .val _ _ hP
    | vec _ _ t' vs ws ht _ he =>
      obtain rfl := TyRel.unique hd ht
      have hlen := elts_len he
      cases vs with
      | nil =>
        cases ws with
        | cons _ _ => simp at hlen
        | nil =>
          simp only [extract_element, Val.extractElement, Val.asVec, Val.asInt_int,
            LLVM2Lean.IR.Ty.elt, Val.extractLane, pure, Except.pure, bind, Except.bind]
          exact .val _ _ (by simpa using hP)
      | cons a as =>
        have := elts_getD hd (Equiv.Bridge.Int.toBV isz x).toNat he
        simp only [extract_element, vector_index, Val.extractElement, Val.asVec, Val.asInt_int,
          LLVM2Lean.IR.Ty.elt, Val.extractLane, pure, Except.pure, bind, Except.bind]
        rw [split_acc_eq _ _ _ (unsigned_idx isz x)]
        cases hk : (a :: as)[(Equiv.Bridge.Int.toBV isz x).toNat]? with
        | none => rw [hk] at this; exact .val _ _ (by simpa using this)
        | some e => rw [hk] at this; exact .val _ _ (by simpa using this)
  | poison _ t' ht =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have hj : Val.poisonOf (.int isz.toNat) = Val.int isz.toNat .poison := rfl
    cases hv with
    | poison _ t' ht =>
      rw [toTy?_complete (.vec n d t hd), Option.some.injEq] at ht; subst ht
      simp only [extract_element, Val.extractElement, poisonOf_vec', Val.asVec, hj, Val.asInt_int,
        LLVM2Lean.IR.Ty.elt, Val.extractLane, pure, Except.pure, bind, Except.bind]
      exact .val _ _ hP
    | vec _ _ t' vs ws ht _ he =>
      obtain rfl := TyRel.unique hd ht
      cases vs <;>
      simp only [extract_element, vector_index, Val.extractElement, Val.asVec, hj, Val.asInt_int,
          LLVM2Lean.IR.Ty.elt, Val.extractLane, pure, Except.pure, bind, Except.bind] <;>
      exact .val _ _ hP

/-! ## `insertelement` -/

/-- Related lanes with a related element put at a position in range: Vellvm's `split_acc` result
rebuilt (`pre ++ [e] ++ post`) and LLVM2Lean's `List.set`. -/
theorem elts_insert {ι : PtrMap} {d : dtyp} {vs : List dvalue} {ws : List Val} {e : dvalue} {x : Val}
    {k : Nat} (he : ValRelElts ι d vs ws) (hex : ValRel ι d e x) (hk : k < vs.length) :
    ValRelElts ι d (vs.take k ++ ([e] ++ vs.drop (k + 1))) (ws.set k x) := by
  rw [take_set_drop _ _ _ hk]; exact elts_set he hex

open Vellvm.Semantics.DynamicValues (canonicalize_agg) in
/-- The `insert_element` lane step at an in-range position `k`. -/
theorem insertLane_in {ι : PtrMap} {n : N} {d : dtyp} {t : LLVM2Lean.IR.Ty} (hd : TyRel d t)
    {vs : List dvalue} {ws : List Val} (he : ValRelElts ι d vs ws) (hl : vs.length = n.toNat)
    {e : dvalue} {x : Val} (hex : ValRel ι d e x) {k : Nat} (hk : k < vs.length) :
    ValRel ι (.DTYPE_Array true n d)
      (canonicalize_agg (.DTYPE_Array true n d) (vs.take k ++ ([e] ++ vs.drop (k + 1))))
      (.vec (ws.set k x)) :=
  ValRel.canonicalize_agg (.vec n d t _ _ hd (by simp [hl]; omega) (elts_insert he hex hk))

/-- **`insertelement`**: on a related vector of type `<n x d>`, a related element of the scalar
type `d` and a related `iN` index, poison included, both sides agree at the vector type. An
out-of-range or poison index is the poison vector on both sides. -/
theorem insertElement_agree (ι : PtrMap) {n : N} {d : dtyp} {t : LLVM2Lean.IR.Ty} {isz : positive}
    {v : dvalue} {b : dvalue_base} {i : dvalue} {w x j : Val} (hd : TyRel d t)
    (hv : ValRel ι (.DTYPE_Array true n d) v w) (hex : ValRel ι d (.DVALUE_Base b) x)
    (hi : ValRel ι (.DTYPE_Base (.DTYPE_I isz)) i j) :
    ResultRel.Strict ι (.DTYPE_Array true n d) (insert_element (.DTYPE_Array true n d) v (.DVALUE_Base b) i)
      (Val.insertElement (m := Except Outcome) (.vec n.toNat t) isz.toNat w x j) := by
  have hPv : ValRel ι (.DTYPE_Array true n d) (.DVALUE_Base .DVALUE_Poison)
      (Val.poisonOf (.vec n.toNat t)) := .poison _ _ (toTy?_complete (.vec n d t hd))
  cases hi with
  | int _ y =>
    cases hv with
    | poison _ t' ht =>
      rw [toTy?_complete (.vec n d t hd), Option.some.injEq] at ht; subst ht
      simp only [insert_element, vector_index, Val.insertElement, poisonOf_vec', Val.asVec,
        Val.asInt_int, pure, Except.pure, bind, Except.bind]
      rw [Equiv.Bridge.Num.N_to_nat_eq]
      have he := eltsRepl (ι := ι) (ValRel.poison d t (toTy?_complete hd)) n.toNat
      have hl : (List.replicate n.toNat (dvalue.DVALUE_Base .DVALUE_Poison)).length = n.toNat := by simp
      revert he hl
      generalize List.replicate n.toNat (dvalue.DVALUE_Base .DVALUE_Poison) = vs
      generalize List.replicate n.toNat (Val.poisonOf t) = ws
      intro he hl
      rw [split_acc_eq _ _ _ (unsigned_idx isz y)]
      have hwl : ws.length = vs.length := elts_len he
      simp only [Val.insertLane, hwl]
      by_cases hk : (Equiv.Bridge.Int.toBV isz y).toNat < vs.length
      · simp only [hk, ↓reduceIte, List.getElem?_eq_getElem hk, Option.map_some]
        exact .val _ _ (insertLane_in hd he hl hex hk)
      · simp only [hk, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.map_none]
        exact .val _ _ hPv
    | vec _ _ t' vs ws ht hl he =>
      obtain rfl := TyRel.unique hd ht
      simp only [insert_element, vector_index, Val.insertElement, Val.asVec,
        Val.asInt_int, pure, Except.pure, bind, Except.bind]
      rw [split_acc_eq _ _ _ (unsigned_idx isz y)]
      have hwl : ws.length = vs.length := elts_len he
      simp only [Val.insertLane, hwl]
      by_cases hk : (Equiv.Bridge.Int.toBV isz y).toNat < vs.length
      · simp only [hk, ↓reduceIte, List.getElem?_eq_getElem hk, Option.map_some]
        exact .val _ _ (insertLane_in hd he hl hex hk)
      · simp only [hk, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.map_none]
        exact .val _ _ hPv
  | poison _ t' ht =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have hj : Val.poisonOf (.int isz.toNat) = Val.int isz.toNat .poison := rfl
    cases hv with
    | poison _ t' ht =>
      rw [toTy?_complete (.vec n d t hd), Option.some.injEq] at ht; subst ht
      simp only [insert_element, vector_index, Val.insertElement, Val.asVec, hj, Val.asInt_int,
        Val.insertLane, pure, Except.pure, bind, Except.bind]
      exact .val _ _ hPv
    | vec _ _ t' vs ws ht _ he =>
      simp only [insert_element, vector_index, Val.insertElement, Val.asVec, hj, Val.asInt_int,
        Val.insertLane, pure, Except.pure, bind, Except.bind]
      exact .val _ _ hPv

/-! ## `shufflevector` -/

/-- **A lane of a `shufflevector` mask**, Vellvm's value against LLVM2Lean's lane: an integer lane
is its unsigned value (`vector_index`), a poison lane is `none`. -/
inductive MaskLaneV : dvalue → Option Nat → Prop where
  | int {sz : positive} (x : Vellvm.Numeric.Integers.bit_int sz) (k : Nat) :
      (Vellvm.Semantics.VellvmIntegers.unsigned x).toInt = k →
      MaskLaneV (.DVALUE_Base (.DVALUE_I sz x)) (some k)
  | poison : MaskLaneV (.DVALUE_Base .DVALUE_Poison) none

/-- `MaskLaneV`, lane by lane. -/
inductive MaskLanesV : List dvalue → List (Option Nat) → Prop where
  | nil : MaskLanesV [] []
  | cons {a : dvalue} {o : Option Nat} {as : List dvalue} {os : List (Option Nat)} :
      MaskLaneV a o → MaskLanesV as os → MaskLanesV (a :: as) (o :: os)

/-- **A `shufflevector` mask**: Vellvm's mask value against LLVM2Lean's lane list. A vector, lane
by lane, or the poison mask (what `undef`, `poison` and an all-poison literal denote), whose lanes are
all poison. -/
inductive MaskV : dvalue → List (Option Nat) → Prop where
  | vec {idxs : List dvalue} {mask : List (Option Nat)} :
      MaskLanesV idxs mask → MaskV (.DVALUE_Array true idxs) mask
  | poison (k : Nat) : MaskV (.DVALUE_Base .DVALUE_Poison) (List.replicate k none)

theorem MaskLanesV.length : ∀ {as os}, MaskLanesV as os → as.length = os.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem elts_map_mask {ι : PtrMap} {d : dtyp} {f : dvalue → dvalue} {g : Option Nat → Val}
    (hfg : ∀ a o, MaskLaneV a o → ValRel ι d (f a) (g o)) :
    ∀ {as os}, MaskLanesV as os → ValRelElts ι d (as.map f) (os.map g)
  | _, _, .nil => .nil _
  | _, _, .cons h hs => .cons (hfg _ _ h) (elts_map_mask hfg hs)

theorem mapM_except_pure {α β ε : Type} (f : α → Except ε β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, f a = .ok (g a)) → l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_except_pure f g l (fun b hb => h b (by simp [hb]))]
    rfl

/-- **`shufflevector`**: on related vectors of type `<n x d>` and a related mask (`MaskV`) whose
integer lanes are in range of the two vectors (`< 2n`, which LLVM2Lean's checker requires), both
sides agree at `<len mask x d>`. A poison lane, and a wholly poison mask, are poison on both sides. -/
theorem shuffle_agree (ι : PtrMap) {n : N} {d : dtyp} {t : LLVM2Lean.IR.Ty} {v₁ v₂ mv : dvalue}
    {w₁ w₂ : Val} {mask : List (Option Nat)} (hd : TyRel d t)
    (h₁ : ValRel ι (.DTYPE_Array true n d) v₁ w₁) (h₂ : ValRel ι (.DTYPE_Array true n d) v₂ w₂)
    (hm : MaskV mv mask) (hr : ∀ k, some k ∈ mask → k < 2 * n.toNat) :
    ResultRel.Strict ι (.DTYPE_Array true (N.ofNat mask.length) d)
      (shuffle_vector (.DTYPE_Array true n d) v₁ v₂ mv)
      (Val.shuffle (m := Except Outcome) t w₁ w₂ mask) := by
  obtain ⟨vs₁, ws₁, hv₁, rfl, he₁, hl₁, hl₁'⟩ := vec_view hd h₁
  obtain ⟨vs₂, ws₂, hv₂, rfl, he₂, hl₂, hl₂'⟩ := vec_view hd h₂
  have he := elts_append he₁ he₂
  have hlen : (ws₁ ++ ws₂).length = 2 * n.toNat := by simp; omega
  have hP : ValRel ι d (.DVALUE_Base .DVALUE_Poison) (Val.poisonOf t) :=
    .poison d t (toTy?_complete hd)
  let g : Option Nat → Val := fun
    | none => Val.poisonOf t
    | some k => (ws₁ ++ ws₂)[k]?.getD (Val.poisonOf t)
  have hL : Val.shuffle (m := Except Outcome) t (.vec ws₁) (.vec ws₂) mask = .ok (.vec (mask.map g)) := by
    simp only [Val.shuffle, Val.asVec, pure, Except.pure, bind, Except.bind]
    rw [mapM_except_pure _ g mask]
    intro o ho
    cases o with
    | none => rfl
    | some k =>
      have hk := hr k ho
      simp only [g, List.getElem?_eq_getElem (show k < (ws₁ ++ ws₂).length by omega),
        Option.getD_some]
  rw [hL]
  cases hm with
  | poison k =>
    simp only [shuffle_vector, hv₁, hv₂]
    refine .val _ _ ?_
    have : (List.replicate k (none : Option Nat)).map g = List.replicate k (Val.poisonOf t) := by
      simp [g]
    rw [this, ← poisonOf_vec']
    refine .poison _ _ ?_
    simp [toTy?, toTy?_complete hd, Equiv.Bridge.Num.N_toNat_ofNat]
  | vec hms =>
    simp only [shuffle_vector, hv₁, hv₂, pure]
    rw [Equiv.Bridge.Num.N_of_nat_eq, hms.length]
    refine .val _ _ (ValRel.canonicalize_agg (.vec _ d t _ _ hd ?_ (elts_map_mask ?_ hms)))
    · simp [Equiv.Bridge.Num.N_toNat_ofNat, hms.length]
    · intro a o hao
      cases hao with
      | poison => simpa [vector_index, g] using hP
      | int x k hk =>
        simp only [vector_index, Equiv.Bridge.Num.Z_to_nat_toNat, hk, Int.toNat_natCast, g]
        have := elts_getD hd k he
        revert this; cases (vs₁ ++ vs₂)[k]? <;> exact id

/-! ## In `MG` -/

section LiftMG
variable {H : Type} [HeapView H]

theorem asVec_MG (w : Val) :
    Val.asVec (m := MG H) w = liftExcept (Val.asVec (m := Except Outcome) w) := by
  cases w <;> rfl

theorem asInt_MG' (iw : Nat) (a : Val) :
    Val.asInt (m := MG H) iw a = liftExcept (Val.asInt (m := Except Outcome) iw a) := by
  cases a <;> simp [Val.asInt, LLVM2Lean.IR.throwIllFormed] <;> (try split) <;> rfl

theorem extractElement_MG (vt : LLVM2Lean.IR.Ty) (iw : Nat) (v j : Val) :
    Val.extractElement (m := MG H) vt iw v j
      = liftExcept (Val.extractElement (m := Except Outcome) vt iw v j) := by
  simp only [Val.extractElement]
  rw [asVec_MG, asInt_MG']
  cases Val.asVec (m := Except Outcome) v with
  | error e => rfl
  | ok vs =>
    cases Val.asInt (m := Except Outcome) iw j with
    | error e => rfl
    | ok i => rfl

theorem insertElement_MG (vt : LLVM2Lean.IR.Ty) (iw : Nat) (v x j : Val) :
    Val.insertElement (m := MG H) vt iw v x j
      = liftExcept (Val.insertElement (m := Except Outcome) vt iw v x j) := by
  simp only [Val.insertElement]
  rw [asVec_MG, asInt_MG']
  cases Val.asVec (m := Except Outcome) v with
  | error e => rfl
  | ok vs =>
    cases Val.asInt (m := Except Outcome) iw j with
    | error e => rfl
    | ok i => rfl

theorem mapM_liftExcept {α β : Type} (F : α → MG H β) (f : α → Except Outcome β)
    (hF : ∀ a, F a = LLVM2Lean.IR.liftExcept (f a)) :
    ∀ l : List α, l.mapM F = LLVM2Lean.IR.liftExcept (l.mapM f)
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, hF a]
    cases f a with
    | error e => rfl
    | ok b =>
      simp only [LLVM2Lean.IR.liftExcept_ok, pure_bind, mapM_liftExcept F f hF l]
      show _ = LLVM2Lean.IR.liftExcept (do let bs ← l.mapM f; pure (b :: bs))
      cases l.mapM f with
      | error e => rfl
      | ok bs => rfl

/-- A lane of `Val.shuffle` in `Except Outcome`. -/
def shufLane (t : LLVM2Lean.IR.Ty) (vs : List Val) : Option Nat → Except Outcome Val
  | none => pure (Val.poisonOf t)
  | some i => match vs[i]? with
    | some l => pure l
    | none => LLVM2Lean.IR.throwIllFormed "shufflevector: mask index out of range"

theorem shuffle_MG (t : LLVM2Lean.IR.Ty) (w₁ w₂ : Val) (mask : List (Option Nat)) :
    Val.shuffle (m := MG H) t w₁ w₂ mask
      = liftExcept (Val.shuffle (m := Except Outcome) t w₁ w₂ mask) := by
  simp only [Val.shuffle]
  rw [asVec_MG, asVec_MG]
  cases Val.asVec (m := Except Outcome) w₁ with
  | error e => rfl
  | ok vs₁ =>
    cases Val.asVec (m := Except Outcome) w₂ with
    | error e => rfl
    | ok vs₂ =>
      simp only [LLVM2Lean.IR.liftExcept_ok, pure_bind]
      show _ = LLVM2Lean.IR.liftExcept
        (do let lanes ← mask.mapM (shufLane t (vs₁ ++ vs₂)); pure (Val.vec lanes))
      rw [mapM_liftExcept _ (shufLane t (vs₁ ++ vs₂)) (by
        intro o; cases o with
        | none => rfl
        | some i => simp only [shufLane]; cases (vs₁ ++ vs₂)[i]? <;> rfl)]
      cases mask.mapM (shufLane t (vs₁ ++ vs₂)) <;> rfl

end LiftMG

section Examples
open Vellvm.Numeric.Integers (repr)

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def v4 : dtyp := .DTYPE_Array true 4 i32
private def vI32 (n : Int) : dvalue := .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt n)))
private def vP : dvalue := .DVALUE_Base .DVALUE_Poison
private def wI32 (n : Int) : Val := .int 32 (.val n)

/-- `third_party/vellvm/tests/ll/vector-poison.ll`, `@extract_defined_lane_of_partial_literal`:
`extractelement <4 x i32> <i32 1, i32 poison, i32 3, i32 poison>, i32 2` is `3` on both sides. -/
example : ResultRel.Strict PtrMap.empty i32
    (extract_element (.DVALUE_Array true [vI32 1, vP, vI32 3, vP]) (vI32 2))
    (Val.extractElement (m := Except Outcome) (.vec 4 (.int 32)) 32
      (.vec [wI32 1, .int 32 .poison, wI32 3, .int 32 .poison]) (wI32 2)) := by
  decide +kernel

/-- Mutation (the index): lane 1 of the LLVM2Lean side is poison, not `3`. -/
example : ¬ ResultRel.Strict PtrMap.empty i32
    (extract_element (.DVALUE_Array true [vI32 1, vP, vI32 3, vP]) (vI32 2))
    (Val.extractElement (m := Except Outcome) (.vec 4 (.int 32)) 32
      (.vec [wI32 1, .int 32 .poison, wI32 3, .int 32 .poison]) (wI32 1)) := by
  decide +kernel

/-- An out-of-range index: `extractelement <4 x i32> <...>, i32 7` is poison on both sides. -/
example : ResultRel.Strict PtrMap.empty i32
    (extract_element (.DVALUE_Array true [vI32 1, vI32 2, vI32 3, vI32 4]) (vI32 7))
    (Val.extractElement (m := Except Outcome) (.vec 4 (.int 32)) 32
      (.vec [wI32 1, wI32 2, wI32 3, wI32 4]) (wI32 7)) := by
  decide +kernel

/-- `vector-poison.ll` line 54: `insertelement <4 x i32> poison, i32 5, i32 1`. Vellvm's operand is
the scalar `DVALUE_Poison`, LLVM2Lean's is four poison lanes. -/
example : ResultRel.Strict PtrMap.empty v4
    (insert_element v4 vP (vI32 5) (vI32 1))
    (Val.insertElement (m := Except Outcome) (.vec 4 (.int 32)) 32
      (Val.poisonOf (.vec 4 (.int 32))) (wI32 5) (wI32 1)) := by
  decide +kernel

/-- Mutation (the lane): inserting at lane 2 on the LLVM2Lean side is not related. -/
example : ¬ ResultRel.Strict PtrMap.empty v4
    (insert_element v4 vP (vI32 5) (vI32 1))
    (Val.insertElement (m := Except Outcome) (.vec 4 (.int 32)) 32
      (Val.poisonOf (.vec 4 (.int 32))) (wI32 5) (wI32 2)) := by
  decide +kernel

/-- `vector-poison.ll` line 84: `shufflevector <4 x i32> %v, <4 x i32> poison, <4 x i32>
zeroinitializer` with `%v = <7, poison, poison, poison>` broadcasts lane 0. -/
example : ResultRel.Strict PtrMap.empty v4
    (shuffle_vector v4 (.DVALUE_Array true [vI32 7, vP, vP, vP]) vP
      (.DVALUE_Array true [vI32 0, vI32 0, vI32 0, vI32 0]))
    (Val.shuffle (m := Except Outcome) (.int 32)
      (.vec [wI32 7, .int 32 .poison, .int 32 .poison, .int 32 .poison])
      (Val.poisonOf (.vec 4 (.int 32))) [some 0, some 0, some 0, some 0]) := by
  decide +kernel

/-- A mask with a poison lane and a lane of the second operand: `<i32 5, i32 poison>`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Array true 2 i32)
    (shuffle_vector v4 (.DVALUE_Array true [vI32 1, vI32 2, vI32 3, vI32 4])
      (.DVALUE_Array true [vI32 5, vI32 6, vI32 7, vI32 8]) (.DVALUE_Array true [vI32 5, vP]))
    (Val.shuffle (m := Except Outcome) (.int 32) (.vec [wI32 1, wI32 2, wI32 3, wI32 4])
      (.vec [wI32 5, wI32 6, wI32 7, wI32 8]) [some 5, none]) := by
  decide +kernel

/-- Mutation (the mask): lane 4 (`5`) is not lane 5 (`6`). -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Array true 2 i32)
    (shuffle_vector v4 (.DVALUE_Array true [vI32 1, vI32 2, vI32 3, vI32 4])
      (.DVALUE_Array true [vI32 5, vI32 6, vI32 7, vI32 8]) (.DVALUE_Array true [vI32 5, vP]))
    (Val.shuffle (m := Except Outcome) (.int 32) (.vec [wI32 1, wI32 2, wI32 3, wI32 4])
      (.vec [wI32 5, wI32 6, wI32 7, wI32 8]) [some 4, none]) := by
  decide +kernel

/-- `shuffle_agree` applies to the broadcast's hypotheses (a non-vacuity check of `MaskV`). -/
example : MaskV (.DVALUE_Array true [vI32 0, vP]) [some 0, none] :=
  .vec (.cons (.int _ 0 (by decide +kernel)) (.cons .poison .nil))

end Examples

end Equiv.Ops
