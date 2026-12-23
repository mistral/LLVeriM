import Equiv.Ops.Result
import Equiv.Bridge.Num
import LLVM2Lean.IR.Value.Aggregate
import LLVM2Lean.IR.Sem.State

/-!
# `extractvalue` and `insertvalue`

* Vellvm: `OP_ExtractValue`/`OP_InsertValue` (`Vellvm/Semantics/Denotation.lean:356`, `:360`) run
  `extract_value`/`insert_value` (`Vellvm/Semantics/DynamicValues.lean:1189`, `:1148`) in `EOU`, at
  the aggregate's type, with the indices as `Z` (`denote_int_syntax`). A poison aggregate is expanded
  by its type (`poison_of_dtyp`); `insert_value` rebuilds each level with `canonicalize_agg` (an
  aggregate of poisons becomes the one `DVALUE_Poison`).
* LLVM2Lean: `.extractValue`/`.insertValue` (`LLVM2Lean/IR/Sem/Inst.lean:484`, `:485`) run
  `Val.extractValue`/`Val.insertValue` (`LLVM2Lean/IR/Value/Aggregate.lean:73`, `:82`), generic in the
  monad, with `Nat` indices. A poison aggregate is already an aggregate of poisons
  (`Val.poisonOf`). An index out of range is `illFormed` (a checker condition, `LangRef
  c46feed:12216-12217`).

## Statements

`pathTy dt is` is the type at the index path `is` (fields of structs, elements of arrays, each in
range), `none` otherwise; `IdxRel zs is`: the indices are the same integers (so nonnegative:
LLVM requires unsigned constant indices). Obligation for Corr: establish `IdxRel` from the two
parsers' index lists (`denote_int_syntax` on Vellvm's AST against LLVM2Lean's `Nat` list).

* `extract_agree`, `insert_agree`: on related operands (`ValRel`, `Equiv/Bridge/Val.lean`), poison
  and empty types included, related indices and a path in range: `ResultRel.Strict` at the result
  type. Both sides make a claim, and the claims agree.
* `extract_nopath`, `insert_nopath`: off the paths, LLVM2Lean makes no claim (`illFormed`), so
  together with the two above every well-typed related input is covered. Well-typed means related
  indices and, for `insertvalue`, an element related at the path's type (`ValRel ι de e x` with
  `pathTy dt is = some de`); that typing comes from Corr and the verifier. On an ill-typed element
  LLVM2Lean inserts it anyway, and neither theorem applies.
* `extractValue_MG`, `insertValue_MG`: in `MG H` (what `Inst.exec` runs), the operations are their
  `Except Outcome` versions lifted (`liftExcept`), as `binOp_MG` (`Equiv/Ops/IntArith.lean`).
* `ValRel.poisonOfDtyp`: Vellvm's `poison_of_dtyp dt` is related to `Val.poisonOf t`.
  A general bridge fact.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base extract_value insert_value poison_of_dtyp
  empty_dvalue_of_dtyp dtyp_is_empty)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome MG HeapView liftExcept)
attribute [local instance] IPZ IPZTheory

/-- The type at an index path of `extractvalue`/`insertvalue`: a field of a struct, an element of
an array, in range at each step; `none` otherwise (out of range, a vector, a scalar). -/
def pathTy : dtyp → List Nat → Option dtyp
  | dt, [] => some dt
  | .DTYPE_Struct _ dts, i :: is => match dts[i]? with
    | some dt => pathTy dt is
    | none => none
  | .DTYPE_Array false n dt, i :: is => if i < n.toNat then pathTy dt is else none
  | _, _ :: _ => none

/-- The indices: Vellvm's `Z` (`denote_int_syntax`) against LLVM2Lean's `Nat`, position by
position. -/
def IdxRel (zs : List Z) (is : List Nat) : Prop := zs.map Z.toInt = is.map (fun i : Nat => (i : Int))

private abbrev pL : LLVM2Lean.IR.Leaves := ⟨fun _ => .poison, .poison⟩

theorem eltsRepl {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} (h : ValRel ι dt v w) :
    ∀ n, ValRelElts ι dt (List.replicate n v) (List.replicate n w)
  | 0 => .nil _
  | n + 1 => .cons h (eltsRepl h n)

mutual
theorem ValRel.empty {ι : PtrMap} : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t →
    dtyp_is_empty dt = true → ValRel ι dt (empty_dvalue_of_dtyp dt) (Val.poisonOf t)
  | _, _, .int _, h | _, _, .byte _, h | _, _, .ptr, h | _, _, .void, h
  | _, _, .fp _ _ _, h => by simp [dtyp_is_empty] at h
  | _, _, .struct p dts ts hts, h => by
    rw [dtyp_is_empty.eq_2] at h
    unfold empty_dvalue_of_dtyp
    simp only [Val.poisonOf, Val.fill]
    exact .struct _ _ _ _ (ValRel.emptyFields hts h)
  | _, _, .arr n dt t ht, h => by
    rw [dtyp_is_empty.eq_3] at h
    unfold empty_dvalue_of_dtyp
    simp only [Val.poisonOf, Val.fill]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · cases n with
      | N0 => exact .arr _ _ t _ _ ht (by simp [N.to_nat, N.toNat]) (by simp [N.toNat]; exact .nil _)
      | Npos _ => cases h
    · have := eltsRepl (ValRel.empty (ι := ι) ht h) n.toNat
      refine .arr _ _ t _ _ ht (by simp [Equiv.Bridge.Num.N_to_nat_eq]) ?_
      rw [Equiv.Bridge.Num.N_to_nat_eq]; exact this
  | _, _, .vec n dt t ht, h => by
    rw [dtyp_is_empty.eq_3] at h
    unfold empty_dvalue_of_dtyp
    simp only [Val.poisonOf, Val.fill]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · cases n with
      | N0 => exact .vec _ _ t _ _ ht (by simp [N.to_nat, N.toNat]) (by simp [N.toNat]; exact .nil _)
      | Npos _ => cases h
    · have := eltsRepl (ValRel.empty (ι := ι) ht h) n.toNat
      refine .vec _ _ t _ _ ht (by simp [Equiv.Bridge.Num.N_to_nat_eq]) ?_
      rw [Equiv.Bridge.Num.N_to_nat_eq]; exact this
theorem ValRel.emptyFields {ι : PtrMap} : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty},
    TyRelList dts ts → dts.all dtyp_is_empty = true →
    ValRelFields ι dts (dts.map empty_dvalue_of_dtyp) (Val.fillList pL ts)
  | _, _, .nil, _ => .nil
  | _, _, .cons ht hts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact .cons (ValRel.empty ht h.1) (ValRel.emptyFields hts h.2)
end

theorem ValRel.poisonOfDtyp {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) :
    ValRel ι dt (poison_of_dtyp dt) (Val.poisonOf t) := by
  unfold Vellvm.Semantics.DynamicValues.poison_of_dtyp; split
  · exact ValRel.empty ht ‹_›
  · exact .poison dt t (toTy?_complete ht)
open Vellvm.Semantics.DynamicValues (split split_h split_indices)

theorem split_h_eq {A : Type} : ∀ (l : List A) (pre : List A) (z : Z) (i : Nat), z.toInt = i →
    split_h pre z l = (l[i]?).map (fun a => ((pre ++ l.take i, a), l.drop (i + 1)))
  | [], pre, z, i, _ => by simp [split_h]
  | h :: tl, pre, z, i, hz => by
    unfold split_h
    cases i with
    | zero =>
      have : Z.eqb z 0 = true := by rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp [hz]
      simp [this]
    | succ i =>
      have : Z.eqb z 0 = false := by rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp [hz]; omega
      simp only [this]
      rw [split_h_eq tl (pre ++ [h]) (z - 1) i (by simp [hz])]
      simp

theorem split_eq {A : Type} (l : List A) (z : Z) (i : Nat) (hz : z.toInt = i) :
    split [] z l = (l[i]?).map (fun a => ((l.take i, a), l.drop (i + 1))) := by
  unfold split
  have : Z.ltb z 0 = false := by rw [Equiv.Bridge.Num.Z_ltb_toInt]; simp [hz]
  simp [this, split_h_eq l [] z i hz]

theorem fields_get {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val} {i : Nat}
    {d : dtyp}, ValRelFields ι dts vs ws → dts[i]? = some d →
    ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ ValRel ι d v w
  | _, _, _, _, _, .nil, h => by simp at h
  | _, _, _, 0, _, .cons hv _, h => by simp at h; subst h; exact ⟨_, _, rfl, rfl, hv⟩
  | _, _, _, i + 1, _, .cons _ hs, h => by simpa using fields_get (i := i) hs (by simpa using h)

theorem fields_set {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val} {i : Nat}
    {d : dtyp} {a : dvalue} {b : Val}, ValRelFields ι dts vs ws → dts[i]? = some d →
    ValRel ι d a b → ValRelFields ι dts (vs.set i a) (ws.set i b)
  | _, _, _, _, _, _, _, .nil, h, _ => by simp at h
  | _, _, _, 0, _, _, _, .cons _ hs, h, hab => by simp at h; subst h; exact .cons hab hs
  | _, _, _, i + 1, _, _, _, .cons hv hs, h, hab => by
    simp only [List.set_cons_succ]; exact .cons hv (fields_set hs (by simpa using h) hab)

theorem elts_get {ι : PtrMap} : ∀ {d : dtyp} {vs : List dvalue} {ws : List Val} {i : Nat},
    ValRelElts ι d vs ws → i < vs.length →
    ∃ v w, vs[i]? = some v ∧ ws[i]? = some w ∧ ValRel ι d v w
  | _, _, _, _, .nil _, h => by simp at h
  | _, _, _, 0, .cons hv _, _ => ⟨_, _, rfl, rfl, hv⟩
  | _, _, _, i + 1, .cons _ hs, h => by simpa using elts_get (i := i) hs (by simpa using h)

theorem elts_set {ι : PtrMap} : ∀ {d : dtyp} {vs : List dvalue} {ws : List Val} {i : Nat}
    {a : dvalue} {b : Val}, ValRelElts ι d vs ws → ValRel ι d a b →
    ValRelElts ι d (vs.set i a) (ws.set i b)
  | _, _, _, _, _, _, .nil _, _ => by simp; exact .nil _
  | _, _, _, 0, _, _, .cons _ hs, hab => .cons hab hs
  | _, _, _, i + 1, _, _, .cons hv hs, hab => by
    simp only [List.set_cons_succ]; exact .cons hv (elts_set hs hab)

theorem fields_poison' {ι : PtrMap} : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty},
    TyRelList dts ts → ValRelFields ι dts (dts.map poison_of_dtyp) (Val.fillList pL ts)
  | _, _, .nil => .nil
  | _, _, .cons ht hts => .cons (ValRel.poisonOfDtyp ht) (fields_poison' hts)

theorem tyList_get : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty} {i : Nat} {d : dtyp},
    TyRelList dts ts → dts[i]? = some d → ∃ t, ts[i]? = some t ∧ TyRel d t
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons ht _, h => by simp at h; subst h; exact ⟨_, rfl, ht⟩
  | _, _, i + 1, _, .cons _ hs, h => by simpa using tyList_get (i := i) hs (by simpa using h)

theorem fillList_get (l : LLVM2Lean.IR.Leaves) : ∀ (ts : List LLVM2Lean.IR.Ty) (i : Nat),
    (Val.fillList l ts)[i]? = (ts[i]?).map (Val.fill l)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, i + 1 => by simpa [Val.fillList] using fillList_get l ts i

theorem iter_double {A : Type} (g : A → A) : ∀ (n : Nat) (a : A),
    Nat.repeat (fun x => g (g x)) n a = Nat.repeat g (2 * n) a
  | 0, _ => rfl
  | n + 1, a => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [Nat.repeat]; rw [iter_double g n a]

theorem repeat_shift {A : Type} (g : A → A) : ∀ (n : Nat) (a : A),
    Nat.repeat g n (g a) = Nat.repeat g (n + 1) a
  | 0, _ => rfl
  | n + 1, a => by simp only [Nat.repeat]; rw [repeat_shift g n a]; rfl

theorem pos_peano_const {A : Type} : ∀ (p : positive) (a : A) (g : A → A),
    Pos.peano_rect (fun _ => A) a (fun _ => g) p = Nat.repeat g (p.toNat - 1) a
  | .xH, a, g => rfl
  | .xO q, a, g => by
    show Pos.peano_rect (fun _ => A) (g a) (fun _ x => g (g x)) q = _
    rw [pos_peano_const q (g a) (fun x => g (g x)), iter_double, repeat_shift, Pos.toNat_xO]
    have := Pos.toNat_pos q; congr 1; omega
  | .xI q, a, g => by
    show g (Pos.peano_rect (fun _ => A) (g a) (fun _ x => g (g x)) q) = _
    rw [pos_peano_const q (g a) (fun x => g (g x)), iter_double, repeat_shift, Pos.toNat_xI]
    have := Pos.toNat_pos q
    show Nat.repeat g (2 * (q.toNat - 1) + 1 + 1) a = _; congr 1; omega

theorem repeatN_eq {A : Type} (n : N) (x : A) :
    Vellvm.Utils.ListUtil.repeatN n x = List.replicate n.toNat x := by
  cases n with
  | N0 => rfl
  | Npos p =>
    show Pos.peano_rect (fun _ => List A) [x] (fun _ xs => x :: xs) p = _
    rw [pos_peano_const]
    have := Pos.toNat_pos p
    show _ = List.replicate p.toNat x
    obtain ⟨k, hk⟩ : ∃ k, p.toNat = k + 1 := ⟨p.toNat - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => simp only [Nat.repeat]; rw [ih]; rfl

open Vellvm.Semantics.EOU (option_ub) in
theorem extract_agree (ι : PtrMap) {dt dt' : dtyp} {v : dvalue} {w : Val} {zs : List Z}
    {is : List Nat} (h : ValRel ι dt v w) (hi : IdxRel zs is) (hp : pathTy dt is = some dt') :
    ResultRel.Strict ι dt' (extract_value dt v zs) (Val.extractValue (m := Except Outcome) w is) := by
  induction is generalizing dt v w zs with
  | nil =>
    cases zs with
    | cons _ _ => simp [IdxRel] at hi
    | nil =>
      simp only [pathTy, Option.some.injEq] at hp; subst hp
      simp only [extract_value, Val.extractValue]; exact .val _ _ h
  | cons i is ih =>
    cases zs with
    | nil => simp [IdxRel] at hi
    | cons z zs =>
      simp only [IdxRel, List.map_cons, List.cons.injEq] at hi
      obtain ⟨hz, hi⟩ := hi
      cases dt with
      | DTYPE_Base b => simp [pathTy] at hp
      | DTYPE_Struct p dts =>
        simp only [pathTy] at hp
        split at hp
        · rename_i d hd
          rw [extract_value, split_eq dts z i hz, hd]
          simp only [Option.map_some, option_ub]
          cases h with
          | struct _ _ vs ws hf =>
            obtain ⟨v', w', hv, hw, hr⟩ := fields_get hf hd
            simp only [bind, split_eq vs z i hz, hv, Option.map_some]
            simp only [Val.extractValue, Val.asAgg, hw, pure, Except.pure, bind, Except.bind]
            exact ih hr hi hp
          | poison _ t ht =>
            have ht := toTy?_sound ht
            cases ht with
            | struct _ _ ts hts =>
              obtain ⟨t', ht', hd'⟩ := tyList_get hts hd
              simp only [Val.poisonOf, Val.fill, Val.extractValue, Val.asAgg, fillList_get, ht',
                Option.map_some, bind, pure, Except.pure, Except.bind]
              exact ih (ValRel.poisonOfDtyp hd') hi hp
        · simp at hp
      | DTYPE_Array vb n d =>
        cases vb with
        | true => simp [pathTy] at hp
        | false =>
        simp only [pathTy] at hp
        split at hp
        · rename_i hin
          cases h with
          | arr _ _ t vs ws ht hl he =>
            obtain ⟨v', w', hv, hw, hr⟩ := elts_get he (by rw [hl]; exact hin)
            rw [extract_value]
            simp only [bind, split_eq vs z i hz, hv, Option.map_some, option_ub]
            simp only [Val.extractValue, Val.asAgg, hw, pure, Except.pure, bind, Except.bind]
            exact ih hr hi hp
          | poison _ t ht =>
            have ht := toTy?_sound ht
            cases ht with
            | arr _ _ t hdt =>
              rw [extract_value]
              simp only [Val.poisonOf, Val.fill, Val.extractValue, Val.asAgg,
                List.getElem?_replicate, hin, ite_true, bind, pure, Except.pure, Except.bind]
              exact ih (ValRel.poisonOfDtyp hdt) hi hp
        · simp at hp

theorem strict_map {ι : PtrMap} {d dt : dtyp} {r : EOU dvalue} {x : Except Outcome Val}
    (h : ResultRel.Strict ι d r x) (f : dvalue → dvalue) (g : Val → Val)
    (hfg : ∀ a b, ValRel ι d a b → ValRel ι dt (f a) (g b)) :
    ResultRel.Strict ι dt (do let a ← r; pure (f a)) (do let b ← x; pure (g b)) := by
  cases h with
  | ub s why => exact .ub s why
  | oom s => exact .oom s
  | val a b hab => exact .val _ _ (hfg a b hab)

theorem split_indices_eq (z : Z) (n : N) (i : Nat) (hz : z.toInt = i) (hi : i < n.toNat) :
    split_indices z n = some (N.ofNat i, N.ofNat (n.toNat - (i + 1))) := by
  open Equiv.Bridge.Num in
  unfold split_indices
  have h1 : Z.ltb z 0 = false := by rw [Z_ltb_toInt]; simp [hz]
  have h2 : Z.ltb z (Z.of_N n) = true := by rw [Z_ltb_toInt, Z_of_N_toInt]; simp [hz]; omega
  simp only [h1, h2, Bool.false_eq_true, if_false, if_true, Option.some.injEq, Prod.mk.injEq]
  constructor
  · apply N_toNat_inj; rw [Z_to_N_toNat, N_toNat_ofNat, hz]; rfl
  · apply N_toNat_inj
    rw [Z_to_N_toNat, N_toNat_ofNat, Z.toInt_sub', Z_of_N_toInt, Z.toInt_add', hz]
    show (↑n.toNat - ((i : Int) + 1)).toNat = _
    omega

theorem take_set_drop {A : Type} (l : List A) (i : Nat) (a : A) (hi : i < l.length) :
    l.take i ++ ([a] ++ l.drop (i + 1)) = l.set i a := by
  rw [List.set_eq_take_append_cons_drop, ite_cond_eq_true _ _ (eq_true hi)]; rfl

open Vellvm.Semantics.EOU (option_ub) in
open Vellvm.Semantics.DynamicValues (canonicalize_agg) in
theorem insert_agree (ι : PtrMap) {dt de : dtyp} {v e : dvalue} {w x : Val} {zs : List Z}
    {is : List Nat} (h : ValRel ι dt v w) (he : ValRel ι de e x) (hi : IdxRel zs is)
    (hp : pathTy dt is = some de) :
    ResultRel.Strict ι dt (insert_value dt v e zs)
      (Val.insertValue (m := Except Outcome) w x is) := by
  induction is generalizing dt v w zs with
  | nil =>
    cases zs with
    | cons _ _ => simp [IdxRel] at hi
    | nil =>
      simp only [pathTy, Option.some.injEq] at hp; subst hp
      simp only [insert_value, Val.insertValue]; exact .val _ _ he
  | cons i is ih =>
    cases zs with
    | nil => simp [IdxRel] at hi
    | cons z zs =>
      simp only [IdxRel, List.map_cons, List.cons.injEq] at hi
      obtain ⟨hz, hi⟩ := hi
      cases dt with
      | DTYPE_Base b => simp [pathTy] at hp
      | DTYPE_Struct p dts =>
        simp only [pathTy] at hp
        split at hp
        · rename_i d hd
          have hlen : i < dts.length := by
            have := List.getElem?_eq_some_iff.mp hd; exact this.1
          cases h with
          | struct _ _ vs ws hf =>
            obtain ⟨v', w', hv, hw, hr⟩ := fields_get hf hd
            have hlv : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
            rw [insert_value, split_eq dts z i hz, hd]
            simp only [Option.map_some, option_ub, bind, split_eq vs z i hz, hv]
            simp only [Val.insertValue, Val.asAgg, hw, pure, Except.pure, bind, Except.bind]
            generalize hI : insert_value d v' e zs = I
            generalize hX : w'.insertValue (m := Except Outcome) x is = X
            have hIX := ih hr hi hp; rw [hI, hX] at hIX
            cases hIX with
            | ub s why => exact .ub s why
            | oom s => exact .oom s
            | val a b hab =>
              refine .val _ _ (ValRel.canonicalize_agg (dt := .DTYPE_Struct p dts) ?_)
              rw [take_set_drop _ _ _ hlv]
              exact .struct _ _ _ _ (fields_set hf hd hab)
          | poison _ t ht =>
            have ht := toTy?_sound ht
            cases ht with
            | struct _ _ ts hts =>
              obtain ⟨t', ht', hd'⟩ := tyList_get hts hd
              rw [insert_value, split_eq dts z i hz, hd]
              simp only [Option.map_some, option_ub, bind]
              simp only [Val.poisonOf, Val.fill, Val.insertValue, Val.asAgg, fillList_get, ht',
                Option.map_some, pure, Except.pure, bind, Except.bind]
              generalize hI : insert_value d (poison_of_dtyp d) e zs = I
              generalize hX : (Val.fill pL t').insertValue (m := Except Outcome) x is = X
              have hIX := ih (ValRel.poisonOfDtyp hd') hi hp
              simp only [Val.poisonOf] at hIX
              rw [hI, hX] at hIX
              cases hIX with
              | ub s why => exact .ub s why
              | oom s => exact .oom s
              | val a b hab =>
                refine .val _ _ (ValRel.canonicalize_agg (dt := .DTYPE_Struct p dts) ?_)
                rw [List.map_take, List.map_drop, take_set_drop _ _ _ (by simpa using hlen)]
                exact .struct _ _ _ _ (fields_set (fields_poison' hts) hd hab)
        · simp at hp
      | DTYPE_Array vb n d =>
        cases vb with
        | true => simp [pathTy] at hp
        | false =>
        simp only [pathTy] at hp
        split at hp
        · rename_i hin
          cases h with
          | arr _ _ t vs ws ht hl he' =>
            obtain ⟨v', w', hv, hw, hr⟩ := elts_get he' (by rw [hl]; exact hin)
            have hlv : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
            rw [insert_value]
            simp only [option_ub, bind, split_eq vs z i hz, hv, Option.map_some]
            simp only [Val.insertValue, Val.asAgg, hw, pure, Except.pure, bind, Except.bind]
            generalize hI : insert_value d v' e zs = I
            generalize hX : w'.insertValue (m := Except Outcome) x is = X
            have hIX := ih hr hi hp; rw [hI, hX] at hIX
            cases hIX with
            | ub s why => exact .ub s why
            | oom s => exact .oom s
            | val a b hab =>
              refine .val _ _ (ValRel.canonicalize_agg (dt := .DTYPE_Array false n d) ?_)
              rw [take_set_drop _ _ _ hlv]
              exact .arr _ _ t _ _ ht (by simpa using hl) (elts_set he' hab)
          | poison _ t ht =>
            have ht := toTy?_sound ht
            cases ht with
            | arr _ _ t hdt =>
              rw [insert_value]
              simp only [option_ub, bind, split_indices_eq z n i hz hin]
              simp only [Val.poisonOf, Val.fill, Val.insertValue, Val.asAgg,
                List.getElem?_replicate, hin, ite_true, pure, Except.pure,
                bind, Except.bind]
              generalize hI : insert_value d (poison_of_dtyp d) e zs = I
              generalize hX : (Val.fill pL t).insertValue (m := Except Outcome) x is = X
              have hIX := ih (ValRel.poisonOfDtyp hdt) hi hp
              simp only [Val.poisonOf] at hIX
              rw [hI, hX] at hIX
              cases hIX with
              | ub s why => exact .ub s why
              | oom s => exact .oom s
              | val a b hab =>
                refine .val _ _ (ValRel.canonicalize_agg (dt := .DTYPE_Array false n d) ?_)
                rw [repeatN_eq, repeatN_eq, Equiv.Bridge.Num.N_toNat_ofNat,
                  Equiv.Bridge.Num.N_toNat_ofNat]
                have e1 : List.replicate i (poison_of_dtyp d) ++
                    ([a] ++ List.replicate (n.toNat - (i + 1)) (poison_of_dtyp d))
                    = (List.replicate n.toNat (poison_of_dtyp d)).set i a := by
                  rw [← take_set_drop _ _ _ (by simpa using hin)]
                  simp [List.take_replicate, List.drop_replicate]; omega
                rw [e1]
                exact .arr _ _ t _ _ hdt (by simp)
                  (elts_set (eltsRepl (ValRel.poisonOfDtyp hdt) n.toNat) hab)
        · simp at hp

theorem fillList_len (l : LLVM2Lean.IR.Leaves) : ∀ ts : List LLVM2Lean.IR.Ty,
    (Val.fillList l ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Val.fillList, fillList_len l ts]

theorem fields_len {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    ValRelFields ι dts vs ws → ws.length = dts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ hs => by simp [fields_len hs]

theorem tyList_len : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    ts.length = dts.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [tyList_len hs]

theorem elts_len {ι : PtrMap} : ∀ {d : dtyp} {vs : List dvalue} {ws : List Val},
    ValRelElts ι d vs ws → ws.length = vs.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ hs => by simp [elts_len hs]

/-- A struct operand, seen from LLVM2Lean: an aggregate with one element per field, each related
to some Vellvm value at the field's type. -/
theorem structView {ι : PtrMap} {p : Bool} {dts : List dtyp} {v : dvalue} {w : Val}
    (h : ValRel ι (.DTYPE_Struct p dts) v w) :
    ∃ ws, w = .agg ws ∧ ws.length = dts.length ∧
      ∀ (i : Nat) d, dts[i]? = some d → ∃ v' w', ws[i]? = some w' ∧ ValRel ι d v' w' := by
  cases h with
  | struct _ _ vs ws hf =>
    refine ⟨ws, rfl, fields_len hf, fun i d hd => ?_⟩
    obtain ⟨v', w', -, hw, hr⟩ := fields_get hf hd; exact ⟨v', w', hw, hr⟩
  | poison _ t ht =>
    cases toTy?_sound ht with
    | struct _ _ ts hts =>
      refine ⟨_, rfl, by simp [fillList_len, tyList_len hts], fun i d hd => ?_⟩
      obtain ⟨t', ht', hd'⟩ := tyList_get hts hd
      exact ⟨_, _, by rw [fillList_get, ht']; rfl, ValRel.poisonOfDtyp hd'⟩

/-- An array operand, seen from LLVM2Lean: an aggregate of `n` elements, each related to some
Vellvm value at the element type. -/
theorem arrView {ι : PtrMap} {n : N} {d : dtyp} {v : dvalue} {w : Val}
    (h : ValRel ι (.DTYPE_Array false n d) v w) :
    ∃ ws, w = .agg ws ∧ ws.length = n.toNat ∧
      ∀ i, i < n.toNat → ∃ v' w', ws[i]? = some w' ∧ ValRel ι d v' w' := by
  cases h with
  | arr _ _ t vs ws ht hl he =>
    refine ⟨ws, rfl, by rw [elts_len he, hl], fun i hi => ?_⟩
    obtain ⟨v', w', -, hw, hr⟩ := elts_get he (by rw [hl]; exact hi); exact ⟨v', w', hw, hr⟩
  | poison _ t ht =>
    cases toTy?_sound ht with
    | arr _ _ t hdt =>
      refine ⟨_, rfl, by simp, fun i hi => ⟨_, _, ?_, ValRel.poisonOfDtyp hdt⟩⟩
      simp [hi]; rfl

/-- At a scalar or vector type, the LLVM2Lean operand is not an aggregate. -/
theorem notAggView {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val}
    (h : ValRel ι dt v w) (hdt : ∀ p dts, dt ≠ .DTYPE_Struct p dts)
    (hda : ∀ n d, dt ≠ .DTYPE_Array false n d) : ∀ ws, w ≠ .agg ws := by
  intro ws hw; subst hw
  obtain ⟨t, ht, hw⟩ := ValRel.hasTy h
  cases ht with
  | struct p dts => exact hdt p dts rfl
  | arr n d => exact hda n d rfl
  | _ => simp [Val.hasTy] at hw

theorem extract_nopath (ι : PtrMap) {dt : dtyp} {v : dvalue} {w : Val} {is : List Nat}
    (h : ValRel ι dt v w) (hp : pathTy dt is = none) :
    ∃ e, Val.extractValue (m := Except Outcome) w is = .error e ∧ Outcome.NoClaim e := by
  induction is generalizing dt v w with
  | nil => simp [pathTy] at hp
  | cons i is ih =>
    have notAgg : (∀ ws, w ≠ .agg ws) →
        ∃ e, Val.extractValue (m := Except Outcome) w (i :: is) = .error e ∧ Outcome.NoClaim e := by
      intro hn
      refine ⟨.illFormed "aggregate: not an aggregate", ?_, trivial⟩
      cases w <;> first | rfl | exact absurd rfl (hn _)
    cases dt with
    | DTYPE_Base b => exact notAgg (notAggView h (fun _ _ => nofun) (fun _ _ => nofun))
    | DTYPE_Struct p dts =>
      obtain ⟨ws, rfl, hl, hget⟩ := structView h
      simp only [pathTy] at hp
      split at hp
      · rename_i d hd
        obtain ⟨v', w', hw, hr⟩ := hget i d hd
        simp only [Val.extractValue, Val.asAgg, hw, pure, Except.pure, bind, Except.bind]
        exact ih hr hp
      · rename_i hd
        have : ws[i]? = none := by
          rw [List.getElem?_eq_none_iff] at hd ⊢; omega
        exact ⟨.illFormed "extractvalue: index out of range", by simp only [Val.extractValue, Val.asAgg, this, pure, Except.pure, bind, Except.bind]; rfl, trivial⟩
    | DTYPE_Array vb n d =>
      cases vb with
      | true => exact notAgg (notAggView h (fun _ _ => nofun) (fun _ _ => by simp))
      | false =>
        obtain ⟨ws, rfl, hl, hget⟩ := arrView h
        simp only [pathTy] at hp
        split at hp
        · rename_i hin
          obtain ⟨v', w', hw, hr⟩ := hget i hin
          simp only [Val.extractValue, Val.asAgg, hw, pure, Except.pure, bind, Except.bind]
          exact ih hr hp
        · rename_i hin
          have : ws[i]? = none := by rw [List.getElem?_eq_none_iff]; omega
          exact ⟨.illFormed "extractvalue: index out of range", by simp only [Val.extractValue, Val.asAgg, this, pure, Except.pure, bind, Except.bind]; rfl, trivial⟩

theorem insert_nopath (ι : PtrMap) {dt : dtyp} {v : dvalue} {w : Val} (x : Val) {is : List Nat}
    (h : ValRel ι dt v w) (hp : pathTy dt is = none) :
    ∃ e, Val.insertValue (m := Except Outcome) w x is = .error e ∧ Outcome.NoClaim e := by
  induction is generalizing dt v w with
  | nil => simp [pathTy] at hp
  | cons i is ih =>
    have notAgg : (∀ ws, w ≠ .agg ws) →
        ∃ e, Val.insertValue (m := Except Outcome) w x (i :: is) = .error e ∧ Outcome.NoClaim e := by
      intro hn
      refine ⟨.illFormed "aggregate: not an aggregate", ?_, trivial⟩
      cases w <;> first | rfl | exact absurd rfl (hn _)
    cases dt with
    | DTYPE_Base b => exact notAgg (notAggView h (fun _ _ => nofun) (fun _ _ => nofun))
    | DTYPE_Struct p dts =>
      obtain ⟨ws, rfl, hl, hget⟩ := structView h
      simp only [pathTy] at hp
      split at hp
      · rename_i d hd
        obtain ⟨v', w', hw, hr⟩ := hget i d hd
        obtain ⟨e, he, hn⟩ := ih hr hp
        exact ⟨e, by simp only [Val.insertValue, Val.asAgg, hw, he, pure, Except.pure, bind, Except.bind], hn⟩
      · rename_i hd
        have : ws[i]? = none := by
          rw [List.getElem?_eq_none_iff] at hd ⊢; omega
        exact ⟨.illFormed "insertvalue: index out of range", by simp only [Val.insertValue, Val.asAgg, this, pure, Except.pure, bind, Except.bind]; rfl, trivial⟩
    | DTYPE_Array vb n d =>
      cases vb with
      | true => exact notAgg (notAggView h (fun _ _ => nofun) (fun _ _ => by simp))
      | false =>
        obtain ⟨ws, rfl, hl, hget⟩ := arrView h
        simp only [pathTy] at hp
        split at hp
        · rename_i hin
          obtain ⟨v', w', hw, hr⟩ := hget i hin
          obtain ⟨e, he, hn⟩ := ih hr hp
          exact ⟨e, by simp only [Val.insertValue, Val.asAgg, hw, he, pure, Except.pure, bind, Except.bind], hn⟩
        · rename_i hin
          have : ws[i]? = none := by rw [List.getElem?_eq_none_iff]; omega
          exact ⟨.illFormed "insertvalue: index out of range", by simp only [Val.insertValue, Val.asAgg, this, pure, Except.pure, bind, Except.bind]; rfl, trivial⟩

section LiftMG
variable {H : Type} [HeapView H]

theorem asAgg_MG (w : Val) :
    Val.asAgg (m := MG H) w = liftExcept (Val.asAgg (m := Except Outcome) w) := by
  cases w <;> rfl

theorem extractValue_MG (w : Val) (is : List Nat) :
    Val.extractValue (m := MG H) w is = liftExcept (Val.extractValue (m := Except Outcome) w is) := by
  induction is generalizing w with
  | nil => rfl
  | cons i is ih =>
    simp only [Val.extractValue]
    rw [asAgg_MG]
    cases Val.asAgg (m := Except Outcome) w with
    | error e => rfl
    | ok vs =>
      simp only [LLVM2Lean.IR.liftExcept_ok, pure_bind]
      show _ = LLVM2Lean.IR.liftExcept (match vs[i]? with
        | some e => Val.extractValue (m := Except Outcome) e is
        | none => LLVM2Lean.IR.throwIllFormed "extractvalue: index out of range")
      cases vs[i]? with
      | some e => exact ih e
      | none => rfl

theorem insertValue_MG (w x : Val) (is : List Nat) :
    Val.insertValue (m := MG H) w x is
      = liftExcept (Val.insertValue (m := Except Outcome) w x is) := by
  induction is generalizing w with
  | nil => rfl
  | cons i is ih =>
    simp only [Val.insertValue]
    rw [asAgg_MG]
    cases Val.asAgg (m := Except Outcome) w with
    | error e => rfl
    | ok vs =>
      simp only [LLVM2Lean.IR.liftExcept_ok, pure_bind]
      show _ = LLVM2Lean.IR.liftExcept (match vs[i]? with
        | some c => do return Val.agg (vs.set i (← Val.insertValue (m := Except Outcome) c x is))
        | none => LLVM2Lean.IR.throwIllFormed "insertvalue: index out of range")
      cases vs[i]? with
      | some c =>
        simp only [ih c]
        cases Val.insertValue (m := Except Outcome) c x is with
        | error e => simp [bind, Except.bind]; rfl
        | ok r => rfl
      | none => rfl
end LiftMG
section Examples
open Vellvm.Numeric.Integers (repr)

private def i32f : dtyp := .DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_FP .FP_float)]

/-- `third_party/vellvm/tests/ll/insertvalue.ll`, `@f`: `insertvalue {i32, float} poison, i32 1, 0`
is `{i32 1, float poison}` on both sides. -/
example : ResultRel.Strict PtrMap.empty i32f
    (insert_value i32f (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      [Z.ofInt 0])
    (Val.insertValue (m := Except Outcome) (Val.poisonOf (.struct false [.int 32, .fp .float]))
      (.int 32 (.val 1)) [0]) := by
  decide +kernel

/-- Mutation: insert at field 1 on the LLVM2Lean side. -/
example : ¬ ResultRel.Strict PtrMap.empty i32f
    (insert_value i32f (.DVALUE_Base .DVALUE_Poison) (.DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt 1))))
      [Z.ofInt 0])
    (Val.insertValue (m := Except Outcome) (Val.poisonOf (.struct false [.int 32, .fp .float]))
      (.int 32 (.val 1)) [1]) := by
  decide +kernel

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def i8 : dtyp := .DTYPE_Base (.DTYPE_I 8)
private def ii : dtyp := .DTYPE_Struct false [i32, i32]
private def vI32 (n : Int) : dvalue := .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt n)))
private def vI8 (n : Int) : dvalue := .DVALUE_Base (.DVALUE_I 8 (repr 8 (Z.ofInt n)))
private def vP : dvalue := .DVALUE_Base .DVALUE_Poison
/-- `%pk = type <{ i8, {i32, i32} }>` of `aggregate-packed-nesting.ll`. -/
private def pk : dtyp := .DTYPE_Struct true [i8, ii]

/-- `third_party/vellvm/tests/ll/aggregate-packed-nesting.ll`, `@roundtrip_inner_first` (store and
load aside): `extractvalue %pk {i8 1, {i32 22, i32 33}}, 1, 0` (a nested path) is `22` on both
sides. -/
example : ResultRel.Strict PtrMap.empty i32
    (extract_value pk (.DVALUE_Struct true [vI8 1, .DVALUE_Struct false [vI32 22, vI32 33]])
      [Z.ofInt 1, Z.ofInt 0])
    (Val.extractValue (m := Except Outcome)
      (.agg [.int 8 (.val 1), .agg [.int 32 (.val 22), .int 32 (.val 33)]]) [1, 0]) := by
  decide +kernel

/-- The same program's `insertvalue %pk %v1, i32 33, 1, 1` (a nested path). -/
example : ResultRel.Strict PtrMap.empty pk
    (insert_value pk (.DVALUE_Struct true [vI8 1, .DVALUE_Struct false [vI32 22, vI32 0]])
      (vI32 33) [Z.ofInt 1, Z.ofInt 1])
    (Val.insertValue (m := Except Outcome)
      (.agg [.int 8 (.val 1), .agg [.int 32 (.val 22), .int 32 (.val 0)]]) (.int 32 (.val 33))
      [1, 1]) := by
  decide +kernel

/-- `aggregate-canonical-poison.ll`, `@nested_extract`: `extractvalue {{i32, i32}, i32}
{{i32 poison, i32 poison}, i32 1}, 0` (Vellvm's operand is canonical: the field is
`DVALUE_Poison`). -/
example : ResultRel.Strict PtrMap.empty ii
    (extract_value (.DTYPE_Struct false [ii, i32]) (.DVALUE_Struct false [vP, vI32 1]) [Z.ofInt 0])
    (Val.extractValue (m := Except Outcome)
      (.agg [.agg [.int 32 .poison, .int 32 .poison], .int 32 (.val 1)]) [0]) := by
  decide +kernel

/-- `aggregate-canonical-poison.ll`, `@insert_overwrite_struct(i32 3)`: `insertvalue {i32 3, i32
poison}, i32 poison, 0`. Vellvm canonicalises to `DVALUE_Poison`, LLVM2Lean gives
`.agg [poison, poison]`; they are related (`ValRel.poison`). -/
example : ResultRel.Strict PtrMap.empty ii
    (insert_value ii (.DVALUE_Struct false [vI32 3, vP]) vP [Z.ofInt 0])
    (Val.insertValue (m := Except Outcome) (.agg [.int 32 (.val 3), .int 32 .poison])
      (.int 32 .poison) [0]) := by
  decide +kernel

/-- A nested array path: `insertvalue [2 x {i32, i32}] poison, i32 7, 1, 0`. -/
example : ResultRel.Strict PtrMap.empty (.DTYPE_Array false 2 ii)
    (insert_value (.DTYPE_Array false 2 ii) vP (vI32 7) [Z.ofInt 1, Z.ofInt 0])
    (Val.insertValue (m := Except Outcome) (Val.poisonOf (.arr 2 (.struct false [.int 32, .int 32])))
      (.int 32 (.val 7)) [1, 0]) := by
  decide +kernel

/-- Off path (`extract_nopath`): index 2 of `{i32, i32}` is out of range; LLVM2Lean: `illFormed`. -/
example : ∃ e, Val.extractValue (m := Except Outcome) (.agg [.int 32 (.val 3), .int 32 (.val 4)]) [2]
    = .error e ∧ Outcome.NoClaim e :=
  extract_nopath PtrMap.empty (dt := ii) (v := .DVALUE_Struct false [vI32 3, vI32 4])
    (by decide +kernel) (by decide)

/-- Mutation (the result type): `extractvalue {i32, float} ..., 0` is not related at `float`. -/
example : ¬ ResultRel.Strict PtrMap.empty (.DTYPE_Base (.DTYPE_FP .FP_float))
    (extract_value i32f (.DVALUE_Struct false [vI32 1, .DVALUE_Base .DVALUE_Poison]) [Z.ofInt 0])
    (Val.extractValue (m := Except Outcome) (.agg [.int 32 (.val 1), .int 32 .poison]) [0]) := by
  decide +kernel

/-- Mutation (the path): `extractvalue %pk ..., 1, 1` is `33`, not `22`. -/
example : ¬ ResultRel.Strict PtrMap.empty i32
    (extract_value pk (.DVALUE_Struct true [vI8 1, .DVALUE_Struct false [vI32 22, vI32 33]])
      [Z.ofInt 1, Z.ofInt 0])
    (Val.extractValue (m := Except Outcome)
      (.agg [.int 8 (.val 1), .agg [.int 32 (.val 22), .int 32 (.val 33)]]) [1, 1]) := by
  decide +kernel

end Examples

end Equiv.Ops
