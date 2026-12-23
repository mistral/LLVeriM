import Equiv.Ops.IntDiv
import Equiv.Ops.IntShift
import Equiv.Ops.CmpConv
import Equiv.Ops.IntBitwise

/-!
# Vector forms of the integer operations

The scalar families (`Equiv/Ops/IntArith.lean`, `IntDiv.lean`, `IntShift.lean`,
`CmpConv.lean`) at `<n x iN>`.

## Entry points

* Binary operations. Vellvm: `eval_iop iop (DTYPE_Array true sz _) v1 v2`
  (`Vellvm/Semantics/DynamicValues.lean:890`): `vector_elts sz` (a scalar `DVALUE_Poison` operand
  becomes `sz` poison lanes), a length test (`N.eqb`, else `raise_ub`), `map_monad
  dvalue_to_dvalue_base`, `vec_loop (eval_iop_integer_base iop)` over the zipped lanes
  (`Vellvm/Utils/ListUtil.lean:290`, a `monad_fold_right`: the *last* lane runs first, and the
  first failing lane from the right decides the failure), then `canonicalize_agg` (all-poison
  lanes become the one `DVALUE_Poison`). LLVM2Lean: `Val.binOp op fl w (.vec as) (.vec bs)`
  (`LLVM2Lean/IR/Value/Dyn.lean:177`): `asIntLanes` both, a length test (else `illFormed`), then
  `IBinOp.runLanes` (`Value/Lanes.lean:142`): UB if *any* lane is UB (`ubDecLanes`), else
  `evalLanes` = `zipWith eval`, rebuilt by `Val.ofLanes w`.
* `icmp`. Vellvm: `eval_icmp` (`Operations/Compare.lean:90`), the same pipeline with
  `eval_icmp_base`, canonicalised at `<sz x i1>`. LLVM2Lean: `icmpVal p s (.vec _ (.int w))` =
  `Val.icmp p s w` (`Sem/Inst.lean:202`), vector case `Val.ofLanes 1 (evalLanes ..)`
  (`Value/Dyn.lean:190`), no UB.
* Integer conversions. Vellvm: `convert_pure` vector case (`Operations/Conversion.lean:226`):
  `get_vector_conversion_type` (both vectors, *equal lane counts*, else `raise_error`), then
  `map_monad (convert_pure_base ..)` and `canonicalize_agg t_to`. LLVM2Lean: `castVal` at
  `.vec _ (.int a), .vec _ (.int b)` = `Val.cast op fl a b` (`Sem/Operand.lean:383-386`), vector
  case `Val.ofLanes v (evalLanes ..)` (`Value/Dyn.lean:204`).
* `select` with a vector condition. Vellvm: `eval_select` (`Operations/Select.lean:50`),
  `DVALUE_Array true conds` case, lane by lane with `eval_select_base_dvalue` (with its own cases for
  an arm that is the scalar poison); an all-poison condition is the scalar `DVALUE_Poison`, which
  gives `poison_of_dtyp v_t`. LLVM2Lean: `Val.select t (.vec cs) a b` (`Value/Dyn.lean:224`), lane by
  lane with `Val.select1 t.elt`.

## Statements

* `vec_binop_agree`: **the lane lift**. For any Vellvm opcode `iop` and LLVM2Lean opcode/flags
  `op fl` whose *scalar* forms agree at `iN` in the `ResultRel.Strict` sense (`ScalarBinAgree`, the
  exact conclusion of `arith_agree_int`, `div_agree_int`, `shift_agree_int`,
  `bitwise_agree_int`), the vector forms agree at `<n x iN>`, on every pair of related operands (lanes defined or poison, and the scalar poison).
  UB: Vellvm is UB iff some lane is (whatever lane its right fold meets first), LLVM2Lean iff some
  lane is (`ubDecLanes`); `ResultRel.Strict.ub` does not compare the messages.
* `arith_agree_vec`, `div_agree_vec`, `shift_agree_vec`: the lift instantiated by the scalar
  theorems, and `bitwise_agree_vec` (`and`, `or` with `disjoint` either way, `xor`) by
  `bitwise_agree_int`.
* `icmp_agree_vec`: `ResultRel.Strict` at `<n x i1>`, every predicate, with and without `samesign`.
* `conv_agree_vec`: at `<n x iN>` to `<n x iM>` (the same `n`), in the conversion's direction
  (`ConvOp.WidthOK`).
* `select_agree_vec`: a condition at `<n x i1>` and arms at `<n x dt>`, `dt` any type with a
  counterpart, the vector type not empty (`dtyp_is_empty = false`: `n ≠ 0` and `dt` not empty, as
  `select_agree`).

## The lift to `MG H`

`binOp_MG` (`IntArith.lean`) needs a non-vector first operand. `binOp_MG_all` drops that
hypothesis: for *all* operands, `Val.binOp` in `MG H` is `liftExcept` of `Val.binOp` in
`Except Outcome`. Likewise `icmp_MG_all`, `cast_MG_all`, `select_MG_all`, and `icmpVal`/`castVal`
reduce to `Val.icmp`/`Val.cast` at vector-of-integer types (`icmpVal_vec`, `castVal_vec`).

## Scope

* Lane counts that differ: Vellvm raises UB on a binary operation or `icmp` (`N.eqb` test), an
  error on a conversion; LLVM2Lean throws `illFormed` (binary operation, `icmp`, `select`) or does
  not test (conversion; its checker does). Related operands at one vector type have equal lane
  counts (`ValRel.vec`), so the theorems never meet the case; it is an obligation of `Corr` that
  well-typed programs have equal counts.
* `<n x iptr>`: no counterpart (`iptr_scope`). Pointer vectors (`icmp` on `<n x ptr>`,
  `ptrtoint`/`inttoptr`) and floating-point vectors are out of scope.
* `<0 x iN>` is not a valid LLVM type; the binary operation, `icmp` and conversion theorems hold for
  every `n` anyway; `select_agree_vec` assumes a non-empty type (Vellvm's poison of an empty type
  is `empty_dvalue_of_dtyp`, as in `select_agree`).
-/

namespace Equiv.Ops

open Equiv.Bridge
open Equiv.Bridge.Int (toBV ofBV)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (ibinop icmp)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base eval_iop dtyp_is_empty vector_elts
  dvalue_to_dvalue_base)
open Vellvm.Utils.ListUtil (map_monad vec_loop)
open Vellvm.Semantics.Operations.Compare (eval_icmp)
open Vellvm.Semantics.Operations.Select (eval_select)
open Vellvm.Semantics.Operations.Conversion (convert_pure)
open Vellvm.Semantics.EOU (EOU)
open LLVM2Lean.IR (Val Outcome IBinOp IFlags PVal)

attribute [local instance] IPZ IPZTheory

/-- The vector type `<n x iN>`. -/
abbrev vecI (n : N) (sz : positive) : dtyp := .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))

/-- Inversion of `TyRel` at an LLVM2Lean vector of integers: callers holding `TyRel dt (.vec k (.int w))`
(as `Corr` does) get `dt = vecI n sz` with `n.toNat = k` and `sz.toNat = w`. -/
theorem TyRel.vecI_inv {dt : dtyp} {k w : Nat} (h : TyRel dt (.vec k (.int w))) :
    ∃ n sz, dt = vecI n sz ∧ n.toNat = k ∧ sz.toNat = w := by
  cases h with
  | vec n dt' t h' => cases h' with
    | int sz => exact ⟨n, sz, rfl, rfl, rfl⟩

/-- The scalar form of a binary operation agrees at `iN`: the conclusion of `arith_agree_int`,
`div_agree_int`, `shift_agree_int` (and `bitwise_agree_int`). -/
def ScalarBinAgree (ι : PtrMap) (iop : ibinop) (op : IBinOp) (fl : IFlags) (sz : positive) : Prop :=
  ∀ (v₁ v₂ : dvalue) (x₁ x₂ : Val),
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz)) (eval_iop iop (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (Val.binOp (m := Except Outcome) op fl sz.toNat x₁ x₂)

/-! ## Lanes -/

/-- One lane: a Vellvm scalar and an LLVM2Lean scalar of width `sz`, related. -/
def LaneRel (ι : PtrMap) (sz : positive) (b : dvalue_base) (p : PVal sz.toNat) : Prop :=
  ValRel ι (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base b) (.int sz.toNat p)

theorem LaneRel.poison (ι : PtrMap) (sz : positive) : LaneRel ι sz .DVALUE_Poison .poison :=
  ValRel.poison (.DTYPE_Base (.DTYPE_I sz)) (.int sz.toNat) rfl

/-- Lanes, position by position. -/
inductive Lanes (ι : PtrMap) (sz : positive) : List dvalue_base → List (PVal sz.toNat) → Prop where
  | nil : Lanes ι sz [] []
  | cons {b p bs ps} : LaneRel ι sz b p → Lanes ι sz bs ps → Lanes ι sz (b :: bs) (p :: ps)

theorem Lanes.length {ι sz} : ∀ {bs ps}, Lanes ι sz bs ps → bs.length = ps.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

private theorem lanes_of_elts {ι : PtrMap} {sz : positive} : ∀ {vs : List dvalue} {ws : List Val},
    ValRelElts ι (.DTYPE_Base (.DTYPE_I sz)) vs ws →
    ∃ bs ps, vs = bs.map .DVALUE_Base ∧ ws = ps.map (Val.int sz.toNat) ∧ Lanes ι sz bs ps
  | _, _, .nil _ => ⟨[], [], rfl, rfl, .nil⟩
  | _, _, .cons h t => by
    obtain ⟨bs, ps, rfl, rfl, hl⟩ := lanes_of_elts t
    cases h with
    | int _ x => exact ⟨_ :: bs, _ :: ps, rfl, rfl, .cons (.int _ x) hl⟩
    | poison _ t' ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
      exact ⟨_ :: bs, _ :: ps, rfl, rfl, .cons (LaneRel.poison ι sz) hl⟩

private theorem elts_of_lanes {ι : PtrMap} {sz : positive} : ∀ {bs ps}, Lanes ι sz bs ps →
    ValRelElts ι (.DTYPE_Base (.DTYPE_I sz)) (bs.map .DVALUE_Base) (ps.map (Val.int sz.toNat))
  | _, _, .nil => .nil _
  | _, _, .cons h t => .cons h (elts_of_lanes t)

private theorem lanes_replicate (ι : PtrMap) (sz : positive) (k : Nat) :
    Lanes ι sz (List.replicate k .DVALUE_Poison) (List.replicate k .poison) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons (LaneRel.poison ι sz) ih

private theorem poisonOf_vec (k : Nat) (t : LLVM2Lean.IR.Ty) :
    Val.poisonOf (.vec k t) = .vec (List.replicate k (Val.poisonOf t)) := by
  simp [Val.poisonOf, Val.fill]

/-- A related vector operand, normalised: its lanes on both sides. -/
theorem vec_norm {ι : PtrMap} {n : N} {sz : positive} {v : dvalue} {x : Val}
    (h : ValRel ι (vecI n sz) v x) :
    ∃ bs ps, vector_elts n v = some (bs.map .DVALUE_Base) ∧ x = .vec (ps.map (Val.int sz.toNat)) ∧
      Lanes ι sz bs ps ∧ bs.length = n.toNat := by
  cases h with
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    refine ⟨List.replicate n.toNat .DVALUE_Poison, List.replicate n.toNat .poison, ?_, ?_,
      lanes_replicate ι sz _, by simp⟩
    · simp [vector_elts, Equiv.Bridge.Num.N_to_nat_eq]
    · simp [Val.poisonOf, Val.fill]
  | vec _ _ t vs ws ht hl he =>
    obtain ⟨bs, ps, rfl, rfl, hb⟩ := lanes_of_elts he
    exact ⟨bs, ps, rfl, rfl, hb, by simpa using hl⟩


private theorem length_h_toNat {A : Type} : ∀ (l : List A) (acc : N),
    (Vellvm.Utils.ListUtil.N.length_h l acc).toNat = l.length + acc.toNat
  | [], acc => by simp [Vellvm.Utils.ListUtil.N.length_h]
  | _ :: l, acc => by
    simp only [Vellvm.Utils.ListUtil.N.length_h, length_h_toNat l, Equiv.Bridge.Num.N_add_toNat,
      List.length_cons]
    show _ + (1 + _) = _; omega

private theorem N_length_toNat {A : Type} (l : List A) :
    (Vellvm.Utils.ListUtil.N.length l).toNat = l.length := by
  simp [Vellvm.Utils.ListUtil.N.length, length_h_toNat]

private theorem map_monad_base (bs : List dvalue_base) :
    map_monad dvalue_to_dvalue_base (bs.map .DVALUE_Base) = (pure bs : EOU _) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, map_monad, ih]; rfl

/-- What a lane of a binary operation does, on each side: UB on both, or related values. -/
def LaneStep (ι : PtrMap) (sz : positive) (f : dvalue_base → dvalue_base → EOU dvalue_base)
    (op : IBinOp) (fl : IFlags) : Prop :=
  ∀ b₁ b₂ p₁ p₂, LaneRel ι sz b₁ p₁ → LaneRel ι sz b₂ p₂ →
    (op.ubDec p₁ p₂ = true → ∃ s, f b₁ b₂ = .raise_ub s) ∧
    (op.ubDec p₁ p₂ = false → ∃ b, f b₁ b₂ = .raise_ret b ∧ LaneRel ι sz b (op.eval fl p₁ p₂))

private theorem vec_loop_lanes {ι : PtrMap} {sz : positive} {f : dvalue_base → dvalue_base → EOU dvalue_base}
    {op : IBinOp} {fl : IFlags} (hf : LaneStep ι sz f op fl) :
    ∀ {bs₁ ps₁ bs₂ ps₂}, Lanes ι sz bs₁ ps₁ → Lanes ι sz bs₂ ps₂ →
    (op.ubDecLanes ps₁ ps₂ = true → ∃ s, vec_loop f (bs₁.zip bs₂) = .raise_ub s) ∧
    (op.ubDecLanes ps₁ ps₂ = false → ∃ bs, vec_loop f (bs₁.zip bs₂) = .raise_ret bs ∧
      Lanes ι sz bs (op.evalLanes fl ps₁ ps₂))
  | _, _, _, _, .nil, _ => ⟨by simp [IBinOp.ubDecLanes], fun _ => ⟨[], rfl, .nil⟩⟩
  | _, _, _, _, .cons _ _, .nil => ⟨by simp [IBinOp.ubDecLanes], fun _ => ⟨[], rfl, .nil⟩⟩
  | _, _, _, _, .cons (b := b₁) (p := p₁) (bs := l₁) (ps := q₁) h₁ t₁,
      .cons (b := b₂) (p := p₂) (bs := l₂) (ps := q₂) h₂ t₂ => by
    obtain ⟨ihU, ihV⟩ := vec_loop_lanes hf t₁ t₂
    obtain ⟨hU, hV⟩ := hf _ _ _ _ h₁ h₂
    have hz : ∀ (l : List (dvalue_base × dvalue_base)), vec_loop f ((b₁, b₂) :: l)
        = (vec_loop f l >>= fun acc => f b₁ b₂ >>= fun v => pure (v :: acc)) := fun _ => rfl
    have hd : op.ubDecLanes (p₁ :: q₁) (p₂ :: q₂) = (op.ubDec p₁ p₂ || op.ubDecLanes q₁ q₂) := rfl
    simp only [List.zip_cons_cons, hz, hd]
    cases hr : op.ubDecLanes q₁ q₂
    · obtain ⟨bs, hbs, hl⟩ := ihV hr
      rw [hbs]
      cases hu : op.ubDec p₁ p₂
      · obtain ⟨b, hb, hbl⟩ := hV hu
        refine ⟨by simp, fun _ => ⟨b :: bs, ?_, .cons hbl hl⟩⟩
        show (f b₁ b₂ >>= fun v => pure (v :: bs)) = _
        rw [hb]; rfl
      · obtain ⟨s, hs⟩ := hU hu
        refine ⟨fun _ => ⟨s, ?_⟩, by simp⟩
        show (f b₁ b₂ >>= fun v => pure (v :: bs)) = _
        rw [hs]; rfl
    · obtain ⟨s, hs⟩ := ihU hr
      refine ⟨fun _ => ⟨s, ?_⟩, by simp⟩
      rw [hs]; rfl

private theorem laneStep_of_scalar {ι : PtrMap} {iop : ibinop} {op : IBinOp} {fl : IFlags} {sz : positive}
    (hs : ScalarBinAgree ι iop op fl sz) :
    LaneStep ι sz (Vellvm.Semantics.DynamicValues.eval_iop_integer_base iop) op fl := by
  intro b₁ b₂ p₁ p₂ h₁ h₂
  have h := hs _ _ _ _ h₁ h₂
  have he : eval_iop iop (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base b₁) (.DVALUE_Base b₂)
      = (dvalue.DVALUE_Base <$> Vellvm.Semantics.DynamicValues.eval_iop_integer_base iop b₁ b₂) := rfl
  rw [he, Val.binOp_int] at h
  simp only [IBinOp.run] at h
  constructor
  · intro hu
    rw [hu] at h
    generalize Vellvm.Semantics.DynamicValues.eval_iop_integer_base iop b₁ b₂ = r at h
    cases r <;> cases h
    exact ⟨_, rfl⟩
  · intro hu
    rw [hu] at h
    generalize Vellvm.Semantics.DynamicValues.eval_iop_integer_base iop b₁ b₂ = r at h
    cases r <;> cases h
    exact ⟨_, rfl, by assumption⟩

private theorem mapM_asInt_int (w : Nat) (ps : List (PVal w)) :
    (ps.map (Val.int w)).mapM (Val.asInt (m := Except Outcome) w) = pure ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [List.mapM_cons, ih]

private theorem binOp_lanes (op : IBinOp) (fl : IFlags) (w : Nat) (ps qs : List (PVal w))
    (h : ps.length = qs.length) :
    Val.binOp (m := Except Outcome) op fl w (.vec (ps.map (Val.int w))) (.vec (qs.map (Val.int w)))
      = (Val.ofLanes w <$> op.runLanes fl ps qs) := by
  simp only [Val.binOp, Val.asIntLanes]
  rw [mapM_asInt_int, mapM_asInt_int]
  simp [h]

private theorem vec_loop_pure {ι : PtrMap} {sz sz' : positive} {f : dvalue_base → dvalue_base → EOU dvalue_base}
    {g : PVal sz.toNat → PVal sz.toNat → PVal sz'.toNat}
    (hf : ∀ b₁ b₂ p₁ p₂, LaneRel ι sz b₁ p₁ → LaneRel ι sz b₂ p₂ →
      ∃ b, f b₁ b₂ = .raise_ret b ∧ LaneRel ι sz' b (g p₁ p₂)) :
    ∀ {bs₁ ps₁ bs₂ ps₂}, Lanes ι sz bs₁ ps₁ → Lanes ι sz bs₂ ps₂ →
    ∃ bs, vec_loop f (bs₁.zip bs₂) = .raise_ret bs ∧ Lanes ι sz' bs (List.zipWith g ps₁ ps₂)
  | _, _, _, _, .nil, _ => ⟨[], rfl, .nil⟩
  | _, _, _, _, .cons _ _, .nil => ⟨[], rfl, by simp; exact .nil⟩
  | _, _, _, _, .cons (b := b₁) (p := p₁) h₁ t₁, .cons (b := b₂) (p := p₂) h₂ t₂ => by
    obtain ⟨bs, hbs, hl⟩ := vec_loop_pure hf t₁ t₂
    obtain ⟨b, hb, hbl⟩ := hf _ _ _ _ h₁ h₂
    refine ⟨b :: bs, ?_, by simpa using Lanes.cons hbl hl⟩
    show (vec_loop f (List.zip _ _) >>= fun acc => f b₁ b₂ >>= fun v => pure (v :: acc)) = _
    rw [hbs]; show (f b₁ b₂ >>= fun v => pure (v :: bs)) = _
    rw [hb]; rfl

private theorem map_monad_pure {ι : PtrMap} {sz sz' : positive} {f : dvalue_base → EOU dvalue_base}
    {g : PVal sz.toNat → PVal sz'.toNat}
    (hf : ∀ b p, LaneRel ι sz b p → ∃ b', f b = .raise_ret b' ∧ LaneRel ι sz' b' (g p)) :
    ∀ {bs ps}, Lanes ι sz bs ps →
    ∃ bs', map_monad f bs = .raise_ret bs' ∧ Lanes ι sz' bs' (ps.map g)
  | _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, .cons (b := b) (bs := bs) h t => by
    obtain ⟨bs', hbs, hl⟩ := map_monad_pure hf t
    obtain ⟨b', hb, hbl⟩ := hf _ _ h
    refine ⟨b' :: bs', ?_, .cons hbl hl⟩
    show (f b >>= fun x => map_monad f bs >>= fun xs => pure (x :: xs)) = _
    rw [hb]; show (map_monad f bs >>= fun xs => pure (b' :: xs)) = _
    rw [hbs]; rfl

open Vellvm.Semantics.Operations.Compare (eval_icmp eval_icmp_base) in
private theorem icmp_lane (ι : PtrMap) (c : icmp) (ss : Bool) (sz : positive) :
    ∀ b₁ b₂ p₁ p₂, LaneRel ι sz b₁ p₁ → LaneRel ι sz b₂ p₂ →
      ∃ b, eval_icmp_base ss c b₁ b₂ = .raise_ret b ∧
        LaneRel ι 1 b ((icmpPred c).eval ss p₁ p₂) := by
  intro b₁ b₂ p₁ p₂ h₁ h₂
  have h := icmp_agree_int ι c ss sz _ _ _ _ h₁ h₂
  have he : eval_icmp ss c (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base b₁) (.DVALUE_Base b₂)
      = (dvalue.DVALUE_Base <$> eval_icmp_base ss c b₁ b₂) := rfl
  rw [he, Val.icmp_int] at h
  generalize eval_icmp_base ss c b₁ b₂ = r at h
  cases r <;> cases h
  exact ⟨_, rfl, by assumption⟩

private theorem icmp_lanes (p : LLVM2Lean.IR.ICmpPred) (s : Bool) (w : Nat) (ps qs : List (PVal w))
    (h : ps.length = qs.length) :
    Val.icmp (m := Except Outcome) p s w (.vec (ps.map (Val.int w))) (.vec (qs.map (Val.int w)))
      = pure (Val.ofLanes 1 (p.evalLanes s ps qs)) := by
  simp only [Val.icmp, Val.asIntLanes]
  rw [mapM_asInt_int, mapM_asInt_int]
  simp [h]

open Vellvm.Semantics.Operations.Conversion (convert_pure_base) in
private theorem conv_lane (ι : PtrMap) (op : ConvOp) (sz sz' : positive) (hw : op.WidthOK sz.toNat sz'.toNat) :
    ∀ b p, LaneRel ι sz b p →
      ∃ b', convert_pure_base op.vconv (.DTYPE_I sz) b (.DTYPE_I sz') = .raise_ret b' ∧
        LaneRel ι sz' b' (op.lop.eval op.lflags sz'.toNat p) := by
  intro b p h
  have h := conv_agree_int ι op sz sz' hw _ _ h
  have he : convert_pure op.vconv (.DTYPE_Base (.DTYPE_I sz)) (.DVALUE_Base b) (.DTYPE_Base (.DTYPE_I sz'))
      = (dvalue.DVALUE_Base <$> convert_pure_base op.vconv (.DTYPE_I sz) b (.DTYPE_I sz')) := rfl
  rw [he, Val.cast_int] at h
  generalize convert_pure_base op.vconv (.DTYPE_I sz) b (.DTYPE_I sz') = r at h
  cases r <;> cases h
  exact ⟨_, rfl, by assumption⟩

open Vellvm.Semantics.Operations.Select (eval_select_base_dvalue)

private theorem sel_lane {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (hty : TyRel dt t)
    (hne : dtyp_is_empty dt = false) {cb : dvalue_base} {cp : PVal (positive.toNat 1)} {e₁ e₂ : dvalue}
    {w₁ w₂ : Val}
    (hc : LaneRel ι 1 cb cp) (h₁ : ValRel ι dt e₁ w₁) (h₂ : ValRel ι dt e₂ w₂) :
    ∃ r r', eval_select_base_dvalue cb e₁ e₂ = .raise_ret r ∧
      Val.select1 (m := Except Outcome) t (.int (positive.toNat 1) cp) w₁ w₂ = .ok r' ∧
      ValRel ι dt r r' := by
  have h := select_agree ι dt t hty hne _ _ _ _ _ _ hc h₁ h₂
  have he : eval_select (.DVALUE_Base cb) dt e₁ e₂ = eval_select_base_dvalue cb e₁ e₂ := by
    cases cb <;> try rfl
    simp [eval_select, eval_select_base_dvalue, Vellvm.Semantics.DynamicValues.poison_of_dtyp, hne]
  have hx : Val.select (m := Except Outcome) t (.int (positive.toNat 1) cp) w₁ w₂
      = Val.select1 t (.int (positive.toNat 1) cp) w₁ w₂ := rfl
  rw [he, hx] at h
  generalize hr : eval_select_base_dvalue cb e₁ e₂ = r at h
  generalize Val.select1 (m := Except Outcome) t (.int (positive.toNat 1) cp) w₁ w₂ = r' at h
  cases h with
  | val v w hv => exact ⟨v, w, rfl, rfl, hv⟩
  | ub s _ =>
    exfalso; unfold eval_select_base_dvalue at hr
    split at hr <;> (try split at hr) <;> cases hr
  | oom s =>
    exfalso; unfold eval_select_base_dvalue at hr
    split at hr <;> (try split at hr) <;> cases hr

private theorem vec_loop_cons {A B C : Type} (f : A → B → EOU C) (a : A) (b : B) (l : List (A × B)) :
    vec_loop f ((a, b) :: l) = (vec_loop f l >>= fun acc => f a b >>= fun v => pure (v :: acc)) := rfl

private theorem sel_loop {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (hty : TyRel dt t)
    (hne : dtyp_is_empty dt = false) :
    ∀ {cbs cps es₁ ws₁ es₂ ws₂}, Lanes ι 1 cbs cps → ValRelElts ι dt es₁ ws₁ → ValRelElts ι dt es₂ ws₂ →
    ∃ rs rws, vec_loop (fun c (p : dvalue × dvalue) => match p with | (v1, v2) => eval_select_base_dvalue c v1 v2)
        (cbs.zip (es₁.zip es₂)) = .raise_ret rs ∧
      ((cps.map (Val.int (positive.toNat 1))).zip (ws₁.zip ws₂)).mapM
        (fun (x : Val × Val × Val) => match x with | (c, a, b) => Val.select1 (m := Except Outcome) t c a b) = .ok rws ∧
      ValRelElts ι dt rs rws ∧ rs.length = (cbs.zip (es₁.zip es₂)).length
  | _, _, _, _, _, _, .nil, _, _ => ⟨[], [], rfl, rfl, .nil _, rfl⟩
  | _, _, _, _, _, _, .cons _ _, .nil _, _ => ⟨[], [], rfl, rfl, .nil _, rfl⟩
  | _, _, _, _, _, _, .cons _ _, .cons _ _, .nil _ => ⟨[], [], rfl, rfl, .nil _, rfl⟩
  | _, _, _, _, _, _, .cons (b := cb) (p := cp) hc tc, .cons (v := e₁) (w := w₁) h₁ t₁,
      .cons (v := e₂) (w := w₂) h₂ t₂ => by
    obtain ⟨rs, rws, hrs, hrws, hel, hlen⟩ := sel_loop hty hne tc t₁ t₂
    obtain ⟨r, r', hr, hr', hv⟩ := sel_lane hty hne hc h₁ h₂
    refine ⟨r :: rs, r' :: rws, ?_, ?_, .cons hv hel, by simp [hlen]⟩
    · rw [List.zip_cons_cons, List.zip_cons_cons, vec_loop_cons, hrs]
      show (eval_select_base_dvalue cb e₁ e₂ >>= fun v => pure (v :: rs)) = _
      rw [hr]; rfl
    · rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons, List.mapM_cons]
      show (Val.select1 t (.int (positive.toNat 1) cp) w₁ w₂ >>= fun a => (List.mapM _ _ >>= fun as => pure (a :: as))) = _
      rw [hr', hrws]; rfl

private theorem elts_poison_replicate {ι : PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (hty : TyRel dt t) (k : Nat) :
    ValRelElts ι dt (List.replicate k (.DVALUE_Base .DVALUE_Poison)) (List.replicate k (Val.poisonOf t)) := by
  induction k with
  | zero => exact .nil _
  | succ k ih => exact .cons (.poison _ _ (Equiv.Bridge.toTy?_complete hty)) ih

/-- An arm at `<n x dt>`: a vector of related elements, or the scalar poison. -/
private theorem arm_norm {ι : PtrMap} {n : N} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (hty : TyRel dt t)
    {v : dvalue} {x : Val} (h : ValRel ι (.DTYPE_Array true n dt) v x) :
    (∃ es ws, v = .DVALUE_Array true es ∧ x = .vec ws ∧ ValRelElts ι dt es ws ∧ es.length = n.toNat) ∨
    (v = .DVALUE_Base .DVALUE_Poison ∧ x = .vec (List.replicate n.toNat (Val.poisonOf t))) := by
  cases h with
  | poison _ t' ht =>
    rw [Equiv.Bridge.toTy?_complete (TyRel.vec n dt t hty)] at ht
    cases ht
    exact .inr ⟨rfl, by simp [Val.poisonOf, Val.fill]⟩
  | vec _ _ t' es ws ht hl he => exact .inl ⟨es, ws, rfl, rfl, he, hl⟩

private theorem relElts_length {ι : PtrMap} {dt : dtyp} : ∀ {vs ws}, ValRelElts ι dt vs ws → vs.length = ws.length
  | _, _, .nil _ => rfl
  | _, _, .cons _ t => by simp [relElts_length t]

private theorem sel_assemble {ι : PtrMap} {n : N} {dt : dtyp} {t : LLVM2Lean.IR.Ty} (hty : TyRel dt t)
    (hne : dtyp_is_empty dt = false) {cbs cps es₁ ws₁ es₂ ws₂}
    (hc : Lanes ι 1 cbs cps) (hcn : cbs.length = n.toNat)
    (h₁ : ValRelElts ι dt es₁ ws₁) (hn₁ : es₁.length = n.toNat)
    (h₂ : ValRelElts ι dt es₂ ws₂) (hn₂ : es₂.length = n.toNat) :
    ResultRel.Strict ι (.DTYPE_Array true n dt)
      (Vellvm.Semantics.DynamicValues.canonicalize_agg (.DTYPE_Array true n dt) <$>
        vec_loop (fun c (p : dvalue × dvalue) => match p with | (v1, v2) => eval_select_base_dvalue c v1 v2)
          (cbs.zip (es₁.zip es₂)))
      (Val.select (m := Except Outcome) (.vec n.toNat t) (.vec (cps.map (Val.int (positive.toNat 1)))) (.vec ws₁) (.vec ws₂)) := by
  obtain ⟨rs, rws, hrs, hrws, hel, hlen⟩ := sel_loop hty hne hc h₁ h₂
  have l1 := hc.length; have l2 := relElts_length h₁; have l3 := relElts_length h₂
  have hsel : Val.select (m := Except Outcome) (.vec n.toNat t) (.vec (cps.map (Val.int (positive.toNat 1)))) (.vec ws₁) (.vec ws₂)
      = .ok (.vec rws) := by
    have hcond : (cps.map (Val.int (positive.toNat 1))).length = ws₁.length ∧ ws₁.length = ws₂.length := by
      simp only [List.length_map]; omega
    simp only [Val.select, Val.asVec, LLVM2Lean.IR.Ty.elt, pure_bind, hcond.1, hcond.2, and_self, ↓reduceIte]
    exact congrArg (Val.vec <$> ·) hrws
  rw [hsel, hrs]
  refine .val _ _ (ValRel.canonicalize_agg ?_)
  refine ValRel.vec n dt t rs rws hty ?_ hel
  rw [hlen]; simp [List.length_zip]; omega

private theorem sel_poison_lanes (t : LLVM2Lean.IR.Ty) : ∀ (ws₁ ws₂ : List Val), ws₁.length = ws₂.length →
    ((List.replicate ws₁.length (Val.int (positive.toNat 1) .poison)).zip (ws₁.zip ws₂)).mapM
      (fun (x : Val × Val × Val) => match x with | (c, a, b) => Val.select1 (m := Except Outcome) t c a b)
      = .ok (List.replicate ws₁.length (Val.poisonOf t))
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.mapM_cons]
    rw [sel_poison_lanes t as bs (by simpa using h)]; rfl

private theorem sel_both_poison (t : LLVM2Lean.IR.Ty) : ∀ (cs : List (PVal (positive.toNat 1))),
    ((cs.map (Val.int (positive.toNat 1))).zip
      ((List.replicate cs.length (Val.poisonOf t)).zip (List.replicate cs.length (Val.poisonOf t)))).mapM
      (fun (x : Val × Val × Val) => match x with | (c, a, b) => Val.select1 (m := Except Outcome) t c a b)
      = .ok (List.replicate cs.length (Val.poisonOf t))
  | [] => rfl
  | c :: cs => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, List.zip_cons_cons, List.mapM_cons]
    rw [sel_both_poison t cs]
    have : Val.select1 (m := Except Outcome) t (.int (positive.toNat 1) c) (Val.poisonOf t) (Val.poisonOf t)
        = .ok (Val.poisonOf t) := by
      cases c with
      | poison => rfl
      | val b => show Except.ok (if b = 1 then _ else _) = _; split <;> rfl
    show (Val.select1 t _ _ _ >>= fun a => (pure _ >>= fun as => pure (a :: as))) = _
    rw [this]; rfl


/-! ## Binary operations -/

/-- **The lane lift**: where the scalar form of a binary operation agrees at `iN`, its vector form
agrees at `<n x iN>`, on every pair of related operands. -/
theorem vec_binop_agree (ι : PtrMap) (iop : ibinop) (op : IBinOp) (fl : IFlags) (sz : positive)
    (n : N) (hs : ScalarBinAgree ι iop op fl sz) (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (vecI n sz) v₁ x₁ → ValRel ι (vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (vecI n sz) (eval_iop iop (vecI n sz) v₁ v₂)
      (Val.binOp (m := Except Outcome) op fl sz.toNat x₁ x₂) := by
  intro h₁ h₂
  obtain ⟨bs₁, ps₁, he₁, rfl, hl₁, hn₁⟩ := vec_norm h₁
  obtain ⟨bs₂, ps₂, he₂, rfl, hl₂, hn₂⟩ := vec_norm h₂
  have hlen : ps₁.length = ps₂.length := by rw [← hl₁.length, ← hl₂.length, hn₁, hn₂]
  rw [binOp_lanes _ _ _ _ _ hlen]
  have hev : eval_iop iop (vecI n sz) v₁ v₂ =
      (do let ans ← vec_loop (Vellvm.Semantics.DynamicValues.eval_iop_integer_base iop) (bs₁.zip bs₂)
          pure (Vellvm.Semantics.DynamicValues.canonicalize_agg (vecI n sz) (ans.map .DVALUE_Base))) := by
    simp only [eval_iop, he₁, he₂, Equiv.Bridge.Num.N_eqb_toNat, N_length_toNat, List.length_map, hn₁, hn₂,
      beq_self_eq_true, ite_true, map_monad_base]
    rfl
  rw [hev]
  obtain ⟨hU, hV⟩ := vec_loop_lanes (laneStep_of_scalar hs) hl₁ hl₂
  simp only [IBinOp.runLanes]
  cases hr : op.ubDecLanes ps₁ ps₂
  · obtain ⟨bs, hbs, hl⟩ := hV hr
    rw [hbs]
    refine .val _ _ (ValRel.canonicalize_agg ?_)
    have : bs.length = n.toNat := by
      rw [hl.length]; simp [IBinOp.evalLanes, List.length_zipWith, ← hl₁.length, ← hl₂.length, hn₁, hn₂]
    exact ValRel.vec n _ _ _ _ (TyRel.int _) (by simpa using this) (elts_of_lanes hl)
  · obtain ⟨s, hs⟩ := hU hr
    rw [hs]
    exact .ub _ _

/-- **Vector `add`/`sub`/`mul` agree**, every flag. -/
theorem arith_agree_vec (ι : PtrMap) (op : ArithOp) (nuw nsw : Bool) (sz : positive) (n : N)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (vecI n sz) v₁ x₁ → ValRel ι (vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (vecI n sz) (eval_iop (op.vop nuw nsw) (vecI n sz) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (arithFlags nuw nsw) sz.toNat x₁ x₂) :=
  vec_binop_agree ι _ _ _ sz n (arith_agree_int ι op nuw nsw sz) v₁ v₂ x₁ x₂

/-- **Vector division and remainder agree**: UB iff some lane is UB on each side. -/
theorem div_agree_vec (ι : PtrMap) (op : DivOp) (ex : Bool) (sz : positive) (n : N)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (vecI n sz) v₁ x₁ → ValRel ι (vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (vecI n sz) (eval_iop (op.vop ex) (vecI n sz) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (divFlags ex) sz.toNat x₁ x₂) :=
  vec_binop_agree ι _ _ _ sz n (div_agree_int ι op ex sz) v₁ v₂ x₁ x₂

/-- **Vector shifts agree**, every flag. -/
theorem shift_agree_vec (ι : PtrMap) (op : ShiftOp) (nuw nsw ex : Bool) (sz : positive) (n : N)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (vecI n sz) v₁ x₁ → ValRel ι (vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (vecI n sz) (eval_iop (op.vop nuw nsw ex) (vecI n sz) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (shiftFlags nuw nsw ex) sz.toNat x₁ x₂) :=
  vec_binop_agree ι _ _ _ sz n (shift_agree_int ι op nuw nsw ex sz) v₁ v₂ x₁ x₂

/-- **Vector `and`/`or`/`xor` agree**, with `disjoint` either way: the lane lift instantiated by
`bitwise_agree_int`. -/
theorem bitwise_agree_vec (ι : PtrMap) (op : BitOp) (dj : Bool) (sz : positive) (n : N)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (vecI n sz) v₁ x₁ → ValRel ι (vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (vecI n sz) (eval_iop (op.vop dj) (vecI n sz) v₁ v₂)
      (Val.binOp (m := Except Outcome) op.lop (bitFlags dj) sz.toNat x₁ x₂) :=
  vec_binop_agree ι _ _ _ sz n (bitwise_agree_int ι op dj sz) v₁ v₂ x₁ x₂

/-! ## `icmp`, conversions, `select` -/

open Vellvm.Semantics.Operations.Compare (eval_icmp_base) in
/-- **Vector `icmp` agrees**, at `<n x i1>`, every predicate, with and without `samesign`. -/
theorem icmp_agree_vec (ι : PtrMap) (c : icmp) (ss : Bool) (sz : positive) (n : N)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (vecI n sz) v₁ x₁ → ValRel ι (vecI n sz) v₂ x₂ →
    ResultRel.Strict ι (vecI n 1) (eval_icmp ss c (vecI n sz) v₁ v₂)
      (Val.icmp (m := Except Outcome) (icmpPred c) ss sz.toNat x₁ x₂) := by
  intro h₁ h₂
  obtain ⟨bs₁, ps₁, he₁, rfl, hl₁, hn₁⟩ := vec_norm h₁
  obtain ⟨bs₂, ps₂, he₂, rfl, hl₂, hn₂⟩ := vec_norm h₂
  have hlen : ps₁.length = ps₂.length := by rw [← hl₁.length, ← hl₂.length, hn₁, hn₂]
  rw [icmp_lanes _ _ _ _ _ hlen]
  obtain ⟨bs, hbs, hl⟩ := vec_loop_pure (icmp_lane ι c ss sz) hl₁ hl₂
  have hev : eval_icmp ss c (vecI n sz) v₁ v₂ =
      .raise_ret (Vellvm.Semantics.DynamicValues.canonicalize_agg (vecI n 1) (bs.map .DVALUE_Base)) := by
    unfold Vellvm.Semantics.Operations.Compare.eval_icmp
    dsimp only [vecI]
    rw [he₁, he₂]
    dsimp only
    have hc : (Vellvm.Utils.ListUtil.N.length (bs₁.map dvalue.DVALUE_Base)).eqb
        (Vellvm.Utils.ListUtil.N.length (bs₂.map dvalue.DVALUE_Base)) = true := by
      simp only [Equiv.Bridge.Num.N_eqb_toNat, N_length_toNat, List.length_map, hn₁, hn₂,
        beq_self_eq_true]
    simp only [hc, ↓reduceIte]
    rw [map_monad_base, map_monad_base]
    change (vec_loop (eval_icmp_base ss c) (bs₁.zip bs₂) >>= fun val =>
      (pure (Vellvm.Semantics.DynamicValues.canonicalize_agg (vecI n 1) (val.map .DVALUE_Base)) : EOU dvalue)) = _
    rw [hbs]; rfl
  rw [hev]
  refine .val _ _ (ValRel.canonicalize_agg ?_)
  have : bs.length = n.toNat := by
    rw [hl.length]
    refine (@List.length_zipWith _ _ (PVal 1) ((icmpPred c).eval ss) ps₁ ps₂).trans ?_
    rw [← hl₁.length, ← hl₂.length, hn₁, hn₂, Nat.min_self]
  exact ValRel.vec n _ _ _ _ (TyRel.int _) (by simpa using this) (elts_of_lanes hl)

/-- **Vector integer conversions agree**, lane counts equal, widths in the conversion's
direction. -/
theorem conv_agree_vec (ι : PtrMap) (op : ConvOp) (sz sz' : positive) (n : N)
    (hw : op.WidthOK sz.toNat sz'.toNat) (v : dvalue) (x : Val) :
    ValRel ι (vecI n sz) v x →
    ResultRel.Strict ι (vecI n sz') (convert_pure op.vconv (vecI n sz) v (vecI n sz'))
      (Val.cast (m := Except Outcome) op.lop op.lflags sz.toNat sz'.toNat x) := by
  intro h
  obtain ⟨bs₀, ps, he, rfl, hl₀, hn⟩ := vec_norm h
  obtain ⟨bs, hbs, hl⟩ := map_monad_pure (conv_lane ι op sz sz' hw) hl₀
  have hx : Val.cast (m := Except Outcome) op.lop op.lflags sz.toNat sz'.toNat
      (.vec (ps.map (Val.int sz.toNat))) = pure (Val.ofLanes sz'.toNat (op.lop.evalLanes op.lflags sz'.toNat ps)) := by
    simp only [Val.cast, Val.asIntLanes]
    rw [mapM_asInt_int]; rfl
  rw [hx]
  have hev : convert_pure op.vconv (vecI n sz) v (vecI n sz') =
      .raise_ret (Vellvm.Semantics.DynamicValues.canonicalize_agg (vecI n sz') (bs.map .DVALUE_Base)) := by
    unfold Vellvm.Semantics.Operations.Conversion.convert_pure
    dsimp only [vecI]
    have hg : Vellvm.Semantics.Operations.Conversion.get_vector_conversion_type (vecI n sz) (vecI n sz')
        = some (.DTYPE_I sz, .DTYPE_I sz') := by
      simp [Vellvm.Semantics.Operations.Conversion.get_vector_conversion_type,
        Equiv.Bridge.Num.N_eqb_toNat]
    rw [hg, he]
    dsimp only
    rw [map_monad_base]
    change (map_monad _ bs₀ >>= fun val =>
      (pure (Vellvm.Semantics.DynamicValues.canonicalize_agg (vecI n sz') (val.map .DVALUE_Base)) : EOU dvalue)) = _
    rw [hbs]; rfl
  rw [hev]
  refine .val _ _ (ValRel.canonicalize_agg ?_)
  have : bs.length = n.toNat := by rw [hl.length, List.length_map, ← hl₀.length, hn]
  exact ValRel.vec n _ _ _ _ (TyRel.int _) (by simpa using this) (elts_of_lanes hl)

/-- **`select` with a vector condition agrees**: condition at `<n x i1>`, arms at `<n x dt>` for
any `dt` with a counterpart `t`, the vector type not empty (as `select_agree`). -/
theorem select_agree_vec (ι : PtrMap) (n : N) (dt : dtyp) (t : LLVM2Lean.IR.Ty) (hty : TyRel dt t)
    (hne : dtyp_is_empty (.DTYPE_Array true n dt) = false) (c v₁ v₂ : dvalue) (xc x₁ x₂ : Val) :
    ValRel ι (vecI n 1) c xc → ValRel ι (.DTYPE_Array true n dt) v₁ x₁ →
    ValRel ι (.DTYPE_Array true n dt) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Array true n dt) (eval_select c (.DTYPE_Array true n dt) v₁ v₂)
      (Val.select (m := Except Outcome) (.vec n.toNat t) xc x₁ x₂) := by
  intro hc h₁ h₂
  have hne' : dtyp_is_empty dt = false := by
    simp only [dtyp_is_empty, Bool.or_eq_false_iff] at hne; exact hne.2
  have hpe : ValRel ι (.DTYPE_Array true n dt) (.DVALUE_Base .DVALUE_Poison)
      (.vec (List.replicate n.toNat (Val.poisonOf t))) := by
    have := ValRel.poison (ι := ι) _ _ (Equiv.Bridge.toTy?_complete (TyRel.vec n dt t hty))
    simpa [Val.poisonOf, Val.fill] using this
  -- the arms' lengths (for LLVM2Lean's lane-count test)
  have arm_len : ∀ {v x}, ValRel ι (.DTYPE_Array true n dt) v x → ∃ ws, x = .vec ws ∧ ws.length = n.toNat := by
    intro v x h
    rcases arm_norm hty h with ⟨es, ws, -, rfl, he, hl⟩ | ⟨-, rfl⟩
    · exact ⟨ws, rfl, by rw [← relElts_length he, hl]⟩
    · exact ⟨_, rfl, by simp⟩
  cases hc with
  | poison _ t' ht =>
    simp only [Equiv.Bridge.toTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    obtain ⟨ws₁, rfl, hl₁⟩ := arm_len h₁
    obtain ⟨ws₂, rfl, hl₂⟩ := arm_len h₂
    have hv : eval_select (.DVALUE_Base .DVALUE_Poison) (.DTYPE_Array true n dt) v₁ v₂
        = pure (.DVALUE_Base .DVALUE_Poison) := by
      simp [eval_select, Vellvm.Semantics.DynamicValues.poison_of_dtyp, hne]
    have hx : Val.select (m := Except Outcome) (.vec n.toNat t)
        (Val.poisonOf (.vec n.toNat (.int (positive.toNat 1))))
        (.vec ws₁) (.vec ws₂) = .ok (.vec (List.replicate n.toNat (Val.poisonOf t))) := by
      rw [poisonOf_vec]
      have hp : Val.poisonOf (.int (positive.toNat 1)) = Val.int (positive.toNat 1) .poison := rfl
      have hcond : (List.replicate n.toNat (Val.int (positive.toNat 1) .poison)).length = ws₁.length ∧
          ws₁.length = ws₂.length := by simp only [List.length_replicate]; omega
      simp only [Val.select, Val.asVec, LLVM2Lean.IR.Ty.elt, hp, pure_bind, hcond.1, hcond.2, and_self,
        ↓reduceIte]
      rw [← hl₁]
      exact congrArg (Val.vec <$> ·) (sel_poison_lanes t ws₁ ws₂ (by omega))
    rw [hv, hx]; exact .val _ _ hpe
  | vec _ _ t' cvs cws ht hl he =>
    cases ht
    obtain ⟨cbs, cps, rfl, rfl, hcl⟩ := lanes_of_elts he
    have hcn : cbs.length = n.toNat := by simpa using hl
    have hmm : map_monad dvalue_to_dvalue_base (cbs.map .DVALUE_Base) = (pure cbs : EOU _) := map_monad_base cbs
    rcases arm_norm hty h₁ with ⟨es₁, ws₁, rfl, rfl, he₁, hn₁⟩ | ⟨rfl, rfl⟩ <;>
    rcases arm_norm hty h₂ with ⟨es₂, ws₂, rfl, rfl, he₂, hn₂⟩ | ⟨rfl, rfl⟩
    · simp only [eval_select, hmm]
      exact sel_assemble hty hne' hcl hcn he₁ hn₁ he₂ hn₂
    · simp only [eval_select, hmm, Equiv.Bridge.Num.N_to_nat_eq]
      exact sel_assemble hty hne' hcl hcn he₁ hn₁ (elts_poison_replicate hty _)
        (by simp)
    · simp only [eval_select, hmm, Equiv.Bridge.Num.N_to_nat_eq]
      exact sel_assemble hty hne' hcl hcn (elts_poison_replicate hty _) (by simp)
        he₂ hn₂
    · simp only [eval_select, hmm]
      have hlc : cps.length = n.toNat := by rw [← hcl.length, hcn]
      have hx : Val.select (m := Except Outcome) (.vec n.toNat t) (.vec (cps.map (Val.int (positive.toNat 1))))
          (.vec (List.replicate n.toNat (Val.poisonOf t))) (.vec (List.replicate n.toNat (Val.poisonOf t)))
          = .ok (.vec (List.replicate n.toNat (Val.poisonOf t))) := by
        have hcond : (cps.map (Val.int (positive.toNat 1))).length =
            (List.replicate n.toNat (Val.poisonOf t)).length ∧
            (List.replicate n.toNat (Val.poisonOf t)).length = (List.replicate n.toNat (Val.poisonOf t)).length := by
          simp [hlc]
        simp only [Val.select, Val.asVec, LLVM2Lean.IR.Ty.elt, pure_bind, hcond.1, and_self, ↓reduceIte]
        rw [← hlc]
        exact congrArg (Val.vec <$> ·) (sel_both_poison t cps)
      rw [hx]; exact .val _ _ hpe

/-! ## Lifting to `MG H` for every operand -/

section LiftMG
open LLVM2Lean.IR

private theorem liftExcept_bind_v {H : Type} [HeapView H] {α β : Type} (x : Except Outcome α) (f : α → Except Outcome β) :
    (LLVM2Lean.IR.liftExcept (x >>= f) : MG H β) = LLVM2Lean.IR.liftExcept x >>= fun a => LLVM2Lean.IR.liftExcept (f a) := by
  cases x with
  | error e => rfl
  | ok a => show _ = (pure a >>= _); rw [pure_bind]; rfl

private theorem liftExcept_pure_v' {H : Type} [HeapView H] {α : Type} (a : α) :
    (LLVM2Lean.IR.liftExcept (pure a : Except Outcome α) : MG H α) = pure a := rfl

private theorem asInt_MG_v {H : Type} [HeapView H] (w : Nat) (a : Val) :
    Val.asInt (m := MG H) w a = LLVM2Lean.IR.liftExcept (Val.asInt (m := Except Outcome) w a) := by
  cases a <;> simp [Val.asInt, LLVM2Lean.IR.throwIllFormed] <;> (try split) <;> rfl

private theorem mapM_asInt_MG_v {H : Type} [HeapView H] (w : Nat) (vs : List Val) :
    vs.mapM (Val.asInt (m := MG H) w) = LLVM2Lean.IR.liftExcept (vs.mapM (Val.asInt (m := Except Outcome) w)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mapM_cons]
    rw [liftExcept_bind_v, asInt_MG_v, ih]
    congr 1; funext a
    rw [liftExcept_bind_v]; congr 1

private theorem asVec_MG_v {H : Type} [HeapView H] (a : Val) :
    Val.asVec (m := MG H) a = LLVM2Lean.IR.liftExcept (Val.asVec (m := Except Outcome) a) := by
  cases a <;> rfl

private theorem run_MG_v {H : Type} [HeapView H] {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    op.run (m := MG H) fl a b = LLVM2Lean.IR.liftExcept (op.run (m := Except Outcome) fl a b) := by
  simp only [IBinOp.run]; split <;> rfl

private theorem runLanes_MG_v {H : Type} [HeapView H] {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    op.runLanes (m := MG H) fl a b = LLVM2Lean.IR.liftExcept (op.runLanes (m := Except Outcome) fl a b) := by
  simp only [IBinOp.runLanes]; split <;> rfl

private theorem asIntLanes_MG_v {H : Type} [HeapView H] (w : Nat) (a : Val) :
    Val.asIntLanes (m := MG H) w a = LLVM2Lean.IR.liftExcept (Val.asIntLanes (m := Except Outcome) w a) := by
  cases a <;> simp only [Val.asIntLanes, mapM_asInt_MG_v] <;> rfl

private theorem select1_MG_v {H : Type} [HeapView H] (t : Ty) (c a b : Val) :
    Val.select1 (m := MG H) t c a b = LLVM2Lean.IR.liftExcept (Val.select1 (m := Except Outcome) t c a b) := by
  simp only [Val.select1]; rw [liftExcept_bind_v, asInt_MG_v]; congr 1

private theorem mapM_lift_v {H : Type} [HeapView H] {α β : Type} (f : α → MG H β) (g : α → Except Outcome β)
    (hf : ∀ a, f a = LLVM2Lean.IR.liftExcept (g a)) (l : List α) :
    l.mapM f = LLVM2Lean.IR.liftExcept (l.mapM g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    rw [liftExcept_bind_v, hf, ih]; congr 1; funext y
    rw [liftExcept_bind_v]; congr 1

/-- `Val.binOp` in `MG H` is `liftExcept` of `Val.binOp` in `Except Outcome`, for *all* operands
(vectors included): `binOp_MG` without its non-vector hypothesis. -/
theorem binOp_MG_all {H : Type} [HeapView H] (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Val.binOp (m := MG H) op fl w a b = liftExcept (Val.binOp (m := Except Outcome) op fl w a b) := by
  have hs : ∀ (a b : Val), (Val.binOp (m := MG H) op fl w a b = (do return .int w (← op.run fl (← a.asInt w) (← b.asInt w)))) ∧
      (Val.binOp (m := Except Outcome) op fl w a b = (do return .int w (← op.run fl (← a.asInt w) (← b.asInt w)))) ∨
      ∃ as bs, a = .vec as ∧ b = .vec bs := by
    intro a b
    cases a <;> cases b <;> first | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl ⟨rfl, rfl⟩
  rcases hs a b with ⟨h1, h2⟩ | ⟨as, bs, rfl, rfl⟩
  · rw [h1, h2, liftExcept_bind_v, asInt_MG_v]
    congr 1; funext x
    rw [liftExcept_bind_v, asInt_MG_v]; congr 1; funext y
    rw [liftExcept_bind_v, run_MG_v]; rfl
  · simp only [Val.binOp]
    rw [liftExcept_bind_v, asIntLanes_MG_v]; congr 1; funext xs
    rw [liftExcept_bind_v, asIntLanes_MG_v]; congr 1; funext ys
    split
    · rw [liftExcept_bind_v, runLanes_MG_v]; rfl
    · rfl

/-- `Val.icmp`, for all operands. -/
theorem icmp_MG_all {H : Type} [HeapView H] (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Val.icmp (m := MG H) p s w a b = liftExcept (Val.icmp (m := Except Outcome) p s w a b) := by
  have hs : ∀ (a b : Val), (Val.icmp (m := MG H) p s w a b = (do return .int 1 (p.eval s (← a.asInt w) (← b.asInt w)))) ∧
      (Val.icmp (m := Except Outcome) p s w a b = (do return .int 1 (p.eval s (← a.asInt w) (← b.asInt w)))) ∨
      ∃ as bs, a = .vec as ∧ b = .vec bs := by
    intro a b
    cases a <;> cases b <;> first | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl ⟨rfl, rfl⟩
  rcases hs a b with ⟨h1, h2⟩ | ⟨as, bs, rfl, rfl⟩
  · rw [h1, h2, liftExcept_bind_v, asInt_MG_v]
    congr 1; funext x
    rw [liftExcept_bind_v, asInt_MG_v]; congr 1
  · simp only [Val.icmp]
    rw [liftExcept_bind_v, asIntLanes_MG_v]; congr 1; funext xs
    rw [liftExcept_bind_v, asIntLanes_MG_v]; congr 1; funext ys
    split <;> rfl

/-- `Val.cast`, for all operands. -/
theorem cast_MG_all {H : Type} [HeapView H] (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Val.cast (m := MG H) op fl w v a = liftExcept (Val.cast (m := Except Outcome) op fl w v a) := by
  cases a with
  | vec as =>
    simp only [Val.cast]
    rw [liftExcept_bind_v, asIntLanes_MG_v]; congr 1
  | _ =>
    simp only [Val.cast]
    rw [liftExcept_bind_v, asInt_MG_v]; congr 1

/-- `Val.select`, for all operands. -/
theorem select_MG_all {H : Type} [HeapView H] (t : Ty) (c a b : Val) :
    Val.select (m := MG H) t c a b = liftExcept (Val.select (m := Except Outcome) t c a b) := by
  cases c with
  | vec cs =>
    simp only [Val.select]
    rw [liftExcept_bind_v, asVec_MG_v]; congr 1; funext as
    rw [liftExcept_bind_v, asVec_MG_v]; congr 1; funext bs
    split
    · rw [mapM_lift_v _ _ (fun _ => select1_MG_v _ _ _ _)]
      show _ = LLVM2Lean.IR.liftExcept ((cs.zip (as.zip bs)).mapM _ >>= fun x => pure (Val.vec x))
      rw [liftExcept_bind_v]; rfl
    · rfl
  | _ => simp only [Val.select]; exact select1_MG_v _ _ _ _

/-- `icmpVal` at a vector-of-integer type is `Val.icmp`. -/
theorem icmpVal_vec {H : Type} [LHeap H] [Who] (p : ICmpPred) (s : Bool) (k w : Nat) (a b : Val) :
    icmpVal (H := H) p s (.vec k (.int w)) a b = Val.icmp p s w a b := rfl

/-- `castVal` of `trunc`/`zext`/`sext` at vector-of-integer types is `Val.cast`. -/
theorem castVal_vec {H : Type} [LHeap H] [Who] (op : ConvOp) (k k' w v : Nat) (x : Val) :
    castVal (H := H) op.lop op.lflags (.vec k (.int w)) (.vec k' (.int v)) x
      = Val.cast op.lop op.lflags w v x := by
  cases op <;> rfl

end LiftMG

/-! ## Non-vacuity, on corpus programs, and mutations -/

section Examples
open Vellvm.Numeric.Integers (repr)

/-- Vellvm's `<4 x i32>` of the given lanes. -/
def vI32 (xs : List Int) : dvalue := .DVALUE_Array true (xs.map fun x => .DVALUE_Base (.DVALUE_I 32 (repr 32 (Z.ofInt x))))
/-- LLVM2Lean's. -/
def lI32 (xs : List Int) : Val := .vec (xs.map fun x => .int 32 (.val (BitVec.ofInt 32 x)))

/-- `tests/ll/vector-poison.ll` `@build_vector_from_poison`: `add <4 x i32> <1,2,3,4>, <10,20,30,40>`. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (.Add false false) (vecI 4 32) (vI32 [1, 2, 3, 4]) (vI32 [10, 20, 30, 40]))
    (Val.binOp (m := Except Outcome) .add {} 32 (lI32 [1, 2, 3, 4]) (lI32 [10, 20, 30, 40])) := by
  decide +kernel

/-- `@add_poison_constant_lane`: `add <4 x i32> <1,2,3,4>, poison` is all poison (Vellvm's one
`DVALUE_Poison`, LLVM2Lean's vector of poisons). -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (.Add false false) (vecI 4 32) (vI32 [1, 2, 3, 4]) (.DVALUE_Base .DVALUE_Poison))
    (Val.binOp (m := Except Outcome) .add {} 32 (lI32 [1, 2, 3, 4]) (Val.poisonOf (.vec 4 (.int 32)))) := by
  decide +kernel

/-- Mutation: LLVM2Lean's second operand with its lanes reversed: not related. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (.Add false false) (vecI 4 32) (vI32 [1, 2, 3, 4]) (vI32 [10, 20, 30, 40]))
    (Val.binOp (m := Except Outcome) .add {} 32 (lI32 [1, 2, 3, 4]) (lI32 [40, 30, 20, 10])) := by
  decide +kernel

/-- `@add_partial_poison_defined_lane`: `add <4 x i32> <1, poison, 3, 4>, <10,20,30,40>`: one poison
lane, the others defined; not the scalar poison. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (.Add false false) (vecI 4 32)
      (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 32 (repr 32 1)), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I 32 (repr 32 3)), .DVALUE_Base (.DVALUE_I 32 (repr 32 4))])
      (vI32 [10, 20, 30, 40]))
    (Val.binOp (m := Except Outcome) .add {} 32
      (.vec [.int 32 (.val 1), .int 32 .poison, .int 32 (.val 3), .int 32 (.val 4)])
      (lI32 [10, 20, 30, 40])) := by
  decide +kernel
/-- Mutation: LLVM2Lean's result all poison instead (its first operand the vector of poisons). -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (.Add false false) (vecI 4 32)
      (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 32 (repr 32 1)), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I 32 (repr 32 3)), .DVALUE_Base (.DVALUE_I 32 (repr 32 4))])
      (vI32 [10, 20, 30, 40]))
    (Val.binOp (m := Except Outcome) .add {} 32 (Val.poisonOf (.vec 4 (.int 32)))
      (lI32 [10, 20, 30, 40])) := by
  decide +kernel

/-- `udiv <2 x i32> <1, 2>, <1, 0>`: UB on both sides (lane 1). -/
example : ResultRel.Strict PtrMap.empty (vecI 2 32)
    (eval_iop (.UDiv false) (vecI 2 32) (vI32 [1, 2]) (vI32 [1, 0]))
    (Val.binOp (m := Except Outcome) .udiv {} 32 (lI32 [1, 2]) (lI32 [1, 0])) := by
  decide +kernel

/-- Mutation: LLVM2Lean's divisor without the zero lane: a value, not UB. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 2 32)
    (eval_iop (.UDiv false) (vecI 2 32) (vI32 [1, 2]) (vI32 [1, 0]))
    (Val.binOp (m := Except Outcome) .udiv {} 32 (lI32 [1, 2]) (lI32 [1, 1])) := by
  decide +kernel

/-- `tests/ll/vector_conv.ll` `@trunc_i16_to_i8(<i16 264, i16 263>)` = `<i8 8, i8 7>`. -/
example : ResultRel.Strict PtrMap.empty (vecI 2 8)
    (convert_pure (.Trunc false false) (vecI 2 16)
      (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 16 (repr 16 264)), .DVALUE_Base (.DVALUE_I 16 (repr 16 263))])
      (vecI 2 8))
    (Val.cast (m := Except Outcome) .trunc {} 16 8 (.vec [.int 16 (.val 264), .int 16 (.val 263)])) := by
  decide +kernel

/-- `icmp slt <4 x i32> <-6,-5,0,3>, splat -5` (as `corpus/stage2/ll/ub_signed_overflow.O2.ll:16`). -/
example : ResultRel.Strict PtrMap.empty (vecI 4 1)
    (eval_icmp false .Slt (vecI 4 32) (vI32 [-6, -5, 0, 3]) (vI32 [-5, -5, -5, -5]))
    (Val.icmp (m := Except Outcome) .slt false 32 (lI32 [-6, -5, 0, 3]) (lI32 [-5, -5, -5, -5])) := by
  decide +kernel

/-- Mutation: `sgt` on LLVM2Lean's side. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 1)
    (eval_icmp false .Slt (vecI 4 32) (vI32 [-6, -5, 0, 3]) (vI32 [-5, -5, -5, -5]))
    (Val.icmp (m := Except Outcome) .sgt false 32 (lI32 [-6, -5, 0, 3]) (lI32 [-5, -5, -5, -5])) := by
  decide +kernel
/-- Mutation: LLVM2Lean's lane 1 `264` instead of `263`: its result `<8, 8>`, not `<8, 7>`. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 2 8)
    (convert_pure (.Trunc false false) (vecI 2 16)
      (.DVALUE_Array true [.DVALUE_Base (.DVALUE_I 16 (repr 16 264)), .DVALUE_Base (.DVALUE_I 16 (repr 16 263))])
      (vecI 2 8))
    (Val.cast (m := Except Outcome) .trunc {} 16 8 (.vec [.int 16 (.val 264), .int 16 (.val 264)])) := by
  decide +kernel

/-- Vellvm's `<n x i1>` condition: `some b` a defined lane, `none` a poison lane. -/
def vC (xs : List (Option Bool)) : dvalue := .DVALUE_Array true (xs.map fun
  | some b => .DVALUE_Base (.DVALUE_I 1 (repr 1 (if b then 1 else 0)))
  | none => .DVALUE_Base .DVALUE_Poison)
/-- LLVM2Lean's. -/
def lC (xs : List (Option Bool)) : Val := .vec (xs.map fun
  | some b => .int 1 (.val (if b then 1 else 0))
  | none => .int 1 .poison)

/-- `tests/ll/vector-poison.ll` `@select_poison_condition_lane`: `select <4 x i1> <true, poison, false,
true>, <1,2,3,4>, <10,20,30,40>` = `<1, poison, 30, 4>` on both sides. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_select (vC [some true, none, some false, some true]) (vecI 4 32)
      (vI32 [1, 2, 3, 4]) (vI32 [10, 20, 30, 40]))
    (Val.select (m := Except Outcome) (.vec 4 (.int 32)) (lC [some true, none, some false, some true])
      (lI32 [1, 2, 3, 4]) (lI32 [10, 20, 30, 40])) := by
  decide +kernel
/-- Mutation: LLVM2Lean's arms swapped. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_select (vC [some true, none, some false, some true]) (vecI 4 32)
      (vI32 [1, 2, 3, 4]) (vI32 [10, 20, 30, 40]))
    (Val.select (m := Except Outcome) (.vec 4 (.int 32)) (lC [some true, none, some false, some true])
      (lI32 [10, 20, 30, 40]) (lI32 [1, 2, 3, 4])) := by
  decide +kernel
/-- Mutation: LLVM2Lean's condition lane 1 `true` instead of poison: its lane 1 is `2`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_select (vC [some true, none, some false, some true]) (vecI 4 32)
      (vI32 [1, 2, 3, 4]) (vI32 [10, 20, 30, 40]))
    (Val.select (m := Except Outcome) (.vec 4 (.int 32)) (lC [some true, some true, some false, some true])
      (lI32 [1, 2, 3, 4]) (lI32 [10, 20, 30, 40])) := by
  decide +kernel
/-- `@select_unchosen_poison_operand`: `select <4 x i1> <false, false, true, false>, poison,
<10,20,30,40>` = `<10, 20, poison, 40>`; Vellvm's first arm is the scalar poison. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_select (vC [some false, some false, some true, some false]) (vecI 4 32)
      (.DVALUE_Base .DVALUE_Poison) (vI32 [10, 20, 30, 40]))
    (Val.select (m := Except Outcome) (.vec 4 (.int 32))
      (lC [some false, some false, some true, some false])
      (Val.poisonOf (.vec 4 (.int 32))) (lI32 [10, 20, 30, 40])) := by
  decide +kernel
/-- Mutation: LLVM2Lean's condition lane 2 `false`: its lane 2 is `30`, not poison. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_select (vC [some false, some false, some true, some false]) (vecI 4 32)
      (.DVALUE_Base .DVALUE_Poison) (vI32 [10, 20, 30, 40]))
    (Val.select (m := Except Outcome) (.vec 4 (.int 32))
      (lC [some false, some false, some false, some false])
      (Val.poisonOf (.vec 4 (.int 32))) (lI32 [10, 20, 30, 40])) := by
  decide +kernel
/-- `select_agree_vec` instantiated on `@select_poison_condition_lane`, its hypotheses discharged. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_select (vC [some true, none, some false, some true]) (vecI 4 32)
      (vI32 [1, 2, 3, 4]) (vI32 [10, 20, 30, 40]))
    (Val.select (m := Except Outcome) (.vec 4 (.int 32)) (lC [some true, none, some false, some true])
      (lI32 [1, 2, 3, 4]) (lI32 [10, 20, 30, 40])) :=
  select_agree_vec PtrMap.empty 4 _ (.int 32) (by decide +kernel) (by decide +kernel) _ _ _ _ _ _
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `tests/llvm-arith/i1/vector-ops.ll` `@v_xor_tt`: `xor <4 x i1> <0,0,1,1>, <0,1,0,1>`, through
`bitwise_agree_vec`, its hypotheses discharged. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 1)
    (eval_iop (BitOp.vop .xor false) (vecI 4 1) (vC [some false, some false, some true, some true])
      (vC [some false, some true, some false, some true]))
    (Val.binOp (m := Except Outcome) (BitOp.lop .xor) (bitFlags false) (1 : positive).toNat
      (lC [some false, some false, some true, some true]) (lC [some false, some true, some false, some true])) :=
  bitwise_agree_vec PtrMap.empty .xor false 1 4 _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- `or disjoint <4 x i32> <3, 2, 3, 4>, <2, 4, 8, 8>`, through `bitwise_agree_vec`: lane 0
(`3 | 2`) overlaps, so it is poison on both sides; lanes 1 to 3 are disjoint and defined. -/
example : ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (BitOp.vop .or true) (vecI 4 32) (vI32 [3, 2, 3, 4]) (vI32 [2, 4, 8, 8]))
    (Val.binOp (m := Except Outcome) (BitOp.lop .or) (bitFlags true) 32 (lI32 [3, 2, 3, 4]) (lI32 [2, 4, 8, 8])) :=
  bitwise_agree_vec PtrMap.empty .or true 32 4 _ _ _ _ (by decide +kernel) (by decide +kernel)

/-- Mutation: LLVM2Lean's `or` without `disjoint` (lane 0 `3|2` = 3, not poison): not related. -/
example : ¬ ResultRel.Strict PtrMap.empty (vecI 4 32)
    (eval_iop (BitOp.vop .or true) (vecI 4 32) (vI32 [3, 2, 3, 4]) (vI32 [2, 4, 8, 8]))
    (Val.binOp (m := Except Outcome) (BitOp.lop .or) (bitFlags false) 32 (lI32 [3, 2, 3, 4]) (lI32 [2, 4, 8, 8])) := by
  decide +kernel

end Examples

end Equiv.Ops
