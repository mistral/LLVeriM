import Vellvm.Numeric.Integers
import Corelib.Floats.SpecFloat

/-!
# Bridge: Rocq's binary numbers against Lean's `Nat` and `Int`

Vellvm computes with Rocq's binary numbers `positive`, `N` and `Z` (`Corelib/Numbers/BinNums.lean`,
root-level names, ported literally). LLVM2Lean computes with Lean's `Nat`, `Int` and `BitVec`.

This file relates the two:

* the relations `PosRel`, `NRel`, `ZRel` (a binary number denotes a Lean number), defined through
  the port's own bridges `positive.toNat`, `N.toNat`, `Z.toInt`;
* decidable checkers `posCheck`, `nCheck`, `zCheck`, with soundness (`*_sound`) and completeness;
* the bijections (`Z.toInt` / `Z.ofInt`, …);
* homomorphism lemmas for the operations Vellvm's `Integers` uses (`*_toInt`, `*_toNat`).

The kernel evaluates binary numbers of 64 bits and more poorly: reason with these lemmas on
`Int`/`Nat` (`omega`, `simp`) instead of evaluating.

Names: `Z`, `N`, `positive` are Rocq's; `Int`, `Nat` are Lean's. No broad `open`.
-/

namespace Equiv.Bridge.Num

/-- Rocq's `comparison` of a Lean `Ordering`. -/
def cmpOfOrdering : Ordering → comparison
  | .lt => .Lt
  | .eq => .Eq
  | .gt => .Gt

/-! ## Relations and checkers -/

/-- A binary positive number denotes a natural number. -/
def PosRel (p : positive) (n : Nat) : Prop := p.toNat = n

/-- A binary natural number denotes a natural number. -/
def NRel (x : N) (n : Nat) : Prop := x.toNat = n

/-- A binary integer denotes an integer. -/
def ZRel (z : Z) (i : Int) : Prop := z.toInt = i

/-- Checker of `PosRel`. -/
def posCheck (p : positive) (n : Nat) : Bool := p.toNat == n
/-- Checker of `NRel`. -/
def nCheck (x : N) (n : Nat) : Bool := x.toNat == n
/-- Checker of `ZRel`. -/
def zCheck (z : Z) (i : Int) : Bool := z.toInt == i

theorem posCheck_sound {p : positive} {n : Nat} (h : posCheck p n = true) : PosRel p n := by
  simpa [posCheck, PosRel] using h
theorem nCheck_sound {x : N} {n : Nat} (h : nCheck x n = true) : NRel x n := by
  simpa [nCheck, NRel] using h
theorem zCheck_sound {z : Z} {i : Int} (h : zCheck z i = true) : ZRel z i := by
  simpa [zCheck, ZRel] using h

theorem posCheck_iff (p : positive) (n : Nat) : posCheck p n = true ↔ PosRel p n := by
  simp [posCheck, PosRel]
theorem nCheck_iff (x : N) (n : Nat) : nCheck x n = true ↔ NRel x n := by
  simp [nCheck, NRel]
theorem zCheck_iff (z : Z) (i : Int) : zCheck z i = true ↔ ZRel z i := by
  simp [zCheck, ZRel]

instance (p : positive) (n : Nat) : Decidable (PosRel p n) := inferInstanceAs (Decidable (_ = _))
instance (x : N) (n : Nat) : Decidable (NRel x n) := inferInstanceAs (Decidable (_ = _))
instance (z : Z) (i : Int) : Decidable (ZRel z i) := inferInstanceAs (Decidable (_ = _))

/-! ## The relations are functional and bijective -/

theorem PosRel.functional {p : positive} {m n : Nat} (h₁ : PosRel p m) (h₂ : PosRel p n) :
    m = n := h₁.symm.trans h₂
theorem PosRel.injective {p q : positive} {n : Nat} (h₁ : PosRel p n) (h₂ : PosRel q n) :
    p = q := Pos.toNat_inj (h₁.trans h₂.symm)
theorem PosRel.pos {p : positive} {n : Nat} (h : PosRel p n) : 0 < n := h ▸ Pos.toNat_pos p
theorem PosRel.ofNat {n : Nat} (h : 0 < n) : PosRel (positive.ofNat n) n :=
  positive.toNat_ofNat n h

/-- `N.toNat` is a bijection with inverse `N.ofNat`. -/
theorem N_toNat_ofNat (n : Nat) : (N.ofNat n).toNat = n := by
  unfold N.ofNat
  split
  · subst_vars; rfl
  · exact positive.toNat_ofNat n (by omega)
theorem N_toNat_inj {x y : N} (h : x.toNat = y.toNat) : x = y := by
  cases x <;> cases y <;> simp only [N.toNat] at h
  · rfl
  · have := Pos.toNat_pos ‹positive›; omega
  · have := Pos.toNat_pos ‹positive›; omega
  · rw [Pos.toNat_inj h]
theorem N_ofNat_toNat (x : N) : N.ofNat x.toNat = x := N_toNat_inj (N_toNat_ofNat _)

theorem NRel.functional {x : N} {m n : Nat} (h₁ : NRel x m) (h₂ : NRel x n) : m = n :=
  h₁.symm.trans h₂
theorem NRel.injective {x y : N} {n : Nat} (h₁ : NRel x n) (h₂ : NRel y n) : x = y :=
  N_toNat_inj (h₁.trans h₂.symm)
theorem NRel.ofNat (n : Nat) : NRel (N.ofNat n) n := N_toNat_ofNat n

theorem ZRel.functional {z : Z} {i j : Int} (h₁ : ZRel z i) (h₂ : ZRel z j) : i = j :=
  h₁.symm.trans h₂
theorem ZRel.injective {z w : Z} {i : Int} (h₁ : ZRel z i) (h₂ : ZRel w i) : z = w :=
  Z.toInt_inj (h₁.trans h₂.symm)
theorem ZRel.ofInt (i : Int) : ZRel (Z.ofInt i) i := Z.toInt_ofInt i

/-- `Z.toInt` is a bijection with inverse `Z.ofInt`. -/
theorem Z_ofInt_toInt (z : Z) : Z.ofInt z.toInt = z := Z.toInt_inj (Z.toInt_ofInt _)
theorem Z_toInt_inj {z w : Z} (h : z.toInt = w.toInt) : z = w := Z.toInt_inj h

/-- `positive.toNat` is a bijection onto the positive naturals, with inverse `positive.ofNat`. -/
theorem pos_ofNat_toNat (p : positive) : positive.ofNat p.toNat = p :=
  Pos.toNat_inj (positive.toNat_ofNat _ (Pos.toNat_pos p))

/-! ## Conversions of the port -/

theorem Pos_to_nat_eq (p : positive) : Pos.to_nat p = p.toNat :=
  Vellvm.Numeric.Integers.to_nat_toNat p
theorem Pos_of_succ_nat_toNat (n : Nat) : (Pos.of_succ_nat n).toNat = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Pos.of_succ_nat, Pos.toNat_succ, ih]
theorem N_to_nat_eq (x : N) : N.to_nat x = x.toNat := by
  cases x <;> simp [N.to_nat, N.toNat, Pos_to_nat_eq]
theorem N_of_nat_eq (n : Nat) : N.of_nat n = N.ofNat n := by
  apply N_toNat_inj
  rw [N_toNat_ofNat]
  cases n with
  | zero => rfl
  | succ n => simp [N.of_nat, N.toNat, Pos_of_succ_nat_toNat]
theorem Z_to_nat_toNat (z : Z) : Z.to_nat z = z.toInt.toNat := by
  cases z <;> simp [Z.to_nat, Pos_to_nat_eq]
theorem Z_of_nat_toInt (n : Nat) : (Z.of_nat n).toInt = n := by
  cases n with
  | zero => rfl
  | succ n => simp [Z.of_nat, Pos_of_succ_nat_toNat]
theorem Z_of_N_toInt (x : N) : (Z.of_N x).toInt = x.toNat := Z.toInt_of_N x
theorem Z_to_N_toNat (z : Z) : (Z.to_N z).toNat = z.toInt.toNat := by
  cases z <;> simp [Z.to_N, N.toNat]
theorem Z_abs_toInt (z : Z) : (Z.abs z).toInt = (z.toInt.natAbs : Int) := by
  cases z <;> simp [Z.abs]

/-! ## Homomorphisms on `positive` -/

theorem pos_add_toNat (p q : positive) : (Pos.add p q).toNat = p.toNat + q.toNat :=
  Pos.toNat_add p q
theorem pos_mul_toNat (p q : positive) : (Pos.mul p q).toNat = p.toNat * q.toNat :=
  Pos.toNat_mul p q
theorem pos_succ_toNat (p : positive) : (Pos.succ p).toNat = p.toNat + 1 := Pos.toNat_succ p
theorem pos_pred_N_toNat (p : positive) : (Pos.pred_N p).toNat = p.toNat - 1 := by
  cases p with
  | xI p => simp [Pos.pred_N, N.toNat]
  | xO p => simp [Pos.pred_N, N.toNat, Pos.toNat_pred_double]
  | xH => rfl
theorem pos_div2_toNat (p : positive) (h : p ≠ xH) : (Pos.div2 p).toNat = p.toNat / 2 := by
  cases p with
  | xI p => simp [Pos.div2]; omega
  | xO p => simp [Pos.div2]
  | xH => exact absurd rfl h

/-- A Rocq comparison determined by the three `iff` characterisations is `cmpOfOrdering` of
Lean's comparison. -/
private theorem cmp_of_iffs {α : Type} [Ord α] [LT α] (a b : α) (c : comparison)
    (hlt : c = .Lt ↔ a < b) (hgt : c = .Gt ↔ b < a) (heq : c = .Eq ↔ a = b)
    (olt : compare a b = .lt ↔ a < b) (ogt : compare a b = .gt ↔ b < a)
    (oeq : compare a b = .eq ↔ a = b) : c = cmpOfOrdering (compare a b) := by
  cases h : compare a b
  · exact hlt.2 (olt.1 h)
  · exact heq.2 (oeq.1 h)
  · exact hgt.2 (ogt.1 h)

theorem pos_compare_toNat (p q : positive) :
    Pos.compare p q = cmpOfOrdering (Ord.compare p.toNat q.toNat) :=
  cmp_of_iffs _ _ _ (Pos.compare_lt_iff_toNat p q) (Pos.compare_gt_iff_toNat p q)
    (Pos.compare_eq_iff_toNat p q) Nat.compare_eq_lt Nat.compare_eq_gt Nat.compare_eq_eq
theorem pos_eqb_toNat (p q : positive) : Pos.eqb p q = (p.toNat == q.toNat) := by
  apply Bool.eq_iff_iff.2
  rw [Pos.eqb_eq, beq_iff_eq]
  exact ⟨fun h => h ▸ rfl, Pos.toNat_inj⟩

/-! Bits of `2 * x` and `2 * x + 1`. -/
private theorem tb_even_zero (x : Nat) : (2 * x).testBit 0 = false := by
  simp [Nat.testBit_zero]
private theorem tb_odd_zero (x : Nat) : (2 * x + 1).testBit 0 = true := by
  simp [Nat.testBit_zero]
private theorem tb_even_succ (x i : Nat) : (2 * x).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit_succ]; congr 1; omega
private theorem tb_odd_succ (x i : Nat) : (2 * x + 1).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit_succ]; congr 1; omega
private theorem tb_one_zero : (1 : Nat).testBit 0 = true := by decide
private theorem tb_one_succ (i : Nat) : (1 : Nat).testBit (i + 1) = false := by
  rw [Nat.testBit_succ]; simp

private theorem N_toNat_N0 : N0.toNat = 0 := rfl
private theorem N_toNat_Npos (p : positive) : (Npos p).toNat = p.toNat := rfl

private theorem Ndouble_toNat (x : N) : (Pos.Ndouble x).toNat = 2 * x.toNat := by
  cases x <;> simp [Pos.Ndouble, N.toNat]
private theorem Nsucc_double_toNat (x : N) : (Pos.Nsucc_double x).toNat = 2 * x.toNat + 1 := by
  cases x <;> simp [Pos.Nsucc_double, N.toNat]

/-- Close a bitwise identity on `Nat` by comparing bits. -/
local macro "bits" : tactic => `(tactic| (
  apply Nat.eq_of_testBit_eq; intro i; cases i <;>
    simp [tb_even_zero, tb_odd_zero, tb_even_succ, tb_odd_succ, tb_one_zero, tb_one_succ,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]))

theorem pos_lor_toNat (p q : positive) : (Pos.lor p q).toNat = p.toNat ||| q.toNat := by
  induction p generalizing q with
  | xI p ih =>
    cases q <;> simp only [Pos.lor, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH, ih] <;> bits
  | xO p ih =>
    cases q <;> simp only [Pos.lor, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH, ih] <;> bits
  | xH => cases q <;> simp only [Pos.lor, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH] <;> bits
set_option linter.unusedSimpArgs false in
theorem pos_land_toNat (p q : positive) : (Pos.land p q).toNat = p.toNat &&& q.toNat := by
  induction p generalizing q with
  | xI p ih =>
    cases q <;> simp only [Pos.land] <;>
      simp only [Ndouble_toNat, Nsucc_double_toNat, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH,
        N_toNat_N0, N_toNat_Npos, ih] <;> bits
  | xO p ih =>
    cases q <;> simp only [Pos.land] <;>
      simp only [Ndouble_toNat, Nsucc_double_toNat, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH,
        N_toNat_N0, N_toNat_Npos, ih] <;> bits
  | xH =>
    cases q <;> simp only [Pos.land, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH, N.toNat] <;> bits
set_option linter.unusedSimpArgs false in
theorem pos_lxor_toNat (p q : positive) : (Pos.lxor p q).toNat = p.toNat ^^^ q.toNat := by
  induction p generalizing q with
  | xI p ih =>
    cases q <;> simp only [Pos.lxor] <;>
      simp only [Ndouble_toNat, Nsucc_double_toNat, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH,
        N_toNat_N0, N_toNat_Npos, ih] <;> bits
  | xO p ih =>
    cases q <;> simp only [Pos.lxor] <;>
      simp only [Ndouble_toNat, Nsucc_double_toNat, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH,
        N_toNat_N0, N_toNat_Npos, ih] <;> bits
  | xH =>
    cases q <;> simp only [Pos.lxor, Pos.toNat_xI, Pos.toNat_xO, Pos.toNat_xH, N.toNat] <;> bits
theorem pos_testbit_toNat (p : positive) (n : N) :
    Pos.testbit p n = p.toNat.testBit n.toNat := by
  induction p generalizing n with
  | xI p ih =>
    cases n with
    | N0 => simp [Pos.testbit, N.toNat]
    | Npos n =>
      have := Pos.toNat_pos n
      simp only [Pos.testbit, ih, pos_pred_N_toNat, N_toNat_Npos, Pos.toNat_xI]
      obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk, tb_odd_succ]; rfl
  | xO p ih =>
    cases n with
    | N0 => simp [Pos.testbit, N.toNat]
    | Npos n =>
      have := Pos.toNat_pos n
      simp only [Pos.testbit, ih, pos_pred_N_toNat, N_toNat_Npos, Pos.toNat_xO]
      obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk, tb_even_succ]; rfl
  | xH =>
    cases n with
    | N0 => rfl
    | Npos n =>
      have := Pos.toNat_pos n
      simp only [Pos.testbit, N_toNat_Npos, Pos.toNat_xH]
      obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
      rw [hk, tb_one_succ]
theorem pos_iter_xO_toNat (p n : positive) :
    (Pos.iter xO p n).toNat = p.toNat * 2 ^ n.toNat := SpecFloat.Aux.iter_xO_toNat n p

/-! ## Homomorphisms on `N` -/

theorem N_add_toNat (x y : N) : (N.add x y).toNat = x.toNat + y.toNat := by
  cases x <;> cases y <;> simp [N.add, N.toNat, Pos.toNat_add]
theorem N_sub_toNat (x y : N) : (N.sub x y).toNat = x.toNat - y.toNat := by
  cases x with
  | N0 => simp [N.sub, N.toNat]
  | Npos p =>
    cases y with
    | N0 => simp [N.sub, N.toNat]
    | Npos q =>
      have h := (SpecFloat.Aux.sub_mask_spec p q).1
      simp only [N.sub, N_toNat_Npos]
      revert h
      cases Pos.sub_mask p q <;> simp [SpecFloat.Aux.maskSpec, N.toNat] <;> omega
theorem N_mul_toNat (x y : N) : (N.mul x y).toNat = x.toNat * y.toNat := by
  cases x <;> cases y <;> simp [N.mul, N.toNat, Pos.toNat_mul]
theorem N_succ_toNat (x : N) : (N.succ x).toNat = x.toNat + 1 := by
  cases x <;> simp [N.succ, N.toNat, Pos.toNat_succ]
theorem N_pred_toNat (x : N) : (N.pred x).toNat = x.toNat - 1 := by
  cases x
  · rfl
  · exact pos_pred_N_toNat _
theorem N_double_toNat (x : N) : (N.double x).toNat = 2 * x.toNat := by
  cases x <;> simp [N.double, N.toNat]
theorem N_succ_double_toNat (x : N) : (N.succ_double x).toNat = 2 * x.toNat + 1 := by
  cases x <;> simp [N.succ_double, N.toNat]

private theorem N_compare_lt (x y : N) : N.compare x y = .Lt ↔ x.toNat < y.toNat := by
  cases x <;> cases y <;> simp [N.compare, N.toNat, Pos.compare_lt_iff_toNat] <;>
    have := Pos.toNat_pos ‹positive› <;> omega
private theorem N_compare_gt (x y : N) : N.compare x y = .Gt ↔ y.toNat < x.toNat := by
  cases x <;> cases y <;> simp [N.compare, N.toNat, Pos.compare_gt_iff_toNat] <;>
    have := Pos.toNat_pos ‹positive› <;> omega
private theorem N_compare_eq (x y : N) : N.compare x y = .Eq ↔ x.toNat = y.toNat := by
  cases x <;> cases y <;> simp [N.compare, N.toNat, Pos.compare_eq_iff_toNat] <;>
    have := Pos.toNat_pos ‹positive› <;> omega

theorem N_compare_toNat (x y : N) :
    N.compare x y = cmpOfOrdering (Ord.compare x.toNat y.toNat) :=
  cmp_of_iffs _ _ _ (N_compare_lt x y) (N_compare_gt x y) (N_compare_eq x y)
    Nat.compare_eq_lt Nat.compare_eq_gt Nat.compare_eq_eq
theorem N_eqb_toNat (x y : N) : N.eqb x y = (x.toNat == y.toNat) := by
  cases x <;> cases y <;> simp [N.eqb, N.toNat, pos_eqb_toNat] <;>
    have := Pos.toNat_pos ‹positive› <;> omega
theorem N_leb_toNat (x y : N) : N.leb x y = decide (x.toNat ≤ y.toNat) := by
  unfold N.leb
  cases h : N.compare x y
  · have := (N_compare_eq x y).1 h; simp; omega
  · have := (N_compare_lt x y).1 h; simp; omega
  · have := (N_compare_gt x y).1 h; simp; omega
theorem N_ltb_toNat (x y : N) : N.ltb x y = decide (x.toNat < y.toNat) := by
  unfold N.ltb
  cases h : N.compare x y
  · have := (N_compare_eq x y).1 h; simp; omega
  · have := (N_compare_lt x y).1 h; simp; omega
  · have := (N_compare_gt x y).1 h; simp; omega

/-- `N.pos_div_eucl a b` is the Euclidean division of `a` by `b > 0`. -/
theorem N_pos_div_eucl_spec (a : positive) (b : N) (hb : 0 < b.toNat) :
    a.toNat = (N.pos_div_eucl a b).1.toNat * b.toNat + (N.pos_div_eucl a b).2.toNat ∧
    (N.pos_div_eucl a b).2.toNat < b.toNat := by
  induction a with
  | xH =>
    cases b with
    | N0 => simp [N.toNat] at hb
    | Npos p =>
      cases p <;> simp [N.pos_div_eucl, N.toNat] <;> have := Pos.toNat_pos ‹positive› <;> omega
  | xO a ih =>
    simp only [N.pos_div_eucl]
    generalize N.pos_div_eucl a b = qr at ih
    obtain ⟨q, r⟩ := qr
    simp only at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    split
    · rename_i h; rw [N_leb_toNat] at h
      simp only [decide_eq_true_eq] at h
      simp only [N_succ_double_toNat, N_sub_toNat, N_double_toNat, Pos.toNat_xO] at h ⊢
      rw [h1, Nat.add_mul]; refine ⟨?_, by omega⟩
      rw [Nat.mul_assoc]; omega
    · rename_i h; rw [N_leb_toNat] at h
      simp only [decide_eq_true_eq] at h
      simp only [N_double_toNat, Pos.toNat_xO] at h ⊢
      rw [h1]; refine ⟨?_, by omega⟩
      rw [Nat.mul_assoc]; omega
  | xI a ih =>
    simp only [N.pos_div_eucl]
    generalize N.pos_div_eucl a b = qr at ih
    obtain ⟨q, r⟩ := qr
    simp only at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    split
    · rename_i h; rw [N_leb_toNat] at h
      simp only [decide_eq_true_eq] at h
      simp only [N_succ_double_toNat, N_sub_toNat, Pos.toNat_xI] at h ⊢
      rw [h1, Nat.add_mul]; refine ⟨?_, by omega⟩
      rw [Nat.mul_assoc]; omega
    · rename_i h; rw [N_leb_toNat] at h
      simp only [decide_eq_true_eq] at h
      simp only [N_double_toNat, N_succ_double_toNat, Pos.toNat_xI] at h ⊢
      rw [h1]; refine ⟨?_, by omega⟩
      rw [Nat.mul_assoc]; omega

theorem N_pos_div_eucl_toNat (a : positive) (b : N) (hb : 0 < b.toNat) :
    (N.pos_div_eucl a b).1.toNat = a.toNat / b.toNat ∧
    (N.pos_div_eucl a b).2.toNat = a.toNat % b.toNat := by
  obtain ⟨h1, h2⟩ := N_pos_div_eucl_spec a b hb
  have := (Nat.div_mod_unique (a := a.toNat) (d := (N.pos_div_eucl a b).1.toNat)
    (c := (N.pos_div_eucl a b).2.toNat) hb).2 ⟨(by rw [h1, Nat.mul_comm]; omega), h2⟩
  exact ⟨this.1.symm, this.2.symm⟩

theorem N_div_toNat (x y : N) : (N.div x y).toNat = x.toNat / y.toNat := by
  cases x with
  | N0 => simp [N.div, N.div_eucl, N.toNat]
  | Npos a =>
    cases y with
    | N0 => simp [N.div, N.div_eucl, N.toNat]
    | Npos b =>
      exact (N_pos_div_eucl_toNat a (Npos b) (Pos.toNat_pos b)).1
theorem N_modulo_toNat (x y : N) : (N.modulo x y).toNat = x.toNat % y.toNat := by
  cases x with
  | N0 => simp [N.modulo, N.div_eucl, N.toNat]
  | Npos a =>
    cases y with
    | N0 => simp [N.modulo, N.div_eucl, N.toNat]
    | Npos b =>
      exact (N_pos_div_eucl_toNat a (Npos b) (Pos.toNat_pos b)).2
theorem N_lor_toNat (x y : N) : (N.lor x y).toNat = x.toNat ||| y.toNat := by
  cases x <;> cases y <;> simp [N.lor, N.toNat, pos_lor_toNat]
theorem N_land_toNat (x y : N) : (N.land x y).toNat = x.toNat &&& y.toNat := by
  cases x <;> cases y <;> simp [N.land, N_toNat_N0, N_toNat_Npos, pos_land_toNat]
theorem N_lxor_toNat (x y : N) : (N.lxor x y).toNat = x.toNat ^^^ y.toNat := by
  cases x <;> cases y <;> simp [N.lxor, N_toNat_N0, N_toNat_Npos, pos_lxor_toNat]
theorem N_testbit_toNat (x n : N) : N.testbit x n = x.toNat.testBit n.toNat := by
  cases x <;> simp [N.testbit, N.toNat, pos_testbit_toNat]

/-! ## Homomorphisms on `Z`

Rocq's `Z.div`/`Z.modulo` round toward `-∞` (Lean's `Int.fdiv`/`Int.fmod`), `Z.quot`/`Z.rem`
toward zero (`Int.tdiv`/`Int.tmod`); all four agree with Lean's on a zero divisor. Lean's core has
no bitwise `and`/`or`/`xor` on `Int`: they are stated on non-negative arguments, through `Nat`,
which is how `Integers` uses them (on `unsigned` values). -/

theorem Z_add_toInt (x y : Z) : (Z.add x y).toInt = x.toInt + y.toInt := Z.toInt_add x y
theorem Z_sub_toInt (x y : Z) : (Z.sub x y).toInt = x.toInt - y.toInt := Z.toInt_sub x y
theorem Z_mul_toInt (x y : Z) : (Z.mul x y).toInt = x.toInt * y.toInt := Z.toInt_mul x y
theorem Z_opp_toInt (x : Z) : (Z.opp x).toInt = -x.toInt := Z.toInt_opp x
theorem Z_succ_toInt (x : Z) : (Z.succ x).toInt = x.toInt + 1 := by
  simp [Z.succ, Z.toInt_add]
theorem Z_pred_toInt (x : Z) : (Z.pred x).toInt = x.toInt - 1 := by
  simp [Z.pred, Z.toInt_add]; omega
theorem Z_double_toInt (x : Z) : (Z.double x).toInt = 2 * x.toInt := Z.toInt_double x
theorem Z_succ_double_toInt (x : Z) : (Z.succ_double x).toInt = 2 * x.toInt + 1 :=
  Z.toInt_succ_double x
theorem Z_div2_toInt (x : Z) : (Z.div2 x).toInt = x.toInt / 2 := SpecFloat.Aux.toInt_div2 x
theorem Z_odd_toInt (x : Z) : Z.odd x = (x.toInt % 2 == 1) := by
  rcases x with _ | p | p
  · rfl
  all_goals cases p <;> simp [Z.odd] <;> omega
theorem Z_even_toInt (x : Z) : Z.even x = (x.toInt % 2 == 0) := by
  rcases x with _ | p | p
  · rfl
  all_goals cases p <;> simp [Z.even] <;> omega

private theorem fdiv_pos_helper {a b q r : Int} (hb : 0 < b) (h : r + b * q = a) (h0 : 0 ≤ r)
    (h1 : r < b) : q = a.fdiv b ∧ r = a.fmod b := by
  have := (Int.fdiv_fmod_unique hb).2 ⟨h, h0, h1⟩
  exact ⟨this.1.symm, this.2.symm⟩
private theorem fdiv_neg_helper {a b q r : Int} (hb : b < 0) (h : r + b * q = a) (h0 : b < r)
    (h1 : r ≤ 0) : q = a.fdiv b ∧ r = a.fmod b := by
  have := (Int.fdiv_fmod_unique' hb).2 ⟨h, h0, h1⟩
  exact ⟨this.1.symm, this.2.symm⟩

/-- `Z.div_eucl` is Lean's floor division with remainder. -/
theorem Z_div_eucl_toInt (x y : Z) :
    (Z.div_eucl x y).1.toInt = x.toInt.fdiv y.toInt ∧
    (Z.div_eucl x y).2.toInt = x.toInt.fmod y.toInt := by
  rcases x with _ | a | a
  · simp [Z.div_eucl]
  all_goals rcases y with _ | b | b
  all_goals first
    | (simp [Z.div_eucl]; done)
    | skip
  all_goals
    have hb := Pos.toNat_pos b
    have hs := SpecFloat.Aux.pos_div_eucl_spec a (Zpos b) (by simp; omega)
    simp only [Z.div_eucl]
    generalize Z.pos_div_eucl a (Zpos b) = qr at hs
    obtain ⟨q, r⟩ := qr
    simp only [Z.toInt_Zpos] at hs ⊢
    obtain ⟨h1, h2, h3⟩ := hs
  · exact fdiv_pos_helper (by omega) (by rw [h1, Int.mul_comm]; omega) h2 h3
  · rcases r with _ | r | r
    · simp only [Z.toInt_opp, Z.toInt_Z0, Z.toInt_Zneg] at h1 h2 h3 ⊢
      apply fdiv_neg_helper (by omega) _ (by omega) (by omega)
      rw [h1]; grind
    · simp only [Z.toInt_opp, Z.toInt_add, Z.toInt_Zpos, Z.toInt_Zneg,
        Pos.toNat_xH] at h1 h2 h3 ⊢
      have := Pos.toNat_pos r
      apply fdiv_neg_helper (by omega) _ (by omega) (by omega)
      rw [h1]; grind
    · simp at h2; have := Pos.toNat_pos r; omega
  · rcases r with _ | r | r
    · simp only [Z.toInt_opp, Z.toInt_Z0, Z.toInt_Zneg] at h1 h2 h3 ⊢
      apply fdiv_pos_helper (by omega) _ (by omega) (by omega)
      rw [h1]; grind
    · simp only [Z.toInt_opp, Z.toInt_add, Z.toInt_sub, Z.toInt_Zpos, Z.toInt_Zneg,
        Pos.toNat_xH] at h1 h2 h3 ⊢
      have := Pos.toNat_pos r
      apply fdiv_pos_helper (by omega) _ (by omega) (by omega)
      rw [h1]; grind
    · simp at h2; have := Pos.toNat_pos r; omega
  · simp only [Z.toInt_opp, Z.toInt_Zneg] at h1 h2 h3 ⊢
    apply fdiv_neg_helper (by omega) _ (by omega) (by omega)
    rw [h1]; grind

theorem Z_div_toInt (x y : Z) : (Z.div x y).toInt = x.toInt.fdiv y.toInt :=
  (Z_div_eucl_toInt x y).1
theorem Z_modulo_toInt (x y : Z) : (Z.modulo x y).toInt = x.toInt.fmod y.toInt :=
  (Z_div_eucl_toInt x y).2

theorem Z_quotrem_toInt (x y : Z) :
    (Z.quotrem x y).1.toInt = x.toInt.tdiv y.toInt ∧
    (Z.quotrem x y).2.toInt = x.toInt.tmod y.toInt := by
  rcases x with _ | a | a
  · simp [Z.quotrem]
  all_goals rcases y with _ | b | b
  all_goals first
    | (simp [Z.quotrem]; done)
    | skip
  all_goals
    have hs := N_pos_div_eucl_toNat a (Npos b) (Pos.toNat_pos b)
    simp only [Z.quotrem]
    generalize N.pos_div_eucl a (Npos b) = qr at hs
    obtain ⟨q, r⟩ := qr
    simp only [N_toNat_Npos] at hs ⊢
    obtain ⟨h1, h2⟩ := hs
    simp only [Z.toInt_opp, Z.toInt_of_N, Z.toInt_Zpos, Z.toInt_Zneg, h1, h2, Int.neg_tdiv,
      Int.tdiv_neg, Int.neg_tmod, Int.tmod_neg, Int.neg_neg, ← Int.ofNat_tdiv, ← Int.ofNat_tmod,
      and_self]

theorem Z_quot_toInt (x y : Z) : (Z.quot x y).toInt = x.toInt.tdiv y.toInt :=
  (Z_quotrem_toInt x y).1
theorem Z_rem_toInt (x y : Z) : (Z.rem x y).toInt = x.toInt.tmod y.toInt :=
  (Z_quotrem_toInt x y).2
/-- For a non-negative divisor, `Z.div` is Lean's `/` on `Int`. -/
theorem Z_div_toInt_of_nonneg (x y : Z) (hy : 0 ≤ y.toInt) :
    (Z.div x y).toInt = x.toInt / y.toInt := by
  rw [Z_div_toInt, Int.fdiv_eq_ediv_of_nonneg _ hy]
/-- For a non-negative divisor, `Z.modulo` is Lean's `%` on `Int`. -/
theorem Z_modulo_toInt_of_nonneg (x y : Z) (hy : 0 ≤ y.toInt) :
    (Z.modulo x y).toInt = x.toInt % y.toInt := by
  rw [Z_modulo_toInt, Int.fmod_eq_emod_of_nonneg _ hy]

theorem Z_compare_toInt (x y : Z) :
    Z.compare x y = cmpOfOrdering (Ord.compare x.toInt y.toInt) :=
  cmp_of_iffs _ _ _ (Z.compare_lt_iff_toInt x y) (Z.compare_gt_iff_toInt x y)
    (Z.compare_eq_iff_toInt x y) Int.compare_eq_lt Int.compare_eq_gt Int.compare_eq_eq
theorem Z_eqb_toInt (x y : Z) : Z.eqb x y = (x.toInt == y.toInt) := by
  apply Bool.eq_iff_iff.2; rw [Z.eqb_iff_toInt, beq_iff_eq]
theorem Z_ltb_toInt (x y : Z) : Z.ltb x y = decide (x.toInt < y.toInt) := by
  apply Bool.eq_iff_iff.2; rw [Z.ltb_iff_toInt, decide_eq_true_eq]
theorem Z_leb_toInt (x y : Z) : Z.leb x y = decide (x.toInt ≤ y.toInt) := by
  apply Bool.eq_iff_iff.2; rw [Z.leb_iff_toInt, decide_eq_true_eq]
theorem Z_gtb_toInt (x y : Z) : Z.gtb x y = decide (y.toInt < x.toInt) := by
  unfold Z.gtb
  cases h : Z.compare x y
  · have := (Z.compare_eq_iff_toInt x y).1 h; simp; omega
  · have := (Z.compare_lt_iff_toInt x y).1 h; simp; omega
  · have := (Z.compare_gt_iff_toInt x y).1 h; simp; omega
theorem Z_geb_toInt (x y : Z) : Z.geb x y = decide (y.toInt ≤ x.toInt) := by
  unfold Z.geb
  cases h : Z.compare x y
  · have := (Z.compare_eq_iff_toInt x y).1 h; simp; omega
  · have := (Z.compare_lt_iff_toInt x y).1 h; simp; omega
  · have := (Z.compare_gt_iff_toInt x y).1 h; simp; omega
theorem Z_max_toInt (x y : Z) : (Z.max x y).toInt = max x.toInt y.toInt :=
  SpecFloat.Aux.toInt_max x y
theorem Z_min_toInt (x y : Z) : (Z.min x y).toInt = min x.toInt y.toInt :=
  SpecFloat.Aux.toInt_min x y

/-- Iterated multiplication by `x`. -/
theorem iter_mul_toInt (x : Z) (p : positive) : ∀ b : Z,
    (Pos.iter (Z.mul x) b p).toInt = x.toInt ^ p.toNat * b.toInt := by
  induction p with
  | xH => intro b; simp [Pos.iter, Z.toInt_mul, Int.pow_one]
  | xO p ih =>
    intro b; simp only [Pos.iter]; rw [ih, ih]
    simp only [Pos.toNat_xO]
    rw [show 2 * p.toNat = p.toNat + p.toNat by omega, Int.pow_add, Int.mul_assoc]
  | xI p ih =>
    intro b; simp only [Pos.iter]; rw [Z.toInt_mul, ih, ih]
    simp only [Pos.toNat_xI]
    rw [show 2 * p.toNat + 1 = (p.toNat + p.toNat) + 1 by omega, Int.pow_succ, Int.pow_add]
    simp only [Int.mul_comm, Int.mul_left_comm]

/-- Iterated `div2`. -/
theorem iter_div2_toInt (p : positive) : ∀ b : Z,
    (Pos.iter Z.div2 b p).toInt = b.toInt / 2 ^ p.toNat := by
  induction p with
  | xH => intro b; simp [Pos.iter, SpecFloat.Aux.toInt_div2]
  | xO p ih =>
    intro b; simp only [Pos.iter]; rw [ih, ih]
    simp only [Pos.toNat_xO]
    rw [Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide)),
      show 2 * p.toNat = p.toNat + p.toNat by omega, Int.pow_add]
  | xI p ih =>
    intro b; simp only [Pos.iter]; rw [SpecFloat.Aux.toInt_div2, ih, ih]
    simp only [Pos.toNat_xI]
    have h0 : (0 : Int) ≤ 2 ^ p.toNat := Int.pow_nonneg (by decide)
    rw [Int.ediv_ediv_of_nonneg h0, Int.ediv_ediv_of_nonneg h0,
      show 2 * p.toNat + 1 = (p.toNat + p.toNat) + 1 by omega, Int.pow_succ, Int.pow_add,
      Int.mul_assoc]

/-- `Z.pow` with a non-negative exponent. -/
theorem Z_pow_toInt (x y : Z) (hy : 0 ≤ y.toInt) :
    (Z.pow x y).toInt = x.toInt ^ y.toInt.toNat := by
  rcases y with _ | p | p
  · simp [Z.pow]
  · simp only [Z.pow, Z.pow_pos, Z.toInt_Zpos, Int.toNat_natCast]
    rw [iter_mul_toInt]; simp
  · simp at hy; have := Pos.toNat_pos p; omega
theorem two_power_pos_toInt' (p : positive) : (two_power_pos p).toInt = 2 ^ p.toNat := by
  rw [Vellvm.Numeric.Integers.two_power_pos_toInt, Pos_to_nat_eq]

/-- `Z.shiftl` by a non-negative amount multiplies by a power of two. -/
theorem Z_shiftl_toInt_of_nonneg (x n : Z) (hn : 0 ≤ n.toInt) :
    (Z.shiftl x n).toInt = x.toInt <<< n.toInt.toNat := by
  rcases n with _ | p | p
  · simp [Z.shiftl]
  · simp only [Z.shiftl, Z.toInt_Zpos, Int.toNat_natCast, Int.shiftLeft_eq]
    rw [iter_mul_toInt]; simp [Int.mul_comm]
  · simp at hn; have := Pos.toNat_pos p; omega
/-- `Z.shiftl` by a negative amount is an arithmetic right shift. -/
theorem Z_shiftl_toInt_of_neg (x n : Z) (hn : n.toInt < 0) :
    (Z.shiftl x n).toInt = x.toInt >>> (-n.toInt).toNat := by
  rcases n with _ | p | p
  · simp at hn
  · simp at hn; omega
  · simp only [Z.shiftl, Z.toInt_Zneg, Int.neg_neg, Int.toNat_natCast, Int.shiftRight_eq_div_pow]
    rw [iter_div2_toInt]; simp
/-- `Z.shiftr` by a non-negative amount is an arithmetic right shift (division rounding toward
`-∞`). -/
theorem Z_shiftr_toInt_of_nonneg (x n : Z) (hn : 0 ≤ n.toInt) :
    (Z.shiftr x n).toInt = x.toInt >>> n.toInt.toNat := by
  rcases n with _ | p | p
  · simp [Z.shiftr, Z.opp, Z.shiftl]
  · simp only [Z.shiftr, Z.opp, Z.shiftl, Z.toInt_Zpos, Int.toNat_natCast,
      Int.shiftRight_eq_div_pow]
    rw [iter_div2_toInt]; simp
  · simp at hn; have := Pos.toNat_pos p; omega

theorem Z_land_toInt_of_nonneg (x y : Z) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    (Z.land x y).toInt = ((x.toInt.toNat &&& y.toInt.toNat : Nat) : Int) := by
  rcases x with _ | a | a
  · simp [Z.land]
  · rcases y with _ | b | b
    · simp [Z.land]
    · simp [Z.land, Z.toInt_of_N, pos_land_toNat]
    · simp at hy; have := Pos.toNat_pos b; omega
  · simp at hx; have := Pos.toNat_pos a; omega
theorem Z_lor_toInt_of_nonneg (x y : Z) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    (Z.lor x y).toInt = ((x.toInt.toNat ||| y.toInt.toNat : Nat) : Int) := by
  rcases x with _ | a | a
  · simp [Z.lor]; omega
  · rcases y with _ | b | b
    · simp [Z.lor]
    · simp [Z.lor, pos_lor_toNat]
    · simp at hy; have := Pos.toNat_pos b; omega
  · simp at hx; have := Pos.toNat_pos a; omega
theorem Z_lxor_toInt_of_nonneg (x y : Z) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    (Z.lxor x y).toInt = ((x.toInt.toNat ^^^ y.toInt.toNat : Nat) : Int) := by
  rcases x with _ | a | a
  · simp [Z.lxor]; omega
  · rcases y with _ | b | b
    · simp [Z.lxor]
    · simp [Z.lxor, Z.toInt_of_N, pos_lxor_toNat]
    · simp at hy; have := Pos.toNat_pos b; omega
  · simp at hx; have := Pos.toNat_pos a; omega
theorem Z_testbit_toInt_of_nonneg (x n : Z) (hx : 0 ≤ x.toInt) (hn : 0 ≤ n.toInt) :
    Z.testbit x n = x.toInt.toNat.testBit n.toInt.toNat := by
  rcases n with _ | p | p
  · rcases x with _ | a | a
    · rfl
    · simp only [Z.testbit, Z.toInt_Zpos, Int.toNat_natCast, Z.toInt_Z0, Int.toNat_zero]
      rw [show (0 : Nat) = N0.toNat from rfl, ← pos_testbit_toNat a N0]
      cases a <;> rfl
    · simp at hx; have := Pos.toNat_pos a; omega
  · rcases x with _ | a | a
    · simp [Z.testbit]
    · simp only [Z.testbit, Z.toInt_Zpos, Int.toNat_natCast, pos_testbit_toNat, N_toNat_Npos]
    · simp at hx; have := Pos.toNat_pos a; omega
  · simp at hn; have := Pos.toNat_pos p; omega

/-! ## Non-vacuity and mutation tests

The constant `9223372036854775807` (`INT64_MAX`) of the corpus program
`../../llvm2lean/corpus/stage0/checker/fold-assoc-nsw-wrap.ll`, line 8, as Vellvm's
dump writes it (`data/vellvm-ocaml/…/fold-assoc-nsw-wrap.ll.v.ast`). -/

example : zCheck (Z.ofInt 9223372036854775807) 9223372036854775807 = true := by
  rw [zCheck, Z.toInt_ofInt]; exact beq_self_eq_true _
example : ZRel (Z.ofInt 9223372036854775807) 9223372036854775807 := Z.toInt_ofInt _
/-- Mutation: another constant is rejected. -/
example : ¬ ZRel (Z.ofInt 9223372036854775807) 9223372036854775806 := by
  rw [ZRel, Z.toInt_ofInt]; omega
/-- Mutation: the sign is rejected. -/
example : ¬ ZRel (Z.ofInt 9223372036854775807) (-9223372036854775807) := by
  rw [ZRel, Z.toInt_ofInt]; omega
/-- `PosRel` and `NRel` on the same constant, and their mutations. -/
example : PosRel (positive.ofNat 9223372036854775807) 9223372036854775807 := PosRel.ofNat (by omega)
example : ¬ PosRel (positive.ofNat 9223372036854775807) 9223372036854775806 := fun h =>
  absurd (PosRel.functional (PosRel.ofNat (by omega)) h) (by omega)
example : NRel (N.ofNat 9223372036854775807) 9223372036854775807 := NRel.ofNat _
example : ¬ NRel (N.ofNat 9223372036854775807) 9223372036854775806 := fun h =>
  absurd (NRel.functional (NRel.ofNat _) h) (by omega)

end Equiv.Bridge.Num
