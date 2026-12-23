/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
/-!
# Binary numbers (Rocq: `Corelib.Numbers.BinNums`)

Rocq's binary positive numbers, natural numbers and integers, ported literally: Vellvm computes
with these representations (so does its OCaml extraction), and the functions on them
(`Corelib/BinNums/*`, `Stdlib/{PArith,NArith,ZArith}/*`) are ported literally too.

The last section bridges to Lean's `Nat` and `Int`, for numerals, tests and later proofs; it is not
part of the port.
-/

/-- Binary positive numbers, least significant bit first: `xI p` is `2p+1`, `xO p` is `2p`,
`xH` is `1` (Rocq: `positive`). -/
inductive positive : Type where
  | xI : positive → positive
  | xO : positive → positive
  | xH : positive
  deriving DecidableEq, Inhabited

export positive (xI xO xH)

/-- Binary natural numbers (Rocq: `N`). -/
inductive N : Type where
  | N0 : N
  | Npos : positive → N
  deriving DecidableEq, Inhabited

export N (N0 Npos)

/-- Binary integers (Rocq: `Z`). -/
inductive Z : Type where
  | Z0 : Z
  | Zpos : positive → Z
  | Zneg : positive → Z
  deriving DecidableEq, Inhabited

export Z (Z0 Zpos Zneg)

/-! ## Bridges to Lean's numbers (not part of the port) -/

/-- The value of a positive number. -/
def positive.toNat : positive → Nat
  | xI p => 2 * p.toNat + 1
  | xO p => 2 * p.toNat
  | xH => 1

/-- `positive.ofNatAux fuel n` is the positive number `n` when `1 ≤ n ≤ fuel`. Structural in
`fuel`, so that the kernel evaluates numerals (`decide`, `rfl`); only `log₂ n` steps are taken. -/
def positive.ofNatAux : Nat → Nat → positive
  | 0, _ => xH
  | fuel + 1, n =>
    if n ≤ 1 then xH
    else if n % 2 = 0 then xO (positive.ofNatAux fuel (n / 2))
    else xI (positive.ofNatAux fuel (n / 2))

/-- The positive number `n`, for `n ≥ 1`; `1` for `n = 0`. -/
def positive.ofNat (n : Nat) : positive := positive.ofNatAux n n

/-- The value of a binary natural number. -/
def N.toNat : N → Nat
  | N0 => 0
  | Npos p => p.toNat

/-- The binary natural number `n`. -/
def N.ofNat (n : Nat) : N := if n = 0 then N0 else Npos (positive.ofNat n)

/-- The value of a binary integer. -/
def Z.toInt : Z → Int
  | Z0 => 0
  | Zpos p => p.toNat
  | Zneg p => -(p.toNat : Int)

/-- The binary integer `i`. -/
def Z.ofInt (i : Int) : Z :=
  match i with
  | .ofNat n => if n = 0 then Z0 else Zpos (positive.ofNat n)
  | .negSucc n => Zneg (positive.ofNat (n + 1))

instance (n : Nat) : OfNat positive (n + 1) := ⟨positive.ofNat (n + 1)⟩
instance (n : Nat) : OfNat N n := ⟨N.ofNat n⟩
instance (n : Nat) : OfNat Z n := ⟨Z.ofInt n⟩

instance : Repr positive := ⟨fun p _ => repr p.toNat⟩
instance : Repr N := ⟨fun n _ => repr n.toNat⟩
instance : Repr Z := ⟨fun z _ => repr z.toInt⟩
instance : ToString positive := ⟨fun p => toString p.toNat⟩
instance : ToString N := ⟨fun n => toString n.toNat⟩
instance : ToString Z := ⟨fun z => toString z.toInt⟩

theorem positive.toNat_pos (p : positive) : 0 < p.toNat := by
  induction p <;> simp [positive.toNat] <;> omega

theorem positive.toNat_ofNatAux (fuel n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ fuel) :
    (positive.ofNatAux fuel n).toNat = n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold positive.ofNatAux
    split
    · simp [positive.toNat]; omega
    · split
      · simp only [positive.toNat]; rw [ih (n / 2) (by omega) (by omega)]; omega
      · simp only [positive.toNat]; rw [ih (n / 2) (by omega) (by omega)]; omega

theorem positive.toNat_ofNat (n : Nat) (h : 1 ≤ n) : (positive.ofNat n).toNat = n :=
  positive.toNat_ofNatAux n n h (Nat.le_refl n)

theorem Z.toInt_ofInt (i : Int) : (Z.ofInt i).toInt = i := by
  cases i with
  | ofNat n =>
    by_cases h : n = 0
    · subst h; rfl
    · simp only [Z.ofInt, h, ite_false, Z.toInt]; rw [positive.toNat_ofNat _ (by omega)]; rfl
  | negSucc n =>
    simp only [Z.ofInt, Z.toInt]; rw [positive.toNat_ofNat _ (by omega)]; rfl
