import LLVM2Lean.IR.Sem.Exec

/-!
# Decidable equality of LLVM machine configurations

The silent-cycle detector (`Progress/Detect.lean`) recognises a configuration that recurs, so it
compares `MCfg = MState CallTarget CallFrame Ret × St` for equality. Frames carry syntax (a
suspended frame keeps its pending `Call` and its `RetK` edges), so every type on the way needs
`DecidableEq`. Lean's deriving handler does not support the nested inductive `Const` (`List
Const` fields), so `Const` gets a hand-written Boolean equality with its correctness proof; every
other instance is derived.

These are instances on types of `IR/Syntax/Ast.lean`, `IR/Memory/Mem.lean`, `IR/Sem/State.lean`,
`IR/Sem/Frame.lean` and `FVM/Core/Machine/Frame.lean`, declared here, where the cycle detector needs
them, rather than next to the types. `Mem`'s instance compares the byte map
extensionally (`Std.ExtTreeMap`'s `DecidableEq`: a size check, then a lookup in the other map for
each stored byte, O(n log n) in the number n of stored bytes).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

mutual
/-- Structural Boolean equality of constants. -/
def Const.beq : Const → Const → Bool
  | .int w k, .int w' k' => w == w' && k.toNat == k'.toNat
  | .poison t, .poison t' => t == t'
  | .undef t, .undef t' => t == t'
  | .null a, .null a' => a == a'
  | .zero t, .zero t' => t == t'
  | .global g a, .global g' a' => g == g' && a == a'
  | .func f, .func f' => f == f'
  | .extern d, .extern d' => d == d'
  | .blockaddr f l, .blockaddr f' l' => f == f' && l == l'
  | .vec t cs, .vec t' cs' => t == t' && Const.beqList cs cs'
  | .arr t cs, .arr t' cs' => t == t' && Const.beqList cs cs'
  | .struct p cs, .struct p' cs' => p == p' && Const.beqList cs cs'
  | .bin op fl w a b, .bin op' fl' w' a' b' =>
    op == op' && fl == fl' && w == w' && a.beq a' && b.beq b'
  | .cast op fl s d c, .cast op' fl' s' d' c' =>
    op == op' && fl == fl' && s == s' && d == d' && c.beq c'
  | .gep fl t b is, .gep fl' t' b' is' =>
    fl == fl' && t == t' && b.beq b' && Const.beqList is is'
  | _, _ => false
/-- Structural Boolean equality of lists of constants. -/
def Const.beqList : List Const → List Const → Bool
  | [], [] => true
  | c :: cs, c' :: cs' => c.beq c' && Const.beqList cs cs'
  | _, _ => false
end

/-- Congruence of the recursive constructors, so that the recursive calls of `Const.eq_of_beq`
stay in term mode (in tactic mode they make the mutual block slow to elaborate). -/
theorem Const.bin_congr {op op' : IBinOp} {fl fl' : IFlags} {w w' : Nat} {a a' b b' : Const}
    (h₁ : op = op') (h₂ : fl = fl') (h₃ : w = w') (h₄ : a = a') (h₅ : b = b') :
    Const.bin op fl w a b = .bin op' fl' w' a' b' := by subst h₁ h₂ h₃ h₄ h₅; rfl
theorem Const.cast_congr {op op' : CastOp} {fl fl' : CastFlags} {s s' d d' : Ty} {c c' : Const}
    (h₁ : op = op') (h₂ : fl = fl') (h₃ : s = s') (h₄ : d = d') (h₅ : c = c') :
    Const.cast op fl s d c = .cast op' fl' s' d' c' := by subst h₁ h₂ h₃ h₄ h₅; rfl
theorem Const.gep_congr {fl fl' : ConstGepFlags} {t t' : Ty} {b b' : Const} {is is' : List Const}
    (h₁ : fl = fl') (h₂ : t = t') (h₃ : b = b') (h₄ : is = is') :
    Const.gep fl t b is = .gep fl' t' b' is' := by subst h₁ h₂ h₃ h₄; rfl

/-- `(a && b) = true` as a conjunction, for one constructor pair of `Const.beq` (stated by
unfolding, so that no `simp` call unfolds the sixteen-way match). -/
theorem and_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by simp

-- The sixteen-way match of `Const.beq` makes this block's elaboration exceed the default budget.
set_option maxHeartbeats 1000000 in
mutual
theorem Const.eq_of_beq : (a b : Const) → a.beq b = true → a = b
  | .int w k, .int w' k', h => by
    have h : (w == w' && k.toNat == k'.toNat) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [BitVec.eq_of_toNat_eq h]
  | .poison t, .poison t', h => by
    have h : (t == t') = true := h
    rw [beq_iff_eq.mp h]
  | .undef t, .undef t', h => by
    have h : (t == t') = true := h
    rw [beq_iff_eq.mp h]
  | .zero t, .zero t', h => by
    have h : (t == t') = true := h
    rw [beq_iff_eq.mp h]
  | .null a, .null a', h => by
    have h : (a == a') = true := h
    rw [beq_iff_eq.mp h]
  | .global g a, .global g' a', h => by
    have h : (g == g' && a == a') = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | .func g, .func g', h => by
    have h : (g == g') = true := h
    rw [beq_iff_eq.mp h]
  | .extern g, .extern g', h => by
    have h : (g == g') = true := h
    rw [beq_iff_eq.mp h]
  | .blockaddr f l, .blockaddr f' l', h => by
    have h : (f == f' && l == l') = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .vec t cs, .vec t' cs', h =>
    have h : (t == t' && Const.beqList cs cs') = true := h
    (beq_iff_eq.mp (and_true_iff.mp h).1) ▸ Const.eq_of_beqList cs cs' (and_true_iff.mp h).2 ▸ rfl
  | .arr t cs, .arr t' cs', h =>
    have h : (t == t' && Const.beqList cs cs') = true := h
    (beq_iff_eq.mp (and_true_iff.mp h).1) ▸ Const.eq_of_beqList cs cs' (and_true_iff.mp h).2 ▸ rfl
  | .struct p cs, .struct p' cs', h =>
    have h : (p == p' && Const.beqList cs cs') = true := h
    (beq_iff_eq.mp (and_true_iff.mp h).1) ▸ Const.eq_of_beqList cs cs' (and_true_iff.mp h).2 ▸ rfl
  | .bin op fl w a b, .bin op' fl' w' a' b', h =>
    have h : (op == op' && fl == fl' && w == w' && a.beq a' && b.beq b') = true := h
    have h : (((op = op' ∧ fl = fl') ∧ w = w') ∧ a.beq a' = true) ∧ b.beq b' = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using h
    Const.bin_congr h.1.1.1.1 h.1.1.1.2 h.1.1.2 (Const.eq_of_beq a a' h.1.2)
      (Const.eq_of_beq b b' h.2)
  | .cast op fl s d c, .cast op' fl' s' d' c', h =>
    have h : (op == op' && fl == fl' && s == s' && d == d' && c.beq c') = true := h
    have h : ((((op = op' ∧ fl = fl') ∧ s = s') ∧ d = d') ∧ c.beq c' = true) := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using h
    Const.cast_congr h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 (Const.eq_of_beq c c' h.2)
  | .gep fl t b is, .gep fl' t' b' is', h =>
    have h : (fl == fl' && t == t' && b.beq b' && Const.beqList is is') = true := h
    have h : ((fl = fl' ∧ t = t') ∧ b.beq b' = true) ∧ Const.beqList is is' = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using h
    Const.gep_congr h.1.1.1 h.1.1.2 (Const.eq_of_beq b b' h.1.2) (Const.eq_of_beqList is is' h.2)
theorem Const.eq_of_beqList : (as bs : List Const) → Const.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h =>
    have h : (a.beq b && Const.beqList as bs) = true := h
    Const.eq_of_beq a b (and_true_iff.mp h).1 ▸ Const.eq_of_beqList as bs (and_true_iff.mp h).2 ▸ rfl
end

mutual
theorem Const.beq_refl : (a : Const) → a.beq a = true
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global _ _ | .func _ | .extern _
  | .blockaddr .. => by simp [Const.beq]
  | .vec _ cs | .arr _ cs | .struct _ cs => by simp [Const.beq, Const.beqList_refl cs]
  | .bin _ _ _ a b => by simp [Const.beq, Const.beq_refl a, Const.beq_refl b]
  | .cast _ _ _ _ c => by simp [Const.beq, Const.beq_refl c]
  | .gep _ _ b is => by simp [Const.beq, Const.beq_refl b, Const.beqList_refl is]
theorem Const.beqList_refl : (as : List Const) → Const.beqList as as = true
  | [] => rfl
  | a :: as => by simp [Const.beqList, Const.beq_refl a, Const.beqList_refl as]
end

instance : DecidableEq Const := fun a b =>
  decidable_of_iff (a.beq b = true) ⟨Const.eq_of_beq a b, fun h => h ▸ Const.beq_refl a⟩

deriving instance DecidableEq for Opd
deriving instance DecidableEq for Callee
deriving instance DecidableEq for Arg
deriving instance DecidableEq for Call
deriving instance DecidableEq for Jump
deriving instance DecidableEq for RetK
deriving instance DecidableEq for FnFrame
deriving instance DecidableEq for EnvFrame
deriving instance DecidableEq for CallFrame
deriving instance DecidableEq for CallTarget
deriving instance DecidableEq for Ret
deriving instance DecidableEq for Mem
deriving instance DecidableEq for Addrs
deriving instance DecidableEq for StG

end LLVM2Lean.IR

/-- Configurations of the LLVM machine have decidable equality. -/
example : DecidableEq LLVM2Lean.IR.MCfg := inferInstance
