import LLVM2Lean.IR.Value.PVal

/-! # Tests for `LLVM2Lean.IR.Value.PVal`: the refinement order, concretisations, lifts -/

namespace LLVM2Lean.Tests.IR.Value.PVal

open LLVM2Lean.IR PVal

-- the order is decidable and flat, with poison at the bottom
#guard decide ((poison : PVal 8) ⊑ val 3)
#guard decide ((val 3 : PVal 8) ⊑ val 3)
#guard !decide ((val 3 : PVal 8) ⊑ val 4)
#guard !decide ((val 3 : PVal 8) ⊑ poison)
#guard decide ((poison : PVal 0) ⊑ val 0)
-- concretisations
#guard (poison : PVal 8).mayBe 0x80
#guard (val 5 : PVal 8).mayBe 5
#guard !(val 5 : PVal 8).mayBe 6
#guard decide ((val 5 : PVal 8).Concr 5)
-- poisonIf
#guard poisonIf (w := 8) true 3 == poison
#guard poisonIf (w := 8) false 3 == val 3
-- lifts propagate poison
#guard lift2 (fun (x y : BitVec 8) => val (x + y)) poison (val 1) == poison
#guard lift2 (fun (x y : BitVec 8) => val (x + y)) (val 1) poison == poison
#guard lift2 (fun (x y : BitVec 8) => val (x + y)) (val 1) (val 2) == val 3
#guard map (fun (x : BitVec 8) => x.setWidth 16) (val 0xFF) == val 0xFF
#guard lift3 (fun (x y z : BitVec 4) => val (x + y + z)) (val 1) (val 2) poison == poison

example (w : Nat) (a : PVal w) : a ⊑ a := refines_refl a
example (w : Nat) (a b c : PVal w) (h : a ⊑ b) (h' : b ⊑ c) : a ⊑ c := refines_trans h h'
example (w : Nat) (a b : PVal w) (h : a ⊑ b) (h' : b ⊑ a) : a = b := refines_antisymm h h'
example (w : Nat) (x : BitVec w) (b : PVal w) (h : val x ⊑ b) : b = val x := eq_of_val_refines h
example (w : Nat) (a : PVal w) : ∃ x, a.Concr x := exists_concr a

/-- Any function on defined bits, lifted, is monotone: here a partial-looking one. -/
example (w : Nat) (a a' b b' : PVal w) (ha : a ⊑ a') (hb : b ⊑ b') :
    lift2 (fun x y => if x = y then poison else val (x - y)) a b ⊑
      lift2 (fun x y => if x = y then poison else val (x - y)) a' b' :=
  lift2_mono _ ha hb

/-- The order on `PVal 1` exhaustively: three elements, five related pairs. -/
example : ((List.flatMap (fun a => [poison, val 0, val 1].map (a, ·))
    [(poison : PVal 1), val 0, val 1]).filter (fun p => decide (p.1 ⊑ p.2))).length = 5 := by
  decide

end LLVM2Lean.Tests.IR.Value.PVal
