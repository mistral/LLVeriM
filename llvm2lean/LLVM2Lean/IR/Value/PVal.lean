import LLVM2Lean.IR.Basic

/-!
# Poison-carrying scalars: refinement, concretisations, lifts

(docs: types and values, "Types and poison granularity"; types and values, "Refinement of values")

`PVal w` (in `IR.Basic`) is an `iN` value: `N` defined bits, or poison as a whole. This file gives it
the structure every operation of the value layer is built from.

* **Refinement** `a ⊑ b`: `b` may replace `a`, i.e. `a` is poison or `a = b`. LangRef: "It is correct
  to replace a poison value with an undef value or any value of the type"
  (`LangRef c46feed:5547-5548`). It is the flat order with poison at the bottom. Undef is not a point
  of it: the semantics reads undef as poison (`Const.eval`), which only adds behaviours because
  every operation is monotone and every UB predicate antitone in this order (docs: readings of
  LangRef, "undef read as poison").
* **Concretisations** `a.Concr x`: the bit patterns a use of `a` may observe. LangRef's UB criterion
  quantifies over them: "immediate undefined behavior occurs if a poison value is used as an
  instruction operand that has any values that trigger undefined behavior" (`LangRef c46feed:5550-5552`).
* **Lifts** `lift1`/`lift2`/`lift3`: poison in any operand gives poison, LangRef's default ("Most
  instructions return poison when one of their arguments is poison", `LangRef c46feed:5542-5543`).
  Every lifted function is monotone (`lift2_mono`), whatever it does on defined bits: this
  discharges the per-op monotonicity obligation for every op built by a lift (docs: types and
  values, "Refinement of values").
* **`poisonIf`**: the shape of every poison-generating flag (`nsw`, `exact`, `disjoint`, …): the
  defined result, or poison when a condition on the defined operands holds.
-/

namespace LLVM2Lean.IR

/-- Refinement of an `iN` value: `a ⊑ b` when `b` may replace `a`, i.e. `a` is poison or `a = b`
(`LangRef c46feed:5547-5548`; docs: types and values, "Refinement of values"). In a refinement
between programs, `a` is the source value and `b` the target value. -/
def PVal.Refines {w : Nat} (a b : PVal w) : Prop := a = .poison ∨ a = b

@[inherit_doc] scoped infix:50 " ⊑ " => PVal.Refines

instance {w : Nat} (a b : PVal w) : Decidable (a ⊑ b) := inferInstanceAs (Decidable (_ ∨ _))

namespace PVal

variable {w v u : Nat}

/-! ## The order -/

@[simp] theorem poison_refines (b : PVal w) : (poison : PVal w) ⊑ b := Or.inl rfl

@[simp] theorem val_refines {x : BitVec w} {b : PVal w} : val x ⊑ b ↔ b = val x := by
  simp only [Refines, reduceCtorEq, false_or]; exact eq_comm

@[simp] theorem refines_poison {a : PVal w} : a ⊑ poison ↔ a = poison := by
  cases a <;> simp [Refines]

@[refl] theorem refines_refl (a : PVal w) : a ⊑ a := Or.inr rfl

theorem refines_of_eq {a b : PVal w} (h : a = b) : a ⊑ b := Or.inr h

theorem refines_trans {a b c : PVal w} : a ⊑ b → b ⊑ c → a ⊑ c := by
  rintro (rfl | rfl) h
  · exact poison_refines c
  · exact h

theorem refines_antisymm {a b : PVal w} : a ⊑ b → b ⊑ a → a = b := by
  rintro (rfl | rfl) h
  · exact (refines_poison.mp h).symm
  · rfl

/-- Refining a defined value changes nothing. -/
theorem eq_of_val_refines {x : BitVec w} {b : PVal w} (h : val x ⊑ b) : b = val x :=
  val_refines.mp h

/-! ## Concretisations -/

/-- `a.Concr x`: `x` is a bit pattern a use of `a` may observe: any pattern if `a` is poison, its
bits otherwise. LangRef's criterion makes an operand position UB iff some concretisation is
(`LangRef c46feed:5550-5552`). -/
def Concr (a : PVal w) (x : BitVec w) : Prop := a ⊑ val x

instance (a : PVal w) (x : BitVec w) : Decidable (a.Concr x) :=
  inferInstanceAs (Decidable (a ⊑ val x))

@[simp] theorem concr_poison (x : BitVec w) : (poison : PVal w).Concr x := Or.inl rfl

@[simp] theorem concr_val {x y : BitVec w} : (val y).Concr x ↔ x = y := by
  simp [Concr]

/-- Every value has a concretisation (`BitVec w` is inhabited, even at `w = 0`). -/
theorem exists_concr (a : PVal w) : ∃ x, a.Concr x := by
  cases a with
  | val y => exact ⟨y, by simp⟩
  | poison => exact ⟨0, by simp⟩

/-- Refining a value shrinks its set of concretisations. This is why a UB criterion of the form
"some concretisation is UB" is antitone: UB of the refined operands implies UB of the original. -/
theorem Concr.anti {a a' : PVal w} {x : BitVec w} (h : a ⊑ a') (hc : a'.Concr x) : a.Concr x :=
  refines_trans h hc

/-- The executable test "`a` may be `x`", i.e. `a.Concr x` as a `Bool`. -/
def mayBe : PVal w → BitVec w → Bool
  | .poison, _ => true
  | .val y, x => y == x

@[simp] theorem mayBe_iff_concr {a : PVal w} {x : BitVec w} : a.mayBe x = true ↔ a.Concr x := by
  cases a with
  | poison => exact ⟨fun _ => concr_poison x, fun _ => rfl⟩
  | val y => simp only [mayBe, beq_iff_eq, concr_val]; exact ⟨Eq.symm, Eq.symm⟩

@[simp] theorem mayBe_poison (x : BitVec w) : (poison : PVal w).mayBe x = true := rfl

@[simp] theorem mayBe_val (x y : BitVec w) : (val y).mayBe x = (y == x) := rfl

/-! ## Poison-generating results -/

/-- The defined result `r`, or poison when `c` holds: the shape of every poison-generating flag
(column "flag → P"; docs: terminators and value operations, "Poison and UB of integer operations").
Inlined so that compiled code does not compute `r` when `c` holds: `shl` by an out-of-range amount
such as `2^63` must not build a `2^63`-bit number. -/
@[macro_inline] def poisonIf (c : Bool) (r : BitVec w) : PVal w := if c then poison else val r

@[simp] theorem poisonIf_false (r : BitVec w) : poisonIf false r = val r := rfl
@[simp] theorem poisonIf_true (r : BitVec w) : poisonIf true r = poison := rfl

theorem poisonIf_eq_val {c : Bool} {r s : BitVec w} : poisonIf c r = val s ↔ c = false ∧ r = s := by
  cases c <;> simp [poisonIf]

theorem poisonIf_eq_poison {c : Bool} {r : BitVec w} : poisonIf c r = poison ↔ c = true := by
  cases c <;> simp [poisonIf]

/-- `poison` is the only poison check: a `poisonIf` is refined by its defined result. -/
theorem poisonIf_refines_val (c : Bool) (r : BitVec w) : poisonIf c r ⊑ val r := by
  cases c <;> simp [poisonIf]

/-- Whether a value is poison. -/
def isPoison : PVal w → Bool
  | .poison => true
  | .val _ => false

@[simp] theorem isPoison_poison : (poison : PVal w).isPoison = true := rfl
@[simp] theorem isPoison_val (x : BitVec w) : (val x).isPoison = false := rfl

/-! ## Lifts: poison in, poison out -/

/-- A unary operation on defined bits, poison-propagating (`LangRef c46feed:5542-5543`). -/
def lift1 (f : BitVec w → PVal v) : PVal w → PVal v
  | .val x => f x
  | .poison => .poison

/-- A binary operation on defined bits, poison-propagating in both operands. -/
def lift2 (f : BitVec w → BitVec v → PVal u) : PVal w → PVal v → PVal u
  | .val x, .val y => f x y
  | _, _ => .poison

/-- A ternary operation on defined bits (`fshl`/`fshr`), poison-propagating. -/
def lift3 {t : Nat} (f : BitVec w → BitVec v → BitVec u → PVal t) :
    PVal w → PVal v → PVal u → PVal t
  | .val x, .val y, .val z => f x y z
  | _, _, _ => .poison

/-- A total bit function, poison-propagating. -/
def map (f : BitVec w → BitVec v) : PVal w → PVal v := lift1 (val ∘ f)

section lifts
variable {f : BitVec w → PVal v} {g : BitVec w → BitVec v → PVal u}

@[simp] theorem lift1_val (x : BitVec w) : lift1 f (val x) = f x := rfl
@[simp] theorem lift1_poison : lift1 f poison = poison := rfl

@[simp] theorem lift2_val_val (x : BitVec w) (y : BitVec v) : lift2 g (val x) (val y) = g x y := rfl
@[simp] theorem lift2_poison_left (b : PVal v) : lift2 g poison b = poison := rfl
@[simp] theorem lift2_poison_right (a : PVal w) : lift2 g a poison = poison := by cases a <;> rfl

@[simp] theorem map_val (h : BitVec w → BitVec v) (x : BitVec w) : map h (val x) = val (h x) := rfl
@[simp] theorem map_poison (h : BitVec w → BitVec v) : map h poison = poison := rfl

section
variable {t : Nat} {k : BitVec w → BitVec v → BitVec u → PVal t}
@[simp] theorem lift3_val (x : BitVec w) (y : BitVec v) (z : BitVec u) :
    lift3 k (val x) (val y) (val z) = k x y z := rfl
@[simp] theorem lift3_poison₁ (b : PVal v) (c : PVal u) : lift3 k poison b c = poison := rfl
@[simp] theorem lift3_poison₂ (a : PVal w) (c : PVal u) : lift3 k a poison c = poison := by
  cases a <;> rfl
@[simp] theorem lift3_poison₃ (a : PVal w) (b : PVal v) : lift3 k a b poison = poison := by
  cases a <;> cases b <;> rfl
end

/-- Every lifted unary operation is monotone. -/
theorem lift1_mono (f : BitVec w → PVal v) {a a' : PVal w} (h : a ⊑ a') :
    lift1 f a ⊑ lift1 f a' := by
  rcases h with rfl | rfl
  · simp
  · rfl

/-- Every lifted binary operation is monotone: the per-op monotonicity for every
op built by `lift2`, whatever its value on defined bits (docs: types and values, "Refinement of
values"). -/
theorem lift2_mono (g : BitVec w → BitVec v → PVal u) {a a' : PVal w} {b b' : PVal v}
    (ha : a ⊑ a') (hb : b ⊑ b') : lift2 g a b ⊑ lift2 g a' b' := by
  rcases ha with rfl | rfl
  · simp
  · rcases hb with rfl | rfl
    · simp
    · rfl

theorem lift3_mono {t : Nat} (k : BitVec w → BitVec v → BitVec u → PVal t)
    {a a' : PVal w} {b b' : PVal v} {c c' : PVal u} (ha : a ⊑ a') (hb : b ⊑ b') (hc : c ⊑ c') :
    lift3 k a b c ⊑ lift3 k a' b' c' := by
  rcases ha with rfl | rfl
  · simp
  · rcases hb with rfl | rfl
    · simp
    · rcases hc with rfl | rfl
      · simp
      · rfl

theorem map_mono (h : BitVec w → BitVec v) {a a' : PVal w} (ha : a ⊑ a') : map h a ⊑ map h a' :=
  lift1_mono _ ha

end lifts

end PVal

end LLVM2Lean.IR
