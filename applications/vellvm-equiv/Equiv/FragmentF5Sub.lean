import Equiv.FragmentXMono

/-!
# F5's sub-fragment without NaN bits as integers

F5's whole-program theorem is stated as **E3**. The reason is D-0011: the sign and payload of a NaN
result are LLVM2Lean's choice, and as soon as those bits are read as an integer they can decide how
the run ends. For witness `F5d-1049`, Vellvm gives UB; LLVM2Lean agrees at `Orc.zero` and seeds
2/4/6, but returns `ret poison` at seeds 1/3/5/7/8.

This file gives the **sub-fragment** of F5 (and F5fr) on which E1 can be stated: no NaN bits are
ever read as an integer. The decider is **syntactic and conservative** and is separate from F5. F5,
`fxfr?` and the E3 decision do not change. `InF5noNaNBitcast p` is `InF5 p` plus `noFpBits p`:

* **no scalar `bitcast` from `float`/`double` to an integer** (`opF5`'s f2i cases). This is the
  channel of D-0011 and F5d-1049. The decider excludes every such `bitcast`, not only those whose
  operand is a NaN. Whether a run's operand is a NaN is a property of the run, not of the syntax.
* **no `float`/`double` bits in memory.** No `store` of a value whose type contains
  `float`/`double`, and no global whose type contains them. F5 includes F4's memory, so without
  this clause a store
  of a `double` followed by a `load i64` (an F5d run does this) would read the same bits as the
  `bitcast`. A `load` at a floating type is allowed. It reads bytes that integers wrote, whose
  value is the same on both sides. `memcpy`/`memmove` only copy bytes already in memory.

The other ways a NaN leaves floating point do not expose its sign or payload. `fcmp` reads
neither: unordered is unordered for every NaN. `fptosi`/`fptoui` of a NaN give `poison` on both
sides. F5 has no `copysign`, no FP intrinsics and no FP vectors. Calls pass FP values by value
between definitions, and `@main` returns `i32`. So on this sub-fragment, D-0011's
both-allowed choice is invisible in the observation. E1 below must make this reasoning precise; it
is **not proved** here.

The semantic counterpart, which the decider over-approximates, is the run hypothesis "in Vellvm's
run, no `bitcast` f2i and no load at an integer type reads the bits of a NaN". It can be used
instead of the decider, in the style of FreeOk / AccessInRange.

**The statement.** `E1F5Sub Hyp` in `Equiv/Whole/F5Sub.lean`: the statement of `equiv_F5`, whatever
its other premises `Hyp` turn out to be (parameter types, as F2's former `intParamsD`; FreeOk,
AccessInRange, StoreInRange on F3 and above), with `InF5` replaced by `InF5noNaNBitcast` and E3
strengthened to E1. `E2F5frSub Hyp` is the same for `InF5frNoNaNBitcast`, at E2 (`Orc.zero`,
D-0037), as on F0fr/F1fr.

Instances (`decide +kernel`, no `native_decide`): `Equiv/FragmentF5SubExamples.lean`.
-/

namespace Equiv.FragX

open Equiv.Fragment Vellvm.Syntax.LLVMAst

mutual
/-- `t` contains `float` or `double` (in an array, a struct or a vector). -/
def hasFp : typ → Bool
  | TYPE_FP _ => true
  | TYPE_Array _ t => hasFp t
  | TYPE_Vector _ t => hasFp t
  | TYPE_Struct ts => hasFpL ts
  | TYPE_Packed_struct ts => hasFpL ts
  | _ => false
def hasFpL : List typ → Bool
  | [] => false
  | t :: ts => hasFp t || hasFpL ts
end

/-- An expression that is a `bitcast` from a floating-point type (F5 allows only `float → i32` and
`double → i64`; any source type with `hasFp` is excluded here). -/
def bitcastFromFp : exp typ → Bool
  | OP_Conversion CONV_Bitcast t _ _ => hasFp t
  | _ => false

/-- An instruction that lets the bits of a floating-point value be read as an integer: a `bitcast`
from a floating-point type, or a `store` of a value whose type contains `float`/`double`. -/
def fpBitsInstr : instr typ → Bool
  | INSTR_Op e => bitcastFromFp e
  | INSTR_Store (t, _) _ _ => hasFp t
  | _ => false

/-- **No floating-point bits read as integers**: in no definition is there a
`bitcast` from `float`/`double` or a `store` of a value containing them, and no global has a type
containing them. -/
def noFpBits (p : Prog) : Bool :=
  (defs p).all (fun d => (blocksOf d).all fun b => b.blk_code.all fun ((_, i), _) => !fpBitsInstr i)
  && (globals p).all (fun g => !hasFp g.g_typ)

/-- F5 (`fr = false`) or F5fr (`fr = true`) without floating-point bits read as integers. -/
def f5subfr? (fr : Bool) (p : Prog) : Bool := f5fr? fr p && noFpBits p

end Equiv.FragX

namespace Equiv.Fragment

open Equiv.FragX

/-- **`InF5noNaNBitcast p`**: `p` is in F5, and no scalar `bitcast` float→int (nor a load of
floating-point bytes) can see a NaN, because none reads floating-point bits as an integer
(`noFpBits`). It is the sub-fragment of E1. -/
def InF5noNaNBitcast (p : Prog) : Prop := f5subfr? false p = true

/-- **`InF5frNoNaNBitcast p`**: the same inside F5fr (`freeze` allowed; E2 at `Orc.zero`). -/
def InF5frNoNaNBitcast (p : Prog) : Prop := f5subfr? true p = true

instance (p : Prog) : Decidable (InF5noNaNBitcast p) :=
  inferInstanceAs (Decidable (f5subfr? false p = true))
instance (p : Prog) : Decidable (InF5frNoNaNBitcast p) :=
  inferInstanceAs (Decidable (f5subfr? true p = true))

theorem InF5noNaNBitcast.inF5 {p : Prog} (h : InF5noNaNBitcast p) : InF5 p := by
  simp only [InF5noNaNBitcast, f5subfr?, Bool.and_eq_true] at h; exact h.1

theorem InF5frNoNaNBitcast.inF5fr {p : Prog} (h : InF5frNoNaNBitcast p) : InF5fr p := by
  simp only [InF5frNoNaNBitcast, f5subfr?, Bool.and_eq_true] at h; exact h.1

theorem InF5noNaNBitcast.noFpBits {p : Prog} (h : InF5noNaNBitcast p) : noFpBits p = true := by
  simp only [InF5noNaNBitcast, f5subfr?, Bool.and_eq_true] at h; exact h.2

theorem InF5noNaNBitcast.inF5frNoNaNBitcast {p : Prog} (h : InF5noNaNBitcast p) :
    InF5frNoNaNBitcast p := by
  simp only [InF5noNaNBitcast, InF5frNoNaNBitcast, f5subfr?, Bool.and_eq_true] at h ⊢
  exact ⟨fxfr?_fr h.1, h.2⟩

/-- F4 has no `float`/`double` type (`tyOk 4`, `memTyOk 4`), so F4 lies inside the sub-fragment. -/
theorem InF4.inF5noNaNBitcast_of_noFpBits {p : Prog} (h : InF4 p) (hb : noFpBits p = true) :
    InF5noNaNBitcast p := by
  simp only [InF5noNaNBitcast, f5subfr?, Bool.and_eq_true]; exact ⟨h.inF5, hb⟩

end Equiv.Fragment
