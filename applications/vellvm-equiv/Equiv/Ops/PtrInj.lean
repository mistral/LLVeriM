import Equiv.Bridge.Val
import Equiv.Bridge.Num

/-!
# Where `PtrRel` is not injective

`PtrFragCanon` (`Equiv/Ops/PtrRun.lean`) asks that the fragments of one LLVM2Lean pointer `q` be
paired with fragments of one Vellvm pointer. A store of `p` related to `q` keeps it when no fragment
of `q` already in memory is paired with another `p'` related to `q` (`PtrFragCanon.store_ptr`'s
`hold`, `WriteCanon` in `Equiv/Ops/PtrFragCanonPres.lean`). `PtrFragCanon.memcpy` needs nothing.

`PtrRel.val_collision` says exactly when two Vellvm pointers meet the same `.val q`, under an
injective pointer map (`MemRel`'s `inj`):

* **the wrap half**: two addresses of one allocation equal modulo `2^64` (D-0045). Excluded by
  `InRange64` on both pointers; at F6 that is the run hypothesis `StoreInRange` (D-0045-b);
* **the null half**: `(a, some [])` (Vellvm's `null`, `EXP_Null`) against `(a, none)` (Vellvm's
  `inttoptr`), which both give LLVM2Lean's block-0 pointer `⟨0, a⟩` only when LLVM2Lean folded a
  constant `inttoptr (i64 a to ptr)` at parse time; its runtime `inttoptr` gives `.noprov`, which is
  stored as data bits, not fragments.

Below F6 neither half can arise: `FragmentX.memTyOk` admits `ptr` in memory only from F6, so no
pointer fragment is ever written, `PtrFragCanon` holds vacuously and `WriteCanon.of_noFrag` covers
every store. At F6 the null half needs a constant `inttoptr`, which `FragmentX.atomX` does not admit
(F6's `inttoptr` is the instruction, `opF6`, which LLVM2Lean's elaborator does not fold); so the
`(a, none)`/`.val ⟨0, a⟩` pairing (`PtrRel.nullBlockWild`) never occurs in an F6 run, and `hold` is
discharged by the F6 value relation together with `StoreInRange` for the wrap half. The instance `null_collides` and the mutation `wrap_collides` show both halves are real
outside these hypotheses.
-/

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory

namespace Equiv.Bridge

theorem ofInt64_emod {x y : Int} (h : BitVec.ofInt 64 x = BitVec.ofInt 64 y) :
    x % 2 ^ 64 = y % 2 ^ 64 := by
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofInt] at this
  omega

/-- The address of a Vellvm pointer is a 64-bit unsigned address. -/
def InRange64 (p : VPtr) : Prop := 0 ≤ p.1.toInt ∧ p.1.toInt < 2 ^ 64

/-- The Vellvm sources of an LLVM2Lean `.val q`: an allocation's pointer, or a null-block pointer
with empty or wildcard provenance. -/
theorem PtrRel.val_cases {ι : PtrMap} {p : VPtr} {q : LLVM2Lean.IR.Ptr} (h : PtrRel ι p (.val q)) :
    (∃ aid base, p.2 = some [aid] ∧ ι.blockOf aid = some (q.blk, base) ∧
      q.off = BitVec.ofInt 64 (p.1.toInt - base.toInt)) ∨
    ((p.2 = some [] ∨ p.2 = none) ∧ q.blk = 0 ∧ q.off = BitVec.ofInt 64 p.1.toInt) := by
  generalize hq : (LLVM2Lean.IR.PPtr.val q) = Q at h
  cases h with
  | alloc a aid b base hb => cases hq; exact .inl ⟨aid, base, rfl, hb, rfl⟩
  | nullBlock a => cases hq; exact .inr ⟨.inl rfl, rfl, rfl⟩
  | nullBlockWild a => cases hq; exact .inr ⟨.inr rfl, rfl, rfl⟩
  | noprovNil => cases hq
  | noprovWild => cases hq

/-- **When two Vellvm pointers meet one `.val q`**: for in-range addresses and an injective map,
they are equal, or they are the null half (same address, provenances `some []` and `none`). -/
theorem PtrRel.val_collision {ι : PtrMap} (hι : ι.Injective) {p p' : VPtr} {q : LLVM2Lean.IR.Ptr}
    (h : PtrRel ι p (.val q)) (h' : PtrRel ι p' (.val q)) (hr : InRange64 p) (hr' : InRange64 p') :
    p = p' ∨ (p.1 = p'.1 ∧ ((p.2 = some [] ∧ p'.2 = none) ∨ (p.2 = none ∧ p'.2 = some []))) := by
  obtain ⟨a, pr⟩ := p
  obtain ⟨a', pr'⟩ := p'
  simp only [InRange64] at hr hr'
  rcases PtrRel.val_cases h with ⟨aid, base, e, hb, ho⟩ | ⟨e, hb, ho⟩ <;>
  rcases PtrRel.val_cases h' with ⟨aid', base', e', hb', ho'⟩ | ⟨e', hb', ho'⟩
  · obtain rfl := hι.2 _ _ _ _ _ hb hb'
    rw [hb] at hb'; cases hb'
    have := ofInt64_emod (ho.symm.trans ho')
    simp only at e e' this
    subst e e'
    have : a.toInt = a'.toInt := by omega
    exact .inl (by rw [Num.Z_toInt_inj this])
  · exact absurd hb' (hι.1 _ _ _ hb)
  · exact absurd hb (hι.1 _ _ _ hb')
  · have := ofInt64_emod (ho.symm.trans ho')
    simp only at e e' this
    have ha : a = a' := Num.Z_toInt_inj (by omega)
    subst ha
    rcases e with rfl | rfl <;> rcases e' with rfl | rfl <;> simp

/-- Without the null-half exclusion, a collision: Vellvm's `null` and `inttoptr 0` both meet
LLVM2Lean's block-0 null, so `val_collision`'s second disjunct is inhabited (instance, rule 6). -/
theorem null_collides (ι : PtrMap) :
    PtrRel ι (Z.ofInt 0, some []) (.val ⟨0, 0, []⟩) ∧ PtrRel ι (Z.ofInt 0, none) (.val ⟨0, 0, []⟩) ∧
    (Z.ofInt 0, (some [] : Option (List N))) ≠ (Z.ofInt 0, none) :=
  ⟨.nullBlock _, .nullBlockWild _, by simp⟩

/-- Mutation (rule 6): drop `InRange64` and the wrap half appears: addresses `0` and `2^64` of one
allocation meet the same `q`, though the Vellvm pointers differ (D-0045). -/
theorem wrap_collides :
    let ι := PtrMap.ofList [(N.ofNat 1, 1, Z.ofInt 0)]
    PtrRel ι (Z.ofInt 0, some [N.ofNat 1]) (.val ⟨1, 0, []⟩) ∧
    PtrRel ι (Z.ofInt (2 ^ 64), some [N.ofNat 1]) (.val ⟨1, 0, []⟩) ∧
    ¬ InRange64 (Z.ofInt (2 ^ 64), some [N.ofNat 1]) := by
  intro ι
  refine ⟨?_, ?_, ?_⟩
  · have := PtrRel.alloc (ι := ι) (Z.ofInt 0) (N.ofNat 1) 1 (Z.ofInt 0) (by decide +kernel)
    simpa using this
  · have := PtrRel.alloc (ι := ι) (Z.ofInt (2 ^ 64)) (N.ofNat 1) 1 (Z.ofInt 0) (by decide +kernel)
    simp only [Z.toInt_ofInt] at this
    exact this
  · simp [InRange64, Z.toInt_ofInt]

end Equiv.Bridge
