import SvComp.Canonical

/-!
# Tests of the no-overflow property

A safety proof through the observed block view over owned memory (`incr_safe`: `llvm_bwalk` leaves
the `InRange` side condition of `add nsw`), violation proofs from the checker's witness (`check_overflowViolation`),
and the checker's verdict on each kind of operation: counted (`nsw`, `sdiv`, `srem`), not counted
(plain `add`/`mul`), rejected (`shl`), and no claim (poison operand, division by zero).
-/

namespace SvComp.Tests.Overflow
open LLVM2Lean FVM LLVM2Lean.IR

svcomp_def incr "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_nondet_int()
define i32 @main() {
  %x = call i32 @__VERIFIER_nondet_int()
  %small = icmp slt i32 %x, 1000
  br i1 %small, label %ok, label %done
ok:
  %y = add nsw i32 %x, 1
  ret i32 %y
done:
  ret i32 0
}"

section Incr
open Lean.Order Std.WP FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

set_option experimental.vcgen true

/-- The measure: the entry above the two exits. -/
def μ : Label × Env → Nat
  | (0, _) => 1
  | _ => 0

section
variable [Who]
/-- The cut map: the body's state with no atom, inside the call from `s₀`; the block of the
increment (label 2) entered with the nondet answer below 1000. -/
def cut (s₀ : St) (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[] ∧ Body stL R [] (InBody s₀) s
  | (1, _), _, s, _ => Body stL R [] (InBody s₀) s
  | (2, ρ), _, s, _ => (∃ x : BitVec 32, x.slt 1000#32 = true ∧
      ρ = #[.int 32 (.val x), .int 1 (.val 1#1)]) ∧ Body stL R [] (InBody s₀) s
  | _, _, _, _ => False

/-- A block of `main`, observed, in body mode at the frame `R`: it returns, the caller's state back,
or jumps into the cut map with the measure down; the error assertion `False`, so no overflow. -/
abbrev BB (s₀ : St) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃fun _ s _ => Body stL R [] (InBody s₀) s⦄
    fnBodyOv semCfg incr (call ovConfig incr) 0 incr.f0 (l, ρ)
  ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (True ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
    (fun j' => ⌜μ j' < μ (l, ρ)⌝ ⊓ cut s₀ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.partial))⦄
end

variable {w : Who} (s₀ : St) (R : LProp)

/-- The entry: the nondet call, the test, the branch. -/
theorem blk0 : BB s₀ R 0 #[] := by
  llvm_bwalk [Spec.call_nondet_wp (wd := 32),
    LTriple.bodySpec0V (body_chooseEnv (InBody s₀) (fun _ h => h.bump _) DivPost.partial) R []]
    using nondet_late (m := incr) (d := 0) rfl
  all_goals first | rfl | (simp [μ]; done) | (rename_i hb _; exact hb) | skip
  rename_i hb hx
  exact ⟨⟨_, hx, by simp [Env.jump, ICmpPred.eval, ICmpPred.evalBits, ICmpPred.bits, hx]⟩, hb⟩

/-- The exit of the other branch: `ret`. -/
theorem blk1 (ρ : Env) : BB s₀ R 1 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (InBody s₀) (fun _ h => h)
    DivPost.partial) R []]
  rename_i hb; exact hb.toPost trivial

/-- The increment: `add nsw` observed (its overflow branch refuted by `x < 1000`), then `ret`. -/
theorem blk2 (x : BitVec 32) (hx : x.slt 1000#32 = true) :
    BB s₀ R 2 #[.int 32 (.val x), .int 1 (.val 1#1)] := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (InBody s₀) (fun _ h => h)
      DivPost.partial) R []]
  case vc1 => rename_i hb; exact hb.toPost trivial
  case vc2 =>
    rename_i hr
    exfalso; apply hr
    have h1 := BitVec.le_toInt x
    have h2 : x.toInt < 1000 := by simpa [BitVec.slt, BitVec.toInt_ofNat] using hx
    simp only [InRange]
    omega

/-- **`main`'s observed body inside the call from `s₀`** (`LTriple.runBM_body`): it returns and
gives the caller its state back; no error, so no overflow. -/
theorem incr_body (s₀ : St) :
    LTriple stL (runBM (fnBodyOv semCfg incr (call ovConfig incr) 0 incr.f0) (0, #[]))
      (fun _ s _ r => InBody s₀ s ∧ sepList [] r)
      (fun _ _ s _ r => (True ∧ St.Kept s₀ s) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.partial := by
  refine LTriple.runBM_body (cut s₀) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ => subst hρ; exact (blk0 s₀ R).le_wp o s hi hb
  | 1, hb => exact (blk1 s₀ R ρ).le_wp o s hi hb
  | 2, ⟨⟨x, hx, hρ⟩, hb⟩ => subst hρ; exact (blk2 s₀ R x hx).le_wp o s hi hb

/-- **`incr` has no signed overflow**: the `add nsw` runs only below 1000 (`bigStepSafe_of_ltripleL`
from the native contract of `main`). -/
theorem incr_safe : CanonicalProperty ovConfig incr :=
  canonicalProperty_of_bigStep (cfg := ovConfig) (main := 0)
    (bigStepSafe_of_ltripleL (I := fun s => s.active = [])
      (admit_of_toOption (by decide +kernel))
      ((TST.initModule_of_globals rfl rfl (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)).pre
        fun s hs => by subst hs; rfl)
      (ltripleL_main_of_body_ov incr.get_f0 rfl rfl
        (fun _ hs => by simp [hs])
        fun s₀ _ => (incr_body s₀).conseq
          (fun _ s _ r ⟨hs, hr⟩ => ⟨hs ▸ inBody_enter .., hr⟩)
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)))

end Incr

/-! ## Violations and the checker -/

svcomp_def incrAll "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_nondet_int()
define i32 @main() {
  %x = call i32 @__VERIFIER_nondet_int()
  %y = add nsw i32 %x, 1
  ret i32 %y
}"

-- `INT_MIN / -1`: C's quotient `2^31` is not an `int`.
svcomp_def divMin "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_nondet_int()
define i32 @main() {
  %x = call i32 @__VERIFIER_nondet_int()
  %q = sdiv i32 %x, -1
  ret i32 %q
}"

-- Unsigned arithmetic wraps: no `nsw`, no overflow.
svcomp_def unsignedWrap "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %y = add i32 4294967295, 1
  %z = mul i32 %y, 65536
  ret i32 0
}"

-- Unary minus of `INT_MIN`, as Clang emits `-x`.
svcomp_def negMin "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %y = sub nsw i32 0, -2147483648
  ret i32 0
}"

-- A 64-bit `long` product.
svcomp_def mulLong "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %y = mul nsw i64 4294967296, 4294967296
  ret i32 0
}"

-- `INT_MIN % -1`, undefined in C11 (6.5.5p6) because the quotient is not representable.
svcomp_def remMin "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %r = srem i32 -2147483648, -1
  ret i32 0
}"

-- Division by zero is LLVM UB, not an overflow: no claim either way.
svcomp_def divZero "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %q = sdiv i32 1, 0
  ret i32 0
}"

-- A signed shift: its signedness is not in the IR, so admission rejects it.
svcomp_def shift "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %y = shl i32 1, 31
  ret i32 0
}"

-- A poison operand of a counted operation: no claim either way.
svcomp_def poisonOpd "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %y = add nsw i32 poison, 1
  ret i32 0
}"

-- A failed `assert` is not an overflow: `__assert_fail` ends the run as `abort`.
svcomp_def assertFail "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @__assert_fail(ptr, ptr, i32, ptr)
define i32 @main() {
  call void @__assert_fail(ptr null, ptr null, i32 0, ptr null)
  unreachable
}"

/-- The all-ones oracle answer: `__VERIFIER_nondet_int` returns `2^31 - 1` on its first call. -/
def intMax : Orc := { Orc.zero with env := fun _ => 2 ^ 31 - 1 }
/-- The oracle whose first nondet answer is `INT_MIN`. -/
def intMinOrc : Orc := { Orc.zero with env := fun _ => 2 ^ 31 }

#guard match admitModule ovConfig incr with | .ok 0 => true | _ => false
#guard match admitModule ovConfig shift with | .error _ => true | _ => false
#guard match admitModule {} shift with | .ok _ => true | _ => false
#guard check ovConfig incr Orc.zero 40 == .runCompleted
#guard check ovConfig incr intMax 40 == .runCompleted
#guard check ovConfig incrAll Orc.zero 40 == .runCompleted
#guard check ovConfig incrAll intMax 40 == .violation "no-overflow" overflowFailure
#guard check ovConfig divMin Orc.zero 40 == .runCompleted
#guard check ovConfig divMin intMinOrc 40 == .violation "no-overflow" overflowFailure
#guard check ovConfig unsignedWrap Orc.zero 40 == .runCompleted
#guard check ovConfig negMin Orc.zero 40 == .violation "no-overflow" overflowFailure
#guard check ovConfig mulLong Orc.zero 40 == .violation "no-overflow" overflowFailure
#guard check ovConfig poisonOpd Orc.zero 40 == .unknown overflowPoison
#guard check ovConfig remMin Orc.zero 40 == .violation "no-overflow" overflowFailure
#guard match check ovConfig divZero Orc.zero 40 with | .unknown _ => true | _ => false
#guard check ovConfig assertFail Orc.zero 40 == .runCompleted
-- The other properties keep LLVM's poison: the overflow is no outcome of their runs.
#guard check {} negMin Orc.zero 40 == .runCompleted
#guard check memConfig mulLong Orc.zero 40 == .runCompleted
#guard check {} assertFail Orc.zero 40 == .unknown "external @__assert_fail not admitted"

/-- **A concrete overflow is a violation**, from the checker's run at the oracle `intMax`
(`check_overflowViolation`, the run evaluated by the kernel). -/
theorem incrAll_violation : CanonicalViolation ovConfig incrAll :=
  check_overflowViolation incrAll intMax 40 (by decide +kernel)

theorem incrAll_not_safe : ¬ CanonicalProperty ovConfig incrAll :=
  canonicalViolation_not_property incrAll_violation

theorem divMin_violation : CanonicalViolation ovConfig divMin :=
  check_overflowViolation divMin intMinOrc 40 (by decide +kernel)

end SvComp.Tests.Overflow
