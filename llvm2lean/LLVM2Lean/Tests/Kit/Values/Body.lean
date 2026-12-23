import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.Intrinsic
import LLVM2Lean.Kit.Values.Overflow
import LLVM2Lean.Kit.Values.FloatLit
import LLVM2Lean.ProofKit.Values.Overflow
import LLVM2Lean.ProofKit.Values.IntCast

/-!
# The value kits in body mode

One-block functions walked by `llvm_bwalk` in body mode (no atom; the facts `SlotsΦ []`, the pop by
`body_popFrame_slots_k`), each read as a local triple over its run (`run1`) whose precondition
holds at a concrete state (`s₀`):

* `neg`: `sub nsw i64 0, %k`, defined away from `intMin` by `ssubOverflow_zero_left_eq_false`
  (`ProofKit.Values`), which reads the flag the walk leaves (`Logic.eval_sub`);
* `narrow`: `trunc nuw nsw i64 %k to i32`, exact below `2^31` by `setWidth_exact_cond_eq_false`;
* `ovf`: a call of `llvm.umul.with.overflow.i32` and the `extractvalue`s of both fields, through
  `LLVM2Lean.Kit.Values.Overflow`'s `@[lspec_pres]` specifications;
* `lit`: a `double` literal `bitcast` to `i64`, its bits (`LLVM2Lean.Kit.Values.FloatLit`);
* `bits`: a `bitcast` of a `float` argument, its bits.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp ProofKit.Values

set_option experimental.vcgen true

namespace LLVMKitTests.Values.Body

ll_def valMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i64 @neg(i64 noundef %k) {
entry:
  %idx = sub nsw i64 0, %k
  ret i64 %idx
}

define i32 @narrow(i64 noundef %k) {
entry:
  %t = trunc nuw nsw i64 %k to i32
  ret i32 %t
}

define i32 @ovf(i32 noundef %a, i32 noundef %b) {
entry:
  %0 = call { i32, i1 } @llvm.umul.with.overflow.i32(i32 %a, i32 %b)
  %1 = extractvalue { i32, i1 } %0, 1
  %2 = extractvalue { i32, i1 } %0, 0
  %c = zext i1 %1 to i32
  %r = add i32 %2, %c
  ret i32 %r
}

define i64 @lit() {
entry:
  %b = bitcast double -1.239000e+02 to i64
  ret i64 %b
}

define i32 @bits(float noundef %x) {
entry:
  %b = bitcast float %x to i32
  ret i32 %b
}

declare { i32, i1 } @llvm.umul.with.overflow.i32(i32, i32)
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- The cut map of a one-block function entered with `ρ`: the entry only, the body's state with no
atom. -/
abbrev cut1 (ρ : Env) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, ρ) ∧ Body stL R [] (SlotsΦ []) s

/-- **A one-block function's block in body mode**, function `g` of `mdl` with body `f`, at the
frame `R`: from the body's state with no atom it returns `v`, with no UB. -/
abbrev BB1 (mdl : Module) (g : FnId) (f : Func) (call : CallTarget → M Ret) (ρ : Env) (v : Ret)
    (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [] (SlotsΦ []) s⦄ fnBody {} mdl call g f (0, ρ)
  ⦃fun v' _ s _ => MemModel.Wf (stL.get s) ∧
      FVM.Memory.own (R ∗ fun r => (v' = v ∧ True) ∧ sepList [] r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, ρ)⌝ ⊓ cut1 ρ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- **A one-block function's contract over its run**, from its block at every frame: from the fast
path with the innermost frame owning no block, it returns `v`; no UB, it terminates. -/
theorem run1 {mdl : Module} {g : FnId} {f : Func} {call : CallTarget → M Ret} {ρ : Env} {v : Ret}
    (hB : ∀ R, BB1 mdl g f call ρ v R) :
    LTriple stL (runBM (fnBody {} mdl call g f) (0, ρ))
      (fun _ s _ r => SlotsΦ [] s ∧ sepList [] r)
      (fun v' _ _ _ r => (v' = v ∧ True) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cut1 ρ) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ'⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (hB R).le_wp o s hi hb

/-- The state of a call's entry: one frame pushed on the empty memory. -/
def s₀ : St := { mem := Mem.empty.pushFrame }

theorem slots_s₀ : SlotsΦ [] s₀ := ⟨rfl, ⟨_, _, rfl, rfl⟩, List.nodup_nil, fun _ h => nomatch h⟩

/-- **`run1`'s precondition holds at `s₀`.** -/
theorem run1_applies {mdl : Module} {g : FnId} {f : Func} {call : CallTarget → M Ret} {ρ : Env}
    {v : Ret} (hB : ∀ R, BB1 mdl g f call ρ v R) : Applies (run1 hB) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨slots_s₀, h⟩) (own_emp _)⟩

variable (mdl : Module) (g : FnId) (call : CallTarget → M Ret) (R : LProp)

/-- `neg`'s block: a negated counter away from `intMin` is defined, `-k`. -/
theorem neg_blk (k : BitVec 64) (hk : k ≠ BitVec.intMin 64) :
    BB1 mdl g valMod.f0 call #[.int 64 (.val k)] (.ret (.int 64 (.val (0#64 - k)))) R := by
  have hs := ssubOverflow_zero_left_eq_false hk
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_k [] [] trivial DivPost.total) R
    [] [] [] [] rfl rfl]
  all_goals rename_i hb
  exact hb.toPost (by simp only [Logic.eval_sub, hs, Bool.true_and, Bool.false_and, Bool.or_false,
    PVal.poisonIf_false])

/-- `narrow`'s block: an exact truncation of a value below `2^31` is defined, its low 32 bits. -/
theorem narrow_blk (k : BitVec 64) (h : k.toNat < 2 ^ 31) :
    BB1 mdl g valMod.f1 call #[.int 64 (.val k)] (.ret (.int 32 (.val (k.setWidth 32)))) R := by
  have hc := setWidth_exact_cond_eq_false 32 (by decide) (by decide) h
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_k [] [] trivial DivPost.total) R
    [] [] [] [] rfl rfl]
  all_goals rename_i hb
  exact hb.toPost (by simp only [Logic.cast_trunc, Bool.true_and, hc, PVal.poisonIf_false])

/-- `ovf`'s block: the wrapped product plus the overflow flag. -/
theorem ovf_blk (a b : BitVec 32) :
    BB1 mdl g valMod.f2 call #[.int 32 (.val a), .int 32 (.val b)]
      (.ret (.int 32 (.val (a * b + (BitVec.ofBool (a.umulOverflow b)).setWidth 32)))) R := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_k [] [] trivial DivPost.total) R
    [] [] [] [] rfl rfl]
  all_goals rename_i hb
  exact hb.toPost rfl

/-- `lit`'s block: a `double` literal is its bits, `-123.9` is `0xC05EF9999999999A`. -/
theorem lit_blk :
    BB1 mdl g valMod.f3 call #[] (.ret (.int 64 (.val 0xC05EF9999999999A#64))) R := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_k [] [] trivial DivPost.total) R
    [] [] [] [] rfl rfl]
  all_goals rename_i hb
  exact hb.toPost rfl

/-- `bits`'s block: a `bitcast` of a `float` argument is its bits. -/
theorem bits_blk (x : BitVec 32) :
    BB1 mdl g valMod.f4 call #[.int 32 (.val x)] (.ret (.int 32 (.val x))) R := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_k [] [] trivial DivPost.total) R
    [] [] [] [] rfl rfl]
  all_goals rename_i hb
  exact hb.toPost rfl

/-! ## The contracts, each applying at `s₀` -/

example (k : BitVec 64) (hk : k ≠ BitVec.intMin 64) :=
  run1_applies (w := w) fun R => neg_blk mdl g call R k hk

example (k : BitVec 64) (h : k.toNat < 2 ^ 31) :=
  run1_applies (w := w) fun R => narrow_blk mdl g call R k h

example (a b : BitVec 32) := run1_applies (w := w) fun R => ovf_blk mdl g call R a b

example := run1_applies (w := w) fun R => lit_blk mdl g call R

example (x : BitVec 32) := run1_applies (w := w) fun R => bits_blk mdl g call R x

#print axioms run1
#print axioms neg_blk
#print axioms ovf_blk

end

end LLVMKitTests.Values.Body
