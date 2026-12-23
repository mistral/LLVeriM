import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Kit
import LLVM2Lean.ProofKit
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.GepSigned
import LLVM2Lean.Kit.VC.OwnNamed

/-!
# F2 `neg_offset`: `sum_back` walks an array backwards with negative indices (`-O1`)

```c
__attribute__((noinline)) int sum_back(const int *end, int n) {
  int s = 0;
  for (int k = 1; k <= n; k++) s += k * end[-k];
  return s;
}
```

Card `bench/cases/f2/neg_offset.yaml`, target `sum_back_spec` (functional, `-O1`, IR
`bench/cases/f2/ll/neg_offset.O1.ll` embedded whole). Clang keeps an `i64` counter `k = 1..n` and
reads `end[-k]` through `getelementptr inbounds [4 x i8], ptr %end, i64 (sub nsw 0, k)`: a
negative index, read signed (`Spec.gep_sval64`, `IR/Own/GepSigned.lean`), then `mul nsw` by
`trunc nuw nsw k` and `add nsw`.

**Contract** (`sum_back_spec`): for `end` with the `int`s `xs` just below it (`IntArr` at
`below end n = end - 4 n`; a caller's array `a` passed as `a + 4 n` meets it, `IntArr.below_end`),
`n = |xs|` (non-negative) and no `nsw` overflow (`NoOv`: no product `k · end[-k]` and no partial
sum overflows), and a well-formed memory, the call returns `bsum xs n = Σ_{k=1..n} k · end[-k]` mod
2³², gives the caller its stack, blocks and contents back (`St.KeptR`) and terminates, with no UB
(`sum_back_safe`). It holds in every module that contains `sum_back` and from every caller state
where `sum_back` is not active and whose activations let a read through `end` pass
(`StG.CallerPasses`). `main`'s instance is `main_call_args`; the mutant `neg_offset_under` (`n = 5`
below `a + 4`) fails the precondition (`under_pre_fails_main`).

It is proved over owned memory, with no whole-state proof underneath: the `|xs|` elements below
`end` owned as their stored bytes with their read guards (`sum_back_call_bytes`), or nothing for an
empty array (`sum_back_call_nil`); the cut map keyed on source labels (`llvm_labels`), and each block
walked by `llvm_lvcs`. On this `BlockTriple` form `llvm_lvcs` does not find the source labels, so a
goal it leaves is tagged by block number (`bb3.inv`); the walks leave one, an empty array's sum at
the entry. The control experiment's other half, without the kit, is
`LLVM2Lean/Tests/CaseStudies/Control/NegOffsetPlain.lean`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2 ProofKit.Arrays MProp

namespace CaseStudies.Control.NegOffsetKit

ll_def negMod "
; ModuleID = 'src/neg_offset.c'
source_filename = \"src/neg_offset.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@__const.main.a = private unnamed_addr constant [4 x i32] [i32 3, i32 5, i32 7, i32 11], align 16

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @sum_back(ptr nofree noundef readonly captures(none) %end, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp.not5 = icmp slt i32 %n, 1
  br i1 %cmp.not5, label %for.cond.cleanup, label %for.body.preheader

for.body.preheader:                               ; preds = %entry
  %0 = add nuw i32 %n, 1
  %wide.trip.count = zext i32 %0 to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add, %for.body ]
  ret i32 %s.0.lcssa

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %s.06 = phi i32 [ 0, %for.body.preheader ], [ %add, %for.body ]
  %1 = sub nsw i64 0, %indvars.iv
  %arrayidx = getelementptr inbounds [4 x i8], ptr %end, i64 %1
  %2 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %3 = trunc nuw nsw i64 %indvars.iv to i32
  %mul = mul nsw i32 %2, %3
  %add = add nsw i32 %mul, %s.06
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @sum_back(ptr noundef nonnull getelementptr inbounds nuw (i8, ptr @__const.main.a, i64 16), i32 noundef 4)
  ret i32 %call
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
"

end CaseStudies.Control.NegOffsetKit

llvm_labels CaseStudies.Control.NegOffsetKit.negMod

namespace CaseStudies.Control.NegOffsetKit

open negMod.f0

/-- `Σ_{k=1..j} k · xs[|xs| - k]` at width 32, in the loop's order (`end[-k] * k + s`): with `end`
one past the last element of `xs`, `end[-k]` is `xs[|xs| - k]`. -/
def bsum (xs : List (BitVec 32)) : Nat → BitVec 32
  | 0 => 0
  | j + 1 => xs.getD (xs.length - (j + 1)) 0 * BitVec.ofNat 32 (j + 1) + bsum xs j

/-- No `nsw` overflow: no product `k · end[-k]` (`mul nsw`) and no partial sum (`add nsw`)
overflows, for `k = 1..|xs|`. -/
def NoOv (xs : List (BitVec 32)) : Prop :=
  ∀ j < xs.length,
    (xs.getD (xs.length - (j + 1)) 0).smulOverflow (BitVec.ofNat 32 (j + 1)) = false ∧
    (xs.getD (xs.length - (j + 1)) 0 * BitVec.ofNat 32 (j + 1)).saddOverflow (bsum xs j) = false

/-- The first of the `n` ints just below `e`: `e - 4 n`, the signed step `getelementptr` makes. -/
abbrev below (e : Ptr) (n : Nat) : Ptr := ptrAddZ e (-((n : Int) * 4))

/-- The measure: the loop runs `n + 1 - k` more times. -/
def μ (N : Nat) : Label × Env → Nat
  | (L.entry, _) => N + 3
  | (L.for_body_preheader, _) => N + 2
  | (L.for_body, ρ) => N + 1 - Val.natD (ρ.getD 5 .unit)
  | _ => 0

section Lemmas
variable {w : Who}

theorem len_lt (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) : xs.length < 2 ^ 31 := by
  have := (BitVec.msb_eq_false_iff_two_mul_lt).mp hn; omega

/-- `sub nsw i64 0, %k` does not overflow for `k < 2⁶³`. -/
theorem ssub_zero_ok (k : BitVec 64) (h : k.toNat < 2 ^ 63) : (0#64).ssubOverflow k = false := by
  have h1 : k.toInt = k.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.ssubOverflow, h1]
  simp; omega

/-- `trunc nuw i64 → i32` of `k < 2³²` is exact. -/
theorem trunc_zext (k : BitVec 64) (h : k.toNat < 2 ^ 32) : (k.setWidth 32).setWidth 64 = k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- `trunc nsw i64 → i32` of `k < 2³¹` is exact. -/
theorem trunc_sext (k : BitVec 64) (h : k.toNat < 2 ^ 31) : (k.setWidth 32).signExtend 64 = k := by
  have hm : (k.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, trunc_zext k (by omega)]

theorem setWidth32 (k : BitVec 64) : BitVec.setWidth 32 k = BitVec.ofNat 32 k.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

/-- **`bsum` one step at a time**: the sum to `k` is element `|xs| - k` times `k` plus the sum to
`k - 1`, for `1 ≤ k ≤ |xs|`. -/
theorem bsum_step (xs : List (BitVec 32)) {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ xs.length) :
    bsum xs k = xs[xs.length - k]'(by omega) * BitVec.ofNat 32 k + bsum xs (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [bsum, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show xs.length - (j + 1) < xs.length by omega)]

theorem NoOv.at {xs : List (BitVec 32)} (h : NoOv xs) {k : Nat} (h1 : 1 ≤ k) (hk : k ≤ xs.length) :
    (xs[xs.length - k]'(by omega)).smulOverflow (BitVec.ofNat 32 k) = false ∧
    (xs[xs.length - k]'(by omega) * BitVec.ofNat 32 k).saddOverflow (bsum xs (k - 1)) = false := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h j (by omega)
  simpa [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show xs.length - (j + 1) < xs.length by omega)] using this

end Lemmas

section
variable [Who]

/-- The activations `bindRoots` prunes the argument's roots over, entering `sum_back` from `s₀`. -/
abbrev sbActs (s₀ : St) : List Act := (negMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `sum_back`'s body receives for the caller's `end`. -/
abbrev sbArg (e : Ptr) (s₀ : St) : Ptr :=
  { e.pruneRoots (sbActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (e.pruneRoots (sbActs s₀)).tags }

end

section
variable {w : Who}

theorem sb_rootVals (e : Ptr) (hb : e.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] s₀ =
      [.ptr (.val (sbArg e s₀)), .int 32 (.val n)] := by
  root_simp [hb, sbActs]

end

section
variable {w : Who}

/-- `below` is the signed step back (`ptrBelow`). -/
theorem below_eq (e : Ptr) (n : Nat) : below e n = ptrBelow e (n * 4) := by
  simp [below, ptrBelow]

/-- **`end` is past `N` ints below it**: their room makes `4 N ≤ end`'s offset, without wrapping
(`ptrBelow_off`). -/
theorem below_off {m : Mem} {p : Ptr} {N : Nat} (hr : Room m (below p N) (N * 4)) :
    N * 4 ≤ p.off.toNat ∧ (below p N).off.toNat + N * 4 = p.off.toNat := by
  rw [below_eq] at hr ⊢
  exact ptrBelow_off hr

end

attribute [local lvcgen_measure] μ

/-- The sum at the loop's exit, the counter at the length (the exit's environment). -/
theorem bsum_len {xs : List (BitVec 32)} {k : Nat} (h : k = xs.length) :
    bsum xs k = bsum xs xs.length := by
  rw [h]

section
variable [Who]

/-- **What every block keeps inside the call of `sum_back`** (function `g`) from `s₀`: the guarded
reader's state facts (`ReadInvG`) of the pointer the body received. -/
abbrev InvK (g : FnId) (s₀ : St) (e : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (sbArg e s₀) xs.length

/-- **The functional part of the cut map**, on source labels, `q` the pointer the body received,
`K` the state facts and the owned memory. At `%for.body` the phis hold `k = %indvars.iv`
(`1 ≤ k ≤ n`) and `s = %s.06 = bsum xs (k - 1)`. Of an empty array only the entry and the exit are
reached. -/
def envK (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) : Label × Env → Prop → Prop
  | (L.entry, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ K
  | (L.for_body_preheader, ρ), K => (∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), c]) ∧
      0 < xs.length ∧ K
  | (L.for_body, ρ), K => (∃ c k, ρ = #[.ptr (.val q), .int 32 (.val n), c,
      .int 32 (.val (n + 1#32)), .int 64 (.val ((n + 1#32).setWidth 64)), .int 64 (.val k),
      .int 32 (.val (bsum xs (k.toNat - 1)))] ∧ 1 ≤ k.toNat ∧ k.toNat ≤ xs.length) ∧ K
  | (L.for_cond_cleanup, ρ), K => (∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), c,
      .int 32 (.val (bsum xs xs.length))]) ∧ K
  | _, _ => False

/-- The owned array: the `|xs|` elements below the pointer the body received, guarded. -/
abbrev ownK (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) : LProp :=
  ownStoredG m₀ 32 (ptrBelow q (xs.length * 4)) π .read 4 xs.length bs

/-- **A block of `sum_back` inside the call from `s₀`, over any state facts `Φ` and owned memory
`S`**, `q` the pointer the body received: from the cut map to a jump into it with the measure down,
or to the return of the sum, `S` given back and the caller its state (`St.KeptR s₀`). -/
abbrev BTOf (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (Φ : St → Prop) (S : LProp) (call : CallTarget → M Ret) (l : Label) (ρ : Env) : Prop :=
  BlockTriple stL (fnBody {} mdl call g negMod.f0) (cutOf (envK q xs n) Φ S) (μ xs.length)
    (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s) ∧ S r)
    (fun _ _ _ _ => False) DivPost.total (l, ρ)

/-- **A block of `sum_back` over the guarded stored bytes below the received pointer.** -/
abbrev BT (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (e : Ptr) (π : Perm) (bs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret) (l : Label) (ρ : Env) :
    Prop :=
  BTOf mdl g s₀ (sbArg e s₀) xs n (InvK g s₀ e xs) (ownK m₀ (sbArg e s₀) π bs xs) call l ρ

end

section Blocks
variable {w : Who} (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (e : Ptr) (π : Perm)
  (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret)

theorem blk_entry (q : Ptr) (Φ : St → Prop) (S : LProp) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BTOf mdl g s₀ q xs n Φ S call L.entry ρ := by
  have hsl : n.slt 1#32 = decide (n.toNat < 1) := by
    rw [BitVec.slt_eq_ult_of_msb_eq (by rw [hn]; rfl)]; simp [BitVec.ult]
  llvm_lvcs [cutOf, envK, hsl, decide_eq_true_eq]
  rw [show xs.length = 0 by omega]; rfl

theorem blk_pre (q : Ptr) (Φ : St → Prop) (S : LProp) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BTOf mdl g s₀ q xs n Φ S call L.for_body_preheader ρ := by
  have hu := uaddOverflow_one32 n (by have := len_lt xs n hL hn; omega)
  llvm_lvcs [cutOf, envK, hu]

attribute [-lspec_pres] Spec.gep_val64 in
attribute [local lspec_pres] Spec.gep_sval64 in
/-- The loop body: `end[-k]` is element `N - k` of the array below `end`, its `getelementptr` has
room (`ReadInvG.roomZ_negIdx`), the load passes the effect check and reads it
(`ltripleL_loadInt32G_negIdx`), and no `nsw` overflows (`NoOv`). -/
theorem blk_body (hK₀ : GuardsKept m₀ s₀.mem)
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ptrBelow (sbArg e s₀) (xs.length * 4)) bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (ρ : Env) :
    BT mdl g s₀ m₀ e π bs xs n call L.for_body ρ := by
  -- the counter `k` fixed first, so that its facts decide the walk's `poison` branches
  refine LTriple.pre (P := fun _ s _ r => ∃ c k, ρ = #[.ptr (.val (sbArg e s₀)),
      .int 32 (.val n), c, .int 32 (.val (n + 1#32)), .int 64 (.val ((n + 1#32).setWidth 64)),
      .int 64 (.val k), .int 32 (.val (bsum xs (k.toNat - 1)))] ∧ 1 ≤ k.toNat ∧
      k.toNat ≤ xs.length ∧ (InvK g s₀ e xs s ∧ ownK m₀ (sbArg e s₀) π bs xs r)) ?_
    fun _ _ _ _ ⟨⟨c, k, hρ, hk1, hk⟩, hK⟩ => ⟨c, k, hρ, hk1, hk, hK⟩
  refine LTriple.exists fun c => LTriple.exists fun k => LTriple.pure_pre fun hρ => ?_
  subst hρ
  refine LTriple.pure_pre fun hk1 => LTriple.pure_pre fun hk => ?_
  have hL31 := len_lt xs n hL hn
  have hss := ssub_zero_ok k (by omega)
  have hs1 := saddOverflow_one64 k (by omega)
  have hu1 := uaddOverflow_one64 k (by omega)
  have htz := trunc_zext k (by omega)
  have hts := trunc_sext k (by omega)
  have hk1' := toNat_add_one64 k (by omega)
  have hn1 : (BitVec.setWidth 64 (n + 1#32)).toNat = n.toNat + 1 := by simp; omega
  have hidx : xs.length - k.toNat < xs.length := by omega
  obtain ⟨hm, ha⟩ := hov.at hk1 hk
  have hx : xs.getD (xs.length - k.toNat) 0#32 = xs[xs.length - k.toNat] := by simp [hidx]
  have hm' : (xs.getD (xs.length - k.toNat) 0#32).smulOverflow (k.setWidth 32) = false := by
    rw [hx, setWidth32]; exact hm
  have ha' : (xs.getD (xs.length - k.toNat) 0#32 * k.setWidth 32).saddOverflow
      (bsum xs (k.toNat - 1)) = false := by
    rw [hx, setWidth32]; exact ha
  have hval : xs.getD (xs.length - k.toNat) 0#32 * k.setWidth 32 + bsum xs (k.toNat - 1) =
      bsum xs k.toNat := by
    rw [hx, setWidth32, ← bsum_step xs hk1 hk]
  -- the exit test as the counter's: the branch facts are then what the leaves need
  have hcond : (k + 1#64 == BitVec.setWidth 64 (n + 1#32)) = decide (k.toNat = xs.length) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, hk1', hn1, decide_eq_true_eq]; omega
  -- only what the walk uses stays in the context, which every step of the walk carries
  clear hm ha hx hidx hov hL31 hn hn1
  llvm_lvcs [cutOf, envK, Val.ptr.injEq, PPtr.val.injEq, exists_eq_left', hss, hs1, hu1, htz,
      hts, bne_self_eq_false, hm', ha', hval, hk1', Nat.add_sub_cancel, hcond,
      decide_eq_true_eq]
    specs [ltripleL_checkInstEffect_load_policed (Φ := InvK g s₀ e xs),
      ltripleL_loadInt32G_negIdx (π := π) (InvK g s₀ e xs) (fun _ h => h.kept hK₀)
        (fun _ h => h.readsInts hR₀)]
    using ReadInvG.roomZ_negIdx, ReadInvG.readsNeg, ReadInvG.top, bsum_len

theorem blk_exit (q : Ptr) (Φ : St → Prop) (S : LProp) (hkept : ∀ s, Φ s → InCallKept g s₀ s)
    (ρ : Env) : BTOf mdl g s₀ q xs n Φ S call L.for_cond_cleanup ρ := by
  have htop : ∀ s, Φ s → TopFrameEmpty s.mem := fun s h => (hkept s h).frame
  llvm_lvcs [cutOf, envK] specs [ltripleL_popFrame_kept s₀ Φ hkept] using htop

end Blocks

section
variable {w : Who}

/-- **`sum_back`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` of the `|xs|` elements below the
pointer it received, owned at `π` with their read guards (off a snapshot `m₀` whose guards `s₀`
keeps) and read as `xs` in `s₀`, total: it returns the sum, gives the bytes back and the caller its
state (`St.KeptR s₀`); no UB. -/
theorem sum_back_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (e : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ptrBelow (sbArg e s₀) (xs.length * 4)) bs xs)
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g negMod.f0)
        (L.entry, #[.ptr (.val (sbArg e s₀)), .int 32 (.val n)]))
      (fun _ s _ r => InvK g s₀ e xs s ∧ ownK m₀ (sbArg e s₀) π bs xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownK m₀ (sbArg e s₀) π bs xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total_of (cutOf (envK (sbArg e s₀) xs n) (InvK g s₀ e xs)
    (ownK m₀ (sbArg e s₀) π bs xs)) (μ xs.length) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | L.entry => exact blk_entry mdl g s₀ xs n call _ _ _ hL hn ρ
  | L.for_body_preheader => exact blk_pre mdl g s₀ xs n call _ _ _ hL hn ρ
  | L.for_body => exact blk_body mdl g s₀ m₀ e π bs xs n call hK₀ hR₀ hL hn hov ρ
  | L.for_cond_cleanup => exact blk_exit mdl g s₀ xs n call _ _ _ (fun _ h => h.inK) ρ
  | _ + 4 => exact LTriple.of_cutOf_false fun _ h => h

/-- The entry, run from the caller state `s₀`: `%end` rooted (`sbArg e s₀`), inside the call. -/
theorem enter_invK (g : FnId) (e : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (s₀ : St)
    (hc : 0 < xs.length → s₀.CallerPasses e false) (hb : e.blk ≠ 0)
    (hroot : rootsNeeded {} negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] = true) :
    InvK g s₀ e xs (enterR {} g negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] s₀).2.mem.blocks =
      s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} g negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] s₀).2.mem.contents =
      s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun h0 => ArgPassR.ofEntered he (hc h0) (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [hb])⟩

/-- **`sum_back` over the stored bytes below `end`**, total correctness, at `-O1`: in every module
`mdl` that has `sum_back` as its function `g`, from a caller state `s₀` where `sum_back` is not
active and, for `n > 0`, whose activations let a read through `end` pass (`end` may carry roots),
with the bytes `bs` stored in the `|xs|` elements below `end` owned at `π` with their read guards
(`ownStoredG` at `ptrBelow e (4·|xs|)`, off a snapshot `m₀` whose guards the caller's state
keeps) and read as the `int`s `xs` (`ReadsInts`; `n = |xs|`, no `nsw` overflow), the call returns
`Σ_{k=1..n} k · end[-k]`, gives the bytes back and the caller its stack, blocks and bytes
(`St.KeptR`); no run has UB or diverges. Any other owned memory passes the call. -/
theorem sum_back_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0)
    (e : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (m₀ : Mem)
    (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses e false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) (ptrBelow e (xs.length * 4)) bs xs) ∧
        ownK m₀ e π bs xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownK m₀ e π bs xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (sbArg e s₀)), .int 32 (.val n)] ∧
        (InvK g s₀ e xs s ∧ GuardsKept m₀ s₀.mem ∧
          ReadsInts 32 (globOf s₀.mem) (ptrBelow e (xs.length * 4)) bs xs) ∧
        ownK m₀ e π bs xs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val e), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (sbArg e s₀)), .int 32 (.val n)] ∧
        InvK g s₀ e xs s ∧ GuardsKept m₀ s₀.mem ∧
        ReadsInts 32 (globOf s₀.mem) (ptrBelow e (xs.length * 4)) bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownK m₀ e π bs xs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : e.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [sb_rootVals e hb n s]
    · exact ⟨enter_invK g e xs n s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((sum_back_body_rooted mdl g s₀ m₀ hK₀ e π bs xs hR₀ n hL hn hov _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot e _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back e _ _ _ _), hr.2⟩

/-! ## No element -/

/-- **`sum_back`'s body with no element**, its pointer `a` whatever it is: it returns `0` and gives
the caller its state (`St.KeptR s₀`); no UB. The entry and the exit are `blk_entry` and `blk_exit`
again, and the loop's labels are not reached (`0 < |[]|` fails). -/
theorem sum_back_body_nil (mdl : Module) (g : FnId) (s₀ : St) (a : Ptr)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g negMod.f0)
        (L.entry, #[.ptr (.val a), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum [] 0))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total_of (cutOf (envK a [] 0#32) (InCallKept g s₀) emp) (μ 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | L.entry => exact blk_entry mdl g s₀ [] 0#32 call a _ emp rfl rfl ρ
  | L.for_body_preheader => exact LTriple.of_cutOf_false fun _ ⟨_, h, _⟩ => Nat.lt_irrefl 0 h
  | L.for_body => exact LTriple.of_cutOf_false fun _ ⟨⟨_, k, _, h0, h⟩, _⟩ => by simp at h; omega
  | L.for_cond_cleanup => exact blk_exit mdl g s₀ [] 0#32 call a _ emp (fun _ h => h) ρ
  | _ + 4 => exact LTriple.of_cutOf_false fun _ h => h

/-- **`sum_back` with no element**, total correctness, at `-O1`: from a caller state `s₀` where
`sum_back` is not active and the pointer's block exists (the entry's check; no element is read),
owning nothing, the call returns `0` and gives the caller its stack, blocks and bytes
(`St.KeptR`); no run has UB or diverges. -/
theorem sum_back_call_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0)
    (e : Ptr) (xs : List (BitVec 32)) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? e.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      (∃ a, ρ = #[.ptr (.val a), .int 32 (.val 0#32)]) ∧ InCallKept g s₀ s ∧ emp r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val e), .int 32 (.val 0#32)] {}
      (Ψ := fun ρ _ s _ => (∃ a, ρ = #[.ptr (.val a), .int 32 (.val 0#32)]) ∧ InCallKept g s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hp⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hp rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (negMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : e.blk = 0
    · have hroot : rootsNeeded {} negMod.f0 {} [.ptr (.val e), .int 32 (.val 0#32)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨e, rfl⟩
    · have hroot : rootsNeeded {} negMod.f0 {} [.ptr (.val e), .int 32 (.val 0#32)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [sb_rootVals e hb _ s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨a, hρ⟩ => ?_
    subst hρ
    exact sum_back_body_nil mdl g s₀ a _

/-! ## The original statements, from the native contracts -/

/-- **`sum_back_spec`** (total correctness at `-O1`, relative to the caller's state `s₀`): in every
module whose function `g` is `sum_back`, from any caller state where `sum_back` is not active, whose
activations let a read through `end` pass (when `n > 0`), with the `int`s `xs` just below `end`
(`IntArr` at `end - 4 n`), `n = |xs|`, no `nsw` overflow (`NoOv`), no fragment of a parameter-based
pointer in those bytes (`NoArgFrag`: an integer load of one is refused under `captures(none)`) and a
well-formed memory (`Mem.Wf`), the call returns `Σ_{k=1..n} k · end[-k]` (`bsum`, mod 2³²), gives
the caller its stack, blocks and contents back, and has no UB, no `unsupported` outcome and no
divergence. From
`sum_back_call_bytes` (a non-empty array, its stored bytes) and `sum_back_call_nil`. -/
theorem sum_back_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0) (e : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses e false) ∧
      IntArr s.mem 32 4 4 (below e xs.length) xs ∧
      NoArgFrag (storedBytes s.mem (below e xs.length) (xs.length * 4)) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hf, hW⟩ => ?_⟩
  rw [below_eq] at hA hf
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? e.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native sum_back_call_nil mdl g hg e xs hx n hL tys s₀
    exact T.le_wp o s h ⟨hs, hna, hA.1.blk_isSome, hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses e false ∧
          IntArr s.mem 32 4 4 (ptrBelow e (xs.length * 4)) xs ∧
          NoArgFrag (storedBytes s.mem (ptrBelow e (xs.length * 4)) (xs.length * 4)) ∧ s.mem.Wf⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native fun bs =>
        sum_back_call_bytes mdl g hg e Perm.full bs xs n hL hn hov tys s₀.mem s₀ using hpos
    exact T.le_wp o s h ⟨hs, hna, hc hpos, hA, hf, hW⟩

/-- **`sum_back` at a call site** (`spec_of_contract_rel_total` over `sum_back_spec`): a caller
meeting the precondition, its memory well formed, continues at the sum, from every state
`St.KeptR` relates to its own. -/
theorem sum_back_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0) (e : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : NoOv xs) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (0 < xs.length → s.CallerPasses e false) ∧
          IntArr s.mem 32 4 4 (below e xs.length) xs ∧
          NoArgFrag (storedBytes s.mem (below e xs.length) (xs.length * 4)) ∧ s.mem.Wf) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val (bsum xs xs.length)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (P := fun _ s _ => g ∉ s.active ∧
      (0 < xs.length → s.CallerPasses e false) ∧ IntArr s.mem 32 4 4 (below e xs.length) xs ∧
      NoArgFrag (storedBytes s.mem (below e xs.length) (xs.length * 4)) ∧ s.mem.Wf)
    (fun s₀ => sum_back_spec mdl g hg e xs n hL hn hov tys s₀) Q EU

/-- **The call is safe** (`SafeCallStrip`: no UB at any oracle, never `unsupported`, `illFormed`,
an exit or a trap) under `sum_back_spec`'s precondition, the caller's memory well formed. Stated
for the binary built without the module's alias metadata (`strip`): the text carries `!tbaa`, and
the claim with it (`SafeCall`) waits for the alias judgement's proof rules. -/
theorem sum_back_safe (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0) (e : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : NoOv xs) (tys : List Ty) (s₀ : St) (hna : g ∉ s₀.active)
    (hc : 0 < xs.length → s₀.CallerPasses e false)
    (harr : IntArr s₀.mem 32 4 4 (below e xs.length) xs)
    (hf : NoArgFrag (storedBytes s₀.mem (below e xs.length) (xs.length * 4))) (hw : s₀.mem.Wf) :
    SafeCallStrip mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩ s₀ := by
  apply safeCallAt_of_wp_total
  intro o
  have := (sum_back_spec (w := w) mdl g hg e xs n hL hn hov tys s₀).le_wp o s₀ []
    ⟨rfl, hna, hc, harr, hf, hw⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

/-- **A caller's array, passed by its end**: `a` pointing to the `int`s `xs`, the pointer
`a + 4 |xs|` (`main`'s `a + 4`) has them just below it. -/
theorem IntArr.below_end {m : Mem} {a : Ptr} {xs : List (BitVec 32)} (h : IntArr m 32 4 4 a xs) :
    IntArr m 32 4 4 (below (a.add (xs.length * 4)) xs.length) xs := by
  have e : below (a.add (xs.length * 4)) xs.length = a := by
    obtain ⟨-, K, -, h1, h2⟩ := h.1
    have hz : ((xs.length * 4 : Nat) : Int) + -((xs.length : Int) * 4) = ((0 : Nat) : Int) := by
      omega
    rw [below, ← ptrAddZ_natCast, ptrAddZ_addZ a _ _ (by omega) (by omega), hz, ptrAddZ_natCast]
    simp [Ptr.add]
  rw [e]; exact h

/-- **`main`'s call** `sum_back(a + 4, 4)`, `a = {3, 5, 7, 11}`: no `nsw` overflow, and the sum
is `1·11 + 2·7 + 3·5 + 4·3 = 52`. -/
theorem main_call_args : NoOv [3#32, 5#32, 7#32, 11#32] ∧ (4#32).msb = false ∧
    bsum [3#32, 5#32, 7#32, 11#32] 4 = 52#32 :=
  ⟨by unfold NoOv; decide, by decide, by decide⟩

/-- **Mutant `neg_offset_under`** (`sum_back(a + 4, 5)`): there are no `N` ints below a pointer
whose offset in its block is less than `4 N` (`a + 4` is at offset 16, `N = 5` needs 20), so
`sum_back_spec`'s precondition fails. -/
theorem under_pre_fails {m : Mem} {e : Ptr} {xs : List (BitVec 32)}
    (he : e.off.toNat < xs.length * 4) : ¬ IntArr m 32 4 4 (below e xs.length) xs := by
  intro h
  have := (below_off h.1).1
  omega

/-- The mutant's instance: `a + 4` (offset 16) and five elements. -/
theorem under_pre_fails_main {m : Mem} {e : Ptr} (he : e.off.toNat = 16)
    {xs : List (BitVec 32)} (h5 : xs.length = 5) : ¬ IntArr m 32 4 4 (below e xs.length) xs :=
  under_pre_fails (by omega)

end

end CaseStudies.Control.NegOffsetKit
