import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.BodyWalk

/-!
# B2 `sum`: the sum of an `int` array

```c
int sum(const int *a, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += a[i];
  return s;
}
```

Clang's default `-O1` (`bench/b2/ll/sum.O1.ll`; `-O2` without vectorisation, `sum.O2nv.ll`, gives
the same body; default `-O2` vectorises it): a rotated loop over an `i64` induction variable,
`getelementptr inbounds nuw [4 x i8]`, `load i32`, `add nsw`. The inferred attributes: `%a` is
`nofree readonly captures(none)`, the function `nofree norecurse nosync nounwind memory(argmem:
read)`. Entering roots a non-null `%a` (`sumArg`); the loads through it pass the effect check by
the top activation (`argmem: read`, a `readonly` shadow) and, for the caller's roots, as the
caller's activations judged the caller's pointer (`ArgPassR`). A null `%a` (an empty array) gets no
root.

**Contract** (`sum_rel`, call-site form `sum_rel_call_of_native`): for `a` (it may carry roots)
pointing to the `int`s `xs` (`IntArr`; null if `xs` is empty, `IntArrOrNull`), `n = |xs|` and no
partial sum overflowing (`NoOv`, the `add nsw`), the call returns `psum xs |xs|`, gives the caller
its stack, blocks and contents back (`St.KeptR`: the root flag and the next activation id may grow)
and terminates; no UB. It holds in every module that contains `sum`, from every caller state with a
well-formed memory (`Mem.Wf`) where `sum` is not active (`norecurse`) and whose activations let the
reads through `a` pass (`StG.CallerPasses`): an unattributed caller with an untagged `a`
(`sum_spec`, `sum_call`), an `-O1` caller passing its own parameter's pointer (`SumCaller.lean`) or
a constant.

**Proof, over owned memory** (local triples through `stL`, no whole-state proof underneath): the
entry (`ltripleL_enterFn`), the body under `sum`'s own `memory(argmem: read)` activation in body
mode (`LTriple.runBM_body`, each block walked by `llvm_bwalk`), each load's effect check by its
whole-state guard `EffectOK`, from the reader's facts, the load by the body form of its local
specification over the owned bytes (`body_loadInt32G_stored`), the `ret`'s frame pop
(`body_popFrame_kept`).

- **`sum_call_bytes`**: the array owned as the bytes stored there, whatever they are, at any
  permission (a reader's share), with its read guards read off a snapshot (`ownStoredG`), and read
  as the `int`s `xs` (`ReadsInts`, a fact on the state). The cut map is the guarded reader's
  template (`IR/Own/StoredInts.lean`): its functional part per label (`envS`), the reader's state
  facts (`ReadInvG`) and the owned bytes.
- **`sum_call_local`**: its corollary over the `int`s' data bytes (`ownInts`) with the guards in the
  caller's state (`ArrOK`).
- **`sum_call_nil`**: an empty array, null or not, owning nothing; its body (`sum_body_nil`) is
  walked by `llvm_lvcgen` block by block over `cutOf`, not in body mode.
- **The whole-state statements** (`sum_rel`, `sum_spec`, and their call-site forms), from the two
  contracts, with `Mem.Wf` at the call (`IR/Own/Bridge.lean`).

Every caller of `sum` is proved over owned memory (`SumCaller.lean`, `WriterCaller.lean`,
`Main.lean`) and calls `sum_call_bytes` and `sum_call_nil` at its call sites.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace BenchProofs.B2.Sum

ll_def sumMod "; ModuleID = 'sum.c'
source_filename = \"sum.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @sum(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp4 = icmp sgt i32 %n, 0
  br i1 %cmp4, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  %s.0.lcssa = phi i32 [ 0, %entry ], [ %add, %for.body ]
  ret i32 %s.0.lcssa

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %s.05 = phi i32 [ 0, %for.body.preheader ], [ %add, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %add = add nsw i32 %0, %s.05
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"Homebrew clang version 23.1.3\"}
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

section
variable [Who]

/-- The sum of the first `k` elements, in the loop's order (`a[i] + s`). -/
def psum (xs : List (BitVec 32)) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => xs.getD k 0 + psum xs k

/-- No partial sum overflows: the `add nsw` never makes poison. -/
def NoOv (xs : List (BitVec 32)) : Prop :=
  ∀ k < xs.length, (xs.getD k 0).saddOverflow (psum xs k) = false

/-- The measure: the loop runs `|xs| - i` more times. -/
def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, _) => L + 2
  | (2, ρ) => L + 1 - Val.natD (ρ.getD 4 .unit)
  | _ => 0

/-- The activations `bindRoots` prunes the argument's roots over, entering `sum` from `s₀`. -/
abbrev sumActs (s₀ : St) : List Act := (sumMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `sum`'s body receives for the caller's `a`: its roots pruned, under the new root
`arg s₀.nextAct 0 none` (`captures(none)`). -/
abbrev sumArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (sumActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (sumActs s₀)).tags }

end

section
variable {w : Who}

theorem psum_succ (xs : List (BitVec 32)) (k : Nat) (h : k < xs.length) :
    psum xs (k + 1) = xs[k] + psum xs k := by
  simp [psum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem len_lt (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) : xs.length < 2 ^ 31 := by
  have := (BitVec.msb_eq_false_iff_two_mul_lt).mp hn; omega

theorem sum_rootVals (a : Ptr) (hb : a.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} sumMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀ =
      [.ptr (.val (sumArg a s₀)), .int 32 (.val n)] := by
  root_simp [hb, sumActs]

end

/-! ## The contracts over owned memory -/

section Native

open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

attribute [local lvcgen_measure] μ

section
variable [Who]

/-- **What every block keeps inside the call of `sum`** (function `g`) from `s₀`: the guarded
reader's state facts (`ReadInvG`) of the array at `%a`. -/
abbrev InvS (g : FnId) (s₀ : St) (p : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (sumArg p s₀) xs.length

/-- **The functional part of the cut map** inside the call, `q` the array's pointer as the body
receives it, `K` the state facts and the owned memory; labels (`sumMod.labels_f0`): 0 `%entry`,
1 `%for.body.preheader`, 2 `%for.body` (the index below the length, the accumulator the sum of the
elements it passed), 3 `%for.cond.cleanup`. Of an empty array only the entry and the exit are
reached. -/
def envS (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ K
  | (1, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), c] ∧ 0 < xs.length ∧ K
  | (2, ρ), K => ∃ c i, ρ = #[.ptr (.val q), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), .int 32 (.val (psum xs i.toNat))] ∧
      i.toNat < xs.length ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), c,
      .int 32 (.val (psum xs xs.length))] ∧ K
  | _, _ => False

/-- **What the caller gives of the array** in `sum_call_local`: its range readable and aligned,
room for it. -/
def ArrOK (m : Mem) (q : Ptr) (n : Nat) : Prop :=
  RangeOK (globOf m) q n ∧ AlignOK (globOf m) q 4 ∧ Room m q n

/-- **`sum`'s block `l` inside the call from `s₀`, over any state facts `Φ` and owned memory `S`**
(`BlockTriple`), `q` the array's pointer as the body receives it: from the cut map to a jump into
it with the measure down, or to the return of the sum, `S` given back and the caller its state
(`St.KeptR s₀`). The empty array's entry and exit (`blk0`, `blk3`) are proved in this form, walked
by `llvm_lvcgen` (`sum_body_nil`). -/
abbrev BTOf (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (Φ : St → Prop) (S : LProp) (call : CallTarget → M Ret) (l : Label) (ρ : Env) : Prop :=
  BlockTriple stL (fnBody {} mdl call g sumMod.f0) (cutOf (envS q xs n) Φ S) (μ xs.length)
    (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧ S r)
    (fun _ _ _ _ => False) DivPost.total (l, ρ)

end

section
variable {w : Who}

section Blocks
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
  (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret)

theorem blk0 (q : Ptr) (Φ : St → Prop) (S : LProp) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BTOf mdl g s₀ q xs n Φ S call 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_lvcgen [cutOf, envS]
  vcs_eq 1
  · rename_i hc _ _
    simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
    have hz : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hc; omega)
    subst hz
    exact ⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump, psum]⟩

theorem blk3 (q : Ptr) (Φ : St → Prop) (S : LProp) (hkept : ∀ s, Φ s → InCallKept g s₀ s)
    (ρ : Env) : BTOf mdl g s₀ q xs n Φ S call 3 ρ := by
  have htop : ∀ s, Φ s → TopFrameEmpty s.mem := fun s h => (hkept s h).frame
  llvm_lvcgen [cutOf, envS] specs [ltripleL_popFrame_kept s₀ Φ hkept] using htop

end Blocks

/-! ## The body over the guarded stored bytes, in body mode

One frame `R`, each block stated from its entry in the cut map `cutBody` of the functional part `envS`
(the environment `ρ` free), opened by `llvm_bwalk` (or `llvm_bentry`) into the body's state
`Body stL R [S] Φ s` (`S` the guarded stored bytes, `Φ` the reader's state facts) over a literal
environment and walked over the whole state. -/

section BodyMode

section
variable [Who]

/-- **`sum`'s block `l` in body mode**, at the frame `R`: from its entry in the cut map `cutBody` to a
return of the sum (the caller its state, `St.KeptR s₀`, the bytes given back) or a jump into `cutBody`
with the measure down; `runBM_body`'s block, as it states it. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (Φ : St → Prop) (S : LProp) (call : CallTarget → M Ret) (R : LProp) (l : Label) (ρ : Env) :
    Prop :=
  ⦃cutBody stL (envS q xs n) Φ [S] R (l, ρ)⦄ fnBody {} mdl call g sumMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
      FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ S r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutBody stL (envS q xs n) Φ [S] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte)
  (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret) (R : LProp)

theorem blk0B (Φ : St → Prop) (S : LProp) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (ρ : Env) : BB mdl g s₀ q xs n Φ S call R 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutBody, envS, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump], by simp at hc; omega,
      hb⟩
  case vc4 =>
    simp only [cutBody, envS, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    have hz : xs.length = 0 := by simp at hc; omega
    exact ⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump, hz, psum], hb⟩

theorem blk1B (Φ : St → Prop) (S : LProp) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n Φ S call R 1 ρ := by
  llvm_bentry
  rename_i h0
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutBody, envS, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    exact ⟨c, 0#64, by simp [Env.jump, psum], by simpa using h0, hb⟩

/-- The loop body: the load through the body form of its local spec, the effect check as the
original's (`EffectOK`, from the reader's facts). -/
theorem blk2B (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 32 (globOf s₀.mem) q bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (ρ : Env) :
    BB mdl g s₀ q xs n (ReadInvG g s₀ q xs.length) (ownStoredG m₀ 32 q π .read 4 xs.length bs)
      call R 2 ρ := by
  llvm_bentry
  rename_i hix
  have hL31 := len_lt xs n hL hn
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  have hovD : (xs.getD i.toNat 0#32).saddOverflow (psum xs i.toNat) = false := hov _ hix
  have h0 : 0 < xs.length := by omega
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32G_stored (π := π) (acc := .read)
      (L := xs.length) (ReadInvG g s₀ q xs.length) (fun _ h => h.kept hK₀)
      (fun _ h => h.readsInts hR₀) i.toNat hix rfl DivPost.total) R
      [ownStoredG m₀ 32 q π .read 4 xs.length bs] [ownStoredG m₀ 32 q π .read 4 xs.length bs]
      [] [] rfl rfl]
    using hs1, hu1, hovD
  case vc1 =>
    rename_i hb
    rw [Logic.allocSize_arr4_i8]
    exact hb.facts.room32 hK₀ (hb.head_fact fun _ h => h.1) hix
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  all_goals simp only [Logic.eval_add, Logic.icmp_eq, hs1, hu1, Bool.false_and,
    Bool.and_false, Bool.or_false, PVal.poisonIf_false]
  case vc3 => simp [μ, Env.jump]; omega
  case vc5 => simp [μ, Env.jump, hi1]; omega
  case vc4 =>
    simp only [cutBody, envS]
    refine ⟨c, ?_, hb'⟩
    have hx : xs.length = i.toNat + 1 := by omega
    simp [Env.jump, hx, psum, List.getD_eq_getElem?_getD]
  case vc6 =>
    simp only [cutBody, envS]
    refine ⟨c, i + 1#64, ?_, by rw [hi1]; omega, hb'⟩
    simp [Env.jump, hi1, psum, List.getD_eq_getElem?_getD]

/-- The exit: the frame pop through the body form of `ltripleL_popFrame_kept`. -/
theorem blk3B (Φ : St → Prop) (S : LProp) (hkept : ∀ s, Φ s → InCallKept g s₀ s) (ρ : Env) :
    BB mdl g s₀ q xs n Φ S call R 3 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_kept s₀ Φ hkept DivPost.total) R [S]]
  rename_i hb
  exact hb.toPost1 rfl

end

end BodyMode

/-- **`sum`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` owned at `π` with their read guards
(read off a snapshot `m₀` whose guards `s₀` keeps) and read as `xs` in `s₀`, total: it returns the
sum, gives the bytes back and the caller its state (`St.KeptR s₀`); no UB. Proved in body mode
(`LTriple.runBM_body`) over the cut map `cutBody` of `envS`, each block its own lemma from its entry in
the cut map (`blk0B`-`blk3B`). -/
theorem sum_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (sumArg p s₀) bs xs) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g sumMod.f0)
        (0, #[.ptr (.val (sumArg p s₀)), .int 32 (.val n)]))
      (fun _ s _ r => InvS g s₀ p xs s ∧ ownStoredG m₀ 32 (sumArg p s₀) π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 (sumArg p s₀) π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envS (sumArg p s₀) xs n) (InvS g s₀ p xs)
      [ownStoredG m₀ 32 (sumArg p s₀) π .read 4 xs.length bs] R) (μ xs.length) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B (hL := hL) (hn := hn) ..
  | 1 => exact blk1B (hn := hn) ..
  | 2 => exact blk2B (hK₀ := hK₀) (hR₀ := hR₀) (hL := hL) (hn := hn) (hov := hov) ..
  | 3 => exact blk3B (hkept := fun _ h => h.inK) ..
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The entry, run from the caller state `s₀`: `%a` rooted (`sumArg p s₀`), inside the call. -/
theorem enter_invS (g : FnId) (p : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (s₀ : St)
    (hc : 0 < xs.length → s₀.CallerPasses p false) (hb : p.blk ≠ 0)
    (hroot : rootsNeeded {} sumMod.f0 {} [.ptr (.val p), .int 32 (.val n)] = true) :
    InvS g s₀ p xs (enterR {} g sumMod.f0 {} [.ptr (.val p), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g sumMod.f0 {} [.ptr (.val p), .int 32 (.val n)] s₀).2.mem.blocks =
      s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} g sumMod.f0 {} [.ptr (.val p), .int 32 (.val n)] s₀).2.mem.contents =
      s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun h0 => ArgPassR.ofEntered he (hc h0) (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [hb])⟩

/-- **`sum` over the array's stored bytes**, total correctness, at default `-O1`: in every module
`mdl` that has `sum` as its function `g`, from a caller state `s₀` where `sum` is not active
(`norecurse`) and, for a non-empty array, whose activations let a read through `p` pass
(`StG.CallerPasses p false`; `p` may carry roots), with the bytes `bs` stored from `p` owned at `π`
with the read guards of `|xs|` `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the
caller's state keeps) and read as the `int`s `xs` (`ReadsInts`: data bytes, or the fragments of a
stored pointer read as their address bytes; `n = |xs|`, no partial sum overflowing), the call
returns the sum, gives the bytes back and the caller its stack, blocks and bytes (`St.KeptR`); no
run has UB or diverges. Any other owned memory passes the call (the frame rule). -/
theorem sum_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0) (p : Ptr)
    (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses p false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (sumArg p s₀)), .int 32 (.val n)] ∧
        (InvS g s₀ p xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val p), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (sumArg p s₀)), .int 32 (.val n)] ∧
        InvS g s₀ p xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) p bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 p π .read 4 xs.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : p.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} sumMod.f0 {} [.ptr (.val p), .int 32 (.val n)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [sum_rootVals p hb n s]
    · exact ⟨enter_invS g p xs n s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((sum_body_rooted mdl g s₀ m₀ hK₀ p π bs xs hR₀ n hL hn hov _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-- `ArrOK` gives the read guards of the array's `int`s. -/
theorem ArrOK.intsOK {m : Mem} {q : Ptr} {L : Nat} (h : ArrOK m q (L * 4)) :
    IntsOK m 32 q 4 L .read :=
  ⟨h.2.2, fun i hi => by
    simpa using h.1.accessOK (d := i * 4) (sz := 4) (by omega) h.2.1.1 (by
      have := h.2.1.2; omega)⟩

/-- **`sum`, total correctness, at default `-O1`, from any caller that lets it read `p`, over
owned memory**: `sum_call_bytes` with the `int`s' data bytes (`ownInts`), which read as the `int`s,
and the guards in the caller's state. From a caller state `s₀` where `sum` is not active
(`norecurse`) and, for a non-empty array, whose activations let a read through `p` pass
(`StG.CallerPasses p false`; `p` may carry roots), with the array's range readable and aligned and
room for it, and the `int`s `xs` owned at `π` from `p` (`n = |xs|`, no partial sum overflowing),
the call returns the sum, gives the array back and the caller its stack, blocks and bytes
(`St.KeptR`); no run has UB or diverges. Any other owned memory passes the call (the frame rule). -/
theorem sum_call_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0) (p : Ptr)
    (π : Perm) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses p false) ∧
        ArrOK s.mem p (xs.length * 4)) ∧ ownInts 32 p π xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownInts 32 p π xs r)
      (fun _ _ _ _ => False) DivPost.total :=
  (sum_call_bytes mdl g hg p π (intBytes 32 xs) xs n hL hn hov tys s₀.mem s₀).conseq
    (fun _ s _ _ ⟨⟨hs, hna, hc, hA⟩, hr⟩ => by
      subst hs
      exact ⟨⟨rfl, hna, hc, .refl _, readsInts_intBytes (by decide) _ _ _ (by
        obtain ⟨-, -, -, -, h2⟩ := hA.2.2; simp only [Ty.storeSize_int]; omega)⟩, hA.intsOK, hr⟩)
    (fun _ _ _ _ _ ⟨hv, _, hr⟩ => ⟨hv, hr⟩) (fun _ _ _ _ h => h)

/-! ## The empty array -/

/-- **`sum`'s body on an empty array**, its pointer `a` whatever it is: it returns `0` and gives
the caller its state (`St.KeptR s₀`); no UB. Walked by `llvm_lvcgen` over `cutOf`: the functional
part `envS` at `a`, the state inside the call unchanged (`InCallKept`) and nothing owned. The entry
and the exit are `blk0` and `blk3` (`BTOf`), and the loop's labels are not reached (`0 < |[]|`
fails). -/
theorem sum_body_nil (mdl : Module) (g : FnId) (s₀ : St) (a : Ptr) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g sumMod.f0) (0, #[.ptr (.val a), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0#32)) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total_of (cutOf (envS a [] 0#32) (InCallKept g s₀) emp) (μ 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 => exact blk0 mdl g s₀ [] 0#32 call a _ emp rfl rfl ρ
  | 1 => exact LTriple.of_cutOf_false fun _ ⟨_, _, h, _⟩ => Nat.lt_irrefl 0 h
  | 2 => exact LTriple.of_cutOf_false fun _ ⟨_, i, _, h, _⟩ => Nat.not_lt_zero i.toNat h
  | 3 => exact blk3 mdl g s₀ [] 0#32 call a _ emp (fun _ h => h) ρ
  | _ + 4 => exact LTriple.of_cutOf_false fun _ h => h

/-- **`sum` on an empty array**, total correctness, at default `-O1`: in every module `mdl` that
has `sum` as its function `g`, from a caller state `s₀` where `sum` is not active and the
pointer's block exists (the entry's check; `p` null or not, with or without roots: no element is
read), owning nothing, the call returns `0` (`psum [] 0`) and gives the caller its stack, blocks and
bytes (`St.KeptR`); no run has UB or diverges. -/
theorem sum_call_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0) (p : Ptr)
    (xs : List (BitVec 32)) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? p.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      (∃ a, ρ = #[.ptr (.val a), .int 32 (.val 0#32)]) ∧ InCallKept g s₀ s ∧ emp r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val p), .int 32 (.val 0#32)] {}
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
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (sumMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : p.blk = 0
    · have hroot : rootsNeeded {} sumMod.f0 {} [.ptr (.val p), .int 32 (.val 0#32)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨p, rfl⟩
    · have hroot : rootsNeeded {} sumMod.f0 {} [.ptr (.val p), .int 32 (.val 0#32)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [sum_rootVals p hb _ s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨a, hρ⟩ => ?_
    subst hρ
    exact sum_body_nil mdl g s₀ a _

/-! ## The whole-state statements, from the native contracts

`sum_rel` asks the array as loads see it, or null when empty (`IntArrOrNull`). A non-empty array
(`IntArr`) gives what `sum_call_bytes` asks: its stored bytes, owned in full and read as its values
whatever they are (`own_storedInts_of_intArr`), its read guards (`IntArr.intsOK`), read off the
caller's own state (the snapshot is `s₀.mem`, so `GuardsKept` holds by reflexivity). An empty one,
null or not, gives what `sum_call_nil` asks: its block (`IntArrOrNull.blk_isSome`). The one added
hypothesis is `Mem.Wf` at the call: a local triple says nothing of a memory outside the invariant.
`llvm_from_native` finds each of these facts. `sum_call_local`, over data bytes (`ownInts`), is
narrower: it excludes an array stored as the fragments of a pointer, which `IntArr` reads as its
address bytes. -/

/-- **`sum`, total correctness, relative to its caller, from any caller that lets the reads through
`a` pass** (default `-O1`: `%a` is `nofree readonly captures(none)`, the function `nofree norecurse
nosync nounwind memory(argmem: read)`): in every module `mdl` that has `sum` as its function `g`,
from any caller state `s₀` with a well-formed memory where `sum` is not active (its `norecurse`)
and, for a non-empty array, whose activations let a read through `a` pass (`StG.CallerPasses a
false`: an unattributed caller with an untagged `a`, `StG.CallerPasses.of_untaggedFree`; an `-O1`
caller passing its own parameter's pointer, `StG.CallerPasses.ofEntered`, its own `alloca`,
`.stack`, a constant, `.const`, or a mutable global under `memory(read)`, `.untagged`), with `a`
pointing to the `int`s `xs` (or null, if `xs` is empty; `a` may carry roots), `n = |xs|` and no
partial sum overflowing: the call, whatever the argument types and with no call-site attribute,
returns the sum, gives the caller its stack, blocks and contents back (`St.KeptR`: entering roots
`%a`, so the root flag and the next activation id may grow), and no run has UB or diverges. From
the native contracts: `sum_call_bytes` for a non-empty array, `sum_call_nil` for an empty one. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem sum_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses a false) ∧
      IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hW, hf⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native sum_call_nil mdl g hg a xs hx n hL tys s₀
    exact T.le_wp o s h ⟨hs, hna, hA.blk_isSome, hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧
          IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native fun bs => sum_call_bytes mdl g hg a Perm.full bs xs n hL hn hov tys s₀.mem s₀
        using hpos
    exact T.le_wp o s h ⟨hs, hna, hc hpos, hA.arr hpos, hW, hf⟩

/-- **`sum` at a call site, from any caller that lets the reads through `a` pass**
(`spec_of_contract_rel_total` over `sum_rel`): a caller in state `s` that meets `sum_rel`'s
precondition, `Mem.Wf` included, continues at the sum, from every state that `St.KeptR` relates to
`s`. -/
theorem sum_rel_call_of_native (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (0 < xs.length → s.CallerPasses a false) ∧
          IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val (psum xs xs.length)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (P := fun _ s _ => g ∉ s.active ∧
      (0 < xs.length → s.CallerPasses a false) ∧ IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4)))
    (fun s₀ => sum_rel mdl g hg a xs n hL hn hov tys s₀) Q EU

/-- **`sum` from an unattributed caller** (`sum_rel` with `StG.CallerPasses.of_untaggedFree`): from
any caller state `s₀` with a well-formed memory where `sum` is not active, whose activations
restrict no access based on none of their parameters (`StG.untaggedFree`; roots may exist elsewhere
in the run) and whose activation ids are fresh (`StG.IdsBelow`), with `a` carrying no root.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem sum_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0)
    (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, harr, hW, hf⟩ =>
    (sum_rel mdl g hg a xs n hL hn hov tys s₀).le_wp o s h
      ⟨hs, hna, fun _ => .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), harr, hW, hf⟩⟩

/-- **`sum` at a call site, from an unattributed caller** (`spec_of_contract_rel_total` over
`sum_spec`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem sum_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sumMod.f0)
    (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
          IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val (psum xs xs.length)))) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_rel_total (P := fun _ s _ => g ∉ s.active ∧ (s.untaggedFree = true ∧
      s.IdsBelow ∧ s.addrs.errno = none) ∧ IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4)))
    (fun s₀ => sum_spec mdl g hg a ha xs n hL hn hov tys s₀) Q EU

end

end Native

end BenchProofs.B2.Sum
