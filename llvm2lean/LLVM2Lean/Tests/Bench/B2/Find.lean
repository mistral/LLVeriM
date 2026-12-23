import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.StoredInts

/-!
# B2 `find`: linear search with an early exit

```c
int find(const int *a, int n, int key) {
  for (int i = 0; i < n; i++)
    if (a[i] == key) return i;
  return -1;
}
```

Clang's default `-O1` (`bench/b2/ll/find.O1.ll`): the loop has two exits, the early `return i`
through a `trunc nuw nsw` of the `i64` counter, and the merge block's `phi` of `-1`, `i`, `-1`. The
inferred attributes make `%a` `nofree readonly captures(none)` and the function `nofree norecurse
nosync nounwind memory(argmem: read)`: entering gives `%a` a root (`arg id 0 .none`) above the
roots the caller's pointer carries, and the activation the right to read only through it.

**The native contracts** are local triples through `stL`, with no whole-state proof underneath, as
`B2/Sum.lean`'s: the entry (`ltripleL_enterFn`), the body under the function's own activation in
body mode (`LTriple.runBM_body`, each block walked by `llvm_bwalk`), the load's effect check by its
whole-state guard `EffectOK`, from the reader's facts, the load by the body form of its local
specification over the owned bytes (`body_loadInt32G_stored`), the `ret`'s frame pop
(`body_popFrame_kept`).
- **`find_call_bytes`**: the array owned as the bytes stored there, whatever they are, at any
  permission, with its read guards read off a snapshot (`ownStoredG`), and read as the `int`s `xs`
  (`ReadsInts`, a fact on the state). The call returns the index of the first `key` in `xs`
  (`List.findIdx?`), or `-1` if there is none, gives the bytes back and the caller its stack, blocks
  and bytes (`St.KeptR`); total, no UB. The blocks other than the probe (`blk2B`) are proved once
  over any state facts and owned memory (`BB`), for this contract and the empty array alike.
- **`find_call_nil`**: an empty array, owning nothing; the call returns `-1`.
- **The original statements** (`find_rel`, `find_kept`, `find_spec`) follow from the two with
  `Mem.Wf` at the call (`IR/Own/Bridge.lean`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.Find

open MProp

ll_def findMod "; ModuleID = 'find.c'
source_filename = \"find.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @find(ptr nofree noundef readonly captures(none) %a, i32 noundef %n, i32 noundef %key) local_unnamed_addr #0 {
entry:
  %cmp.not5 = icmp sgt i32 %n, 0
  br i1 %cmp.not5, label %for.body.preheader, label %cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.body:                                         ; preds = %for.body.preheader, %for.inc
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.inc ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %cmp1 = icmp eq i32 %0, %key
  br i1 %cmp1, label %cleanup.loopexit.split.loop.exit, label %for.inc

for.inc:                                          ; preds = %for.body
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %cleanup, label %for.body, !llvm.loop !10

cleanup.loopexit.split.loop.exit:                 ; preds = %for.body
  %1 = trunc nuw nsw i64 %indvars.iv to i32
  br label %cleanup

cleanup:                                          ; preds = %cleanup.loopexit.split.loop.exit, %for.inc, %entry
  %spec.select = phi i32 [ -1, %entry ], [ %1, %cleanup.loopexit.split.loop.exit ], [ -1, %for.inc ]
  ret i32 %spec.select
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

/-- The result: the first index holding `key`, or `-1`. -/
def res (xs : List (BitVec 32)) (key : BitVec 32) : BitVec 32 :=
  match xs.findIdx? (· == key) with
  | some i => BitVec.ofNat 32 i
  | none => -1#32

/-- No element before `i` is `key`. -/
def Before (xs : List (BitVec 32)) (key : BitVec 32) (i : Nat) : Prop :=
  ∀ j (h : j < xs.length), j < i → xs[j] ≠ key

/-- The measure: two steps per iteration left (`%for.body`, then `%for.inc`). -/
def μ (L : Nat) : Label × Env → Nat
  | (0, _) => 2 * L + 4
  | (1, _) => 2 * L + 3
  | (2, ρ) => 2 * (L - Val.natD (ρ.getD 5 .unit)) + 2
  | (3, ρ) => 2 * (L - Val.natD (ρ.getD 5 .unit)) + 1
  | (4, _) => 1
  | _ => 0

end

section
variable {w : Who}

theorem res_none (xs : List (BitVec 32)) (key : BitVec 32) (h : Before xs key xs.length) :
    res xs key = -1#32 := by
  have : xs.findIdx? (· == key) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa using h j hj hj
  simp [res, this]

theorem res_some (xs : List (BitVec 32)) (key : BitVec 32) (i : Nat) (hi : i < xs.length)
    (hk : xs[i] = key) (h : Before xs key i) : res xs key = BitVec.ofNat 32 i := by
  have : xs.findIdx? (· == key) = some i :=
    List.findIdx?_eq_some_iff_getElem.mpr ⟨hi, by simpa using hk, fun j hji => by
      simpa using h j (Nat.lt_trans hji hi) hji⟩
  simp [res, this]

end

section
variable [Who]

/-- The activations the entry prunes the argument's roots over (`rootArgs`): the new one above
the caller's. -/
abbrev acts (s₀ : St) : List Act := (findMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- **The pointer the body receives for the caller's `a`** (`rootVals`): `a`'s roots, pruned
(`Ptr.pruneRoots`), under the root `arg s₀.nextAct 0 .none` (`captures(none)` keeps nothing). -/
abbrev ar (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (acts s₀)).tags }

end

section
variable {w : Who}

theorem rootVals_eq (a : Ptr) (hb : a.blk ≠ 0) (n key : BitVec 32) (s₀ : St) :
    rootVals {} findMod.f0 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)] s₀ =
      [.ptr (.val (ar a s₀)), .int 32 (.val n), .int 32 (.val key)] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

end

attribute [local lvcgen_measure] μ

section
variable [Who]

/-- **What every block keeps inside the call of `find`** (function `g`) from `s₀`: the guarded
reader's state facts (`ReadInvG`) of the array at `%a`. -/
abbrev InvF (g : FnId) (s₀ : St) (p : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (ar p s₀) xs.length

/-- **The functional part of the cut map** inside the call, `q` the array's pointer as the body
receives it, `K` the state facts and the owned memory; labels (`findMod.labels_f0`): 0 `%entry`,
1 `%for.body.preheader`, 2 `%for.body`, 3 `%for.inc`, 4 `%cleanup.loopexit.split.loop.exit`,
5 `%cleanup`. No element before the index is `key` (`Before`); at 4 the element at the index is.
Of an empty array only the entry and the exit are reached. -/
def envF (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key)] ∧ K
  | (1, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c] ∧
      0 < xs.length ∧ K
  | (2, ρ), K => ∃ c i, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i)] ∧ i.toNat < xs.length ∧
      Before xs key i.toNat ∧ K
  | (3, ρ), K => ∃ c i g x d, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), g, x, d] ∧ i.toNat < xs.length ∧
      Before xs key (i.toNat + 1) ∧ K
  | (4, ρ), K => ∃ c i g x d, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), g, x, d] ∧ i.toNat < xs.length ∧
      xs.getD i.toNat 0 = key ∧ Before xs key i.toNat ∧ K
  | (5, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c,
      .int 32 (.val (res xs key))] ∧ K
  | _, _ => False

end

section
variable {w : Who}

/-! ## The blocks in body mode

One frame `R`, each block stated from its entry in the cut map `cutBody` of `envF` (the environment `ρ`
free), opened by `llvm_bwalk` (or `llvm_bentry`) into the body's state `Body stL R [S] Φ s` over a
literal environment and walked. -/

section
variable [Who]

/-- **`find`'s block `l` in body mode** at the frame `R`: from its entry in the cut map `cutBody` to the
return of the result, `S` given back and the caller its state, or a jump into `cutBody` with the
measure down; `runBM_body`'s block, as it states it. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
    (Φ : St → Prop) (S : LProp) (call : CallTarget → M Ret) (R : LProp) (l : Label) (ρ : Env) :
    Prop :=
  ⦃cutBody stL (envF q xs n key) Φ [S] R (l, ρ)⦄ fnBody {} mdl call g findMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s) ∧ S r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutBody stL (envF q xs n key) Φ [S] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
  (call : CallTarget → M Ret) (Φ : St → Prop) (S R : LProp)

theorem blk0B (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutBody, envF, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨_, by env_eq, by simp at hc; omega, hb⟩
  case vc4 =>
    have hz : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hc; omega)
    subst hz
    simp only [cutBody, envF, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump, res], hb⟩

theorem blk1B (hn : n.msb = false) (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 1 ρ := by
  llvm_bentry
  rename_i h0
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutBody, envF, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    exact ⟨c, 0#64, by env_eq, by simpa using h0, fun _ _ h => absurd h (by simp), hb⟩

theorem blk3B (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 3 ρ := by
  llvm_bentry
  rename_i hiL hB
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk using hs1, hu1
  all_goals rename_i hb hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ, Env.jump, hi1]; omega
  case vc2 =>
    have hx : i.toNat + 1 = xs.length := by omega
    simp only [cutBody, envF]
    refine ⟨c, ?_, hb⟩
    rw [res_none xs key (by rwa [← hx])]
    simp [Env.jump]
  case vc4 =>
    simp only [cutBody, envF]
    exact ⟨c, i + 1#64, by env_eq, by rw [hi1]; omega, by rw [hi1]; exact hB, hb⟩

theorem blk4B (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 4 ρ := by
  llvm_bentry
  rename_i hiL hk hB
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have ht1 : (BitVec.setWidth 64 (BitVec.setWidth 32 i) != i) = false := by
    simp only [bne_eq_false_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth]; omega
  have ht2 : (BitVec.signExtend 64 (BitVec.setWidth 32 i) != i) = false := by
    have hm : (BitVec.setWidth 32 i).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth]; omega
    simp only [bne_eq_false_iff_eq, BitVec.signExtend_eq_setWidth_of_msb_false hm,
      ← BitVec.toNat_inj, BitVec.toNat_setWidth]; omega
  have hw : BitVec.setWidth 32 i = BitVec.ofNat 32 i.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  llvm_bwalk using ht1, ht2
  all_goals rename_i hb
  case vc1 => simp [μ]
  case vc2 =>
    simp only [cutBody, envF]
    refine ⟨c, ?_, hb⟩
    rw [res_some xs _ i.toNat hiL (by simpa [hiL] using hk) hB, ← hw]
    simp [Env.jump]

theorem blk5B (hkept : ∀ s, Φ s → InCallKept g s₀ s) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 5 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total)
    R [S]]
  rename_i hb
  exact hb.toPost1 rfl

/-- The loop's probe in body mode: the load through the body form of its local spec, the effect
check as the original's (`EffectOK`). -/
theorem blk2B (m₀ : Mem) (π : Perm) (bs : List Byte) (hK₀ : GuardsKept m₀ s₀.mem)
    (hR₀ : ReadsInts 32 (globOf s₀.mem) q bs xs) (ρ : Env) :
    BB mdl g s₀ q xs n key (ReadInvG g s₀ q xs.length) (ownStoredG m₀ 32 q π .read 4 xs.length bs)
      call R 2 ρ := by
  llvm_bentry
  rename_i hiL hB
  have h0 : 0 < xs.length := by omega
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt32G_stored (π := π) (acc := .read) (L := xs.length) (ReadInvG g s₀ q xs.length)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) i.toNat hiL rfl DivPost.total) R
      [ownStoredG m₀ 32 q π .read 4 xs.length bs] [ownStoredG m₀ 32 q π .read 4 xs.length bs]
      [] [] rfl rfl]
  case vc1 =>
    rename_i hb
    rw [Logic.allocSize_arr4_i8]
    exact hb.facts.room32 hK₀ (hb.head_fact fun _ h => h.1) hiL
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb hc
  case vc3 => simp [μ]
  case vc5 => simp [μ]
  case vc4 =>
    simp only [cutBody, envF]
    exact ⟨c, i, _, _, _, by env_eq, hiL, by simpa using hc, hB, hb⟩
  case vc6 =>
    simp only [cutBody, envF]
    refine ⟨c, i, _, _, _, by env_eq, hiL, fun j hj hji => ?_, hb⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | rfl
    · exact hB j hj h
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL] using hc

end

/-- **`find`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` owned at `π` with their read guards
(read off a snapshot `m₀` whose guards `s₀` keeps) and read as `xs` in `s₀`, total: it returns the
first index of `key`, or `-1`, gives the bytes back and the caller its state (`St.KeptR s₀`); no
UB. -/
theorem find_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ar p s₀) bs xs) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g findMod.f0)
        (0, #[.ptr (.val (ar p s₀)), .int 32 (.val n), .int 32 (.val key)]))
      (fun _ s _ r => InvF g s₀ p xs s ∧ ownStoredG m₀ 32 (ar p s₀) π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 (ar p s₀) π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envF (ar p s₀) xs n key) (InvF g s₀ p xs)
      [ownStoredG m₀ 32 (ar p s₀) π .read 4 xs.length bs] R) (μ xs.length) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B (hL := hL) (hn := hn) ..
  | 1 => exact blk1B (hn := hn) ..
  | 2 => exact blk2B (hK₀ := hK₀) (hR₀ := hR₀) ..
  | 3 => exact blk3B (hL := hL) (hn := hn) ..
  | 4 => exact blk4B (hL := hL) (hn := hn) ..
  | 5 => exact blk5B (hkept := fun _ h => h.inK) ..
  | _ + 6 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The entry, run from the caller state `s₀`: `%a` rooted (`ar p s₀`), inside the call. -/
theorem enter_invF (g : FnId) (p : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32) (s₀ : St)
    (hc : 0 < xs.length → s₀.CallerPasses p false) (hb : p.blk ≠ 0)
    (hroot : rootsNeeded {} findMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] =
      true) :
    InvF g s₀ p xs
      (enterR {} g findMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g findMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)]
      s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} g findMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)]
      s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun h0 => ArgPassR.ofEntered he (hc h0) (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [hb])⟩

/-- **`find` over the array's stored bytes**, total correctness, at default `-O1`: in every module
`mdl` that has `find` as its function `g`, from a caller state `s₀` where `find` is not active
(`norecurse`) and, for a non-empty array, whose activations let a read through `p` pass
(`StG.CallerPasses p false`; `p` may carry roots), with the bytes `bs` stored from `p` owned at `π`
with the read guards of `|xs|` `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the
caller's state keeps) and read as the `int`s `xs` (`ReadsInts`: data bytes, or the fragments of a
stored pointer read as their address bytes; `n = |xs|`), the call returns the first index of `key`
(`List.findIdx?`), `-1` if there is none, gives the bytes back and the caller its stack, blocks and
bytes (`St.KeptR`); no run has UB or diverges. Any other owned memory passes the call (the frame
rule). -/
theorem find_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some findMod.f0) (p : Ptr)
    (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses p false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar p s₀)), .int 32 (.val n), .int 32 (.val key)] ∧
        (InvF g s₀ p xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar p s₀)), .int 32 (.val n), .int 32 (.val key)] ∧
        InvF g s₀ p xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) p bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 p π .read 4 xs.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : p.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} findMod.f0 {}
        [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl))
        (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _))), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb n key s]
    · exact ⟨enter_invF g p xs n key s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((find_body_rooted mdl g s₀ m₀ hK₀ p π bs xs hR₀ n key hL hn _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The empty array -/

/-- **`find`'s body on an empty array**, its pointer `a` whatever it is: it returns `-1` and gives
the caller its state (`St.KeptR s₀`); no UB. Proved in body mode over the cut map `cutBody` of `envF`
at `a`, with the state inside the call unchanged (`InCallKept`) and nothing owned (`[emp]`): the
entry and the exit are `blk0B` and `blk5B` at these facts, and the loop's labels are not reached
(`0 < |[]|` fails). -/
theorem find_body_nil (mdl : Module) (g : FnId) (s₀ : St) (a : Ptr) (key : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g findMod.f0)
        (0, #[.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val key)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (res [] key))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envF a [] 0#32 key) (InCallKept g s₀) [emp] R)
    (μ 0) _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B (hL := rfl) (hn := rfl) ..
  | 1 => llvm_bentry; rename_i h; exact (Nat.lt_irrefl 0 h).elim
  | 2 => llvm_bentry; rename_i h _; exact (Nat.not_lt_zero _ h).elim
  | 3 => llvm_bentry; rename_i h _; exact (Nat.not_lt_zero _ h).elim
  | 4 => llvm_bentry; rename_i h _ _; exact (Nat.not_lt_zero _ h).elim
  | 5 => exact blk5B (hkept := fun _ h => h) ..
  | _ + 6 => exact ⟨fun _ _ _ h => h.elim⟩

/-- **`find` on an empty array**, total correctness, at default `-O1`: in every module `mdl` that
has `find` as its function `g`, from a caller state `s₀` where `find` is not active and the
pointer's block exists (the entry's check; `p` null or not, with or without roots: no element is
read), owning nothing, the call returns `-1` (`res [] key`) and gives the caller its stack, blocks
and bytes (`St.KeptR`); no run has UB or diverges. -/
theorem find_call_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some findMod.f0) (p : Ptr)
    (xs : List (BitVec 32)) (hx : xs = []) (n key : BitVec 32) (hL : xs.length = n.toNat)
    (tys : List Ty) (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? p.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      (∃ a, ρ = #[.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val key)]) ∧ InCallKept g s₀ s ∧
        emp r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val key)] {}
      (Ψ := fun ρ _ s _ => (∃ a, ρ = #[.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val key)]) ∧
        InCallKept g s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hp⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hp rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _))),
        trivial, ?_, InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (findMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : p.blk = 0
    · have hroot : rootsNeeded {} findMod.f0 {}
          [.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val key)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨p, rfl⟩
    · have hroot : rootsNeeded {} findMod.f0 {}
          [.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val key)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb _ key s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨a, hρ⟩ => ?_
    subst hρ
    exact find_body_nil mdl g s₀ a key _

/-! ## The original statements, from the native contracts

`find_rel` asks the array as loads see it (`IntArr`). A non-empty one gives what `find_call_bytes`
asks: its stored bytes, owned in full and read as its values whatever they are
(`own_storedInts32G_of_intArr`, `readsInts32_of_intArr`), with its read guards read off the caller's
own state (the snapshot is `s₀.mem`, so `GuardsKept` holds by reflexivity). An empty one gives what
`find_call_nil` asks: its block. The one added hypothesis is `Mem.Wf` at the call: a local triple
says nothing of a memory outside the invariant. `llvm_from_native` finds each of these facts. -/

/-- **`find` relative to its caller, total correctness, from any caller that lets it read `a`**
(Clang's default `-O1`: `%a` is `nofree readonly captures(none)`, the function `nofree norecurse
nosync nounwind memory(argmem: read)`): from a caller state `s₀` where `find` is not active
(`norecurse`), whose activations let a read through `a` pass (`StG.CallerPasses a false`: an
unattributed caller with an untagged `a`, an `-O1` caller passing its own parameter's pointer, its
own `alloca` or a constant) and whose memory is well-formed, on an array `a` (which may carry roots)
of the `int`s `xs` with `n = |xs|`, the call returns the first index of `key` (`List.findIdx?`),
`-1` if there is none, and gives the caller its stack, blocks and contents back (`St.KeptR`); no run
has UB or diverges. From the native contracts `find_call_bytes` and `find_call_nil`. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem find_rel (a : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧ IntArr s.mem 32 4 4 a xs ∧
      s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} findMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hW, hf⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} findMod
          ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native find_call_nil findMod 0 findMod.get_f0 a xs hx n key hL tys s₀
    exact T.le_wp o s h ⟨hs, hna, hA.1.blk_isSome, hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧
          IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} findMod
          ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native fun bs => find_call_bytes findMod 0 findMod.get_f0 a Perm.full bs xs n key
        hL hn tys s₀.mem s₀ using hpos
    exact T.le_wp o s h ⟨hs, hna, hc, hA, hW, hf⟩

/-- **`find` relative to its caller, from a caller whose activations restrict nothing** (`find_rel`
with `StG.CallerPasses.of_untaggedFree`): from a caller state `s₀` where `find` is not active, whose
activations restrict no access based on none of their parameters (`StG.untaggedFree`), whose
activation ids are fresh (`StG.IdsBelow`) and whose memory is well-formed, on an array `a` carrying
no root, as `find_rel`. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem find_kept (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} findMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (res xs key))) ∧ St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hA, hW, hf⟩ => (find_rel a xs n key hL hn tys s₀).le_wp o s h
    ⟨hs, hna, .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), hA, hW, hf⟩⟩

/-- **`find`, total correctness**, from the environment: on an array `a` of the `int`s `xs` with
`n = |xs|`, in a well-formed memory, the call returns the first index of `key` (`List.findIdx?`),
`-1` if there is none; the array is unchanged; no run has UB or diverges.

Scope: a call from the environment (no caller in the module, which has only this function), any
argument types, no call-site attribute, from a state where `find` is not active (its `norecurse`),
whose activations restrict no access based on none of their parameters and whose activation ids
are fresh; the postcondition keeps the result and the arguments' points-to, not the caller's other
facts (the relational forms: `find_rel`, `find_kept`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem find_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (tys : List Ty) :
    ⦃fun _ s _ => 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} findMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (res xs key))) ∧ IntArr s.mem 32 4 4 a xs; ET⦄ :=
  ⟨fun o s h hP =>
    (spec_of_contract_rel_total (fun s₀ => find_kept a ha xs n key hL hn tys s₀)
      (fun r _ s _ => r = .ret (.int 32 (.val (res xs key))) ∧ IntArr s.mem 32 4 4 a xs)
      (fun _ _ _ => False)).le_wp o s h (by
        simp only [meet_apply_3]
        exact ⟨hP, fun _ _ hk => ⟨trivial, hP.2.2.1.congr hk.blocks hk.contents⟩⟩)⟩

end

end BenchProofs.B2.Find
