import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.Consts

/-!
# B2 `bin_search`: binary search in a sorted array, native over owned memory

```c
int bin_search(const int *a, int n, int key) {
  int lo = 0, hi = n;
  while (lo < hi) {
    int mid = lo + (hi - lo) / 2;
    if (a[mid] < key) lo = mid + 1;
    else if (a[mid] > key) hi = mid;
    else return mid;
  }
  return -1;
}
```

Clang's default `-O1` (`bench/b2/ll/bin_search.O1.ll`): 8 blocks; the `return mid` is merged into
a `cleanup` block whose `i1` parameter says whether the loop goes on; `(hi - lo) / 2` is an `lshr`;
the return value's `phi` starts as `undef` (poison here, `IR/Own/Consts.lean`). The inferred
attributes make `%a` `nofree readonly captures(none)` and the function `nofree norecurse nosync
nounwind memory(argmem: read)`: entering gives `%a` a root (`arg id 0 .none`) above the roots the
caller's pointer carries, and the activation the right to read only through it.

The proofs are local triples through `stL`, with no whole-state proof underneath: the entry
(`ltripleL_enterFn`), the body under `bin_search`'s own `memory(argmem: read)` activation in body
mode (`LTriple.runBM_body`, each block walked by `llvm_bwalk`), the probe's effect check by its
whole-state guard `EffectOK`, from the reader's facts, the probe by the body form of its local
specification over the owned bytes (`body_loadInt32G_stored`), the `ret`'s frame pop
(`body_popFrame_kept`). The empty array's body takes the same blocks, owning nothing. The search's
arithmetic is stated apart from the IR (`mid_facts`, `inv_left`, `inv_right`, `bsres_found`,
`bsres_exit`), and shared with the `-O2` body (`BinSearchO2.lean`).

- **`bin_search_call_bytes`**: the array owned as the bytes stored there, whatever they are, at any
  permission (a reader's share), with its read guards read off a snapshot (`ownStoredG`), and read
  as the `int`s `xs` (`ReadsInts`, a fact on the state).
- **`bin_search_call_nil`**: an empty array, null or not, owning nothing.
- **The original statements** (`bin_search_rel`, `bin_search_kept`, `bin_search_spec`): for `a`
  pointing to the `int`s `xs`, sorted (signed), and `n = |xs|`, from any caller that lets a read
  through `a` pass (`StG.CallerPasses a false`; `a` may carry the caller's roots), the call returns
  an index of `key` in `xs`, or `-1` when `key` is not in `xs` (`BSRes`), and the caller's stack,
  blocks and contents come back (`St.KeptR`); total, no UB. They follow from the two contracts,
  with `Mem.Wf` at the call.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace BenchProofs.B2.BinSearch

ll_def bsMod "; ModuleID = 'bin_search.c'
source_filename = \"bin_search.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @bin_search(ptr nofree noundef readonly captures(none) %a, i32 noundef %n, i32 noundef %key) local_unnamed_addr #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %cleanup, %entry
  %lo.0 = phi i32 [ 0, %entry ], [ %lo.2, %cleanup ]
  %hi.0 = phi i32 [ %n, %entry ], [ %hi.2, %cleanup ]
  %retval.0 = phi i32 [ undef, %entry ], [ %retval.1, %cleanup ]
  %cmp = icmp slt i32 %lo.0, %hi.0
  br i1 %cmp, label %while.body, label %cleanup9

while.body:                                       ; preds = %while.cond
  %sub = sub nsw i32 %hi.0, %lo.0
  %div20 = lshr i32 %sub, 1
  %add = add nuw nsw i32 %div20, %lo.0
  %idxprom = zext nneg i32 %add to i64
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %idxprom
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %cmp1 = icmp slt i32 %0, %key
  br i1 %cmp1, label %if.then, label %if.else

if.then:                                          ; preds = %while.body
  %add2 = add nuw nsw i32 %add, 1
  br label %cleanup

if.else:                                          ; preds = %while.body
  %cmp5 = icmp sgt i32 %0, %key
  br i1 %cmp5, label %if.end8, label %cleanup

if.end8:                                          ; preds = %if.else
  br label %cleanup

cleanup:                                          ; preds = %if.then, %if.else, %if.end8
  %lo.2 = phi i32 [ %lo.0, %if.else ], [ %add2, %if.then ], [ %lo.0, %if.end8 ]
  %hi.2 = phi i32 [ %hi.0, %if.else ], [ %hi.0, %if.then ], [ %add, %if.end8 ]
  %retval.1 = phi i32 [ %add, %if.else ], [ %retval.0, %if.then ], [ %retval.0, %if.end8 ]
  %cond = phi i1 [ false, %if.else ], [ true, %if.then ], [ true, %if.end8 ]
  br i1 %cond, label %while.cond, label %cleanup9, !llvm.loop !10

cleanup9:                                         ; preds = %while.cond, %cleanup
  %retval.2 = phi i32 [ %retval.1, %cleanup ], [ -1, %while.cond ]
  ret i32 %retval.2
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

/-- Sorted in signed order. -/
def Sorted (xs : List (BitVec 32)) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i].toInt ≤ xs[j].toInt

/-- `key` is not outside `[lo, hi)`. -/
def Out (xs : List (BitVec 32)) (key : BitVec 32) (lo hi : Nat) : Prop :=
  ∀ j (h : j < xs.length), (j < lo ∨ hi ≤ j) → xs[j] ≠ key

/-- The loop invariant on the bounds. -/
def Inv (xs : List (BitVec 32)) (key lo hi : BitVec 32) : Prop :=
  lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ xs.length ∧ Out xs key lo.toNat hi.toNat

/-- The result: `-1` and `key ∉ xs`, or an index of `key`. -/
def BSRes (xs : List (BitVec 32)) (key m : BitVec 32) : Prop :=
  (m = -1#32 ∧ ∀ x ∈ xs, x ≠ key) ∨ (∃ h : m.toNat < xs.length, xs[m.toNat] = key)

/-- The probe: `lo ≤ mid < hi`, `x = xs[mid]`. -/
def Probe (xs : List (BitVec 32)) (lo hi m x : BitVec 32) : Prop :=
  lo.toNat ≤ m.toNat ∧ m.toNat < hi.toNat ∧ xs.getD m.toNat 0 = x

end

/-! ## The search's arithmetic, apart from the IR -/

/-- Inside the loop the bounds are at most `|xs| < 2³¹`: their signed comparison is their order. -/
theorem slt_iff_of_inv {xs : List (BitVec 32)} {key lo hi : BitVec 32} (hI : Inv xs key lo hi)
    (hL31 : xs.length < 2 ^ 31) : lo.slt hi = true ↔ lo.toNat < hi.toNat := by
  obtain ⟨hlh, hhL, -⟩ := hI
  have hlo : lo.toInt = lo.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hhi : hi.toInt = hi.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.slt, hlo, hhi, decide_eq_true_eq, Int.ofNat_lt]

/-- **The probe's arithmetic** inside a non-empty range `[lo, hi)` of an array shorter than `2³¹`:
`hi - lo` (`sub nsw`), `(hi - lo) >>> 1 + lo` (`add nuw nsw`) and its widening (`zext nneg`) are
values, and the midpoint is in the range. -/
theorem mid_facts {xs : List (BitVec 32)} {key lo hi : BitVec 32} (hI : Inv xs key lo hi)
    (hlt : lo.toNat < hi.toNat) (hL31 : xs.length < 2 ^ 31) :
    hi.ssubOverflow lo = false ∧ ((hi - lo) >>> 1).saddOverflow lo = false ∧
      ((hi - lo) >>> 1).uaddOverflow lo = false ∧ ((hi - lo) >>> 1 + lo).msb = false ∧
      (BitVec.setWidth 64 ((hi - lo) >>> 1 + lo)).toNat = ((hi - lo) >>> 1 + lo).toNat ∧
      lo.toNat ≤ ((hi - lo) >>> 1 + lo).toNat ∧ ((hi - lo) >>> 1 + lo).toNat < hi.toNat := by
  obtain ⟨hlh, hhL, -⟩ := hI
  have hlo : lo.toInt = lo.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hhi : hi.toInt = hi.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hss : hi.ssubOverflow lo = false := by
    simp only [BitVec.ssubOverflow, hlo, hhi]; simp; omega
  have hd : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hlh)]
    simp [Nat.shiftRight_eq_div_pow]
  have hm : ((hi - lo) >>> 1 + lo).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
    rw [BitVec.toNat_add, hd]; omega
  have hdi : ((hi - lo) >>> 1).toInt = ((hi - lo) >>> 1).toNat :=
    BitVec.toInt_eq_toNat_of_lt (by omega)
  have hsa : ((hi - lo) >>> 1).saddOverflow lo = false := by
    simp only [BitVec.saddOverflow, hdi, hlo, hd]; simp; omega
  have hua : ((hi - lo) >>> 1).uaddOverflow lo = false := by
    simp only [BitVec.uaddOverflow, hd]; simp; omega
  have hmsb : ((hi - lo) >>> 1 + lo).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hm]; omega
  have hw : (BitVec.setWidth 64 ((hi - lo) >>> 1 + lo)).toNat = ((hi - lo) >>> 1 + lo).toNat := by
    simp; omega
  exact ⟨hss, hsa, hua, hmsb, hw, by omega, by omega⟩

/-- A probe reads an element of the array. -/
theorem Probe.get {xs : List (BitVec 32)} {lo hi m x : BitVec 32} (hhL : hi.toNat ≤ xs.length)
    (hP : Probe xs lo hi m x) : ∃ h : m.toNat < xs.length, xs[m.toNat] = x := by
  obtain ⟨-, hmh, hg⟩ := hP
  have hmL : m.toNat < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmL, Option.getD_some] at hg
  exact ⟨hmL, hg⟩

/-- **`key < xs[m]`** (sorted): `key` is not in `[m, hi)` either, the range becomes `[lo, m)`. -/
theorem inv_left {xs : List (BitVec 32)} {key lo hi m x : BitVec 32} (hs : Sorted xs)
    (hI : Inv xs key lo hi) (hP : Probe xs lo hi m x) (hx : key.toInt < x.toInt) :
    Inv xs key lo m := by
  obtain ⟨hmL, hg⟩ := hP.get hI.2.1
  obtain ⟨hlh, hhL, hout⟩ := hI
  obtain ⟨hlm, hmh, -⟩ := hP
  refine ⟨hlm, by omega, fun j hj hji => ?_⟩
  rcases hji with h | h
  · exact hout j hj (Or.inl h)
  · intro hk
    have := hs m.toNat j hmL hj h
    rw [hg, hk] at this; omega

/-- **`xs[m] < key`** (sorted): `key` is not in `[lo, m]` either, the range becomes `[m + 1, hi)`. -/
theorem inv_right {xs : List (BitVec 32)} {key lo hi m x : BitVec 32} (hs : Sorted xs)
    (hI : Inv xs key lo hi) (hP : Probe xs lo hi m x) (hx : x.toInt < key.toInt)
    (hm1 : (m + 1#32).toNat = m.toNat + 1) : Inv xs key (m + 1#32) hi := by
  obtain ⟨hmL, hg⟩ := hP.get hI.2.1
  obtain ⟨hlh, hhL, hout⟩ := hI
  obtain ⟨hlm, hmh, -⟩ := hP
  refine ⟨by rw [hm1]; omega, hhL, fun j hj hji => ?_⟩
  rw [hm1] at hji
  rcases hji with h | h
  · intro hk
    have := hs j m.toNat hj hmL (by omega)
    rw [hg, hk] at this; omega
  · exact hout j hj (Or.inr h)

/-- **Neither `xs[m] < key` nor `key < xs[m]`**: `m` is an index of `key`. -/
theorem bsres_found {xs : List (BitVec 32)} {key lo hi m x : BitVec 32} (hI : Inv xs key lo hi)
    (hP : Probe xs lo hi m x) (hx : ¬ x.toInt < key.toInt) (hx' : ¬ key.toInt < x.toInt) :
    BSRes xs key m := by
  obtain ⟨hmL, hg⟩ := hP.get hI.2.1
  have hxk : x = key := BitVec.eq_of_toInt_eq (by omega)
  exact Or.inr ⟨hmL, by rw [hg, hxk]⟩

/-- **The range is empty**: `key` is outside it, so `key ∉ xs`, and the result is `-1`. -/
theorem bsres_exit {xs : List (BitVec 32)} {key lo hi : BitVec 32} (hI : Inv xs key lo hi)
    (h : ¬ lo.toNat < hi.toNat) : BSRes xs key (-1#32) := by
  refine Or.inl ⟨rfl, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := hI.1
  exact hI.2.2 j hj (by omega)

/-- The whole range at entry: `key` is outside `[0, n)` vacuously. -/
theorem inv_entry {xs : List (BitVec 32)} {key n : BitVec 32} (hL : xs.length = n.toNat) :
    Inv xs key 0#32 n :=
  ⟨by simp, by omega, fun j hj h => by simp at h; omega⟩


section
variable [Who]

/-- The postcondition: an index of `key` or `-1` (`BSRes`), the array unchanged. -/
def Post (a : Ptr) (xs : List (BitVec 32)) (key : BitVec 32) : Ret → SemM.Assn St Event :=
  fun r _ s _ => (∃ m, r = .ret (.int 32 (.val m)) ∧ BSRes xs key m) ∧ IntArr s.mem 32 4 4 a xs

/-- The postcondition relative to the caller's state `s₀`: an index of `key` or `-1` (`BSRes`),
the caller's stack, blocks and contents back (`St.KeptR`). -/
def PostK (s₀ : St) (xs : List (BitVec 32)) (key : BitVec 32) : Ret → SemM.Assn St Event :=
  fun r _ s _ => (∃ m, r = .ret (.int 32 (.val m)) ∧ BSRes xs key m) ∧ St.KeptR s₀ s

/-- The activations the entry prunes the argument's roots over (`rootArgs`): the new one above
the caller's. -/
abbrev acts (s₀ : St) : List Act := (bsMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- **The pointer the body receives for the caller's `a`** (`rootVals`): `a`'s roots, pruned
(`Ptr.pruneRoots`), under the root `arg s₀.nextAct 0 .none` (`captures(none)` keeps nothing). -/
abbrev ar (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (acts s₀)).tags }

/-- **What every block keeps inside the call of `bin_search`** (function `g`) from `s₀`: the
guarded reader's state facts (`ReadInvG`) of the array at `%a`. -/
abbrev InvS (g : FnId) (s₀ : St) (p : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (ar p s₀) xs.length

/-- **At `%cleanup`**: the loop goes on (`cd = 1`) with the range's invariant, or it stops and `r`
is the result (`cd = 0`). -/
def Cleanup (xs : List (BitVec 32)) (key lo hi : BitVec 32) (r : Val) (cd : BitVec 1) : Prop :=
  (cd = 1#1 → Inv xs key lo hi) ∧ (cd = 0#1 → ∃ m, r = .int 32 (.val m) ∧ BSRes xs key m)

/-- **The functional part of the cut map** inside the call, `q` the array's pointer as the body
receives it, `K` the state facts and the owned memory; labels (`bsMod.labels_f0`): 0 `%entry`,
1 `%while.cond`, 2 `%while.body`, 3 `%if.else`, 4 `%if.end8`, 5 `%if.then`, 6 `%cleanup`,
7 `%cleanup9`. At `%cleanup` the `i1` parameter `cd` says whether the loop goes on (the range's
invariant) or `r` is the index found. -/
def envS (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key)] ∧ K
  | (1, ρ), K => ∃ lo hi r, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key),
      .int 32 (.val lo), .int 32 (.val hi), r] ∧ Inv xs key lo hi ∧ K
  | (2, ρ), K => ∃ lo hi r c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key),
      .int 32 (.val lo), .int 32 (.val hi), r, c] ∧ Inv xs key lo hi ∧ lo.toNat < hi.toNat ∧ K
  | (3, ρ), K => ∃ lo hi r c v7 v8 m v10 v11 x v13, ρ = #[.ptr (.val q), .int 32 (.val n),
      .int 32 (.val key), .int 32 (.val lo), .int 32 (.val hi), r, c, v7, v8, .int 32 (.val m),
      v10, v11, .int 32 (.val x), v13] ∧ Inv xs key lo hi ∧ Probe xs lo hi m x ∧
      ¬ x.toInt < key.toInt ∧ K
  | (4, ρ), K => ∃ lo hi r c v7 v8 m v10 v11 x v13 v14, ρ = #[.ptr (.val q),
      .int 32 (.val n), .int 32 (.val key), .int 32 (.val lo), .int 32 (.val hi), r, c, v7, v8,
      .int 32 (.val m), v10, v11, .int 32 (.val x), v13, v14] ∧ Inv xs key lo hi ∧
      Probe xs lo hi m x ∧ key.toInt < x.toInt ∧ K
  | (5, ρ), K => ∃ lo hi r c v7 v8 m v10 v11 x v13, ρ = #[.ptr (.val q), .int 32 (.val n),
      .int 32 (.val key), .int 32 (.val lo), .int 32 (.val hi), r, c, v7, v8, .int 32 (.val m),
      v10, v11, .int 32 (.val x), v13] ∧ Inv xs key lo hi ∧ Probe xs lo hi m x ∧
      x.toInt < key.toInt ∧ K
  | (6, ρ), K => ∃ v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 lo hi r cd, ρ = #[.ptr (.val q),
      .int 32 (.val n), .int 32 (.val key), v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13,
      .int 32 (.val lo), .int 32 (.val hi), r, .int 1 (.val cd)] ∧
      Cleanup xs key lo hi r cd ∧ K
  | (7, ρ), K => ∃ v3 v4 v5 v6 m, ρ = #[.ptr (.val q), .int 32 (.val n),
      .int 32 (.val key), v3, v4, v5, v6, .int 32 (.val m)] ∧ BSRes xs key m ∧ K
  | _, _ => False

/-- The width of the search range, read off the environment at levels `l`, `h`. -/
def D (ρ : Env) (l h : Nat) : Nat := Val.natD (ρ.getD h .unit) - Val.natD (ρ.getD l .unit)

/-- The measure: six steps per iteration; at `%cleanup`, the new range (or `1`, about to exit). -/
def μ (L : Nat) : Label × Env → Nat
  | (0, _) => 6 * L + 20
  | (1, ρ) => 6 * D ρ 3 4 + 6
  | (2, ρ) => 6 * D ρ 3 4 + 5
  | (3, ρ) => 6 * D ρ 3 4 + 4
  | (4, ρ) => 6 * D ρ 3 4 + 3
  | (5, ρ) => 6 * D ρ 3 4 + 3
  | (6, ρ) => if Val.natD (ρ.getD 17 .unit) = 1 then 6 * D ρ 14 15 + 7 else 1
  | _ => 0

end

attribute [local lvcgen_measure] μ

/-! ## The blocks in body mode

One frame `R`, each block stated from its entry in the cut map `cutBody` of `envS` (the environment
`ρ` free), opened by `llvm_bwalk` (or `llvm_bentry`) into the body's state `Body stL R [S] Φ s` over
a literal environment and walked over the whole state. -/

section
variable [Who]

/-- **`bin_search`'s block `l` in body mode** at the frame `R`: from its entry in the cut map `cutBody`
to a return of an index of `key` or `-1` (`BSRes`), `S` given back and the caller its state, or a
jump into `cutBody` with the measure down; `runBM_body`'s block, as it states it. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
    (Φ : St → Prop) (S : LProp) (call : CallTarget → M Ret) (R : LProp) (l : Label) (ρ : Env) :
    Prop :=
  ⦃cutBody stL (envS q xs n key) Φ [S] R (l, ρ)⦄ fnBody {} mdl call g bsMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      ((∃ m, v = .ret (.int 32 (.val m)) ∧ BSRes xs key m) ∧ St.KeptR s₀ s) ∧ S r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutBody stL (envS q xs n key) Φ [S] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
  (call : CallTarget → M Ret) (Φ : St → Prop) (S R : LProp)

theorem blk0B (hL : xs.length = n.toNat) (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 0 ρ := by
  llvm_bwalk
  case vc1 => simp [μ, D, Env.jump]; omega
  case vc2 => simp only [cutBody, envS]; exact ⟨0#32, n, _, by env_eq, inv_entry hL, ‹_›⟩

theorem blk1B (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 1 ρ := by
  llvm_bentry
  rename_i hI
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  llvm_bwalk
  case vc1 => simp [μ, D, Env.jump]
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨lo, hi, r, _, by env_eq, hI, (slt_iff_of_inv hI hL31).1 ‹_›, ‹_›⟩
  case vc3 => simp [μ]
  case vc4 =>
    simp only [cutBody, envS]
    refine ⟨_, _, _, _, _, by env_eq, ?_, ‹_›⟩
    rw [show (4294967295#32 : BitVec 32) = -1#32 by decide]
    exact bsres_exit hI fun h => ‹¬ _› ((slt_iff_of_inv hI hL31).2 h)

theorem blk3B (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 3 ρ := by
  llvm_bentry
  rename_i hI hP hx
  llvm_bwalk
  case vc1 => simp [μ, D, Env.jump]
  case vc2 =>
    simp only [cutBody, envS]
    rename_i hc
    simp only [BitVec.slt, decide_eq_true_eq] at hc
    exact ⟨lo, hi, r, c, v7, v8, m, v10, v11, x, v13, _, by env_eq, hI, hP, hc, ‹_›⟩
  case vc3 => simp [μ, D]
  case vc4 =>
    simp only [cutBody, envS]
    rename_i hc
    simp only [BitVec.slt, decide_eq_true_eq] at hc
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, lo, hi, .int 32 (.val m), 0#1, by env_eq,
      ⟨fun h => absurd h (by decide), fun _ => ⟨m, rfl, bsres_found hI hP hx hc⟩⟩, ‹_›⟩

theorem blk4B (hs : Sorted xs) (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 4 ρ := by
  llvm_bentry
  rename_i hI hP hx
  llvm_bwalk
  case vc1 => have := hP.1; have := hP.2.1; simp [μ, D, Env.jump]; omega
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, lo, m, r, 1#1, by env_eq,
      ⟨fun _ => inv_left hs hI hP hx, fun h => absurd h (by decide)⟩, ‹_›⟩

theorem blk5B (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 5 ρ := by
  llvm_bentry
  rename_i hI hP hx
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hmL : m.toNat < xs.length := by have := hP.2.1; have := hI.2.1; omega
  have hs1 := saddOverflow_one32 m (by omega)
  have hu1 := uaddOverflow_one32 m (by omega)
  have hm1 := toNat_add_one32 m (by omega)
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk using hs1, hu1
  case vc1 =>
    have := hP.1; have := hP.2.1
    simp [μ, D, Env.jump, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, hs1, hu1, hm1]; omega
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, m + 1#32, hi, r, 1#1, by
      simp only [Env.jump]; simp [IBinOp.evalBits, IBinOp.poisonCond, hs1, hu1]
      try (and_intros <;> rfl),
      ⟨fun _ => inv_right hs hI hP hx hm1, fun h => absurd h (by decide)⟩, ‹_›⟩

theorem blk6B (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 6 ρ := by
  llvm_bentry
  rename_i hC
  llvm_bwalk
  case vc1 =>
    have hcd : cd = 1#1 := by simpa using ‹(cd == 1#1) = true›
    subst hcd; simp [μ, D, Env.jump]
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨lo, hi, r, by env_eq, hC.1 (by simpa using ‹(cd == 1#1) = true›), ‹_›⟩
  case vc3 => simp only [μ]; split <;> omega
  case vc4 =>
    have h0 : cd = 0#1 := by
      have : ∀ c : BitVec 1, ¬c = 1#1 → c = 0#1 := by decide
      exact this cd (by simpa using ‹¬ (cd == 1#1) = true›)
    obtain ⟨m, rfl, hm⟩ := hC.2 h0
    simp only [cutBody, envS]
    exact ⟨_, _, _, _, m, by env_eq, hm, ‹_›⟩

theorem blk7B (hkept : ∀ s, Φ s → InCallKept g s₀ s) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 7 ρ := by
  llvm_bentry
  rename_i hm
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total)
    R [S]]
  rename_i hb
  exact hb.toPost1 ⟨m, rfl, hm⟩

/-- The probe in body mode: the load through the body form of its local spec at the probe's index,
the effect check as the original's (`EffectOK`). -/
theorem blk2B (m₀ : Mem) (π : Perm) (bs : List Byte) (hK₀ : GuardsKept m₀ s₀.mem)
    (hR₀ : ReadsInts 32 (globOf s₀.mem) q bs xs) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (ρ : Env) :
    BB mdl g s₀ q xs n key (ReadInvG g s₀ q xs.length) (ownStoredG m₀ 32 q π .read 4 xs.length bs)
      call R 2 ρ := by
  llvm_bentry
  rename_i hI hlt
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  obtain ⟨hss, hsa, hua, hmsb, hw, hlm, hmh⟩ := mid_facts hI hlt hL31
  have hmL : (BitVec.setWidth 64 ((hi - lo) >>> 1 + lo)).toNat < xs.length := by
    have := hI.2.1; omega
  have h0 : 0 < xs.length := by omega
  have hmv : IBinOp.add.eval { nsw := true, nuw := true }
      (IBinOp.lshr.eval { } (IBinOp.sub.eval { nsw := true } (PVal.val hi) (PVal.val lo))
        (PVal.val 1#32)) (PVal.val lo) = PVal.val ((hi - lo) >>> 1 + lo) := by
    simp [IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, IBinOp.shiftOOR, hss, hsa, hua]
  have hP : Probe xs lo hi ((hi - lo) >>> 1 + lo)
      (xs.getD (BitVec.setWidth 64 ((hi - lo) >>> 1 + lo)).toNat 0) := ⟨hlm, hmh, by rw [hw]⟩
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt32G_stored (π := π) (acc := .read) (L := xs.length) (ReadInvG g s₀ q xs.length)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀)
        (BitVec.setWidth 64 ((hi - lo) >>> 1 + lo)).toNat hmL rfl DivPost.total) R
      [ownStoredG m₀ 32 q π .read 4 xs.length bs] [ownStoredG m₀ 32 q π .read 4 xs.length bs]
      [] [] rfl rfl]
    using hss, hsa, hua, hmsb
  case vc1 =>
    rename_i hb
    rw [Logic.allocSize_arr4_i8]
    exact hb.facts.room32 hK₀ (hb.head_fact fun _ h => h.1) hmL
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  case vc3 => simp [μ, D]
  case vc5 => simp [μ, D]
  case vc4 =>
    rename_i hc
    simp only [BitVec.slt, decide_eq_true_eq] at hc
    simp only [cutBody, envS]
    exact ⟨lo, hi, r, c, _, _, _, _, _, _, _,
      by simp only [Env.jump, hmv]; simp; try (and_intros <;> rfl),
      hI, hP, hc, ‹_›⟩
  case vc6 =>
    rename_i hc
    simp only [BitVec.slt, decide_eq_true_eq] at hc
    simp only [cutBody, envS]
    exact ⟨lo, hi, r, c, _, _, _, _, _, _, _,
      by simp only [Env.jump, hmv]; simp; try (and_intros <;> rfl),
      hI, hP, hc, ‹_›⟩

end

section
variable {w : Who}

/-- **`bin_search`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` owned at `π` with their read guards
(read off a snapshot `m₀` whose guards `s₀` keeps) and read as the sorted `xs` in `s₀`, total: it
returns an index of `key` or `-1` (`BSRes`), gives the bytes back and the caller its state
(`St.KeptR s₀`); no UB. Proved in body mode (`LTriple.runBM_body`) over the cut map `cutBody` of
`envS`, each block its own lemma from its entry in the cut map (`blk0B`-`blk7B`). -/
theorem bin_search_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ar p s₀) bs xs) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g bsMod.f0)
        (0, #[.ptr (.val (ar p s₀)), .int 32 (.val n), .int 32 (.val key)]))
      (fun _ s _ r => InvS g s₀ p xs s ∧ ownStoredG m₀ 32 (ar p s₀) π .read 4 xs.length bs r)
      (fun v _ s _ r => ((∃ m, v = .ret (.int 32 (.val m)) ∧ BSRes xs key m) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 (ar p s₀) π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envS (ar p s₀) xs n key) (InvS g s₀ p xs)
      [ownStoredG m₀ 32 (ar p s₀) π .read 4 xs.length bs] R) (μ xs.length) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B (hL := hL) ..
  | 1 => exact blk1B (hL := hL) (hn := hn) ..
  | 2 => exact blk2B (hK₀ := hK₀) (hR₀ := hR₀) (hL := hL) (hn := hn) ..
  | 3 => exact blk3B ..
  | 4 => exact blk4B (hs := hs) ..
  | 5 => exact blk5B (hL := hL) (hn := hn) (hs := hs) ..
  | 6 => exact blk6B ..
  | 7 => exact blk7B (hkept := fun _ h => h.inK) ..
  | _ + 8 => exact ⟨fun _ _ _ h => h.elim⟩

theorem rootVals_eq (a : Ptr) (hb : a.blk ≠ 0) (n key : BitVec 32) (s₀ : St) :
    rootVals {} bsMod.f0 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)] s₀ =
      [.ptr (.val (ar a s₀)), .int 32 (.val n), .int 32 (.val key)] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

/-- The entry, run from the caller state `s₀`: `%a` rooted (`ar p s₀`), inside the call. -/
theorem enter_inv (g : FnId) (p : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32) (s₀ : St)
    (hc : 0 < xs.length → s₀.CallerPasses p false) (hb : p.blk ≠ 0)
    (hroot : rootsNeeded {} bsMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] =
      true) :
    InvS g s₀ p xs
      (enterR {} g bsMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g bsMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)]
      s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} g bsMod.f0 {} [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)]
      s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun h0 => ArgPassR.ofEntered he (hc h0) (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [hb])⟩

/-- **`bin_search` over the array's stored bytes**, total correctness: in every module
`mdl` that has `bin_search` as its function `g`, from a caller state `s₀` where it is not active
(`norecurse`) and, for a non-empty array, whose activations let a read through `p` pass
(`StG.CallerPasses p false`; `p` may carry roots), with the bytes `bs` stored from `p` owned at `π`
with the read guards of `|xs|` `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the
caller's state keeps) and read as the sorted `int`s `xs` (`ReadsInts`; `n = |xs|`), the call returns
an index of `key` in `xs`, or `-1` when `key ∉ xs` (`BSRes`), gives the bytes back and the caller
its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. Any other owned memory passes
the call (the frame rule). -/
theorem bin_search_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some bsMod.f0)
    (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (tys : List Ty) (m₀ : Mem)
    (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses p false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun v o s h r => PostK s₀ xs key v o s h ∧ ownStoredG m₀ 32 p π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar p s₀)), .int 32 (.val n), .int 32 (.val key)] ∧
        (InvS g s₀ p xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) p bs xs) ∧
        ownStoredG m₀ 32 p π .read 4 xs.length bs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar p s₀)), .int 32 (.val n), .int 32 (.val key)] ∧
        InvS g s₀ p xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) p bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 p π .read 4 xs.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs₀, hna, hc, hK, hR⟩ => ?_⟩
    subst hs₀
    have hRm := hK.room hA.1
    have hb : p.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} bsMod.f0 {}
        [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl)
          (.cons (Or.inl rfl) (.nil _ _))),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb n key s]
    · exact ⟨enter_inv g p xs n key s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((bin_search_body mdl g s₀ m₀ hK₀ p π bs xs hR₀ n key hL hn hs _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The empty array -/

/-- **`bin_search`'s body on an empty array**, its pointer `a` whatever it is: it returns `-1` and
gives the caller its state (`St.KeptR s₀`); no UB. Proved in body mode over the cut map `cutBody` of
`envS` at `a`, with the state inside the call unchanged (`InCallKept`) and nothing owned
(`[emp]`): the blocks that read no element are `bin_search_body`'s lemmas at these facts
(`blk0B`, `blk1B`, `blk3B`-`blk7B`), and the probe's label is not reached (`lo < hi ≤ |[]|`
fails). -/
theorem bin_search_body_nil (mdl : Module) (g : FnId) (s₀ : St) (a : Ptr) (key : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g bsMod.f0)
        (0, #[.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val key)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => ((∃ m, v = .ret (.int 32 (.val m)) ∧ BSRes [] key m) ∧ St.KeptR s₀ s) ∧
        emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hs : Sorted [] := fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  refine LTriple.runBM_body (fun R => cutBody stL (envS a [] 0#32 key) (InCallKept g s₀) [emp] R)
    (μ 0) _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B (hL := rfl) ..
  | 1 => exact blk1B (hL := rfl) (hn := rfl) ..
  | 2 =>
    llvm_bentry
    rename_i h hlt
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt h.2.1)).elim
  | 3 => exact blk3B ..
  | 4 => exact blk4B (hs := hs) ..
  | 5 => exact blk5B (hL := rfl) (hn := rfl) (hs := hs) ..
  | 6 => exact blk6B ..
  | 7 => exact blk7B (hkept := fun _ h => h) ..
  | _ + 8 => exact ⟨fun _ _ _ h => h.elim⟩

/-- **`bin_search` on an empty array**, total correctness: in every module `mdl` that has
`bin_search` as its function `g`, from a caller state `s₀` where it is not active and the pointer's
block exists (the entry's check; `p` null or not, with or without roots: no element is read), owning
nothing, the call returns `-1` and gives the caller its stack, blocks and bytes (`St.KeptR`); no run
has UB or diverges. -/
theorem bin_search_call_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some bsMod.f0)
    (p : Ptr) (xs : List (BitVec 32)) (hx : xs = []) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (tys : List Ty) (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val p), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? p.blk).isSome = true) ∧ emp r)
      (fun v o s h r => PostK s₀ xs key v o s h ∧ emp r)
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
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (bsMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : p.blk = 0
    · have hroot : rootsNeeded {} bsMod.f0 {}
          [.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val key)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨p, rfl⟩
    · have hroot : rootsNeeded {} bsMod.f0 {}
          [.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val key)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb _ key s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨a, hρ⟩ => ?_
    subst hρ
    exact bin_search_body_nil mdl g s₀ a key _

/-! ## The original statements, from the native contracts

`bin_search_rel` asks the array as loads see it (`IntArr`). A non-empty one gives what
`bin_search_call_bytes` asks: its stored bytes, owned in full and read as its values whatever
they are (`own_storedInts_of_intArr`), its read guards (`IntArr.intsOK`), read off the caller's own
state (`GuardsKept` by reflexivity). An empty one gives what `bin_search_call_nil` asks: its
block (`Room.blk_isSome`). The one added hypothesis is `Mem.Wf` at the call: a local triple says
nothing of a memory outside the invariant. -/

/-- **`bin_search` relative to its caller, total correctness, from any caller that lets it read
`a`** (Clang's default `-O1`: `%a` is `nofree readonly captures(none)`, the function `nofree
norecurse nosync nounwind memory(argmem: read)`): from a caller state `s₀` where `bin_search` is not
active (`norecurse`) and whose activations let a read through `a` pass (`StG.CallerPasses a false`),
on a sorted array `a` (which may carry roots) of the `int`s `xs` with `n = |xs|`, in a well-formed
memory (`Mem.Wf`), the call returns an index of `key` in `xs`, or `-1` when `key ∉ xs`, and gives
the caller its stack, blocks and contents back (`St.KeptR`); no run has UB or diverges. From the
native contracts (`bin_search_call_bytes`, `bin_search_call_nil`). The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem bin_search_rel (a : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧ IntArr s.mem 32 4 4 a xs ∧
      s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} bsMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃PostK s₀ xs key; ET⦄ := by
  refine ⟨fun o s h ⟨hs₀, hna, hc, hA, hW, hf⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} bsMod
          ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
        ⦃PostK s₀ xs key; ET⦄ := by
      llvm_from_native bin_search_call_nil bsMod 0 bsMod.get_f0 a xs hx n key hL tys s₀
    exact T.le_wp o s h ⟨hs₀, hna, hA.1.blk_isSome, hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧
          IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} bsMod
          ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
        ⦃PostK s₀ xs key; ET⦄ := by
      llvm_from_native fun bs => bin_search_call_bytes bsMod 0 bsMod.get_f0 a Perm.full bs xs
        n key hL hn hs tys s₀.mem s₀ using hpos
    exact T.le_wp o s h ⟨hs₀, hna, hc, hA, hW, hf⟩

/-- **`bin_search` relative to its caller, from a caller whose activations restrict nothing**
(`bin_search_rel` with `StG.CallerPasses.of_untaggedFree`): from a caller state `s₀` where
`bin_search` is not active, whose activations restrict no access based on none of their parameters
(`StG.untaggedFree`) and whose activation ids are fresh (`StG.IdsBelow`), on an array `a` carrying no
root, as `bin_search_rel`. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem bin_search_kept (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} bsMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃PostK s₀ xs key; ET⦄ :=
  ⟨fun o s h ⟨hs₀, hna, ⟨hu, hids, hen⟩, hA, hW, hf⟩ =>
    (bin_search_rel a xs n key hL hn hs tys s₀).le_wp o s h
      ⟨hs₀, hna, .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), hA, hW, hf⟩⟩

/-- **`bin_search`, total correctness**, from the environment: on a sorted array `a` of the `int`s
`xs` with `n = |xs|`, in a well-formed memory, the call returns an index of `key` in `xs`, or `-1`
when `key ∉ xs`; the array is unchanged; no run has UB or diverges.

Scope: a call from the environment (no caller in the module, which has only this function), any
argument types, no call-site attribute, from a state where `bin_search` is not active (its
`norecurse`), whose activations restrict no access based on none of their parameters and whose
activation ids are fresh; the postcondition keeps the result and the arguments' points-to, not the
caller's other facts (the relational forms: `bin_search_rel`, `bin_search_kept`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem bin_search_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (tys : List Ty) :
    ⦃fun _ s _ => 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} bsMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃Post a xs key; ET⦄ :=
  ⟨fun o s h hP => Triple.entails_wp_of_post (bin_search_kept a ha xs n key hL hn hs tys s)
    (fun _ _ _ _ hq => ⟨hq.1, hP.2.2.1.congr hq.2.blocks hq.2.contents⟩) o s h ⟨rfl, hP⟩⟩

end

end BenchProofs.B2.BinSearch
