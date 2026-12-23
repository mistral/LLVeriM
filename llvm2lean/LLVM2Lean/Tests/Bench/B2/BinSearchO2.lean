import LLVM2Lean.Tests.Bench.B2.BinSearch
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.Consts

/-!
# B2 `bin_search` at `-O2`: the rotated loop, native over owned memory

The `-O2` body of `bin_search` (`bench/b2/ll/bin_search.O2.ll`, Clang's default attributes) differs
from `-O1`'s: the loop is rotated (the guard `lo < hi` is tested before the first iteration and at
the bottom of each), the `undef` return value and the `i1` "continue" parameter are gone, and
`return mid` jumps straight to the exit. 6 blocks instead of 8. The attributes are `-O1`'s (`%a`
`nofree readonly captures(none)`, the function `nofree norecurse nosync nounwind memory(argmem:
read)`), plus `range(i32 -1, -2147483648)` on the return value, which the `ret` checks
(`triple_checkAttrsFull_int`, `inRange_res`).

The proofs are local triples through `stL`, with no whole-state proof underneath: the entry
(`ltripleL_enterFn`), the body under `bin_search`'s own `memory(argmem: read)` activation in body
mode (`LTriple.runBM_body`, each block stated from its entry in the cut map `cutBody` of `envS` and
walked by `llvm_bwalk`), the probe's effect check by its whole-state guard `EffectOK`, from the
reader's facts, the probe by the body form of its local specification over the owned bytes
(`body_loadInt32G_stored`), the `ret`'s range check and frame pop (`body_popFrame_kept`). The
empty array's body takes the same blocks, owning nothing. The search's arithmetic is `-O1`'s
(`mid_facts`, `inv_left`, `inv_right`, `bsres_found`, `bsres_exit`).

- **`bin_search_O2_call_bytes`**: the array owned as the bytes stored there, whatever they are, at
  any permission (a reader's share), with its read guards read off a snapshot (`ownStoredG`), and
  read as the `int`s `xs` (`ReadsInts`, a fact on the state).
- **`bin_search_O2_call_nil`**: an empty array, null or not, owning nothing.
- **The original statements** (`bin_search_O2_rel`, `bin_search_O2_kept`, `bin_search_O2_spec`),
  from the two contracts, with `Mem.Wf` at the call.

The definitions (`Sorted`, `Out`, `Inv`, `Probe`, `BSRes`, `Post`, `PostK`) are `-O1`'s.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
open BenchProofs.B2.BinSearch (Sorted Out Inv BSRes Probe Post PostK slt_iff_of_inv mid_facts inv_left
  inv_right bsres_found bsres_exit inv_entry)

namespace BenchProofs.B2.BinSearchO2

ll_def bsMod "; ModuleID = 'bin_search.c'
source_filename = \"bin_search.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local range(i32 -1, -2147483648) i32 @bin_search(ptr nofree noundef readonly captures(none) %a, i32 noundef %n, i32 noundef %key) local_unnamed_addr #0 {
entry:
  %cmp25 = icmp sgt i32 %n, 0
  br i1 %cmp25, label %while.body, label %cleanup9

while.body:                                       ; preds = %entry, %cleanup
  %hi.027 = phi i32 [ %hi.2, %cleanup ], [ %n, %entry ]
  %lo.026 = phi i32 [ %lo.2, %cleanup ], [ 0, %entry ]
  %sub = sub nsw i32 %hi.027, %lo.026
  %div20 = lshr i32 %sub, 1
  %add = add nuw nsw i32 %div20, %lo.026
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
  br i1 %cmp5, label %cleanup, label %cleanup9

cleanup:                                          ; preds = %if.else, %if.then
  %lo.2 = phi i32 [ %add2, %if.then ], [ %lo.026, %if.else ]
  %hi.2 = phi i32 [ %hi.027, %if.then ], [ %add, %if.else ]
  %cmp = icmp slt i32 %lo.2, %hi.2
  br i1 %cmp, label %while.body, label %cleanup9, !llvm.loop !10

cleanup9:                                         ; preds = %cleanup, %if.else, %entry
  %retval.2 = phi i32 [ -1, %entry ], [ %add, %if.else ], [ -1, %cleanup ]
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
!10 = distinct !{!10, !11}
!11 = !{!\"llvm.loop.mustprogress\"}
"

section
variable [Who]

/-- The activations the entry prunes the argument's roots over (`rootArgs`): the new one above
the caller's. -/
abbrev acts (s₀ : St) : List Act := (bsMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- **The pointer the body receives for the caller's `a`** (`rootVals`): `a`'s roots, pruned, under
the root `arg s₀.nextAct 0 .none`. -/
abbrev ar (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (acts s₀)).tags }

/-- **What every block keeps inside the call of `bin_search`** (function `g`) from `s₀`: the
guarded reader's state facts (`ReadInvG`) of the array at `%a`. -/
abbrev InvS (g : FnId) (s₀ : St) (p : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (ar p s₀) xs.length

/-- **The functional part of the cut map** inside the call, `q` the array's pointer as the body
receives it, `K` the state facts and the owned memory; labels (`bsMod.labels_f0`): 0 `%entry`,
1 `%while.body`, 2 `%if.else`, 3 `%if.then`, 4 `%cleanup`, 5 `%cleanup9`. The loop's parameters
are `hi` then `lo`. -/
def envS (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key)] ∧ K
  | (1, ρ), K => ∃ c hi lo, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c,
      .int 32 (.val hi), .int 32 (.val lo)] ∧ Inv xs key lo hi ∧ lo.toNat < hi.toNat ∧ K
  | (2, ρ), K => ∃ c hi lo v6 v7 m v9 v10 x v12, ρ = #[.ptr (.val q), .int 32 (.val n),
      .int 32 (.val key), c, .int 32 (.val hi), .int 32 (.val lo), v6, v7, .int 32 (.val m), v9, v10,
      .int 32 (.val x), v12] ∧ Inv xs key lo hi ∧ Probe xs lo hi m x ∧ ¬ x.toInt < key.toInt ∧ K
  | (3, ρ), K => ∃ c hi lo v6 v7 m v9 v10 x v12, ρ = #[.ptr (.val q), .int 32 (.val n),
      .int 32 (.val key), c, .int 32 (.val hi), .int 32 (.val lo), v6, v7, .int 32 (.val m), v9, v10,
      .int 32 (.val x), v12] ∧ Inv xs key lo hi ∧ Probe xs lo hi m x ∧ x.toInt < key.toInt ∧ K
  | (4, ρ), K => ∃ c v4 v5 v6 v7 v8 v9 v10 v11 v12 lo hi, ρ = #[.ptr (.val q),
      .int 32 (.val n), .int 32 (.val key), c, v4, v5, v6, v7, v8, v9, v10, v11, v12,
      .int 32 (.val lo), .int 32 (.val hi)] ∧ Inv xs key lo hi ∧ K
  | (5, ρ), K => ∃ c m, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val key), c,
      .int 32 (.val m)] ∧ BSRes xs key m ∧ K
  | _, _ => False

def D (ρ : Env) (l h : Nat) : Nat := Val.natD (ρ.getD h .unit) - Val.natD (ρ.getD l .unit)

/-- The measure: five steps per iteration. -/
def μ (L : Nat) : Label × Env → Nat
  | (0, _) => 5 * L + 10
  | (1, ρ) => 5 * D ρ 5 4 + 4
  | (2, ρ) => 5 * D ρ 5 4 + 3
  | (3, ρ) => 5 * D ρ 5 4 + 3
  | (4, ρ) => 5 * D ρ 13 14 + 5
  | _ => 0

/-- **`bin_search`'s block `l` in body mode** at the frame `R`: from its entry in the cut map `cutBody`
of `envS` (the environment `ρ` free; `llvm_bwalk` or `llvm_bentry` opens it into the body's state
`Body stL R [S] Φ s` over a literal environment) to a return of an index of `key` or `-1`
(`BSRes`), `S` given back and the caller its state, or a jump into `cutBody` with the measure down;
`runBM_body`'s block, as it states it. The blocks that read no element are proved once in this
form, for the stored-bytes contract and the empty array alike. -/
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

/-- `-1` and every index of an array of fewer than `2³¹` elements are in the return value's
`range(i32 -1, -2147483648)` (as parsed: `[2³² - 1, 2³¹)`, wrapping). -/
theorem inRange_res (xs : List (BitVec 32)) (key m : BitVec 32) (hL31 : xs.length < 2 ^ 31)
    (hm : BSRes xs key m) : inRange m 4294967295 2147483648 = true := by
  rcases hm with ⟨rfl, -⟩ | ⟨hm, -⟩
  · decide
  · simp only [inRange]
    simp; omega

section Blocks
variable (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
  (call : CallTarget → M Ret) (Φ : St → Prop) (S R : LProp)

/-- The entry: `n > 0` enters the loop on the whole range, else the result is `-1`. -/
theorem blk0B (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
  case vc1 => simp [μ, D, Env.jump]; omega
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨_, n, 0#32, by env_eq, inv_entry hL, by simp at hc ⊢; omega, hb⟩
  case vc4 =>
    simp only [cutBody, envS]
    rw [show (4294967295#32 : BitVec 32) = -1#32 by decide]
    exact ⟨_, _, by env_eq, bsres_exit (inv_entry hL) (by simp at hc ⊢; omega), hb⟩

/-- The probe: the load through the body form of its local specification at the probe's index,
the effect check as the `-O1` probe's (`EffectOK`, from the reader's facts). -/
theorem blk1B (m₀ : Mem) (π : Perm) (bs : List Byte) (hK₀ : GuardsKept m₀ s₀.mem)
    (hR₀ : ReadsInts 32 (globOf s₀.mem) q bs xs) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (ρ : Env) :
    BB mdl g s₀ q xs n key (ReadInvG g s₀ q xs.length) (ownStoredG m₀ 32 q π .read 4 xs.length bs)
      call R 1 ρ := by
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
    exact ⟨c, hi, lo, _, _, _, _, _, _, _,
      by simp only [Env.jump, hmv]; simp; try (and_intros <;> rfl),
      hI, hP, hc, ‹_›⟩
  case vc6 =>
    rename_i hc
    simp only [BitVec.slt, decide_eq_true_eq] at hc
    simp only [cutBody, envS]
    exact ⟨c, hi, lo, _, _, _, _, _, _, _,
      by simp only [Env.jump, hmv]; simp; try (and_intros <;> rfl),
      hI, hP, hc, ‹_›⟩

/-- `%if.else`: `key < xs[m]` narrows the range to `[lo, m)` (`inv_left`), else `m` is found. -/
theorem blk2B (hs : Sorted xs) (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 2 ρ := by
  llvm_bentry
  rename_i hI hP hx
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, decide_eq_true_eq] at hc
  case vc1 => have := hP.1; have := hP.2.1; simp [μ, D, Env.jump]; omega
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨_, _, _, _, _, _, _, _, _, _, lo, m, by env_eq, inv_left hs hI hP hc, hb⟩
  case vc4 =>
    simp only [cutBody, envS]
    exact ⟨_, m, by env_eq, bsres_found hI hP hx hc, hb⟩

/-- `%if.then`: `xs[m] < key` narrows the range to `[m + 1, hi)` (`inv_right`). -/
theorem blk3B (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 3 ρ := by
  llvm_bentry
  rename_i hI hP hx
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hmL : m.toNat < xs.length := by have := hP.2.1; have := hI.2.1; omega
  have hs1 := saddOverflow_one32 m (by omega)
  have hu1 := uaddOverflow_one32 m (by omega)
  have hm1 := toNat_add_one32 m (by omega)
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk using hs1, hu1
  all_goals rename_i hb
  case vc1 => have := hP.1; have := hP.2.1; simp [μ, D, Env.jump, hm1]; omega
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨_, _, _, _, _, _, _, _, _, _, m + 1#32, hi, by env_eq, inv_right hs hI hP hx hm1, hb⟩

/-- `%cleanup`: back to the loop while `lo < hi`, else `-1` (`bsres_exit`). -/
theorem blk4B (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n key Φ S call R 4 ρ := by
  llvm_bentry
  rename_i hI
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  llvm_bwalk
  all_goals rename_i hb hc
  case vc1 => simp [μ, D, Env.jump]
  case vc3 => simp [μ, D]
  case vc2 =>
    simp only [cutBody, envS]
    exact ⟨c, hi, lo, by env_eq, hI, (slt_iff_of_inv hI hL31).1 hc, hb⟩
  case vc4 =>
    simp only [cutBody, envS]
    rw [show (4294967295#32 : BitVec 32) = -1#32 by decide]
    exact ⟨c, _, by env_eq, bsres_exit hI fun h => hc ((slt_iff_of_inv hI hL31).2 h), hb⟩

/-- The `ret`: the return value's `range(i32 -1, -2147483648)` holds of `-1` and of an index
(`inRange_res`); the frame pop gives the caller its stack, blocks and contents back
(`body_popFrame_kept`). -/
theorem blk5B (hkept : ∀ s, Φ s → InCallKept g s₀ s) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BB mdl g s₀ q xs n key Φ S call R 5 ρ := by
  llvm_bentry
  rename_i hm
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total)
    R [S]]
  case vc1 =>
    refine ⟨rfl, fun _ => by simp, fun b hb' => ?_⟩
    cases hb'
    simpa using inRange_res xs key _ hL31 hm
  case vc2 => rename_i hb; exact hb.toPost1 ⟨m, rfl, hm⟩

end Blocks

end

section
variable {w : Who}

/-- **`bin_search`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` owned at `π` with their read guards
(read off a snapshot `m₀` whose guards `s₀` keeps) and read as the sorted `xs` in `s₀`, total: it
returns an index of `key` or `-1` (`BSRes`), gives the bytes back and the caller its state
(`St.KeptR s₀`); no UB. Proved in body mode (`LTriple.runBM_body`) over the cut map `cutBody` of
`envS`, each block its own lemma from its entry in the cut map (`blk0B`-`blk5B`). -/
theorem bin_search_O2_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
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
  | 0 => exact blk0B (hL := hL) (hn := hn) ..
  | 1 => exact blk1B (hK₀ := hK₀) (hR₀ := hR₀) (hL := hL) (hn := hn) ..
  | 2 => exact blk2B (hs := hs) ..
  | 3 => exact blk3B (hL := hL) (hn := hn) (hs := hs) ..
  | 4 => exact blk4B (hL := hL) (hn := hn) ..
  | 5 => exact blk5B (hkept := fun _ h => h.inK) (hL := hL) (hn := hn) ..
  | _ + 6 => exact ⟨fun _ _ _ h => h.elim⟩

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

/-- **`bin_search` at `-O2` over the array's stored bytes**, total correctness: in every module
`mdl` that has `bin_search` as its function `g`, from a caller state `s₀` where it is not active
(`norecurse`) and, for a non-empty array, whose activations let a read through `p` pass
(`StG.CallerPasses p false`; `p` may carry roots), with the bytes `bs` stored from `p` owned at `π`
with the read guards of `|xs|` `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the
caller's state keeps) and read as the sorted `int`s `xs` (`ReadsInts`; `n = |xs|`), the call returns
an index of `key` in `xs`, or `-1` when `key ∉ xs` (`BSRes`), gives the bytes back and the caller
its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. Any other owned memory passes
the call (the frame rule). -/
theorem bin_search_O2_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some bsMod.f0)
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
    exact ((bin_search_O2_body mdl g s₀ m₀ hK₀ p π bs xs hR₀ n key hL hn hs _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The empty array -/

/-- **`bin_search`'s body on an empty array**, its pointer `a` whatever it is: it returns `-1` and
gives the caller its state (`St.KeptR s₀`); no UB. Proved in body mode over the cut map `cutBody` of
`envS` at `a`, with the state inside the call unchanged (`InCallKept`) and nothing owned (`[emp]`):
the blocks that read no element are `bin_search_O2_body`'s lemmas at these facts (`blk0B`,
`blk2B`-`blk5B`), and the probe's label is not reached (`lo < hi ≤ |[]|` fails). -/
theorem bin_search_O2_body_nil (mdl : Module) (g : FnId) (s₀ : St) (a : Ptr) (key : BitVec 32)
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
  | 0 => exact blk0B (hL := rfl) (hn := rfl) ..
  | 1 =>
    llvm_bentry
    rename_i h hlt
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hlt h.2.1)).elim
  | 2 => exact blk2B (hs := hs) ..
  | 3 => exact blk3B (hL := rfl) (hn := rfl) (hs := hs) ..
  | 4 => exact blk4B (hL := rfl) (hn := rfl) ..
  | 5 => exact blk5B (hkept := fun _ h => h) (hL := rfl) (hn := rfl) ..
  | _ + 6 => exact ⟨fun _ _ _ h => h.elim⟩

/-- **`bin_search` at `-O2` on an empty array**, total correctness: in every module `mdl` that has
`bin_search` as its function `g`, from a caller state `s₀` where it is not active and the pointer's
block exists (the entry's check; `p` null or not, with or without roots: no element is read), owning
nothing, the call returns `-1` and gives the caller its stack, blocks and bytes (`St.KeptR`); no run
has UB or diverges. -/
theorem bin_search_O2_call_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some bsMod.f0)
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
    exact bin_search_O2_body_nil mdl g s₀ a key _

/-! ## The original statements, from the native contracts

`bin_search_O2_rel` asks the array as loads see it (`IntArr`). A non-empty one gives what
`bin_search_O2_call_bytes` asks: its stored bytes, owned in full and read as its values whatever
they are (`own_storedInts_of_intArr`), its read guards (`IntArr.intsOK`), read off the caller's own
state (`GuardsKept` by reflexivity). An empty one gives what `bin_search_O2_call_nil` asks: its
block (`Room.blk_isSome`). The one added hypothesis is `Mem.Wf` at the call: a local triple says
nothing of a memory outside the invariant. -/

/-- **`bin_search` at `-O2` relative to its caller, total correctness, from any caller that lets it
read `a`**: the contract of `BinSearch.bin_search_rel`, on the rotated `-O2` body, whose return
value also carries `range(i32 -1, -2147483648)`; from the native contracts
(`bin_search_O2_call_bytes`, `bin_search_O2_call_nil`), with `Mem.Wf` at the call. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem bin_search_O2_rel (a : Ptr) (xs : List (BitVec 32)) (n key : BitVec 32)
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
      llvm_from_native bin_search_O2_call_nil bsMod 0 bsMod.get_f0 a xs hx n key hL tys s₀
    exact T.le_wp o s h ⟨hs₀, hna, hA.1.blk_isSome, hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧
          IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
          NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} bsMod
          ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
        ⦃PostK s₀ xs key; ET⦄ := by
      llvm_from_native fun bs => bin_search_O2_call_bytes bsMod 0 bsMod.get_f0 a Perm.full bs xs
        n key hL hn hs tys s₀.mem s₀ using hpos
    exact T.le_wp o s h ⟨hs₀, hna, hc, hA, hW, hf⟩

/-- **`bin_search` at `-O2` relative to its caller, from a caller whose activations restrict
nothing** (`bin_search_O2_rel` with `StG.CallerPasses.of_untaggedFree`): the contract of
`BinSearch.bin_search_kept`, on the rotated `-O2` body, with `Mem.Wf` at the call.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem bin_search_O2_kept (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} bsMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃PostK s₀ xs key; ET⦄ :=
  ⟨fun o s h ⟨hs₀, hna, ⟨hu, hids, hen⟩, hA, hW, hf⟩ =>
    (bin_search_O2_rel a xs n key hL hn hs tys s₀).le_wp o s h
      ⟨hs₀, hna, .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), hA, hW, hf⟩⟩

/-- **`bin_search` at `-O2`, total correctness**, from the environment: the contract of
`BinSearch.bin_search_spec`, on the rotated `-O2` body, with `Mem.Wf` at the call.

Scope: a call from the environment (no caller in the module, which has only this function), any
argument types, no call-site attribute, from a state where `bin_search` is not active (its
`norecurse`), whose activations restrict no access based on none of their parameters and whose
activation ids are fresh; the postcondition keeps the result and the arguments' points-to, not the
caller's other facts (the relational forms: `bin_search_O2_rel`, `bin_search_O2_kept`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem bin_search_O2_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n key : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hs : Sorted xs) (tys : List Ty) :
    ⦃fun _ s _ => 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} bsMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val key)], tys, {}⟩
    ⦃Post a xs key; ET⦄ :=
  ⟨fun o s h hP => Triple.entails_wp_of_post (bin_search_O2_kept a ha xs n key hL hn hs tys s)
    (fun _ _ _ _ hq => ⟨hq.1, hP.2.2.1.congr hq.2.blocks hq.2.contents⟩) o s h ⟨rfl, hP⟩⟩

end

end BenchProofs.B2.BinSearchO2
