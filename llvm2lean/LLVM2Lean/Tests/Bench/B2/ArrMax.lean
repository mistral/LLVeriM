import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.IntOps

/-!
# B2 `arr_max`: the maximum of a non-empty `int` array

```c
int arr_max(const int *a, int n) {
  int m = a[0];
  for (int i = 1; i < n; i++)
    if (a[i] > m) m = a[i];
  return m;
}
```

Clang's default `-O1` (`bench/b2/ll/arr_max.O1.ll`; `-O2` without vectorisation, `arr_max.O2nv.ll`,
gives the same body; default `-O2` vectorises the loop): the `if` becomes a call to the intrinsic
`llvm.smax.i32` (`Spec.beginCall_intrinsic`, `IR/Own/IntOps.lean`), and `a[0]` is loaded before the
loop guard. The inferred attributes are `nofree readonly captures(none)` on `%a` and `nofree
norecurse nosync memory(argmem: read)` on the function: entering gives `%a` a root
(`arg id 0 .none`, `rootVals`) above the roots the caller's pointer carries, and pushes an
activation that reads through `%a` only.

**The native contract** (`arr_max_call_bytes`) is a local triple through `stL`, with no whole-state
proof underneath, as `B2/Sum.lean`'s: the entry (`ltripleL_enterFn`), the body under the function's
own activation in body mode (`LTriple.runBM_body`, each block walked by `llvm_bwalk`), each load's
effect check by its whole-state guard `EffectOK`, from the reader's facts, the loads by the body
forms of their local specifications over the owned bytes (`body_loadInt32G_stored_base` for `a[0]`,
`body_loadInt32G_stored` in the loop), the `ret`'s frame pop (`body_popFrame_kept`). The array is
owned as the bytes stored there, whatever they are, at any permission, with its read guards read off
a snapshot (`ownStoredG`), and read as the `int`s `xs` (`ReadsInts`, a fact on the state);
`n = |xs| ≥ 1`. The call returns `pmax xs (|xs| - 1)`, which is an element of `xs` and at least
every element (`pmax_mem`, `pmax_ge`), gives the bytes back and the caller its stack, blocks and
bytes (`St.KeptR`); total, no UB.

**The original statements** (`arr_max_rel`, `arr_max_spec`) follow from it with `Mem.Wf` at the call
(`IR/Own/Bridge.lean`): an array as loads see it (`IntArr`) gives its stored bytes, owned in full
and read as its values, and its read guards.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.ArrMax

open MProp

ll_def maxMod "; ModuleID = 'arr_max.c'
source_filename = \"arr_max.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @arr_max(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %0 = load i32, ptr %a, align 4, !tbaa !9
  %cmp11 = icmp sgt i32 %n, 1
  br i1 %cmp11, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  %m.0.lcssa = phi i32 [ %0, %entry ], [ %spec.select, %for.body ]
  ret i32 %m.0.lcssa

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %m.012 = phi i32 [ %0, %for.body.preheader ], [ %spec.select, %for.body ]
  %arrayidx1 = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %1 = load i32, ptr %arrayidx1, align 4, !tbaa !9
  %spec.select = tail call i32 @llvm.smax.i32(i32 %1, i32 %m.012)
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

; Function Attrs: nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.smax.i32(i32, i32) #1

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }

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

/-- `llvm.smax` as the loop applies it, `smax(a[i], m)`. -/
def smax (x m : BitVec 32) : BitVec 32 := if x.sle m then m else x

/-- The maximum of `xs[0..k]`. -/
def pmax (xs : List (BitVec 32)) : Nat → BitVec 32
  | 0 => xs.getD 0 0
  | k + 1 => smax (xs.getD (k + 1) 0) (pmax xs k)

end

section
variable {w : Who}

theorem pmax_ge (xs : List (BitVec 32)) : ∀ k j, j ≤ k → j < xs.length →
    (xs.getD j 0).toInt ≤ (pmax xs k).toInt
  | 0, j, hj, _ => by simp at hj; subst hj; simp [pmax]
  | k + 1, j, hj, hjl => by
    simp only [pmax, smax, BitVec.sle, decide_eq_true_eq]
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · have := pmax_ge xs k j (by omega) hjl
      split <;> omega
    · split <;> omega

theorem pmax_mem (xs : List (BitVec 32)) (h : 0 < xs.length) : ∀ k, k < xs.length →
    pmax xs k ∈ xs
  | 0, _ => by simp [pmax, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  | k + 1, hk => by
    simp only [pmax, smax]
    split
    · exact pmax_mem xs h k (by omega)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

end

section
variable [Who]

/-- The activations the entry prunes the argument's roots over (`rootArgs`): the new one above
the caller's. -/
abbrev acts (s₀ : St) : List Act := (maxMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- `%a` inside the call entered from `s₀` (`rootVals`): the caller's `a`, its roots pruned
(`Ptr.pruneRoots`), under the root of parameter 0 of the new activation (`captures(none)` keeps
nothing, `.none`). -/
abbrev ar (s₀ : St) (a : Ptr) : Ptr :=
  { a.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (acts s₀)).tags }

end

section
variable {w : Who}

theorem rootVals_eq (a : Ptr) (hb : a.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀ =
      [.ptr (.val (ar s₀ a)), .int 32 (.val n)] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

end

section
variable [Who]

def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, _) => L + 2
  | (2, ρ) => L + 1 - Val.natD (ρ.getD 5 .unit)
  | _ => 0

/-- The postcondition: the maximum, the array, the caller's stack, blocks and contents. -/
abbrev Post (s₀ : St) (a : Ptr) (xs : List (BitVec 32)) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (pmax xs (xs.length - 1)))) ∧
    IntArr s.mem 32 4 4 a xs ∧ St.KeptR s₀ s

end

attribute [local lvcgen_measure] μ

section
variable [Who]

/-- **What every block keeps inside the call of `arr_max`** (function `g`) from `s₀`: the guarded
reader's state facts (`ReadInvG`) of the array at `%a`. -/
abbrev InvM (g : FnId) (s₀ : St) (a : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (ar s₀ a) xs.length

/-- **The functional part of the cut map** inside the call, `q` the array's pointer as the body
receives it, `K` the state facts and the owned memory; labels (`maxMod.labels_f0`): 0 `%entry`,
1 `%for.body.preheader`, 2 `%for.body` (the index from 1 below the length, the running maximum of
the elements before it), 3 `%for.cond.cleanup`. -/
def envM (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ K
  | (1, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val (xs.getD 0 0)), c] ∧
      1 < xs.length ∧ K
  | (2, ρ), K => ∃ c i, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val (xs.getD 0 0)), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), .int 32 (.val (pmax xs (i.toNat - 1)))] ∧
      1 ≤ i.toNat ∧ i.toNat < xs.length ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 32 (.val (xs.getD 0 0)), c,
      .int 32 (.val (pmax xs (xs.length - 1)))] ∧ K
  | _, _ => False

end

section
variable {w : Who}

/-! ## The blocks in body mode -/

section
variable [Who]

/-- **`arr_max`'s block `l` in body mode** at the frame `R`, over the guarded stored bytes: from its
entry in the cut map `cutBody` of `envM` (the environment `ρ` free; `llvm_bwalk` or `llvm_bentry` opens
it into the body's state over a literal environment); `runBM_body`'s block, as it states it. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (a : Ptr) (π : Perm) (bs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret) (R : LProp) (l : Label)
    (ρ : Env) : Prop :=
  ⦃cutBody stL (envM (ar s₀ a) xs n) (InvM g s₀ a xs) [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs]
      R (l, ρ)⦄
    fnBody {} mdl call g maxMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val (pmax xs (xs.length - 1)))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutBody stL (envM (ar s₀ a) xs n)
      (InvM g s₀ a xs) [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (a : Ptr) (π : Perm) (bs : List Byte)
  (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret) (R : LProp)

theorem blk0B (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 32 (globOf s₀.mem) (ar s₀ a) bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (ρ : Env) :
    BB mdl g s₀ m₀ a π bs xs n call R 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt32G_stored_base (π := π) (acc := .read) (L := xs.length) (InvM g s₀ a xs)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) h0 rfl DivPost.total) R
      [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs]
      [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs] [] [] rfl rfl]
  case vc1 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, show (1#32).toInt = 1 from rfl, decide_eq_true_eq] at hc
  case vc2 => simp [μ]
  case vc4 => simp [μ]
  case vc3 =>
    simp only [cutBody, envM, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨_, by env_eq, by omega, hb⟩
  case vc5 =>
    simp only [cutBody, envM, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    rw [show xs.length - 1 = 0 by omega]
    exact ⟨.int 1 (.val (BitVec.ofBool ((1#32).slt n))), by simp [Env.jump, pmax], hb⟩

theorem blk1B (hn : n.msb = false) (ρ : Env) : BB mdl g s₀ m₀ a π bs xs n call R 1 ρ := by
  llvm_bentry
  rename_i h1
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutBody, envM, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    exact ⟨c, 1#64, by simp only [Env.jump]; simp [pmax]; try (and_intros <;> rfl), by simp,
      by simpa using h1, hb⟩

theorem blk2B (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 32 (globOf s₀.mem) (ar s₀ a) bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ m₀ a π bs xs n call R 2 ρ := by
  llvm_bentry
  rename_i h1 hiL
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  have h0 : 0 < xs.length := by omega
  have hp : pmax xs i.toNat = smax xs[i.toNat] (pmax xs (i.toNat - 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, i.toNat = k + 1 := ⟨i.toNat - 1, by omega⟩
    simp only [hk, pmax, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    simp only [← hk, List.getElem?_eq_getElem hiL, Option.getD_some]
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt32G_stored (π := π) (acc := .read) (L := xs.length) (InvM g s₀ a xs)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) i.toNat hiL rfl DivPost.total) R
      [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs]
      [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs] [] [] rfl rfl]
    using hs1, hu1
  case vc1 =>
    rename_i hb
    rw [Logic.allocSize_arr4_i8]
    exact hb.facts.room32 hK₀ (hb.head_fact fun _ h => h.1) hiL
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc3 => simp [μ]; omega
  case vc5 => simp [μ, Env.jump, hi1]; omega
  case vc4 =>
    have hx : i.toNat + 1 = xs.length := by omega
    simp only [cutBody, envM]
    refine ⟨c, ?_, hb⟩
    rw [show xs.length - 1 = i.toNat by omega, hp]
    simp [Env.jump, smax, List.getElem?_eq_getElem hiL]
  case vc6 =>
    simp only [cutBody, envM]
    refine ⟨c, i + 1#64, ?_, by rw [hi1]; omega, by rw [hi1]; omega, hb⟩
    rw [hi1, Nat.add_sub_cancel, hp]
    simp [Env.jump, smax, List.getElem?_eq_getElem hiL]

theorem blk3B (ρ : Env) : BB mdl g s₀ m₀ a π bs xs n call R 3 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ (InvM g s₀ a xs)
    (fun _ h => h.inK) DivPost.total) R [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs]]
  rename_i hb
  exact hb.toPost1 rfl

end

/-- **`arr_max`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` owned at `π` with their read guards
(read off a snapshot `m₀` whose guards `s₀` keeps) and read as `xs` in `s₀`, total: it returns the
maximum, gives the bytes back and the caller its state (`St.KeptR s₀`); no UB. -/
theorem arr_max_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ar s₀ a) bs xs) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g maxMod.f0)
        (0, #[.ptr (.val (ar s₀ a)), .int 32 (.val n)]))
      (fun _ s _ r => InvM g s₀ a xs s ∧ ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (pmax xs (xs.length - 1)))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envM (ar s₀ a) xs n) (InvM g s₀ a xs)
      [ownStoredG m₀ 32 (ar s₀ a) π .read 4 xs.length bs] R) (μ xs.length) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B (hK₀ := hK₀) (hR₀ := hR₀) (hL := hL) (hn := hn) (h0 := h0) ..
  | 1 => exact blk1B (hn := hn) ..
  | 2 => exact blk2B (hK₀ := hK₀) (hR₀ := hR₀) (hL := hL) (hn := hn) ..
  | 3 => exact blk3B ..
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The entry, run from the caller state `s₀`: `%a` rooted (`ar s₀ a`), inside the call. -/
theorem enter_invM (g : FnId) (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses a false) (hb : a.blk ≠ 0)
    (hroot : rootsNeeded {} maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] = true) :
    InvM g s₀ a xs (enterR {} g maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀).2.mem.blocks =
      s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} g maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀).2.mem.contents =
      s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun _ => ArgPassR.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [hb])⟩

/-- **`arr_max` over the array's stored bytes**, total correctness, at default `-O1`: in every
module `mdl` that has `arr_max` as its function `g`, from a caller state `s₀` where `arr_max` is not
active (`norecurse`) and whose activations let a read through `a` pass (`StG.CallerPasses a false`;
`a` may carry roots), with the bytes `bs` stored from `a` owned at `π` with the read guards of
`|xs|` `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the caller's state keeps) and
read as the `int`s `xs` (`ReadsInts`: data bytes, or the fragments of a stored pointer read as
their address bytes; `n = |xs| ≥ 1`), the call returns the maximum `pmax xs (|xs| - 1)`, gives the
bytes back and the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. Any
other owned memory passes the call (the frame rule). -/
theorem arr_max_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some maxMod.f0)
    (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) a bs xs) ∧
        ownStoredG m₀ 32 a π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (pmax xs (xs.length - 1)))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 a π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar s₀ a)), .int 32 (.val n)] ∧
        (InvM g s₀ a xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) a bs xs) ∧
        ownStoredG m₀ 32 a π .read 4 xs.length bs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar s₀ a)), .int 32 (.val n)] ∧
        InvM g s₀ a xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) a bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 a π .read 4 xs.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : a.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq a hb n s]
    · exact ⟨enter_invM g a xs n s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((arr_max_body_rooted mdl g s₀ m₀ hK₀ a π bs xs hR₀ n hL hn h0 _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The original statements, from the native contract

An array as loads see it (`IntArr`, non-empty) gives what `arr_max_call_bytes` asks: its stored
bytes, owned in full and read as its values whatever they are (`own_storedInts32G_of_intArr`,
`readsInts32_of_intArr`), with its read guards read off the caller's own state (the snapshot is
`s₀.mem`, so `GuardsKept` holds by reflexivity). The array at the return is the caller's, its blocks
and bytes kept (`St.KeptR`, `IntArr.congr`). The one added hypothesis is `Mem.Wf` at the call: a
local triple says nothing of a memory outside the invariant. `llvm_from_native` finds each of these
facts. -/

/-- **`arr_max`, total correctness, at default `-O1`, from any caller that lets it read `a`**: on an
array `a` (which may carry roots) of the `int`s `xs`, `n = |xs| ≥ 1`, from a caller state `s₀` where
`arr_max` is not active (`norecurse`), whose activations let a read through `a` pass
(`StG.CallerPasses a false`: an unattributed caller with an untagged `a`, an `-O1` caller passing
its own parameter's pointer, its own `alloca` or a constant) and whose memory is well-formed, the
call returns `pmax xs (|xs| - 1)`, the maximum (`pmax_mem`, `pmax_ge`); the array is unchanged and the
caller gets its stack, blocks and contents back (`St.KeptR`); no run has UB or diverges. From the
native contract `arr_max_call_bytes`.

Scope: the module has only this function; any argument types, no call-site attribute. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem arr_max_rel (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧ IntArr s.mem 32 4 4 a xs ∧
      s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃Post s₀ a xs; ET⦄ := by
  llvm_from_native fun bs => arr_max_call_bytes maxMod 0 maxMod.get_f0 a Perm.full bs xs n hL hn h0
    tys s₀.mem s₀ using h0

/-- **`arr_max` from a caller whose activations restrict nothing** (`arr_max_rel` with
`StG.CallerPasses.of_untaggedFree`): from a caller state `s₀` where `arr_max` is not active, whose
activations restrict no access based on none of their parameters (`StG.untaggedFree`), whose
activation ids are fresh (`StG.IdsBelow`) and whose memory is well-formed, on an array `a` carrying
no root, as `arr_max_rel`. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem arr_max_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (pmax xs (xs.length - 1)))) ∧
      IntArr s.mem 32 4 4 a xs ∧ St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hA, hW, hf⟩ => (arr_max_rel a xs n hL hn h0 tys s₀).le_wp o s h
    ⟨hs, hna, .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), hA, hW, hf⟩⟩

end

end BenchProofs.B2.ArrMax
