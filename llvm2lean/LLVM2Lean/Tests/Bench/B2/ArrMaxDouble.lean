import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.Arr64
import LLVM2Lean.IR.Own.Float

/-!
# B2 `arr_max_double`: the maximum of a non-empty `double` array, bit for bit

```c
double arr_max_double(const double *a, int n) {
  double m = a[0];
  for (int i = 1; i < n; i++)
    if (a[i] > m) m = a[i];
  return m;
}
```

Clang's default `-O1` (`bench/b2/ll/arr_max_double.O1.ll`; `-O2` without vectorisation or unrolling,
`arr_max_double.O2nv.ll`, gives the same body; default `-O2` unrolls the loop by four): the `if`
becomes `fcmp ogt` then `select`, without fast-math flags. The attributes are those of the `int`
version (`ArrMax.lean`): `nofree readonly captures(none)` on `%a`, `nofree norecurse nosync
memory(argmem: read)` on the function, so the call is entered with a root on `%a` and the contract
is proved as `arr_max`'s.

**The floating-point steps.** A `load double` reads the element's bits (`Spec.exec_load_double`,
`IR/Own/Arr64.lean`); `fcmp ogt` on defined operands is `FCmpPred.ogt.bits`, with no choice and no
poison (`Spec.fcmpVal_double_val`); `select` on its defined `i1` chooses an arm
(`IR/Own/Float.lean`), so each arm reaches the `phi` as written. The result is therefore exact: the
bits of one element, `fpmax xs (|xs| - 1)`, at every oracle.

**NaN.** `fcmp ogt` is ordered: false when an operand is a NaN (`LangRef c46feed:13882`,
`FCmpPred.bits_nan_left`/`_right`). So a NaN element never replaces the running maximum
(`gtSel_nan_left`), and a NaN first element is never replaced: the result is then that NaN, its
bits included (`fpmax_nan_head`). Otherwise the result is no NaN (`fpmax_not_nan`). In every case
it is an element of the array (`fpmax_mem`), and no element compares greater than it
(`fpmax_max`, from the transitivity and irreflexivity of `fcmp ogt`, `ogt_trans`, `ogt_irrefl`).

**The native contract** (`arr_max_double_call_bytes`) is a local triple through `stL`, with no
whole-state proof underneath, the body in body mode (`LTriple.runBM_body`, each block stated from
its entry in the cut map `cutBody` of `envD` and walked by `llvm_bwalk`): the array owned as the bytes
stored there, whatever they are, at any permission, with the read guards of its 8-byte elements
read off a snapshot (`ownStoredG _ 64`), and read as the elements' bits `xs` (`ReadsInts 64`, a fact
on the state), each load by the body form of its local specification (`body_loadInt64G_stored`),
each load's effect check by its whole-state guard `EffectOK`, from the reader's facts;
`n = |xs| ≥ 1`.
The call returns `fpmax xs (|xs| - 1)`, gives the bytes back and the caller its stack, blocks and
bytes (`St.KeptR`); total, no UB.

**The original statements** (`arr_max_double_rel`, `arr_max_double_spec`) follow from it with
`Mem.Wf` at the call (`IR/Own/Bridge.lean`): an array of 8-byte elements as loads see it
(`IntArr _ 64 8 8`) gives its stored bytes, owned in full and read as its elements
(`own_storedInts64G_of_intArr`, `readsInts64_of_intArr`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.ArrMaxDouble

open MProp

ll_def maxMod "; ModuleID = 'arr_max_double.c'
source_filename = \"arr_max_double.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local double @arr_max_double(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %0 = load double, ptr %a, align 8, !tbaa !9
  %cmp11 = icmp sgt i32 %n, 1
  br i1 %cmp11, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  %m.0.lcssa = phi double [ %0, %entry ], [ %m.1, %for.body ]
  ret double %m.0.lcssa

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 1, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %m.012 = phi double [ %0, %for.body.preheader ], [ %m.1, %for.body ]
  %arrayidx1 = getelementptr inbounds nuw [8 x i8], ptr %a, i64 %indvars.iv
  %1 = load double, ptr %arrayidx1, align 8, !tbaa !9
  %cmp2 = fcmp ogt double %1, %m.012
  %m.1 = select i1 %cmp2, double %1, double %m.012
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !11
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
!9 = !{!10, !10, i64 0}
!10 = !{!\"double\", !7, i64 0}
!11 = distinct !{!11, !12, !13}
!12 = !{!\"llvm.loop.mustprogress\"}
!13 = !{!\"llvm.loop.unroll.disable\"}
"

section
variable [Who]

/-- `a[i] > m ? a[i] : m` as the loop computes it: `fcmp ogt`, then `select`. -/
def gtSel (x m : BitVec 64) : BitVec 64 := if FCmpPred.ogt.bits .double x m then x else m

/-- The running maximum of `xs[0..k]`, as the loop computes it. -/
def fpmax (xs : List (BitVec 64)) : Nat → BitVec 64
  | 0 => xs.getD 0 0
  | k + 1 => gtSel (xs.getD (k + 1) 0) (fpmax xs k)

end

section
variable {w : Who}

/-- A NaN element never replaces the running maximum. -/
theorem gtSel_nan_left {x m : BitVec 64} (h : FP.isNaN .double x = true) : gtSel x m = m := by
  have : FCmpPred.ogt.bits .double x m = false := (FCmpPred.bits_nan_left h).trans rfl
  simp [gtSel, this]

/-- A NaN running maximum is never replaced. -/
theorem gtSel_nan_right {x m : BitVec 64} (h : FP.isNaN .double m = true) : gtSel x m = m := by
  have : FCmpPred.ogt.bits .double x m = false := (FCmpPred.bits_nan_right h).trans rfl
  simp [gtSel, this]

/-- With a NaN first element, the result is that NaN, bit for bit. -/
theorem fpmax_nan_head (xs : List (BitVec 64)) (h : FP.isNaN .double (xs.getD 0 0) = true) :
    ∀ k, fpmax xs k = xs.getD 0 0
  | 0 => rfl
  | k + 1 => by
    simp only [fpmax]
    rw [fpmax_nan_head xs h k, gtSel_nan_right h]

/-- With a first element that is no NaN, the result is no NaN: only an operand that compares
greater, so no NaN, replaces the running maximum. -/
theorem fpmax_not_nan (xs : List (BitVec 64)) (h : FP.isNaN .double (xs.getD 0 0) = false) :
    ∀ k, FP.isNaN .double (fpmax xs k) = false
  | 0 => h
  | k + 1 => by
    simp only [fpmax, gtSel]
    split
    · rename_i hgt
      cases hx : FP.isNaN .double (xs.getD (k + 1) 0)
      · rfl
      · have := (FCmpPred.bits_nan_left (p := .ogt) (f := .double) (y := fpmax xs k) hx).symm
        exact absurd (this.trans hgt) (by decide)
    · exact fpmax_not_nan xs h k

/-- The result is an element of the array. -/
theorem fpmax_mem (xs : List (BitVec 64)) (h : 0 < xs.length) : ∀ k, k < xs.length →
    fpmax xs k ∈ xs
  | 0, _ => by simp [fpmax, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  | k + 1, hk => by
    simp only [fpmax, gtSel]
    split
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    · exact fpmax_mem xs h k (by omega)

/-! ### IEEE `>` is a strict order on the values it relates -/

theorem compare_gt_trans {a b c : Float.Model.UnpackedFloat} (h1 : a.compare b = some .gt)
    (h2 : b.compare c = some .gt) : a.compare c = some .gt := by
  rcases a with sa | _ | sa | ⟨sa, ma, ea, ha⟩ <;> rcases b with sb | _ | sb | ⟨sb, mb, eb, hb⟩ <;>
    rcases c with sc | _ | sc | ⟨sc, mc, ec, hc⟩ <;>
    (try cases sa) <;> (try cases sb) <;> (try cases sc) <;>
    simp_all [Float.Model.UnpackedFloat.compare, Ordering.then_eq_gt, Ordering.then_eq_lt,
      Ordering.swap_eq_gt, Int.compare_eq_gt, Int.compare_eq_lt, Nat.compare_eq_gt,
      Nat.compare_eq_lt] <;> first | decide | omega

theorem compare_self_ne_gt (a : Float.Model.UnpackedFloat) : a.compare a ≠ some .gt := by
  rcases a with sa | _ | sa | ⟨sa, ma, ea, ha⟩ <;> (try cases sa) <;>
    simp [Float.Model.UnpackedFloat.compare] <;> decide

theorem ogt_trans {x y z : BitVec 64} (h1 : FCmpPred.ogt.bits .double x y = true)
    (h2 : FCmpPred.ogt.bits .double y z = true) : FCmpPred.ogt.bits .double x z = true := by
  simp only [FCmpPred.bits, beq_iff_eq] at h1 h2 ⊢
  exact compare_gt_trans h1 h2

theorem ogt_irrefl (x : BitVec 64) : FCmpPred.ogt.bits .double x x = false := by
  simp only [FCmpPred.bits, beq_eq_false_iff_ne, ne_eq]
  exact compare_self_ne_gt _

/-- **The result is a maximum**: no element of `xs[0..k]` compares greater (`fcmp ogt`) than
the running maximum. With a NaN first element this is because nothing compares with a NaN; with
none, the result is the IEEE maximum of the elements that are no NaN. -/
theorem fpmax_max (xs : List (BitVec 64)) : ∀ k j, j ≤ k →
    FCmpPred.ogt.bits .double (xs.getD j 0) (fpmax xs k) = false
  | 0, j, hj => by simp at hj; subst hj; exact ogt_irrefl _
  | k + 1, j, hj => by
    simp only [fpmax, gtSel]
    split
    · rename_i hgt
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · have ih := fpmax_max xs k j (by omega)
        cases hj' : FCmpPred.ogt.bits .double (xs.getD j 0) (xs.getD (k + 1) 0)
        · rfl
        · rw [ogt_trans hj' hgt] at ih; cases ih
      · exact ogt_irrefl _
    · rename_i hgt
      rcases Nat.lt_or_eq_of_le hj with h | rfl
      · exact fpmax_max xs k j (by omega)
      · simpa using hgt

end

section
variable [Who]

/-- The activations the entry prunes the argument's roots over (`rootArgs`): the new one above
the caller's. -/
abbrev acts (s₀ : St) : List Act := (maxMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- `%a` inside the call entered from `s₀` (`rootVals`), as in `ArrMax.ar`. -/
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

/-- The postcondition: the maximum's bits, the array, the caller's stack, blocks and contents. -/
abbrev Post (s₀ : St) (a : Ptr) (xs : List (BitVec 64)) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 64 (.val (fpmax xs (xs.length - 1)))) ∧
    IntArr s.mem 64 8 8 a xs ∧ St.KeptR s₀ s

end

section
variable [Who]

/-- **What every block keeps inside the call of `arr_max_double`** (function `g`) from `s₀`: the
guarded reader's state facts (`ReadInvG`) of the array at `%a`. -/
abbrev InvD (g : FnId) (s₀ : St) (a : Ptr) (xs : List (BitVec 64)) : St → Prop :=
  ReadInvG g s₀ (ar s₀ a) xs.length

/-- **The functional part of the cut map** inside the call, `q` the array's pointer as the body
receives it, `K` the state facts and the owned memory; labels (`maxMod.labels_f0`): 0 `%entry`,
1 `%for.body.preheader`, 2 `%for.body` (the index from 1 below the length, the running maximum of
the elements before it), 3 `%for.cond.cleanup`. -/
def envD (q : Ptr) (xs : List (BitVec 64)) (n : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ K
  | (1, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 64 (.val (xs.getD 0 0)), c] ∧
      1 < xs.length ∧ K
  | (2, ρ), K => ∃ c i, ρ = #[.ptr (.val q), .int 32 (.val n), .int 64 (.val (xs.getD 0 0)), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), .int 64 (.val (fpmax xs (i.toNat - 1)))] ∧
      1 ≤ i.toNat ∧ i.toNat < xs.length ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), .int 64 (.val (xs.getD 0 0)), c,
      .int 64 (.val (fpmax xs (xs.length - 1)))] ∧ K
  | _, _ => False

/-- **`arr_max_double`'s block `l` in body mode** at the frame `R`, over the guarded stored bytes:
from its entry in the cut map `cutBody` of `envD` (the environment `ρ` free; `llvm_bwalk` or
`llvm_bentry` opens it into the body's state over a literal environment) to a jump into it with
the measure down, or to the return of the maximum's bits, the bytes given back and the caller its
state (`St.KeptR s₀`); `runBM_body`'s block, as it states it. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (a : Ptr) (π : Perm) (bs : List Byte)
    (xs : List (BitVec 64)) (n : BitVec 32) (call : CallTarget → M Ret) (R : LProp) (l : Label)
    (ρ : Env) : Prop :=
  ⦃cutBody stL (envD (ar s₀ a) xs n) (InvD g s₀ a xs) [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs]
      R (l, ρ)⦄
    fnBody {} mdl call g maxMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 64 (.val (fpmax xs (xs.length - 1)))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutBody stL (envD (ar s₀ a) xs n)
      (InvD g s₀ a xs) [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

section Blocks
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (a : Ptr) (π : Perm) (bs : List Byte)
  (xs : List (BitVec 64)) (n : BitVec 32) (call : CallTarget → M Ret) (R : LProp)

theorem blk0B (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 64 (globOf s₀.mem) (ar s₀ a) bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (ρ : Env) :
    BB mdl g s₀ m₀ a π bs xs n call R 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt64G_stored_base (π := π) (acc := .read) (L := xs.length) (InvD g s₀ a xs)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) h0 rfl DivPost.total) R
      [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs]
      [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs] [] [] rfl rfl]
  case vc1 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, show (1#32).toInt = 1 from rfl, decide_eq_true_eq] at hc
  case vc2 => simp [μ]
  case vc4 => simp [μ]
  case vc3 =>
    simp only [cutBody, envD, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨_, by env_eq, by omega, hb⟩
  case vc5 =>
    simp only [cutBody, envD, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    rw [show xs.length - 1 = 0 by omega]
    exact ⟨.int 1 (.val (BitVec.ofBool ((1#32).slt n))), by simp [Env.jump, fpmax], hb⟩

theorem blk1B (hn : n.msb = false) (ρ : Env) : BB mdl g s₀ m₀ a π bs xs n call R 1 ρ := by
  llvm_bentry
  rename_i h1
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutBody, envD, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    exact ⟨c, 1#64, by simp only [Env.jump]; simp [fpmax]; try (and_intros <;> rfl), by simp,
      by simpa using h1, hb⟩

theorem blk2B (hK₀ : GuardsKept m₀ s₀.mem) (hR₀ : ReadsInts 64 (globOf s₀.mem) (ar s₀ a) bs xs)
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
  have hp : fpmax xs i.toNat = gtSel xs[i.toNat] (fpmax xs (i.toNat - 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, i.toNat = k + 1 := ⟨i.toNat - 1, by omega⟩
    simp only [hk, fpmax, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    simp only [← hk, List.getElem?_eq_getElem hiL, Option.getD_some]
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt64G_stored (π := π) (acc := .read) (L := xs.length) (InvD g s₀ a xs)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) i.toNat hiL rfl DivPost.total) R
      [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs]
      [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs] [] [] rfl rfl]
    using hs1, hu1
  case vc1 =>
    rename_i hb
    rw [show (Ty.arr 8 (Ty.int 8)).allocSize = 8 from rfl]
    exact hb.facts.room64 hK₀ (hb.head_fact fun _ h => h.1) hiL
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc3 => simp [μ]; omega
  case vc5 => simp [μ, Env.jump, hi1]; omega
  case vc4 =>
    have hx : i.toNat + 1 = xs.length := by omega
    simp only [cutBody, envD]
    refine ⟨c, ?_, hb'⟩
    rw [show xs.length - 1 = i.toNat by omega, hp]
    simp [Env.jump, selectWith_ofBool, gtSel, List.getElem?_eq_getElem hiL]
    split <;> rfl
  case vc6 =>
    simp only [cutBody, envD]
    refine ⟨c, i + 1#64, ?_, by rw [hi1]; omega, by rw [hi1]; omega, hb'⟩
    rw [hi1, Nat.add_sub_cancel, hp]
    simp [Env.jump, selectWith_ofBool, gtSel, List.getElem?_eq_getElem hiL]
    split <;> rfl

theorem blk3B (ρ : Env) : BB mdl g s₀ m₀ a π bs xs n call R 3 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ (InvD g s₀ a xs)
    (fun _ h => h.inK) DivPost.total) R [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs]]
  rename_i hb
  exact hb.toPost1 rfl

end Blocks

/-- **`arr_max_double`'s body inside the call from `s₀`**, as function `g` of any module, under its
own `memory(argmem: read)` activation, over the stored bytes `bs` owned at `π` with their read
guards (read off a snapshot `m₀` whose guards `s₀` keeps) and read as the elements' bits `xs` in
`s₀`, total: it returns the maximum's bits, gives the bytes back and the caller its state
(`St.KeptR s₀`); no UB. -/
theorem arr_max_double_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 64))
    (hR₀ : ReadsInts 64 (globOf s₀.mem) (ar s₀ a) bs xs) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g maxMod.f0)
        (0, #[.ptr (.val (ar s₀ a)), .int 32 (.val n)]))
      (fun _ s _ r => InvD g s₀ a xs s ∧ ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (fpmax xs (xs.length - 1)))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envD (ar s₀ a) xs n) (InvD g s₀ a xs)
      [ownStoredG m₀ 64 (ar s₀ a) π .read 8 xs.length bs] R) (μ xs.length) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0B mdl g s₀ m₀ a π bs xs n call R hK₀ hR₀ hL hn h0 ρ
  | 1 => exact blk1B mdl g s₀ m₀ a π bs xs n call R hn ρ
  | 2 => exact blk2B mdl g s₀ m₀ a π bs xs n call R hK₀ hR₀ hL hn ρ
  | 3 => exact blk3B mdl g s₀ m₀ a π bs xs n call R ρ
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The entry, run from the caller state `s₀`: `%a` rooted (`ar s₀ a`), inside the call. -/
theorem enter_invD (g : FnId) (a : Ptr) (xs : List (BitVec 64)) (n : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses a false) (hb : a.blk ≠ 0)
    (hroot : rootsNeeded {} maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] = true) :
    InvD g s₀ a xs (enterR {} g maxMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀).2 := by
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

/-- **`arr_max_double` over the array's stored bytes**, total correctness, bit-exact, at default
`-O1`: in every module `mdl` that has `arr_max_double` as its function `g`, from a caller state `s₀`
where `arr_max_double` is not active (`norecurse`) and whose activations let a read through `a`
pass (`StG.CallerPasses a false`; `a` may carry roots), with the bytes `bs` stored from `a` owned
at `π` with the read guards of `|xs|` 8-byte elements (`ownStoredG`, read off a snapshot `m₀` whose
guards the caller's state keeps) and read as the elements' bits `xs` (`ReadsInts 64`: data bytes,
or the fragments of a stored pointer read as their address bytes; `n = |xs| ≥ 1`), the call returns
`fpmax xs (|xs| - 1)` at every oracle (`fcmp` and `select` make no choice), gives the bytes back and
the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. Any other owned
memory passes the call (the frame rule). -/
theorem arr_max_double_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some maxMod.f0)
    (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 64)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 64 (globOf s.mem) a bs xs) ∧
        ownStoredG m₀ 64 a π .read 8 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (fpmax xs (xs.length - 1)))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 64 a π .read 8 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar s₀ a)), .int 32 (.val n)] ∧
        (InvD g s₀ a xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 64 (globOf s₀.mem) a bs xs) ∧
        ownStoredG m₀ 64 a π .read 8 xs.length bs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar s₀ a)), .int 32 (.val n)] ∧
        InvD g s₀ a xs s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 64 (globOf s₀.mem) a bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 64 a π .read 8 xs.length bs)).conseq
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
    · exact ⟨enter_invD g a xs n s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((arr_max_double_body_rooted mdl g s₀ m₀ hK₀ a π bs xs hR₀ n hL hn h0 _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The original statements, from the native contract

An array of 8-byte elements as loads see it (`IntArr _ 64 8 8`, non-empty) gives what
`arr_max_double_call_bytes` asks: its stored bytes, owned in full and read as its elements whatever
they are (`own_storedInts64G_of_intArr`, `readsInts64_of_intArr`), with its read guards read off the
caller's own state (`GuardsKept` by reflexivity). The array at the return is the caller's, its
blocks and bytes kept (`St.KeptR`, `IntArr.congr`). The one added hypothesis is `Mem.Wf` at the
call. `llvm_from_native` finds each of these facts. -/

/-- **`arr_max_double`, total correctness, bit-exact, at default `-O1`, from any caller that lets
it read `a`**: on an array `a` (which may carry roots) of the `double`s whose bits are `xs`,
`n = |xs| ≥ 1`, from a caller state `s₀` where `arr_max_double` is not active (`norecurse`), whose
activations let a read through `a` pass (`StG.CallerPasses a false`) and whose memory is
well-formed, the call returns the bits `fpmax xs (|xs| - 1)`, at every oracle (no internal choice is
made: `fcmp` and `select` are exact); the array is unchanged and the caller gets its stack, blocks
and contents back (`St.KeptR`); no run has UB or diverges. What the result is, NaN elements
included: `fpmax_mem`, `fpmax_max`, `fpmax_nan_head`, `fpmax_not_nan`. From the native contract
`arr_max_double_call_bytes`.

Scope: the module has only this function; any argument types, no call-site attribute. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem arr_max_double_rel (a : Ptr) (xs : List (BitVec 64)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses a false ∧ IntArr s.mem 64 8 8 a xs ∧
      s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 8))⦄
      Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃Post s₀ a xs; ET⦄ := by
  llvm_from_native fun bs => arr_max_double_call_bytes maxMod 0 maxMod.get_f0 a Perm.full bs xs n
    hL hn h0 tys s₀.mem s₀ using h0

/-- **`arr_max_double` from a caller whose activations restrict nothing** (`arr_max_double_rel`
with `StG.CallerPasses.of_untaggedFree`), as `ArrMax.arr_max_spec`.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem arr_max_double_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 64)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (h0 : 0 < xs.length) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ IntArr s.mem 64 8 8 a xs ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem a (xs.length * 8))⦄
      Module.call {} maxMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (fpmax xs (xs.length - 1)))) ∧
      IntArr s.mem 64 8 8 a xs ∧ St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hA, hW, hf⟩ =>
    (arr_max_double_rel a xs n hL hn h0 tys s₀).le_wp o s h
      ⟨hs, hna, .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), hA, hW, hf⟩⟩

end

end BenchProofs.B2.ArrMaxDouble
