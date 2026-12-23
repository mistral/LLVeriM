import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.GepSigned
import LLVM2Lean.IR.Own.BodySpecs
import LLVM2Lean.IR.Own.BodyWalk

/-!
# F2 `neg_offset`: walking an array backwards from its end (functional, `-O1`), without the kit

```c
__attribute__((noinline)) int sum_back(const int *end, int n) {
  int s = 0;
  for (int k = 1; k <= n; k++) s += k * end[-k];
  return s;
}
```

`bench/cases/f2/ll/neg_offset.O1.ll`, card `bench/cases/f2/neg_offset.yaml`, target
`sum_back_spec`. `%end` is `nofree noundef readonly captures(none)`, the function `nofree noinline
norecurse nosync nounwind memory(argmem: read)`: entered with a root on `%end`, as B2's `sum`. The
loop indexes `%end` by `getelementptr inbounds [4 x i8], ptr %end, i64 -k`, a negative index, read
signed (`Spec.gep_sval64`, `IR/Own/GepSigned.lean`).

**Contract** (`sum_back_spec`): for `end` with the `int`s `xs` below it (`IntsBelow`: `end -
4·|xs|` points to `xs`), `n = |xs|` and no `nsw` overflow of a product or partial sum (`NoOv`, the
caller's bound), the call returns `bsum xs |xs| = Σ_{k=1..n} k·end[-k]` (mod 2³²), gives the caller
its stack, blocks and contents back (`St.KeptR`) and terminates; no UB.

It is proved over owned memory, in the body view (`LTriple.runBM_body`, each block walked by
`llvm_bwalk`), with no whole-state proof underneath, the reader's way (`LLVM2Lean/Tests/Bench/B2/Sum.lean`):
- **`sum_back_call_bytes`**: the `|xs|` elements below `end` owned as the bytes stored there,
  whatever they are, at any permission, with their read guards off a snapshot (`ownStoredG` at
  `ptrBelow end (4·|xs|)`), and read as the `int`s `xs` (`ReadsInts`, a fact on the state). Each
  `end[-k]` is a signed step back into them (its guard by `ReadInvG.roomZ_negIdx`) and the load of
  element `|xs| - k` by the body form of its local specification (`body_loadInt32G_negIdx'`);
- **`sum_back_call_nil`**: no element, owning nothing;
- **`sum_back_spec`**, the original statement with `Mem.Wf` at the call, from the two.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2 MProp

namespace CaseStudies.Control.NegOffsetPlain

ll_def negMod "; ModuleID = 'src/neg_offset.c'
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

section
variable [Who]

/-- `Σ_{j=1..k} j·end[-j]` in the loop's order (`end[-j]·j + s`), with `end[-j] = xs[|xs| - j]`. -/
def bsum (xs : List (BitVec 32)) : Nat → BitVec 32
  | 0 => 0
  | k + 1 => xs.getD (xs.length - (k + 1)) 0 * BitVec.ofNat 32 (k + 1) + bsum xs k

/-- The caller's bound: no product `end[-k]·k` (`mul nsw`) and no partial sum (`add nsw`)
overflows. -/
def NoOv (xs : List (BitVec 32)) : Prop :=
  ∀ k < xs.length,
    (xs.getD (xs.length - (k + 1)) 0).smulOverflow (BitVec.ofNat 32 (k + 1)) = false ∧
    (xs.getD (xs.length - (k + 1)) 0 * BitVec.ofNat 32 (k + 1)).saddOverflow (bsum xs k) = false

/-- `e` moved `d` bytes down, modulo 2⁶⁴. -/
def below (e : Ptr) (d : Nat) : Ptr := { e with off := e.off - BitVec.ofNat 64 d }

/-- **`xs` readable below `e`**: `e - 4·|xs|` (no wrap) points to the `int`s `xs`. -/
def IntsBelow (m : Mem) (e : Ptr) (xs : List (BitVec 32)) : Prop :=
  xs.length * 4 ≤ e.off.toNat ∧ IntArr m 32 4 4 (below e (xs.length * 4)) xs

end

section
variable [Who]

/-- The measure: the loop runs `|xs| + 1 - k` more times. -/
def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, _) => L + 2
  | (2, ρ) => L + 1 - Val.natD (ρ.getD 5 .unit)
  | _ => 0

/-- The activations `bindRoots` prunes the argument's roots over, entering `sum_back` from `s₀`. -/
abbrev sbActs (s₀ : St) : List Act := (negMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer the body receives for the caller's `e`: its roots pruned, under the new root. -/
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

/-- `below` is the signed step back (`ptrBelow`). -/
theorem below_eq (e : Ptr) (d : Nat) : below e d = ptrBelow e d := by
  simp only [below, ptrBelow, ptrAddZ, Ptr.mk.injEq, true_and, and_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have := e.off.isLt
  omega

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
abbrev InvB (g : FnId) (s₀ : St) (e : Ptr) (xs : List (BitVec 32)) : St → Prop :=
  ReadInvG g s₀ (sbArg e s₀) xs.length

/-- **The functional part of the cut map** inside the call, `q` the pointer the body received, `K`
the state facts and the owned memory; labels (`negMod.labels_f0`): 0 `%entry`, 1
`%for.body.preheader`, 2 `%for.body` (`%indvars.iv = k`, `1 ≤ k ≤ |xs|`, `%s = bsum xs (k-1)`), 3
`%for.cond.cleanup`. Of an empty array only the entry and the exit are reached. -/
def envB (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ K
  | (1, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), c] ∧ 0 < xs.length ∧ K
  | (2, ρ), K => ∃ c i, ρ = #[.ptr (.val q), .int 32 (.val n), c,
      .int 32 (.val (n + 1#32)), .int 64 (.val ((n + 1#32).setWidth 64)), .int 64 (.val i),
      .int 32 (.val (bsum xs (i.toNat - 1)))] ∧ 0 < i.toNat ∧ i.toNat ≤ xs.length ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val q), .int 32 (.val n), c,
      .int 32 (.val (bsum xs xs.length))] ∧ K
  | _, _ => False

/-- The owned array: the `|xs|` elements below the pointer the body received, guarded. -/
abbrev ownB (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) : LProp :=
  ownStoredG m₀ 32 (ptrBelow q (xs.length * 4)) π .read 4 xs.length bs

/-- **`sum_back`'s block `l` inside the call from `s₀`, in the body view**
(`FVM/Core/Memory/Body.lean`): at the frame `R`, from its entry in the whole-state cut map
(`cutBody`, the functional part `envB`; the environment `ρ` free, opened by `llvm_bwalk` or
`llvm_bentry` into the body's state `Body` over a literal environment: the invariant, the owned atom
`S` under `R`, the facts `Φ`), to a jump into the cut map with the measure down, or to the return of
the sum with `S` given back and the caller its state (`St.KeptR s₀`); an error is impossible. `q` is
the pointer the body received. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (Φ : St → Prop) (S : LProp) (call : CallTarget → M Ret) (R : LProp) (l : Label) (ρ : Env) :
    Prop :=
  ⦃cutBody stL (envB q xs n) Φ [S] R (l, ρ)⦄ fnBody {} mdl call g negMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
      FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ S r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutBody stL (envB q xs n) Φ [S] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- The entry block (`%entry`): the test `n < 1`, to the exit or the loop's preheader. -/
theorem blk0 (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (call : CallTarget → M Ret) (Φ : St → Prop) (S : LProp) (R : LProp)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BB mdl g s₀ q xs n Φ S call R 0 ρ := by
  have hsl : n.slt 1#32 = decide (n.toNat < 1) := by
    rw [BitVec.slt_eq_ult_of_msb_eq (by rw [hn]; rfl)]; simp [BitVec.ult]
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals rw [hsl] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    have hz : xs.length = 0 := by simp at hc; omega
    simp only [cutBody, envB, Logic.icmp_slt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨.int 1 (.val (BitVec.ofBool (n.slt 1#32))), by simp [Env.jump, hz, bsum], hb⟩
  case vc4 =>
    have hp : 0 < xs.length := by simp at hc; omega
    simp only [cutBody, envB, Logic.icmp_slt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨.int 1 (.val (BitVec.ofBool (n.slt 1#32))), by simp [Env.jump], hp, hb⟩

/-- The preheader (`%for.body.preheader`): into the loop at `k = 1`. -/
theorem blk1 (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (call : CallTarget → M Ret) (Φ : St → Prop) (S : LProp) (R : LProp) (hn : n.msb = false)
    (ρ : Env) : BB mdl g s₀ q xs n Φ S call R 1 ρ := by
  llvm_bentry
  rename_i h0
  have hu : n.uaddOverflow 1#32 = false := uaddOverflow_one32 n (by
    have := toNat_lt_of_msb n hn; omega)
  llvm_bwalk using hu
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutBody, envB, Logic.eval_add, Logic.cast_zext, hu, Bool.false_and, Bool.false_or,
      Bool.true_and, PVal.poisonIf_false]
    exact ⟨c, 1#64, by simp [Env.jump, bsum], by simp, by simp; omega, hb⟩

attribute [-lspec_pres] Spec.gep_val64 in
attribute [local lspec_pres] Spec.gep_sval64 in
/-- **The loop's block** (`%for.body`), its atom the guarded stored bytes below the received
pointer: the signed `getelementptr` (`Spec.gep_sval64`) and its room by the reader's facts, the
load of `end[-k]` by its local specification in the body view (`body_loadInt32G_negIdx'`, the value
substituted in the walk), the effect check by the reader's facts. -/
theorem blk2 (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm)
    (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32) (call : CallTarget → M Ret)
    (hK₀ : GuardsKept m₀ s₀.mem)
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ptrBelow q (xs.length * 4)) bs xs)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (R : LProp) (ρ : Env) :
    BB mdl g s₀ q xs n (ReadInvG g s₀ q xs.length) (ownB m₀ q π bs xs) call R 2 ρ := by
  llvm_bentry
  rename_i hi0 hi
  have hL31 := toNat_lt_of_msb n hn
  have hsub : (0#64).ssubOverflow i = false := by
    simp only [BitVec.ssubOverflow]
    rw [BitVec.toInt_eq_toNat_of_lt (x := i) (by omega)]
    simp; omega
  have ht1 : ((i.setWidth 32).setWidth 64 != i) = false := by
    simp only [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; simp; omega
  have ht2 : ((i.setWidth 32).signExtend 64 != i) = false := by
    have hm : (i.setWidth 32).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]; exact ht1
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  obtain ⟨k, hk⟩ : ∃ k, i.toNat = k + 1 := ⟨i.toNat - 1, by omega⟩
  have hkL : k < xs.length := by omega
  have hw : i.setWidth 32 = BitVec.ofNat 32 (k + 1) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  obtain ⟨hm, ha⟩ := hov k hkL
  -- the overflow facts and the step of the sum in the walk's normal form (`xs[j]?.getD 0`)
  have hmW : (xs[xs.length - i.toNat]?.getD 0#32).smulOverflow (i.setWidth 32) = false := by
    rw [hw, hk]; have h := hm; simp only [List.getD_eq_getElem?_getD] at h; exact h
  have haW : (xs[xs.length - i.toNat]?.getD 0#32 * i.setWidth 32).saddOverflow
      (bsum xs (i.toNat - 1)) = false := by
    rw [hw, hk, Nat.add_sub_cancel]; have h := ha; simp only [List.getD_eq_getElem?_getD] at h
    exact h
  have hvalW : xs[xs.length - i.toNat]?.getD 0#32 * i.setWidth 32 + bsum xs (i.toNat - 1) =
      bsum xs i.toNat := by
    rw [hw, hk, Nat.add_sub_cancel]; simp only [bsum, List.getD_eq_getElem?_getD]; rfl
  have hstep : IBinOp.add.eval { nsw := true }
      (PVal.poisonIf ((xs[xs.length - i.toNat]?.getD 0#32).smulOverflow (BitVec.setWidth 32 i))
        (xs[xs.length - i.toNat]?.getD 0#32 * BitVec.setWidth 32 i))
      (PVal.val (bsum xs (i.toNat - 1))) = PVal.val (bsum xs i.toNat) := by
    simp only [hmW, Bool.true_and, Bool.false_and, Bool.or_false, PVal.poisonIf_false,
      Logic.eval_add, haW, hvalW]
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (BitVec.setWidth 64 (n + 1#32)).toNat = n.toNat + 1 := by
    simp [BitVec.toNat_add]; omega
  have h0 : 0 < xs.length := by omega
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [LTriple.bodySpecAtLit (L := stL)
      (body_loadInt32G_negIdx' (π := π) (acc := .read) (L := xs.length) (ReadInvG g s₀ q xs.length)
        (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) i hi0 hi rfl DivPost.total) R
      [ownB m₀ q π bs xs] [ownB m₀ q π bs xs] [] [] rfl rfl]
    using hsub, ht1, ht2, hs1, hu1
  case vc1 =>
    rename_i hb
    rw [Logic.allocSize_arr4_i8]
    exact ⟨rfl, hb.facts.roomZ_negIdx hK₀ (hb.head_fact fun _ h => h.1) hi⟩
  case vc2 => rename_i hb; exact (hb.facts.pass h0).effectOK rfl rfl rfl
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc3 => simp [μ, Env.jump]; omega
  case vc5 => simp [μ, Env.jump, hi1]; omega
  case vc4 =>
    have hiL : i.toNat = xs.length := by omega
    simp only [cutBody, envB]
    refine ⟨c, ?_, hb'⟩
    simp [Env.jump, hstep]; simp [hiL]
  case vc6 =>
    simp only [cutBody, envB]
    refine ⟨c, i + 1#64, ?_, by rw [hi1]; omega, by rw [hi1]; omega, hb'⟩
    simp [Env.jump, hi1, hstep]

/-- The exit (`%for.cond.cleanup`): the frame pop in the body view (`body_popFrame_kept`), the
facts becoming `St.KeptR s₀`, then the return of the sum. -/
theorem blk3 (mdl : Module) (g : FnId) (s₀ : St) (q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (call : CallTarget → M Ret) (Φ : St → Prop) (S : LProp) (R : LProp)
    (hkept : ∀ s, Φ s → InCallKept g s₀ s) (ρ : Env) : BB mdl g s₀ q xs n Φ S call R 3 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total)
    R [S]]
  rename_i hb
  exact hb.toPost1 rfl

/-- **`sum_back`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: read)` activation, over the stored bytes `bs` of the `|xs|` elements below the
pointer it received, owned at `π` with their read guards (off a snapshot `m₀` whose guards `s₀`
keeps) and read as `xs` in `s₀`, total: it returns the sum, gives the bytes back and the caller its
state (`St.KeptR s₀`); no UB. Proved in the body view (`LTriple.runBM_body`), each block its own
lemma from its entry in the cut map. -/
theorem sum_back_body_rooted (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (e : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (ptrBelow (sbArg e s₀) (xs.length * 4)) bs xs)
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g negMod.f0)
        (0, #[.ptr (.val (sbArg e s₀)), .int 32 (.val n)]))
      (fun _ s _ r => InvB g s₀ e xs s ∧ ownB m₀ (sbArg e s₀) π bs xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownB m₀ (sbArg e s₀) π bs xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (L := stL)
    (fun R => cutBody stL (envB (sbArg e s₀) xs n) (InvB g s₀ e xs) [ownB m₀ (sbArg e s₀) π bs xs] R)
    (μ xs.length) _ (fun _ _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0 mdl g s₀ _ xs n call _ _ R hL hn ρ
  | 1 => exact blk1 mdl g s₀ _ xs n call _ _ R hn ρ
  | 2 => exact blk2 mdl g s₀ m₀ _ π bs xs n call hK₀ hR₀ hL hn hov R ρ
  | 3 => exact blk3 mdl g s₀ _ xs n call _ _ R (fun _ h => h.inK) ρ
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- The entry, run from the caller state `s₀`: `%end` rooted (`sbArg e s₀`), inside the call. -/
theorem enter_invB (g : FnId) (e : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (s₀ : St)
    (hc : 0 < xs.length → s₀.CallerPasses e false) (hb : e.blk ≠ 0)
    (hroot : rootsNeeded {} negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] = true) :
    InvB g s₀ e xs (enterR {} g negMod.f0 {} [.ptr (.val e), .int 32 (.val n)] s₀).2 := by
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
active (`norecurse`) and, for `n > 0`, whose activations let a read through `end` pass
(`StG.CallerPasses e false`; `end` may carry roots), with the bytes `bs` stored in the `|xs|`
elements below `end` owned at `π` with their read guards (`ownStoredG` at `ptrBelow e (4·|xs|)`,
read off a snapshot `m₀` whose guards the caller's state keeps) and read as the `int`s `xs`
(`ReadsInts`; `n = |xs|`, no `nsw` overflow), the call returns `Σ_{k=1..n} k·end[-k]`, gives the
bytes back and the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. Any
other owned memory passes the call (the frame rule). -/
theorem sum_back_call_bytes (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0)
    (e : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs) (tys : List Ty) (m₀ : Mem)
    (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses e false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) (ptrBelow e (xs.length * 4)) bs xs) ∧
        ownB m₀ e π bs xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownB m₀ e π bs xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (sbArg e s₀)), .int 32 (.val n)] ∧
        (InvB g s₀ e xs s ∧ GuardsKept m₀ s₀.mem ∧
          ReadsInts 32 (globOf s₀.mem) (ptrBelow e (xs.length * 4)) bs xs) ∧
        ownB m₀ e π bs xs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val e), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (sbArg e s₀)), .int 32 (.val n)] ∧
        InvB g s₀ e xs s ∧ GuardsKept m₀ s₀.mem ∧
        ReadsInts 32 (globOf s₀.mem) (ptrBelow e (xs.length * 4)) bs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownB m₀ e π bs xs)).conseq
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
    · exact ⟨enter_invB g e xs n s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((sum_back_body_rooted mdl g s₀ m₀ hK₀ e π bs xs hR₀ n hL hn hov _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## No element -/

/-- **`sum_back`'s body with no element**, its pointer `a` whatever it is: it returns `0` and gives
the caller its state (`St.KeptR s₀`); no UB. The entry and the exit are `blk0` and `blk3` again,
and the loop's labels are not reached (`0 < |[]|` fails). -/
theorem sum_back_body_nil (mdl : Module) (g : FnId) (s₀ : St) (a : Ptr)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g negMod.f0) (0, #[.ptr (.val a), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (bsum [] 0))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (L := stL)
    (fun R => cutBody stL (envB a [] 0#32) (InCallKept g s₀) [emp] R) (μ 0) _
    (fun _ _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0 mdl g s₀ a [] 0#32 call _ _ R rfl rfl ρ
  | 1 => llvm_bentry; rename_i h; exact (Nat.lt_irrefl 0 h).elim
  | 2 => llvm_bentry; rename_i h0 h; exact absurd h (by simp; omega)
  | 3 => exact blk3 mdl g s₀ a [] 0#32 call _ _ R (fun _ h => h) ρ
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- **`sum_back` with no element**, total correctness, at `-O1`: in every module `mdl` that has
`sum_back` as its function `g`, from a caller state `s₀` where `sum_back` is not active and the
pointer's block exists (the entry's check; no element is read), owning nothing, the call returns
`0` (`bsum [] 0`) and gives the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or
diverges. -/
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

/-! ## The original statement, from the native contracts

`IntsBelow` asks the `|xs|` `int`s below `end` as loads see them (`IntArr` at `below end (4·|xs|)`,
which is `ptrBelow`). A non-empty array gives what `sum_back_call_bytes` asks: its stored bytes,
owned in full and read as its values, its read guards, off the caller's own state. An empty one
gives what `sum_back_call_nil` asks: the block of `end`. The added hypotheses are `Mem.Wf` at the
call (a local triple says nothing of a memory outside the invariant) and `NoArgFrag` of the bytes
below `end` (an integer load of a fragment of a parameter-based pointer is refused under
`captures(none)`). -/

/-- **`sum_back_spec`** (total correctness at `-O1`, relative to its caller; `%end` is `nofree
noundef readonly captures(none)`, the function `nofree noinline norecurse nosync nounwind
memory(argmem: read)`): in every module `mdl` that has `sum_back` as its function `g`, from any
caller state `s₀` where `sum_back` is not active and, for `n > 0`, whose activations let a read
through `end` pass (`StG.CallerPasses`), with the `int`s `xs` readable below `end` (`IntsBelow`),
`n = |xs|`, no product or partial sum overflowing (`NoOv`), no fragment of a parameter-based pointer
in those bytes (`NoArgFrag`: an integer load of one is refused under `captures(none)`), and a
well-formed memory (`Mem.Wf`): the
call returns `Σ_{k=1..n} k·end[-k]` (`bsum`, mod 2³²), gives the caller its stack, blocks and
contents back (`St.KeptR`), and no run has UB or diverges. From `sum_back_call_bytes` and
`sum_back_call_nil`. -/
theorem sum_back_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some negMod.f0) (e : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (0 < xs.length → s.CallerPasses e false) ∧
      IntsBelow s.mem e xs ∧
      NoArgFrag (storedBytes s.mem (below e (xs.length * 4)) (xs.length * 4)) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val e), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (bsum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, ⟨_, hA⟩, hf, hW⟩ => ?_⟩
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

/-- **The mutant `neg_offset_under`** (`sum_back(a + 4, 5)`): `end = a + 4` sits 16 bytes into its
block, so no five `int`s are below it and `sum_back_spec`'s precondition fails at `n = 5`. -/
theorem under_pre_fails (m : Mem) (e : Ptr) (he : e.off.toNat = 16) (xs : List (BitVec 32))
    (hx : xs.length = 5) : ¬ IntsBelow m e xs := by
  rintro ⟨h, -⟩; omega

/-- **The contract is not vacuous at `main`'s call** (`sum_back(a + 4, 4)`, `a = {3, 5, 7, 11}`):
the bound holds and the sum is `1·11 + 2·7 + 3·5 + 4·3 = 52`. -/
theorem main_args : NoOv [3#32, 5#32, 7#32, 11#32] ∧ bsum [3#32, 5#32, 7#32, 11#32] 4 = 52#32 := by
  unfold NoOv; decide

end

end CaseStudies.Control.NegOffsetPlain
