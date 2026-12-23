import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Spec.Modifies
import LLVM2Lean.IR.Own.AttrContract
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.BodySpecs
import LLVM2Lean.IR.Own.BodyWalk
import Std.Tactic.Do

/-!
# B2 `copy`: a `memcpy`-style loop over two arrays

```c
void copy(int *restrict dst, const int *restrict src, int n) {
  for (int i = 0; i < n; i++) dst[i] = src[i];
}
```

`clang -O1 -fno-builtin` at Clang's default `-O1` (`bench/b2/ll/copy.O1.ll`; `-O2` without
vectorisation, `copy.O2nv.ll`, gives the same body; default `-O2` vectorises it). Without
`-fno-builtin`, `-O1` turns the loop into a call to `llvm.memcpy`. `dst` is `noalias nofree
writeonly captures(none)`, `src` `noalias nofree readonly captures(none)`, the function `nofree
norecurse nosync nounwind memory(argmem: readwrite)`. The proofs here are at the relaxed
configuration (`SemCfg.relaxed`), where `noalias` is the caller's assumption (the exact check is
off): `dst` and `src` in different blocks. Under the exact check of the default configuration
(`SemCfg.exact`) the same precondition proves it: `CopyExact.lean`.

**The native contract** (`copy_local`): a local triple through `stL`, with no whole-state proof
underneath, the body proved in the body view (`LTriple.runBM_body` over the whole-state cut map
`cutW`, each block walked by `llvm_bwalk`). The entry roots both pointers; each access's effect
check is the access policy's request, by the body form of its local specification
(`body_checkInstEffect_pol`): a load through `src` passes with the policy state unchanged
(`WriterInvN.polR`), a store through `dst` is noted by the activation, which tracks its writes for
`writeonly` (`WriterInvN.polW`, `polPass_noted`), the caller's activations letting it pass without
noting it. The destination is owned as `|xs|` `int` slots whatever they hold (`ownSlotsG`: a fresh
`alloca`'s cells hold nothing), the loop writes them one by one (`body_storeInt32S`); the source as
the bytes stored there, read as `xs` (`ownStoredG`, `ReadsInts`; each load by `body_loadInt32J`),
given back as it was; the `ret` pops the frame (`body_popFrame_keptG`). The call returns, `dst`
holds `xs`'s data bytes, and the caller gets its stack and blocks' records back (`KeptG`). An empty
array has its own contract, owning nothing (`copy_local_nil`, its body in the body view too).

**The original statements** (`copy_rel`, `copy_rel_call`, `copy_rel_spec`, `copy_call`,
`copy_spec`): from the two contracts with `Mem.Wf` at the call. The two arrays as loads see them
(`Arrs`: `src` as `IntArr`, `dst` as `IntArrU`) give the source's stored bytes and the destination's
cells, owned together (`own_sep_blockPt`); the frame is exact at the call, the source given back as
it was (`triple_of_ltripleL_writer2`), so the call writes only `dst`'s range and keeps every block's
record and the caller's stack (`St.WritesOnlyR`), and `dst`'s data bytes, with their write guards,
make it a writable array of `xs` (`intArrW_of_own`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.Copy

open MProp MemModel

ll_def copyMod "; ModuleID = 'copy.c'
source_filename = \"copy.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @copy(ptr noalias nofree noundef writeonly captures(none) %dst, ptr noalias nofree noundef readonly captures(none) %src, i32 noundef %n) local_unnamed_addr #0 {
entry:
  %cmp6 = icmp sgt i32 %n, 0
  br i1 %cmp6, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  ret void

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %src, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %arrayidx2 = getelementptr inbounds nuw [4 x i8], ptr %dst, i64 %indvars.iv
  store i32 %0, ptr %arrayidx2, align 4, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-builtins\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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

/-- **The two arrays**: `src` holds `xs`, `dst` has as many writable `int` slots, whatever they
hold (`IntArrU`, poison included: what a fresh `alloca` or a block after `llvm.lifetime.start`
holds). -/
abbrev Arrs (d q : Ptr) (xs : List (BitVec 32)) (m : Mem) : Prop :=
  IntArr m 32 4 4 q xs ∧ IntArrU m 32 4 4 d xs.length

/-- **What `copy` writes**: the `|xs|` `int`s at `dst`. -/
def wset (d : Ptr) (xs : List (BitVec 32)) : WSet := [(d.blk, d.off.toNat, xs.length * 4)]


end

def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, _) => L + 2
  | (2, ρ) => L + 1 - Val.natD (ρ.getD 5 .unit)
  | _ => 0

/-! ## The native contract -/

attribute [local lvcgen_measure] μ

section
variable [Who]

/-- **What every block keeps inside the call of `copy`** (function `g`) from `s₀`, with `d` and
`q` the pointers the body received: the caller's blocks kept, the reads through `q` passing, the
writes through `d` noted (`WriterInvN`). -/
abbrev InvC (g : FnId) (s₀ : St) (d q : Ptr) : St → Prop := WriterInvN g s₀ 0 d 1 q

/-- **The two arrays' guards**, off the snapshot `m₀`: `dst`'s `L` slots writable, `src`'s `L`
elements readable. -/
abbrev GuardsC (m₀ : Mem) (d q : Ptr) (L : Nat) : Prop :=
  IntsOK m₀ 32 d 4 L .write ∧ IntsOK m₀ 32 q 4 L .read

/-- **The whole-state cut map inside the call, at the frame `R`** (the body view,
`FVM/Core/Memory/Body.lean`): the literal environment, the arrays' guards, and the body's state over
the destination's slots, the prefix `zs` written, and the source's stored bytes; labels
(`copyMod.labels_f0`): 0 `%entry`, 1 `%for.body.preheader`, 2 `%for.body`, 3 `%for.cond.cleanup`. -/
def cutW (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm) (sbs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n)] ∧
      GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length [], ownArr q π sbs] (InvC g s₀ d q) s
  | (1, ρ), _, s, _ => (∃ c, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n), c]) ∧
      0 < xs.length ∧ GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length [], ownArr q π sbs] (InvC g s₀ d q) s
  | (2, ρ), _, s, _ => ∃ c i zs, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i)] ∧ i.toNat < xs.length ∧
      zs = xs.take i.toNat ∧ GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length zs, ownArr q π sbs] (InvC g s₀ d q) s
  | (3, ρ), _, s, _ => (∃ c, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val n), c]) ∧
      GuardsC m₀ d q xs.length ∧
      Body stL R [ownSlots d xs.length xs, ownArr q π sbs] (InvC g s₀ d q) s
  | _, _, _, _ => False

/-- **`copy`'s block `l` inside the call from `s₀`, in the body view**: at the frame `R`, from its
entry in the whole-state cut map `cutW` (the environment `ρ` free; `llvm_bwalk` or `llvm_bentry`
opens it into the body's state over a literal environment), to a jump into the cut map with the
measure down, or to the return with `dst` holding `xs`, the source given back and the caller its
state (`KeptG s₀`); an error is impossible. -/
abbrev BBC (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm) (sbs : List Byte)
    (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃cutW g s₀ m₀ d q π sbs xs n R (l, ρ)⦄
    fnBody SemCfg.relaxed mdl (Module.call SemCfg.relaxed mdl) g copyMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret .unit ∧ KeptG s₀ s) ∧ (ownSlots d xs.length xs ∗ ownArr q π sbs) r) (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutW g s₀ m₀ d q π sbs xs n R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

/-- The functional part of the cut map of empty arrays: the entry, and the exit `%entry` jumps
to. -/
def envN (d q : Ptr) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)] ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32), c] ∧ K
  | _, _ => False

/-- The activations `bindRoots` prunes the arguments' roots over, entering `copy` from `s₀`. -/
abbrev copyActs (s₀ : St) : List Act :=
  (copyMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `copy`'s body receives at parameter `i` for the caller's `p`: its roots pruned,
under the new root `arg s₀.nextAct i none` (`captures(none)`). -/
abbrev copyArg (p : Ptr) (s₀ : St) (i : Nat) : Ptr :=
  { p.pruneRoots (copyActs s₀) with
    tags := .arg s₀.nextAct i .none :: (p.pruneRoots (copyActs s₀)).tags }

end

section
variable {w : Who}

theorem take_succ_getD (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    xs.take i ++ [xs.getD i 0#32] = xs.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

/-- The entry block (`%entry`): the test `0 < n`, to the loop's preheader or the exit. -/
theorem blk0 (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm)
    (sbs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BBC mdl g s₀ m₀ d q π sbs xs n R 0 ρ := by
  llvm_bentry
  rename_i hG
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutW, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump]⟩,
      by simp at hc; omega, hG, hb⟩
  case vc4 =>
    have hz : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hc; omega)
    subst hz
    simp only [cutW, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨⟨.int 1 (.val (BitVec.ofBool ((0#32).slt n))), by simp [Env.jump]⟩, hG, hb⟩

/-- The preheader (`%for.body.preheader`): into the loop at index `0`, nothing written. -/
theorem blk1 (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm)
    (sbs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp) (hn : n.msb = false)
    (ρ : Env) : BBC mdl g s₀ m₀ d q π sbs xs n R 1 ρ := by
  llvm_bentry
  rename_i h0 hG
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutW, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    exact ⟨c, 0#64, [], by simp [Env.jump], by simpa using h0, by simp, hG, hb⟩

/-- **The loop's block** (`%for.body`), over the destination's slots (the prefix `xs.take i`
written) and the source's bytes: each access's effect check through the policy
(`body_checkInstEffect_pol`), the load of `src[i]` (`body_loadInt32J`, the source at position 1)
and the store of `dst[i]` (`body_storeInt32S`, the destination at position 0), each by its local
specification in the body view. -/
theorem blk2 (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem)
    (d q : Ptr) (π : Perm) (sbs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) q sbs xs) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (R : LProp) (ρ : Env) : BBC mdl g s₀ m₀ d q π sbs xs n R 2 ρ := by
  llvm_bentry
  rename_i hi hG
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  have h44 : i.toNat * 4 / 4 = i.toNat := by omega
  have hchk := fun ρ ins Q EU => LTriple.bodySpec0 (L := stL)
    (body_checkInstEffect_pol (w := w) ρ ins (InvC g s₀ d q) DivPost.total) R
    [ownSlots d xs.length (xs.take i.toNat), ownArr q π sbs] Q EU
  have hld := fun Q EU => LTriple.bodySpecAt (L := stL)
    (body_loadInt32J (π := π) (acc := .read) (L := xs.length) (InvC g s₀ d q)
      (fun _ h => h.kept hK₀) (fun _ h => hR₀.congr h.inG.blocks) hG.2 (i.toNat * 4)
      (by omega) (by omega) rfl DivPost.total) R [ownSlots d xs.length (xs.take i.toNat)] [] Q EU
  have hst := fun Q EU => LTriple.bodySpecAt (L := stL)
    (body_storeInt32S (InvC g s₀ d q) (fun _ h => h.kept hK₀) (WriterInvN.keep g s₀ 0 d 1 q)
      hG.1 (xs.take i.toNat) (i.toNat * 4) (.int 32 (.val (xs.getD (i.toNat * 4 / 4) 0)))
      (by simp; omega) (by omega) (by omega) (by simp [i32D]) DivPost.total) R []
      [ownArr q π sbs] Q EU
  have htk : xs.take i.toNat ++ [i32D (.int 32 (.val (xs.getD (i.toNat * 4 / 4) 0)))] =
      xs.take (i.toNat + 1) := by
    rw [h44]; simp only [i32D, BitVec.setWidth_eq]; exact take_succ_getD xs _ hi
  -- the atom lists as literals, so that a step's `Body` precondition is the hypothesis itself
  simp only [List.cons_append, List.nil_append] at hld hst
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  llvm_bwalk [hchk, hld, hst] using hs1, hu1
  case vc1 => rename_i hb; rw [Logic.allocSize_arr4_i8]; exact hb.facts.room32 hK₀ hG.2 hi
  case vc2 => rename_i hb; exact Exists.intro _ ⟨rfl, hb.facts.polR _ _⟩
  case vc3 => rename_i hb; rw [Logic.allocSize_arr4_i8]; exact hb.facts.room32 hK₀ hG.1 hi
  case vc4 => rename_i hb; exact Exists.intro _ ⟨rfl, hb.facts.polW _ _⟩
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc5 => simp [μ]; omega
  case vc7 => simp [μ, Env.jump, hi1]; omega
  case vc6 =>
    have hxl : i.toNat + 1 = xs.length := by omega
    rw [htk, hxl, List.take_length] at hb'
    simp only [cutW]
    exact ⟨⟨c, by simp [Env.jump]⟩, hG, hb'⟩
  case vc8 =>
    simp only [cutW]
    refine ⟨c, i + 1#64, _, by simp [Env.jump], by rw [hi1]; omega, ?_, hG, hb'⟩
    rw [htk, hi1]

/-- The exit (`%for.cond.cleanup`): the frame pop in the body view (`body_popFrame_keptG`), the
facts becoming `KeptG s₀`, then the return. -/
theorem blk3 (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (d q : Ptr) (π : Perm)
    (sbs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32) (R : LProp) (ρ : Env) :
    BBC mdl g s₀ m₀ d q π sbs xs n R 3 ρ := by
  have hpop := fun Q EU => LTriple.bodySpec0 (L := stL)
    (body_popFrame_keptG (w := w) s₀ (InvC g s₀ d q) (fun _ h => h.inG) DivPost.total) R
    [ownSlots d xs.length xs, ownArr q π sbs] Q EU
  llvm_bwalk [hpop]
  rename_i hb
  exact hb.to fun _ ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, by rwa [sepList_two] at hr⟩

/-- **`copy`'s body inside the call from `s₀`**, under its own activation, over the destination's
`|xs|` slots, nothing written, and the source's stored bytes read as `xs` (their guards off a
snapshot `m₀` that `s₀` keeps), total: it returns, `dst` holds `xs`, the source is given back, and
the caller gets its stack and blocks back (`KeptG s₀`); no UB. Proved in the body view
(`LTriple.runBM_body`): at each frame, the whole-state cut map `cutW`, each block its own lemma
from its entry in the cut map (`blk0`-`blk3`). -/
theorem copy_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem)
    (d q : Ptr) (π : Perm) (sbs : List Byte) (xs : List (BitVec 32))
    (hR₀ : ReadsInts 32 (globOf s₀.mem) q sbs xs) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) :
    LTriple stL (runBM (fnBody SemCfg.relaxed mdl (Module.call SemCfg.relaxed mdl) g copyMod.f0)
        (0, #[.ptr (.val d), .ptr (.val q), .int 32 (.val n)]))
      (fun _ s _ r => InvC g s₀ d q s ∧ GuardsC m₀ d q xs.length ∧
        (ownSlots d xs.length [] ∗ ownArr q π sbs) r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧ (ownSlots d xs.length xs ∗ ownArr q π sbs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (L := stL) (fun R => cutW g s₀ m₀ d q π sbs xs n R) (μ xs.length) _
    (fun _ _ _ _ h => ⟨rfl, own_elim h.2 fun _ hr => sep_elim_right hr fun _ h => h.2.1,
      Body.of h fun _ ⟨hI, _, hr⟩ => ⟨hI, by rw [sepList_two]; exact hr⟩⟩)
    fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0 mdl g s₀ m₀ d q π sbs xs n R hL hn ρ
  | 1 => exact blk1 mdl g s₀ m₀ d q π sbs xs n R hn ρ
  | 2 => exact blk2 mdl g s₀ m₀ hK₀ d q π sbs xs hR₀ n hL hn R ρ
  | 3 => exact blk3 mdl g s₀ m₀ d q π sbs xs n R ρ
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

theorem copy_rootVals (d q : Ptr) (hd : d.blk ≠ 0) (hq : q.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals SemCfg.relaxed copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] s₀ =
      [.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val n)] := by
  root_simp [hd, hq, copyActs]

/-- The entry, run from the caller state `s₀`: both pointers rooted, inside the call; the reads
through `src` pass and the writes through `dst` are noted (`copy`'s attributes). -/
theorem enter_inv (g : FnId) (d q : Ptr) (n : BitVec 32) (s₀ : St)
    (hcd : s₀.CallerPasses d true) (hcq : s₀.CallerPasses q false) (hd0 : d.blk ≠ 0)
    (hq0 : q.blk ≠ 0)
    (hroot : rootsNeeded SemCfg.relaxed copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] =
      true) :
    InvC g s₀ (copyArg d s₀ 0) (copyArg q s₀ 1)
      (enterR SemCfg.relaxed g copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR SemCfg.relaxed g copyMod.f0 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)]
      s₀).2.mem.blocks = s₀.mem.blocks := by rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ s₀.acts, c ∈ copyActs s₀ := fun c hc => List.mem_cons_of_mem _ hc
  exact ⟨InCallG.enter he hm, ArgPassR.ofEntered he hcq hacts rfl rfl (by root_simp [hd0, hq0]),
    ArgNoteR.ofEntered he hcd hacts rfl rfl (by root_simp [hd0, hq0])⟩

/-- **`copy`, total correctness, at default `-O1`, from any caller that lets the writes through
`dst` and the reads through `src` pass, over owned memory**: in every module `mdl` that has `copy`
as its function `g`, from a caller state `s₀` where `copy` is not active (`norecurse`) and whose
activations let a write through `dst` and a read through `src` pass (`StG.CallerPasses`; both may
carry roots), with `n = |xs|`, `dst`'s `|xs|` `int` slots owned in full whatever they hold with
their write guards (`ownSlotsG`), and the bytes stored from `src` owned at `π` with the read
guards of `|xs|` `int`s (`ownStoredG`, both off a snapshot `m₀` whose guards the caller's state
keeps) and read as `xs` (`ReadsInts`), the call returns, `dst` holds `xs` (`ownIntsG`), the source
is given back as it was, and the caller gets its stack and blocks' records back (`KeptG`); no run
has UB or diverges. Any other owned memory passes the call (the frame rule). -/
theorem copy_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (tys : List Ty) (π : Perm) (sbs : List Byte) (m₀ : Mem) (s₀ : St) :
    LTriple stL
      (Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
          GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) q sbs xs) ∧
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        (ownIntsG m₀ 32 d Perm.full .write 4 xs ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (φ := GuardsC m₀ d q xs.length)
    (fun _ _ _ _ hp => ⟨sep_elim_left hp.2 fun _ h => h.1, sep_elim_right hp.2 fun _ h => h.1⟩)
    fun ⟨hAd, hAq⟩ => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val n)] ∧
        (InvC g s₀ (copyArg d s₀ 0) (copyArg q s₀ 1) s ∧ GuardsKept m₀ s₀.mem ∧
          ReadsInts 32 (globOf s₀.mem) q sbs xs) ∧
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
    ((ltripleL_enterFn SemCfg.relaxed mdl g [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ =>
        ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val n)] ∧
        InvC g s₀ (copyArg d s₀ 0) (copyArg q s₀ 1) s ∧ GuardsKept m₀ s₀.mem ∧
          ReadsInts 32 (globOf s₀.mem) q sbs xs)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hcd, hcq⟩, hK, hR⟩ => ?_⟩
    subst hs
    have hRd := hK.room hAd.1
    have hRq := hK.room hAq.1
    have hd0 : d.blk ≠ 0 := hRd.1
    have hq0 : q.blk ≠ 0 := hRq.1
    have hroot : rootsNeeded SemCfg.relaxed copyMod.f0 {}
        [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] = true := by root_simp [hd0]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRd.blk_isSome rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRq.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _))),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [copy_rootVals d q hd0 hq0 n s]
    · exact ⟨enter_inv g d q n s hcd hcq hd0 hq0 hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact (copy_body mdl g s₀ m₀ hK₀ (copyArg d s₀ 0) (copyArg q s₀ 1) π sbs xs hR₀ n hL
      hn).conseq
      (fun _ _ _ _ ⟨⟨hI, _⟩, a, b, hj, ⟨_, ha⟩, ⟨_, hb⟩⟩ => ⟨hI,
        ⟨hAd.retag rfl rfl (Ptr.masksKept_argRoot d _ _ _ _),
          hAq.retag rfl rfl (Ptr.masksKept_argRoot q _ _ _ _)⟩, a, b, hj, ha, hb⟩)
      (fun _ _ _ _ _ ⟨hv, a, b, hj, ha, hb⟩ =>
        ⟨hv, a, b, hj, ⟨hAd, ownSlots_full rfl ha⟩, ⟨hAq, hb⟩⟩)
      (fun _ _ _ _ h => h)

/-! ## Empty arrays -/

section
variable [Who]

/-- **`copy`'s block `l` on empty arrays, in the body view**: nothing owned (`[emp]`), the state
inside the call kept (`InCallKept`), from its entry in the cut map of `envN` to a jump into it or to
the return with the caller's state (`St.KeptR s₀`). -/
abbrev BBN (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr) (call : CallTarget → M Ret)
    (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃cutBody stL (envN d q) (InCallKept g s₀) [emp] R (l, ρ)⦄ fnBody SemCfg.relaxed mdl call g copyMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r) (stL.get s);
    (fun j' => ⌜μ 0 j' < μ 0 (l, ρ)⌝ ⊓ cutBody stL (envN d q) (InCallKept g s₀) [emp] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

/-- The entry on empty arrays (`n = 0`): to the exit. -/
theorem blk0_nil (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr) (call : CallTarget → M Ret)
    (R : LProp) (ρ : Env) : BBN mdl g s₀ d q call R 0 ρ := by
  llvm_bwalk
  case vc1 => simp [μ]
  case vc2 =>
    rename_i hb
    simp only [cutBody, envN, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨.int 1 (.val (BitVec.ofBool false)), by simp [Env.jump], hb⟩

/-- The exit on empty arrays: the frame pop (`body_popFrame_kept`), then the return. -/
theorem blk3_nil (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr) (call : CallTarget → M Ret)
    (R : LProp) (ρ : Env) : BBN mdl g s₀ d q call R 3 ρ := by
  have hpop := fun Q EU => LTriple.bodySpec0 (L := stL)
    (body_popFrame_kept (w := w) s₀ (InCallKept g s₀) (fun _ h => h) DivPost.total) R [emp] Q EU
  llvm_bwalk [hpop]
  rename_i hb
  exact hb.toPost1 rfl

/-- **`copy`'s body on empty arrays**, its pointers whatever they are: it returns and gives the
caller its state (`St.KeptR s₀`); no UB. The loop's labels are not reached. -/
theorem copy_body_nil (mdl : Module) (g : FnId) (s₀ : St) (d q : Ptr)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody SemCfg.relaxed mdl call g copyMod.f0)
        (0, #[.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (L := stL)
    (fun R => cutBody stL (envN d q) (InCallKept g s₀) [emp] R) (μ 0) _
    (fun _ _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0_nil mdl g s₀ d q call R ρ
  | 3 => exact blk3_nil mdl g s₀ d q call R ρ
  | 1 | 2 | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

/-- **`copy` on empty arrays**, total correctness, at default `-O1`: in every module `mdl` that
has `copy` as its function `g`, from a caller state `s₀` where `copy` is not active and both
pointers' blocks exist and are not the null block, owning nothing, the call returns and gives the
caller its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. -/
theorem copy_local_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0)
    (d q : Ptr) (xs : List (BitVec 32)) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
    (tys : List Ty) (s₀ : St) :
    LTriple stL
      (Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (d.blk ≠ 0 ∧ q.blk ≠ 0) ∧
        ((s.mem.meta? d.blk).isSome = true ∧ (s.mem.meta? q.blk).isSome = true)) ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val 0#32)] ∧
        InCallKept g s₀ s ∧ emp r)
    ((ltripleL_enterFn SemCfg.relaxed mdl g [.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)] {}
      (Ψ := fun ρ _ s _ =>
        ρ = #[.ptr (.val (copyArg d s₀ 0)), .ptr (.val (copyArg q s₀ 1)), .int 32 (.val 0#32)] ∧
        InCallKept g s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hd0, hq0⟩, ⟨hpd, hpq⟩⟩ => ?_⟩
    subst hs
    have hroot : rootsNeeded SemCfg.relaxed copyMod.f0 {}
        [.ptr (.val d), .ptr (.val q), .int 32 (.val 0#32)] = true := by root_simp [hd0]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hpd rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hpq rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _))),
        trivial, ?_, InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty SemCfg.relaxed g (copyMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    rw [enterR_of_rooted s hroot]
    simp only [copy_rootVals d q hd0 hq0 _ s]
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact copy_body_nil mdl g s₀ _ _ _


/-! ## The original statements, from the native contracts -/

/-- **`copy`, total correctness, relative to its caller, from any caller that lets the writes
through `dst` and the reads through `src` pass** (default `-O1`): in every module `mdl` that has
`copy` as its function `g`, from any caller state `s₀` where `copy` is not active (its `norecurse`)
and whose activations let a write through `dst` and a read through `src` pass
(`StG.CallerPasses d true`, `StG.CallerPasses q false`: an unattributed caller with untagged
pointers; an `-O1` caller passing its own parameters' pointers, `StG.CallerPasses.ofEntered`), with
`src` holding `xs`, `dst` as many writable `int` slots in another block whatever they hold (`Arrs`:
a fresh `alloca` included; `noalias`, the caller's assumption; both may carry roots), `n = |xs|`
and a well-formed memory: the call leaves `xs` in `dst` and **writes nothing else**: the caller's
memory is `s₀`'s but for `dst`'s `|xs|` `int`s, its stack kept (`St.WritesOnlyR (wset d xs)`;
`src` is then unchanged by `IntArr.writesOnly`); no run has UB or diverges. From `copy_local`
(`triple_of_ltripleL_writer2`) and `copy_local_nil`. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem copy_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
      Arrs d q xs s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset d xs) s₀ s ∧
      IntArrW s.mem 32 4 4 d xs; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hW, hnf⟩ => ?_⟩
  subst hs
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hx
    have T : ⦃fun _ s' _ => s' = s ∧ g ∉ s'.active ∧ (d.blk ≠ 0 ∧ q.blk ≠ 0) ∧
          ((s'.mem.meta? d.blk).isSome = true ∧ (s'.mem.meta? q.blk).isSome = true) ∧ s'.mem.Wf⦄
        Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s' _ => r = .ret .unit ∧ St.KeptR s s'; ET⦄ := by
      llvm_from_native copy_local_nil mdl g hg d q [] rfl n hL tys s
    have hd := hA.2.1
    have hq := hA.1.1
    have hW0 : IntArrW s.mem 32 4 4 d [] :=
      ⟨⟨hd, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    exact (triple_post_mono T fun _ _ _ _ ⟨hr, hk⟩ =>
      ⟨hr, hk.writesOnlyR _, IntArrW.congr hW0 hk.blocks hk.contents⟩).le_wp o s h
      ⟨rfl, hna, ⟨hd.1, hq.1⟩, ⟨hd.blk_isSome, hq.blk_isSome⟩, hW⟩
  · have hown : own ((fun r => ∃ f, blockPt (cellsIn d.blk d.off.toNat (xs.length * 4)) Perm.full f
          d.blk Perm.full .alive r) ∗
        ownStoredG s.mem 32 q Perm.full .read 4 xs.length (storedBytes s.mem q (xs.length * 4)))
        s.mem :=
      own_mono (fun _ ⟨a, b, hj, ha, hb'⟩ => ⟨a, b, hj, ⟨_, ha⟩, ⟨IntArr.intsOK hA.1, hb'⟩⟩)
        (own_sep_blockPt hb (fun l h1 h2 => hb (h1.1.symm.trans h2.1))
          (own_cells_of_intArrU hA.2 hpos)
          (own_storedInts_of_intArr (wd := 32) (by decide) hA.1 hpos hnf).1)
    refine (triple_of_ltripleL_writer2 (d := d) (n := xs.length * 4)
      (S := ownStoredG s.mem 32 q Perm.full .read 4 xs.length (storedBytes s.mem q (xs.length * 4)))
      (R := ownIntsG s.mem 32 d Perm.full .write 4 xs)
      (A := fun _ s' _ => (s' = s ∧ g ∉ s'.active ∧
        (s'.CallerPasses d true ∧ s'.CallerPasses q false) ∧ GuardsKept s.mem s'.mem ∧
        ReadsInts 32 (globOf s'.mem) q (storedBytes s.mem q (xs.length * 4)) xs) ∧
        IntsOK s.mem 32 d 4 xs.length .write)
      (B := fun v _ s' _ => v = .ret .unit ∧ KeptG s s')
      (Φ := fun _ s' _ => s' = s ∧ g ∉ s'.active ∧
        (s'.CallerPasses d true ∧ s'.CallerPasses q false) ∧ Arrs d q xs s'.mem ∧ s'.mem.Wf)
      ((copy_local mdl g hg d q xs n hL hn tys Perm.full (storedBytes s.mem q (xs.length * 4))
        s.mem s).pre fun _ _ _ _ ⟨⟨hP, hok⟩, a, b, hj, ⟨f, hf⟩, hb'⟩ =>
          ⟨hP, a, b, hj, ⟨hok, f, fun _ h => absurd h (by simp), hf⟩, hb'⟩)
      (fun _ _ h h' => blockPt_unique h.2 h'.2) (fun _ h => ⟨Perm.full, h.2.2.2.1⟩)
      (fun _ s' _ ⟨hs', _, _, _, hW'⟩ => by
        subst hs'
        exact ⟨hW', ⟨⟨rfl, hna, hc, GuardsKept.refl _, readsInts32_of_intArr hA.1 hpos hnf⟩,
          IntArrU.intsOK hA.2⟩, hown⟩)
      (fun _ s' _ ⟨hs', _⟩ v _ s'' _ ⟨hv, hk⟩ => by
        subst hs'
        refine ⟨hk.blocks, fun hw' ho hwo => ⟨hv, ⟨hwo, hk.toStackKept⟩, ?_⟩⟩
        have hok := own_elim ho fun _ h => h.1
        exact intArrW_of_own (wd := 32) (by decide) hw' (own_mono (fun _ h => h.2) ho)
          (hok.kept hk.guardsKept) (readsInts_intBytes (by decide) _ _ _ (by
            have := hok.lt; omega)))).le_wp o s h ⟨rfl, hna, hc, hA, hW⟩

/-- **`copy` at a call site, from any caller that lets its accesses pass**
(`spec_of_contract_writesR_total`): a caller that meets `copy_rel`'s precondition continues from
every state that writes only `dst`'s `int`s from its own, keeps its stack, and holds `xs` there. -/
theorem copy_rel_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
          Arrs d q xs s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (wset d xs) s s' → IntArrW s'.mem 32 4 4 d xs →
          Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_writesR_total
    (P := fun _ s _ => g ∉ s.active ∧ (s.CallerPasses d true ∧ s.CallerPasses q false) ∧
      Arrs d q xs s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4)))
    (fun s₀ => copy_rel mdl g hg d q xs n hL hn hb tys s₀) Q EU

/-- **`copy` from an unattributed caller** (`copy_rel` with `StG.CallerPasses.of_untaggedFree`):
from any caller state `s₀` where `copy` is not active, whose activations restrict no access based
on none of their parameters (`StG.untaggedFree`) and whose activation ids are fresh
(`StG.IdsBelow`), with `dst` and `src` carrying no root, `dst` holding `|xs|` defined `int`s `ys`
(the older statement; its slots are writable, `IntArrU.of_intArrW`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem copy_rel_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (hd : d.tags = []) (hq : q.tags = []) (xs ys : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hy : ys.length = xs.length)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ IntArr s.mem 32 4 4 q xs ∧ IntArrW s.mem 32 4 4 d ys ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset d xs) s₀ s ∧
      IntArrW s.mem 32 4 4 d xs; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, harr, hW⟩ =>
    (copy_rel mdl g hg d q xs n hL hn hb tys s₀).le_wp o s h
      ⟨hs, hna, ⟨.of_untaggedFree hu hids hd true (StG.errnoAt_of_none hen),
        .of_untaggedFree hu hids hq false (StG.errnoAt_of_none hen)⟩,
        ⟨harr, hy ▸ IntArrU.of_intArrW hW.1⟩, hW.2⟩⟩

/-- **`copy` at a call site, from an unattributed caller** (`spec_of_contract_writesR_total` over
`copy_rel_spec`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem copy_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some copyMod.f0) (d q : Ptr)
    (hd : d.tags = []) (hq : q.tags = []) (xs ys : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hy : ys.length = xs.length)
    (hb : d.blk ≠ q.blk) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
          IntArr s.mem 32 4 4 q xs ∧ IntArrW s.mem 32 4 4 d ys ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (wset d xs) s s' → IntArrW s'.mem 32 4 4 d xs →
          Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_writesR_total
    (P := fun _ s _ => g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
      IntArr s.mem 32 4 4 q xs ∧ IntArrW s.mem 32 4 4 d ys ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4)))
    (fun s₀ => copy_rel_spec mdl g hg d q hd hq xs ys n hL hn hy hb tys s₀) Q EU

/-- **`copy`, total correctness, from the environment**: in the module of `copy` alone, from a
state where it is not active, whose activations restrict no unbased access and whose ids are fresh,
with `src` holding `xs`, `dst` holding as many writable `int`s in another block, both carrying no
root, `n = |xs|` and a well-formed memory: after the call `dst` holds `xs` and `src` still holds
`xs`; no run has UB or diverges. A corollary of `copy_rel_spec`: `src` is outside the write set
(`IntArr.writesOnly`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem copy_spec (d q : Ptr) (hd : d.tags = []) (hq : q.tags = []) (xs ys : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hy : ys.length = xs.length)
    (hb : d.blk ≠ q.blk) (tys : List Ty) :
    ⦃fun _ s _ => 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ IntArr s.mem 32 4 4 q xs ∧ IntArrW s.mem 32 4 4 d ys ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call SemCfg.relaxed copyMod ⟨.fn 0, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ IntArr s.mem 32 4 4 q xs ∧ IntArrW s.mem 32 4 4 d xs; ET⦄ :=
  ⟨fun o s h hp => (triple_post_mono (copy_rel_spec copyMod 0 copyMod.get_f0 d q hd hq xs ys n hL
    hn hy hb tys s) (fun _ _ _ _ hr => ⟨hr.1, hp.2.2.1.writesOnly hr.2.1.cells (by decide)
      (WSet.avoids_single (Or.inl hb)), hr.2.2⟩)).le_wp o s h ⟨rfl, hp.1, hp.2.1, hp.2.2⟩⟩

end

end BenchProofs.B2.Copy
