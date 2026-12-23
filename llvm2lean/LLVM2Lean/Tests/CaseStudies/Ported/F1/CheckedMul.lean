import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Spec.Modifies
import LLVM2Lean.IR.Own.Initializes
import LLVM2Lean.IR.Own.Intrinsic
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.Kit.Values.Overflow
import LLVM2Lean.ProofKit.Values.Overflow
import Std.Tactic.Do

/-!
# F1 `checked_mul`: `__builtin_mul_overflow` on `int` (`-O2`, target `checked_mul_spec`)

```c
__attribute__((noinline)) int checked_mul(int a, int b, int *out) {
  return __builtin_mul_overflow(a, b, out);
}
```

`bench/cases/f1/ll/checked_mul.O2.ll` (clang 23.1.5, `-O2`), card `bench/cases/f1/checked_mul.yaml`.
`checked_mul` (`f0`) is one block: `llvm.smul.with.overflow.i32`, two `extractvalue`s, a store of
the product through `out` (`nofree noundef writeonly captures(none) initializes((0, 4))`), and the
flag zero-extended (`range(i32 0, 2)`). The IR is embedded here; there is no `PortCheck`.

**Over owned memory** (`checked_mul_local`): the block in body mode (`cm_blk0B`, from its entry in
the cut map `cutBody` of `envC`, walked by `llvm_bwalk`; `cm_body_local` by `LTriple.runBM_body`),
with no whole-state proof underneath. The value steps through `LLVM2Lean.Kit.Values.Overflow`'s
specifications; the store's effect check is the policy's, which marks `out`'s `initializes` range
(`OutInv.polW`, `body_checkStore_polTo`); the store fills the destination, owned whatever it held
(`ownOutG`, `body_storeInt32_ownOutG`); the exit finalizes the range, which the store marked in
full, so it writes nothing (`body_finalizeInit_kept`); the frame pop gives the caller its stack and
blocks' records (`KeptG`, `body_popFrame_keptG`). The bytes outside `out` are the frame rule's.

**The original statement** (`checked_mul_spec`) is derived from it with `Mem.Wf` added
(`triple_of_out32`): `IntArrU` gives the destination owned with its write guards, whatever it
holds, and the frame at the call gives `St.WritesOnlyR`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
  BenchProofs.B2 BenchProofs.B1
set_option experimental.vcgen true

namespace CaseStudies.Ported.F1.CheckedMul

ll_def cmMod "; ModuleID = 'src/checked_mul.c'
source_filename = \"src/checked_mul.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [25 x i8] c\"%d %d %d %d %d %d %d %d\\0A\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable
define dso_local range(i32 0, 2) i32 @checked_mul(i32 noundef %a, i32 noundef %b, ptr nofree noundef writeonly captures(none) initializes((0, 4)) %out) local_unnamed_addr #0 {
entry:
  %0 = tail call { i32, i1 } @llvm.smul.with.overflow.i32(i32 %a, i32 %b)
  %1 = extractvalue { i32, i1 } %0, 1
  %2 = extractvalue { i32, i1 } %0, 0
  store i32 %2, ptr %out, align 4
  %conv = zext i1 %1 to i32
  ret i32 %conv
}

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare { i32, i1 } @llvm.smul.with.overflow.i32(i32, i32) #1

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 0, 16) i32 @main() local_unnamed_addr #2 {
entry:
  %r1 = alloca i32, align 4
  %r2 = alloca i32, align 4
  %r3 = alloca i32, align 4
  %r4 = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %r1) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r2) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r3) #5
  call void @llvm.lifetime.start.p0(ptr nonnull %r4) #5
  %call = call i32 @checked_mul(i32 noundef 1000, i32 noundef 1000, ptr noundef nonnull %r1)
  %call1 = call i32 @checked_mul(i32 noundef 46341, i32 noundef 46341, ptr noundef nonnull %r2)
  %call2 = call i32 @checked_mul(i32 noundef -2147483648, i32 noundef -1, ptr noundef nonnull %r3)
  %call3 = call i32 @checked_mul(i32 noundef -46340, i32 noundef 46341, ptr noundef nonnull %r4)
  %0 = load i32, ptr %r1, align 4, !tbaa !9
  %1 = load i32, ptr %r2, align 4, !tbaa !9
  %2 = load i32, ptr %r3, align 4, !tbaa !9
  %3 = load i32, ptr %r4, align 4, !tbaa !9
  %call4 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %0, i32 noundef %call1, i32 noundef %1, i32 noundef %call2, i32 noundef %2, i32 noundef %call3, i32 noundef %3)
  %mul = shl nuw nsw i32 %call1, 1
  %mul5 = shl nuw nsw i32 %call2, 2
  %4 = or disjoint i32 %mul5, %mul
  %mul7 = shl nuw nsw i32 %call3, 3
  %5 = or disjoint i32 %4, %mul7
  %add8 = or disjoint i32 %5, %call
  call void @llvm.lifetime.end.p0(ptr nonnull %r4) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %r3) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %r2) #5
  call void @llvm.lifetime.end.p0(ptr nonnull %r1) #5
  ret i32 %add8
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #3

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #4

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #3

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #2 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #4 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #5 = { nounwind }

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
"

section
variable [Who]

/-- What `checked_mul` writes: the `int` at `out`. -/
def wset (d : Ptr) : WSet := [(d.blk, d.off.toNat, 4)]

/-- `out`'s `initializes((0, 4))` range as the activation's shadow records it: 4 bytes from the
argument's offset. -/
abbrev outR (d : Ptr) : List (Nat × Nat) := [(d.off.toNat, 4)]

/-- The overflow flag `checked_mul` returns: `1` iff `a * b` overflows `int`. -/
abbrev flag (a b : BitVec 32) : BitVec 32 := (BitVec.ofBool (a.smulOverflow b)).setWidth 32

/-- The postcondition: the flag, the wrapped product at `out`, nothing else written. -/
abbrev Post (s₀ : St) (a b : BitVec 32) (d : Ptr) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (flag a b))) ∧ St.WritesOnlyR (wset d) s₀ s ∧
    IntArrW s.mem 32 4 4 d [a * b]

/-- The activations `bindRoots` prunes the arguments' roots over, entering `checked_mul` from
`s₀`. -/
abbrev cmActs (s₀ : St) : List Act :=
  (cmMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `checked_mul`'s body receives for the caller's `out = p`: its roots pruned, under
the new root `arg s₀.nextAct 2 none` (`captures(none)`). -/
abbrev cmArg (p : Ptr) (s₀ : St) : Ptr :=
  { p.pruneRoots (cmActs s₀) with
    tags := .arg s₀.nextAct 2 .none :: (p.pruneRoots (cmActs s₀)).tags }

/-- The arguments of a call of `checked_mul`. -/
abbrev args (a b : BitVec 32) (d : Ptr) : List Val :=
  [.int 32 (.val a), .int 32 (.val b), .ptr (.val d)]

/-- **The state inside a call of `checked_mul`** (function `g`) from `s₀`, `d` the pointer it
received: inside the call with the caller's blocks kept, `out` (parameter 2) an out-parameter
whose range `outR d` has the bytes `iv` marked. -/
abbrev OI (g : FnId) (s₀ : St) (d : Ptr) (iv : List (Nat × Nat)) : St → Prop :=
  OutInv g s₀ 2 d (outR d) iv

/-- The marks once `out`'s `int` is stored. -/
abbrev outM (d : Ptr) : List (Nat × Nat) := [(d.off.toNat, d.off.toNat + 4)]

/-- The functional part of the cut map: the single block `%entry`, entered with the arguments. -/
def envC (a b : BitVec 32) (d : Ptr) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.int 32 (.val a), .int 32 (.val b), .ptr (.val d)] ∧ K
  | _, _ => False

/-- The measure: one block, no jump. -/
def μC (_ : Label × Env) : Nat := 0

end

section
variable {w : Who}

/-- The store marks `out`'s whole range: the return writes nothing. -/
theorem outM_covers (d : Ptr) (hnw : d.off.toNat + 4 ≤ 2 ^ 64) :
    ∀ r ∈ outR d, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (outM d) = true := by
  intro r hr
  simp only [outR, List.mem_singleton] at hr
  subst hr
  exact ⟨by simp; omega, fun y h1 h2 => by simp [ivMem]; omega⟩

open MProp in
/-- **`checked_mul`'s block in body mode** at the frame `R`: from its entry in the cut map `cutBody` of
`envC` (nothing marked, the destination owned whatever it holds) to the return of the flag, the
destination holding `a * b` and the caller its stack and blocks' records (`KeptG`). -/
theorem cm_blk0B (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (a b : BitVec 32) (d : Ptr)
    (hb₀ : (s₀.mem.meta? d.blk).isSome = true) (hnw : d.off.toNat + 4 ≤ 2 ^ 64)
    (f : BlockId × Nat → Option Byte) (R : LProp) (ρ : Env) :
    ⦃cutBody stL (envC a b d) (OI g s₀ d []) [ownOutG m₀ 32 d 4 1 f] R (0, ρ)⦄
      fnBody {} mdl (Module.call {} mdl) g cmMod.f0 (0, ρ)
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret (.int 32 (.val (flag a b))) ∧ KeptG s₀ s) ∧
          ownIntsG m₀ 32 d Perm.full .write 4 [a * b] r) (stL.get s);
      (fun j' => ⌜μC j' < μC (0, ρ)⌝ ⊓ cutBody stL (envC a b d) (OI g s₀ d []) [ownOutG m₀ 32 d 4 1 f] R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
          DivPost.total))⦄ := by
  have hpol : ∀ s, OI g s₀ d [] s → PolPass (OI g s₀ d (outM d)) s d 4 true :=
    fun _ h => h.polW (by simp) hb₀ rfl rfl 4
  -- the stored value, as `extractvalue` gives it, and the destination's atom after the store
  have hv : Val.int 32 (.val (a * b)) = .int 32 (.val (i32D (.int 32 (.val (a * b))))) := rfl
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_checkStore_polTo 2 (OI g s₀ d [])
      (OI g s₀ d (outM d)) DivPost.total) R [ownOutG m₀ 32 d 4 1 f],
    LTriple.bodySpecAtLit (L := stL) (body_storeInt32_ownOutG (m₀ := m₀) (q := d) (f := f)
      (OI g s₀ d (outM d)) (fun _ h => hK₀.trans h.kept) (OutInv.keep g s₀ 2 d (outR d) (outM d))
      (.int 32 (.val (a * b))) hv DivPost.total) R [ownOutG m₀ 32 d 4 1 f]
      [ownIntsG m₀ 32 d Perm.full .write 4 [i32D (.int 32 (.val (a * b)))]] [] [] rfl rfl,
    LTriple.bodySpec0 (L := stL) (body_finalizeInit_kept 2 (OI g s₀ d (outM d))
      (fun _ h => h.finalizeQuiet (outM_covers d hnw)) DivPost.total) R
      [ownIntsG m₀ 32 d Perm.full .write 4 [i32D (.int 32 (.val (a * b)))]],
    LTriple.bodySpec0 (L := stL) (body_popFrame_keptG s₀ (OI g s₀ d (outM d)) (fun _ h => h.inG)
      DivPost.total) R [ownIntsG m₀ 32 d Perm.full .write 4 [i32D (.int 32 (.val (a * b)))]]]
    using OutInv.top
  all_goals rename_i hb
  case vc1 => exact ⟨d, rfl, hpol _ hb.facts⟩
  case vc2 =>
    -- the return's `range(i32 0, 2)` on the flag
    refine ⟨rfl, fun _ => by cases a.smulOverflow b <;> decide, fun c hc => ?_⟩
    simp only [Logic.cast_zext, Bool.false_and, PVal.poisonIf_false, PVal.val.injEq] at hc
    subst hc
    cases a.smulOverflow b <;> decide
  case vc3 =>
    have h32 : i32D (.int 32 (.val (a * b))) = a * b := BitVec.setWidth_eq _
    rw [h32] at hb
    exact hb.toPost1 (by simp only [Logic.cast_zext, Bool.false_and, PVal.poisonIf_false])

/-- **The body of `checked_mul` over owned memory**, as function `g` of any module, called from
`s₀`, with `d` the pointer it received: from the state inside the call with nothing marked, and
the destination owned whatever it holds with its write guards (read off a snapshot `m₀` the caller
keeps), it returns the flag, the destination holds `a * b`, and the caller gets its stack and
blocks' records back (`KeptG`); no UB, no divergence. Proved in body mode
(`LTriple.runBM_body`, the block `cm_blk0B`). -/
theorem cm_body_local (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hK₀ : GuardsKept m₀ s₀.mem) (a b : BitVec 32) (d : Ptr)
    (hb₀ : (s₀.mem.meta? d.blk).isSome = true) (hnw : d.off.toNat + 4 ≤ 2 ^ 64)
    (f : BlockId × Nat → Option Byte) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g cmMod.f0)
        (0, #[.int 32 (.val a), .int 32 (.val b), .ptr (.val d)]))
      (fun _ s _ r => OI g s₀ d [] s ∧ ownOutG m₀ 32 d 4 1 f r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (flag a b))) ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 d Perm.full .write 4 [a * b] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envC a b d) (OI g s₀ d []) [ownOutG m₀ 32 d 4 1 f] R)
    μC _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact cm_blk0B mdl g s₀ m₀ hK₀ a b d hb₀ hnw f R ρ
  | _ + 1 => exact ⟨fun _ _ _ h => h.elim⟩

theorem cm_rootVals (d : Ptr) (hd : d.blk ≠ 0) (a b : BitVec 32) (s₀ : St) :
    rootVals {} cmMod.f0 {} (args a b d) s₀ =
      [.int 32 (.val a), .int 32 (.val b), .ptr (.val (cmArg d s₀))] := by
  root_simp [hd, cmActs]

/-- The entered activation's shadow of `out`: on `out`'s block, the range `[off, off + 4)`, nothing
marked. -/
theorem cm_shadow (d : Ptr) (hd : d.blk ≠ 0) (a b : BitVec 32) (s₀ : St) :
    ∀ pr ∈ (rootAct {} cmMod.f0 {} (args a b d) s₀).params, pr.idx = 2 →
      pr.blk = d.blk ∧ pr.inits = [(d.off.toNat, 4)] ∧ pr.marked = [] := by
  root_simp [hd, d.off.isLt]

/-- **The state inside the call at its entry**, run from the caller state `s₀` that lets a write
through `d` pass: inside the call, the caller's blocks, `out` rooted (`cmArg d s₀`) and its shadow
with nothing marked. -/
theorem enter_inv (g : FnId) (a b : BitVec 32) (d : Ptr) (s₀ : St) (hd : d.blk ≠ 0)
    (hc : s₀.CallerPasses d true) (hroot : rootsNeeded {} cmMod.f0 {} (args a b d) = true) :
    OI g s₀ (cmArg d s₀) [] (enterR {} g cmMod.f0 {} (args a b d) s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g cmMod.f0 {} (args a b d) s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ s₀.acts, c ∈ cmActs s₀ := fun c hc => List.mem_cons_of_mem _ hc
  obtain ⟨hs, -, -, -⟩ := he.fresh hc.1
  refine ⟨InCallG.enter he hm,
    ArgMarked.ofArgMark (ArgMark.ofEntered he hc hacts rfl rfl (by root_simp [hd])) ?_⟩
  rw [hs]
  intro a' ha' pr hpr hi
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
  subst ha'
  exact cm_shadow d hd a b s₀ pr hpr hi

/-- **`checked_mul` over owned memory, total correctness at `-O2`, relative to its caller**: in
every module `mdl` whose function `g` is this `checked_mul`, from a caller state `s₀` where it is
not active and whose activations let a write through `out = d` pass (`StG.CallerPasses`), with
`out`'s `int` owned whatever it holds (`f`) with its write guard, read off a snapshot `m₀` the
caller's state keeps (`ownOutG`), the call returns the overflow flag, `out` holds `a * b` modulo
`2^32`, and the caller gets its stack and blocks' records back (`KeptG`); no run has UB or
diverges. Any other owned memory passes the call (the frame rule): it writes only `out`. -/
theorem checked_mul_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some cmMod.f0)
    (a b : BitVec 32) (d : Ptr) (tys : List Ty) (m₀ : Mem) (f : BlockId × Nat → Option Byte)
    (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b d, tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses d true ∧ GuardsKept m₀ s.mem) ∧
        ownOutG m₀ 32 d 4 1 f r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (flag a b))) ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 d Perm.full .write 4 [a * b] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  obtain ⟨⟨hb, -, -, -, hlt⟩, -⟩ := id hA
  have hnw : d.off.toNat + 4 ≤ 2 ^ 64 := by simp at hlt; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.int 32 (.val a), .int 32 (.val b), .ptr (.val (cmArg d s₀))] ∧
        (OI g s₀ (cmArg d s₀) [] s ∧ GuardsKept m₀ s₀.mem) ∧ ownOutG m₀ 32 d 4 1 f r)
    ((ltripleL_enterFn {} mdl g (args a b d) {}
      (Ψ := fun ρ _ s _ => ρ = #[.int 32 (.val a), .int 32 (.val b), .ptr (.val (cmArg d s₀))] ∧
        OI g s₀ (cmArg d s₀) [] s ∧ GuardsKept m₀ s₀.mem)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownOutG m₀ 32 d 4 1 f)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK⟩ => ?_⟩
    subst hs
    have hR := hK.room hA.1
    have hroot : rootsNeeded {} cmMod.f0 {} (args a b d) = true := by root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (Or.inl rfl) (.cons (Or.inl rfl)
        (.cons (ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl))
          (.nil _ _))), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [cm_rootVals d hb a b s]
    · exact ⟨enter_inv g a b d s hb hc hroot, hK⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hK₀ => ?_
    exact ((cm_body_local mdl g s₀ m₀ hK₀ a b (cmArg d s₀) (hK₀.room hA.1).blk_isSome hnw f).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-- **`checked_mul_spec`: `checked_mul` computes the overflow flag and stores the wrapped product,
total correctness at `-O2`, relative to its caller** (derived from `checked_mul_local`, with
`Mem.Wf` at the call). In every module `mdl` whose function `g` is this `checked_mul`, from any
caller state `s₀` where it is not active and whose activations let a write through `out` pass
(`StG.CallerPasses d true`: an unattributed caller with an untagged pointer, or an `-O1` caller
passing its own parameter's pointer), with `out` one writable `int` slot whatever it holds (a fresh
`alloca` included), the call of `checked_mul(a, b, out)`, for every pair of `int`s, returns `1`
iff `a * b` overflows `int` (`flag`; `smulOverflow_eq_false_iff`: the product leaves
`[-2^31, 2^31)`), leaves `a * b` modulo `2^32` at `out`, and writes nothing else
(`St.WritesOnlyR (wset d)`); no run has UB or diverges (`ET`). -/
theorem checked_mul_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some cmMod.f0)
    (a b : BitVec 32) (d : Ptr) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses d true ∧ IntArrU s.mem 32 4 4 d 1 ∧
      s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a b d, tys, {}⟩
    ⦃Post s₀ a b d; ET⦄ :=
  triple_of_out32 (P := fun s => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses d true) s₀
    (fun f => (checked_mul_local mdl g hg a b d tys s₀.mem f s₀).pre
      fun _ _ _ _ ⟨⟨hs, hna, hc⟩, hr⟩ => ⟨⟨hs, hna, hc, hs ▸ GuardsKept.refl _⟩, hr⟩)
    (by decide)
    ⟨fun _ s _ ⟨hs, hna, hc, hU, hwf⟩ => ⟨hs, ⟨hs, hna, hc⟩, hU, hwf⟩,
      fun _ _ _ _ hv hW hA => ⟨hv ▸ rfl, hW, hA⟩⟩

/-- The value side of the card: no overflow flag, the stored product is the integer product. -/
example (a b : BitVec 32) (h : a.smulOverflow b = false) : (a * b).toInt = a.toInt * b.toInt :=
  BitVec.toInt_mul_of_not_smulOverflow (Bool.ne_true_of_eq_false h)

/-- `main`'s four calls: the flags `0, 1, 1, 0` and the stored products. -/
example : flag 1000 1000 = 0 ∧ flag 46341 46341 = 1 ∧ flag (BitVec.intMin 32) (-1) = 1 ∧
    flag (-46340) 46341 = 0 ∧ (46341 * 46341 : BitVec 32) = -2147479015 := by decide

end

end CaseStudies.Ported.F1.CheckedMul
