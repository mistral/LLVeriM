import LLVM2Lean.Tests.Bench.B2.AddAll
import LLVM2Lean.Tests.Bench.B2.CopyExact
import LLVM2Lean.Tests.Bench.B2.Sum
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.WriterCall
import Std.Tactic.Do

/-!
# B2 writers at a call site: `add_then_sum` and `copy_then_sums`, from Clang's `-O1` callers

```c
__attribute__((noinline)) void add_all(int *a, int n, int k) { … }                // B2's
__attribute__((noinline)) int sum(const int *a, int n) { … }                      // B2's
__attribute__((noinline)) void copy(int *restrict dst, const int *restrict src, int n) { … }
int add_then_sum(int *a, int n, int k, const int *b, int m) {
  add_all(a, n, k);
  return sum(b, m);
}
int copy_then_sums(int *dst, const int *src, int n) {
  copy(dst, src, n);
  return sum(dst, n) == sum(src, n);
}
```

Clang's default `-O1` (Clang 23.1.3, `--target=x86_64-unknown-linux-gnu -std=c11 -S -emit-llvm -O1
-fno-discard-value-names -fno-builtin`) of the C above, the callees as in `bench/b2/src/`:
`-fno-builtin` as for B2's `copy` (otherwise `copy`'s loop becomes `llvm.memcpy`; it also marks the
calls `nobuiltin`, which the front end drops); the callees `noinline` (`-O1` inlines them
otherwise). Their bodies are B2's (`get_add_all`, `get_sum`, `get_copy`). The callers get
`memory(argmem: readwrite)` and `captures(none)` pointer parameters (`%b`, `%src` `readonly`),
call their callees in `tail` calls, and `copy_then_sums` returns `range(i32 0, 2)`. Entering roots
their pointer arguments, and each caller's activation then judges its callees' accesses (docs:
attributes and operand bundles, "Limits on the callee"):

* `add_then_sum(a, n, k, b, m)` calls `add_all(a, n, k)`, then returns `sum(b, m)` for an array
  `b` outside `a`'s `int`s: `b`'s sum is the one before the call (`add_then_sum_rel`);
* `copy_then_sums(dst, src, n)` calls `copy(dst, src, n)`, then compares `sum(dst, n)` with
  `sum(src, n)`: they are equal (`copy_then_sums_rel`).

**Proof, over owned memory** (local triples through `stL`, `llvm_lvcgen`, no whole-state proof
underneath). Each caller's one block is walked once, through one specification per call
(`ats_body_of`, `cts_body_of`): the callees' native contracts (`AddAll.add_all_local`,
`CopyExact.copy_local`, `Sum.sum_call_bytes`, and their empty-array forms) at the call site
(`ltripleL_call_keep`), with the caller's state inside its own call as the state predicate they
keep (`ATSInv`, `CTSInv`: `add_all` and `copy` leave `KeptG`, `sum` `St.KeptR`) and the other
array in the frame. The call's other steps are `IR/Own/CallBody.lean`'s (a `void` result,
`IR/Own/WriterCall.lean`). The entry (`ats_call_of`, `cts_call_of`) roots the pointers and gives
the invariant from the caller's facts (`ATSPre`, `CTSPre`).

- **`add_then_sum_local`**: `a`'s array owned in full by its values (`ownReadsG`), `b`'s stored
  bytes in another block (`ownStoredG`); `add_then_sum_local_same`: `b` beside `a` in its block,
  owned by its cells alone (`ownCellsG`), its record with `a`'s, half of each lent to `sum`
  (`ownArr_sep_cells_split`); `_nilB`, `_nilA`, `_nil`: empty arrays, owning nothing of them.
- **`copy_then_sums_local`**: `dst`'s slots whatever they hold (`ownSlotsG`) and `src`'s stored
  bytes; `sum` reads `dst`'s data bytes after `copy`. `copy_then_sums_local_nil`: empty arrays.
- **The whole-state statements** (`add_then_sum_rel`, `copy_then_sums_rel` and their unattributed
  callers' `_spec`), from those contracts with `Mem.Wf` at the call: a writer's reading of its
  frame (`triple_of_writer32RS`, `triple_of_writer32R`, `triple_of_ltripleL_writer2`) gives
  `St.WritesOnlyR` over the written array, the empty cases `St.KeptR`.

-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.WriterCaller

open BenchProofs.B2.Sum MProp

/-! ## A parameter's pointer and its caller's: the same guarded arrays (`IntsOK.argRoot_iff`) -/

section
variable {m₀ : Mem} (q : Ptr) (acts : List Act) (x i : Nat) (k : Keep)

/-- `ownReadsG` through a parameter's pointer is its caller's. -/
theorem ownReadsG_argRoot {w : Nat} {π : Perm} {acc : Mem.Access} {al : Nat} {ys : List (BitVec w)} :
    ownReadsG m₀ w { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } π acc al
      ys = ownReadsG m₀ w q π acc al ys :=
  funext fun _ => propext (and_congr (IntsOK.argRoot_iff q acts x i k) Iff.rfl)

/-- `ownStoredG` through a parameter's pointer is its caller's. -/
theorem ownStoredG_argRoot {w : Nat} {π : Perm} {acc : Mem.Access} {al L : Nat} {bs : List Byte} :
    ownStoredG m₀ w { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } π acc al
      L bs = ownStoredG m₀ w q π acc al L bs :=
  funext fun _ => propext (and_congr (IntsOK.argRoot_iff q acts x i k) Iff.rfl)

/-- `ownSlotsG` through a parameter's pointer is its caller's. -/
theorem ownSlotsG_argRoot {n : Nat} {zs : List (BitVec 32)} :
    ownSlotsG m₀ { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } n zs =
      ownSlotsG m₀ q n zs :=
  funext fun _ => propext (and_congr (IntsOK.argRoot_iff q acts x i k) Iff.rfl)

/-- `ownIntsG` through a parameter's pointer is its caller's. -/
theorem ownIntsG_argRoot {w : Nat} {π : Perm} {acc : Mem.Access} {al : Nat} {ys : List (BitVec w)} :
    ownIntsG m₀ w { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } π acc al
      ys = ownIntsG m₀ w q π acc al ys :=
  funext fun _ => propext (and_congr (IntsOK.argRoot_iff q acts x i k) Iff.rfl)

end

section
variable {w : Who}

ll_def writerMod "; ModuleID = 'writers.c'
source_filename = \"writers.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @add_all(ptr nofree noundef captures(none) %a, i32 noundef %n, i32 noundef %k) local_unnamed_addr #0 {
entry:
  %cmp3 = icmp sgt i32 %n, 0
  br i1 %cmp3, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  ret void

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %add = add nsw i32 %0, %k
  store i32 %add, ptr %arrayidx, align 4, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i32 @sum(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #1 {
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
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !13
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable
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
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !14
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local i32 @add_then_sum(ptr nofree noundef captures(none) %a, i32 noundef %n, i32 noundef %k, ptr nofree noundef readonly captures(none) %b, i32 noundef %m) local_unnamed_addr #2 {
entry:
  tail call void @add_all(ptr noundef %a, i32 noundef %n, i32 noundef %k) #3
  %call = tail call i32 @sum(ptr noundef %b, i32 noundef %m) #3
  ret i32 %call
}

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local range(i32 0, 2) i32 @copy_then_sums(ptr nofree noundef captures(none) %dst, ptr nofree noundef readonly captures(none) %src, i32 noundef %n) local_unnamed_addr #2 {
entry:
  tail call void @copy(ptr noundef %dst, ptr noundef %src, i32 noundef %n) #3
  %call = tail call i32 @sum(ptr noundef %dst, i32 noundef %n) #3
  %call1 = tail call i32 @sum(ptr noundef %src, i32 noundef %n) #3
  %cmp = icmp eq i32 %call, %call1
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-builtins\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-builtins\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-builtins\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { nobuiltin \"no-builtins\" }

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
!13 = distinct !{!13, !11, !12}
!14 = distinct !{!14, !11, !12}
"

/-- The module's `add_all` is B2's. -/
theorem get_add_all : writerMod.funcs[0]? = some AddAll.addMod.f0 := rfl

/-- The module's `sum` is B2's. -/
theorem get_sum : writerMod.funcs[1]? = some sumMod.f0 := rfl

/-- The module's `copy` is B2's. -/
theorem get_copy : writerMod.funcs[2]? = some Copy.copyMod.f0 := rfl

end

/-! ## `add_all`, then `sum` of another array -/

section
variable [Who]

/-- The arguments `add_then_sum`'s body receives. -/
abbrev atsArgs (a b : Ptr) (n k m : BitVec 32) : Env :=
  #[.ptr (.val a), .int 32 (.val n), .int 32 (.val k), .ptr (.val b), .int 32 (.val m)]

/-- The cut map of a body of one block: block 0 from the entry `ρ₀`, `Φ` on the state, the owned
memory `S`. -/
def cut0 (ρ₀ : Env) (Φ : St → Prop) (S : LProp) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = ρ₀ ∧ Φ s ∧ S r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

/-- **`add_then_sum`'s body through contracts of its two calls**, inside the call from `s₀`, with
`a` and `b` the pointers it received: the call of `add_all` takes the owned memory from `S₀` to
`S₁` and keeps `Φ`; the call of `sum` returns `x`, keeps `Φ` and `S₁`; the `ret`'s frame pop gives
the caller `Rel s₀`. The body returns `x`; no UB; it terminates. -/
theorem ats_body_of (a b : Ptr) (n k m x : BitVec 32) (s₀ : St) (Φ : St → Prop)
    (Rel : St → St → Prop) (S₀ S₁ : LProp)
    (htop : ∀ s, Φ s → TopFrameEmpty s.mem)
    (hpa : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] a)
    (hpb : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] b)
    (hA : ∀ tys (G : LProp) (QE : OwnQE), LTriple stL
      (Module.call {} writerMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys,
        {}⟩)
      (fun _ s _ r => Φ s ∧ (S₀ ∗ G) r) (fun v _ s _ r => v = .ret .unit ∧ Φ s ∧ (S₁ ∗ G) r) QE
      DivPost.total)
    (hS : ∀ tys (G : LProp) (QE : OwnQE), LTriple stL
      (Module.call {} writerMod ⟨.fn 1, [.ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => Φ s ∧ (S₁ ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val x)) ∧ Φ s ∧ (S₁ ∗ G) r) QE DivPost.total)
    (hpop : ∀ (F : LProp) (QE : OwnQE), LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ r => Φ s ∧ F r) (fun _ _ s _ r => Rel s₀ s ∧ F r) QE DivPost.total) :
    LTriple stL (runBM (fnBody {} writerMod (Module.call {} writerMod) 3 writerMod.f3)
        (0, atsArgs a b n k m))
      (fun _ s _ r => Φ s ∧ S₀ r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val x)) ∧ Rel s₀ s) ∧ S₁ r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut0 (atsArgs a b n k m) Φ S₀) (fun _ => 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hΦ, hS⟩ => ⟨rfl, hΦ, hS⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut0] specs [hA, hS, hpop] using htop, hpa, hpb
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

end

section
variable [Who]

/-- The activations `bindRoots` prunes the arguments' roots over, entering `add_then_sum`. -/
abbrev atsActs (s₀ : St) : List Act :=
  (writerMod.f3.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `add_then_sum`'s body receives at parameter `i` for the caller's `p`. -/
abbrev atsArg (p : Ptr) (s₀ : St) (i : Nat) : Ptr :=
  { p.pruneRoots (atsActs s₀) with
    tags := .arg s₀.nextAct i .none :: (p.pruneRoots (atsActs s₀)).tags }

/-- **What `add_then_sum`'s caller gives** at a state `s`, for the arrays `a` (`xs`) and `b`
(`ys`, the bytes `bs`), the guards read off the snapshot `m₀`: none of the three functions active
(`norecurse`), the snapshot's records, a read and a write through `a` passing its activations
(`StG.CallerPasses`) when `xs` is not empty, a read through `b` when `ys` is not empty, `a` not
null, both pointers' blocks present, and the bytes `bs` read as `ys`. -/
structure ATSPre (m₀ : Mem) (a b : Ptr) (xs ys : List (BitVec 32)) (bs : List Byte) (s : St) :
    Prop where
  inact : 0 ∉ s.active ∧ 1 ∉ s.active ∧ 3 ∉ s.active
  glob : (globOf s.mem).blocks = (globOf m₀).blocks
  passA : 0 < xs.length → s.CallerPasses a false ∧ s.CallerPasses a true
  passB : 0 < ys.length → s.CallerPasses b false
  nnA : a.blk ≠ 0
  blkA : (s.mem.meta? a.blk).isSome = true
  blkB : (s.mem.meta? b.blk).isSome = true
  reads : ReadsInts 32 (globOf s.mem) b bs ys

/-- **What `add_then_sum`'s body keeps** inside its call from `s₀`, with `p` and `q` the pointers it
received: inside the call with the caller's records (`InCallG`), the snapshot's records, neither
callee active, what each callee's contract asks of its caller (`ATSPre`'s facts at `p` and `q`),
and, when `add_all` has nothing to write, the caller's blocks and bytes. Every callee keeps it
(`ATSInv.keptG`, `ATSInv.keptR`). -/
structure ATSInv (s₀ : St) (m₀ : Mem) (p q : Ptr) (xs ys : List (BitVec 32)) (bs : List Byte)
    (s : St) : Prop extends InCallG 3 s₀ s where
  glob : (globOf s.mem).blocks = (globOf m₀).blocks
  inact : 0 ∉ s₀.active ∧ 1 ∉ s₀.active
  passA : 0 < xs.length → s.CallerPasses p false ∧ s.CallerPasses p true
  passB : 0 < ys.length → s.CallerPasses q false
  blkA : (s.mem.meta? p.blk).isSome = true
  blkB : (s.mem.meta? q.blk).isSome = true
  reads : ReadsInts 32 (globOf s.mem) q bs ys
  same : xs = [] → s.mem.blocks = s₀.mem.blocks ∧ s.mem.contents = s₀.mem.contents

end

section
variable {w : Who}

variable {s₀ : St} {m₀ : Mem} {p q : Ptr} {xs ys : List (BitVec 32)} {bs : List Byte}

/-- The invariant across a callee that leaves `KeptG`, given what it says of the bytes. -/
theorem ATSInv.keptG' {s s' : St} (h : ATSInv s₀ m₀ p q xs ys bs s) (hk : KeptG s s')
    (hs : xs = [] → s'.mem.blocks = s₀.mem.blocks ∧ s'.mem.contents = s₀.mem.contents) :
    ATSInv s₀ m₀ p q xs ys bs s' :=
  { h.toInCallG.keptG hk with
    glob := hk.blocks.trans h.glob
    inact := h.inact
    passA := fun h0 => ⟨keptGStable_callerPasses p false _ _ (h.passA h0).1 hk,
      keptGStable_callerPasses p true _ _ (h.passA h0).2 hk⟩
    passB := fun h0 => keptGStable_callerPasses q false _ _ (h.passB h0) hk
    blkA := hk.meta_isSome h.blkA
    blkB := hk.meta_isSome h.blkB
    reads := h.reads.congr hk.blocks
    same := hs }

/-- **`add_all`'s call keeps the invariant** (`KeptG`), on a non-empty array. -/
theorem ATSInv.keptG (hx : 0 < xs.length) {s s' : St} (h : ATSInv s₀ m₀ p q xs ys bs s)
    (hk : KeptG s s') : ATSInv s₀ m₀ p q xs ys bs s' :=
  h.keptG' hk fun h0 => absurd hx (by simp [h0])

/-- **A reader's call keeps the invariant** (`St.KeptR`). -/
theorem ATSInv.keptR {s s' : St} (h : ATSInv s₀ m₀ p q xs ys bs s) (hk : St.KeptR s s') :
    ATSInv s₀ m₀ p q xs ys bs s' :=
  h.keptG' (keptG_of_keptR hk) fun h0 =>
    ⟨hk.blocks.trans (h.same h0).1, hk.contents.trans (h.same h0).2⟩

theorem ATSInv.active {s : St} (h : ATSInv s₀ m₀ p q xs ys bs s) :
    0 ∉ s.active ∧ 1 ∉ s.active := by
  rw [h.inCall.active_eq]; simpa using h.inact

/-- Inside the call of a body that wrote nothing: the caller's blocks and bytes (`InCallKept`). -/
theorem ATSInv.inCallKept (hx : xs = []) {s : St} (h : ATSInv s₀ m₀ p q xs ys bs s) :
    InCallKept 3 s₀ s :=
  h.toInCallG.inCallKept (h.same hx).1 (h.same hx).2

end

section
variable {w : Who}

theorem ats_rootVals (a b : Ptr) (ha : a.blk ≠ 0) (hb : b.blk ≠ 0) (n k m : BitVec 32) (s₀ : St) :
    rootVals {} writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k), .ptr (.val b),
      .int 32 (.val m)] s₀ = [.ptr (.val (atsArg a s₀ 0)), .int 32 (.val n), .int 32 (.val k),
      .ptr (.val (atsArg b s₀ 3)), .int 32 (.val m)] := by
  root_simp [ha, hb, atsActs]

/-- A null `b` (an empty array) gets no root (`needsRoot`). -/
theorem ats_rootVals_null (a b : Ptr) (ha : a.blk ≠ 0) (hb : b.blk = 0) (n k m : BitVec 32)
    (s₀ : St) :
    rootVals {} writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k), .ptr (.val b),
      .int 32 (.val m)] s₀ = [.ptr (.val (atsArg a s₀ 0)), .int 32 (.val n), .int 32 (.val k),
      .ptr (.val b), .int 32 (.val m)] := by
  root_simp [ha, hb, atsActs]

/-- **`add_then_sum`'s call from its body**, the entry's checks from `ATSPre`: for a body proved
from the state entering it, at the pointers it receives (`b` unrooted when null, which only an
empty `ys` allows), with the invariant `ATSInv` there. -/
theorem ats_call_of (a b : Ptr) (xs ys : List (BitVec 32)) (bs : List Byte) (n k m : BitVec 32)
    (hbn : b.blk = 0 → ys = []) (tys : List Ty) (m₀ : Mem) (s₀ : St) (F : LProp)
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    (hbody : ∀ q, (q = b ∨ q = atsArg b s₀ 3) →
      LTriple stL (runBM (fnBody {} writerMod (Module.call {} writerMod) 3 writerMod.f3)
          (0, atsArgs (atsArg a s₀ 0) q n k m))
        (fun _ s _ r => ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs s ∧ F r) Q
        (fun _ _ _ _ => False) DivPost.total) :
    LTriple stL (Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n),
        .int 32 (.val k), .ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ ATSPre m₀ a b xs ys bs s) ∧ F r) Q
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_of_body (cfg := {}) (A := fun s => s = s₀ ∧ ATSPre m₀ a b xs ys bs s)
    writerMod.get_f3
    rfl (fun s ⟨_, h⟩ => ⟨NorecOK.of_not_mem h.inact.2.2, .cons (ArgOK.forEntry_ptr rfl rfl
      (PtrArgOK.of_meta h.blkA rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.cons (Or.inl rfl)
      (.cons (ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta h.blkB rfl rfl rfl rfl))
      (.cons (Or.inl rfl) (.nil _ _))))), trivial⟩) fun s ⟨hs, h⟩ => ?_
  subst hs
  have ha0 := h.nnA
  have hroot : rootsNeeded {} writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
      .ptr (.val b), .int 32 (.val m)] = true := by root_simp [ha0]
  have he := EnteredR.enter (f := 3) s hroot
  have hm : (enterR {} 3 writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
      .ptr (.val b), .int 32 (.val m)] s).2.mem.blocks = s.mem.blocks := by rw [enterR_mem]; rfl
  have hct : (enterR {} 3 writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
      .ptr (.val b), .int 32 (.val m)] s).2.mem.contents = s.mem.contents := by
    rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ s.acts, c ∈ atsActs s := fun c hc => List.mem_cons_of_mem _ hc
  have hgl := globOf_blocks_congr hm
  have hmeta : ∀ c, ((enterR {} 3 writerMod.f3 {} [.ptr (.val a), .int 32 (.val n),
      .int 32 (.val k), .ptr (.val b), .int 32 (.val m)] s).2.mem.meta? c).isSome =
      (s.mem.meta? c).isSome := fun c => by rw [he.meta_eq]
  have hinv : ∀ q : Ptr, (0 < xs.length → (enterR {} 3 writerMod.f3 {}
      [.ptr (.val a), .int 32 (.val n), .int 32 (.val k), .ptr (.val b), .int 32 (.val m)]
      s).2.CallerPasses (atsArg a s 0) false ∧ (enterR {} 3 writerMod.f3 {}
      [.ptr (.val a), .int 32 (.val n), .int 32 (.val k), .ptr (.val b), .int 32 (.val m)]
      s).2.CallerPasses (atsArg a s 0) true) →
      (0 < ys.length → (enterR {} 3 writerMod.f3 {}
      [.ptr (.val a), .int 32 (.val n), .int 32 (.val k), .ptr (.val b), .int 32 (.val m)]
      s).2.CallerPasses q false) → q.blk = b.blk →
      ReadsInts 32 (globOf s.mem) q bs ys →
      ATSInv s m₀ (atsArg a s 0) q xs ys bs (enterR {} 3 writerMod.f3 {} [.ptr (.val a),
        .int 32 (.val n), .int 32 (.val k), .ptr (.val b), .int 32 (.val m)] s).2 :=
    fun q hpA hq hqb hR =>
    { InCallG.enter he hm with
      glob := hgl.trans h.glob
      inact := ⟨h.inact.1, h.inact.2.1⟩
      passA := hpA
      passB := hq
      blkA := by rw [hmeta]; exact h.blkA
      blkB := by rw [hmeta, hqb]; exact h.blkB
      reads := hR.congr hgl
      same := fun _ => ⟨hm, hct⟩ }
  have hρ := enterR_of_rooted (f := 3) s hroot
  by_cases hb0 : b.blk = 0
  · have hy := hbn hb0
    subst hy
    have hρ' : (enterR {} 3 writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
        .ptr (.val b), .int 32 (.val m)] s).1.toArray = atsArgs (atsArg a s 0) b n k m := by
      rw [hρ]; simp only [ats_rootVals_null a b ha0 hb0 n k m s]
    rw [hρ']
    exact (hbody b (.inl rfl)).pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ hinv b
      (fun hx => ⟨StG.CallerPasses.ofEntered he (h.passA hx).1 hacts rfl rfl
        (by root_simp [ha0, hb0]), StG.CallerPasses.ofEntered he (h.passA hx).2 hacts rfl rfl
        (by root_simp [ha0, hb0])⟩)
      (fun h0 => absurd h0 (Nat.lt_irrefl 0)) rfl h.reads, hr⟩
  · have hρ' : (enterR {} 3 writerMod.f3 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
        .ptr (.val b), .int 32 (.val m)] s).1.toArray =
        atsArgs (atsArg a s 0) (atsArg b s 3) n k m := by
      rw [hρ]; simp only [ats_rootVals a b ha0 hb0 n k m s]
    rw [hρ']
    exact (hbody _ (.inr rfl)).pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ hinv _
      (fun hx => ⟨StG.CallerPasses.ofEntered he (h.passA hx).1 hacts rfl rfl
        (by root_simp [ha0, hb0]), StG.CallerPasses.ofEntered he (h.passA hx).2 hacts rfl rfl
        (by root_simp [ha0, hb0])⟩)
      (fun hy => StG.CallerPasses.ofEntered he (h.passB hy) hacts rfl rfl
        (by root_simp [ha0, hb0])) rfl h.reads, hr⟩

end

section
variable {w : Who}

/-! ### The callees' contracts at `add_then_sum`'s call sites

Each is the callee's native contract through `ltripleL_call_keep`, the invariant `ATSInv` as the
caller's state predicate and the other array (`T`) in the frame. -/

variable {s₀ : St} {m₀ : Mem} {q : Ptr} {xs ys : List (BitVec 32)} {bs : List Byte}

/-- `add_all_local` at its call site: the array by its values, `T` beside it. -/
theorem ats_addAll (a : Ptr) (n k : BitVec 32) (hx : 0 < xs.length) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false) (T : LProp) (tys : List Ty)
    (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 0, [.ptr (.val (atsArg a s₀ 0)), .int 32 (.val n),
        .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs s ∧
        ((ownReadsG m₀ 32 a Perm.full .write 4 xs ∗ T) ∗ G) r)
      (fun v _ s _ r => v = .ret .unit ∧ ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs s ∧
        ((ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) ∗ T) ∗ G) r) QE DivPost.total :=
  (ltripleL_call_keep (R := KeptG) (fun _ h => ⟨h.active.1, h.passA hx, h.glob⟩)
    (fun _ _ h hk => h.keptG hx hk)
    (fun s₁ => AddAll.add_all_local writerMod 0 get_add_all (atsArg a s₀ 0) xs n k hL hn hov tys
      m₀ s₁) (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ =>
      ⟨hΦ, SepTactic.of_eq (by rw [ownReadsG_argRoot]; exact sep_assoc _ _ _) hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ =>
      ⟨hv, hΦ, SepTactic.of_eq (by rw [ownReadsG_argRoot]; exact (sep_assoc _ _ _).symm) hr⟩)
    (fun _ _ _ _ h => h)

/-- `add_all_local_nil` at its call site: an empty array, `T` passing. -/
theorem ats_addAllNil (a : Ptr) (n k : BitVec 32) (hx : xs = []) (hL : xs.length = n.toNat)
    (T : LProp) (tys : List Ty) (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 0, [.ptr (.val (atsArg a s₀ 0)), .int 32 (.val n),
        .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs s ∧ (T ∗ G) r)
      (fun v _ s _ r => v = .ret .unit ∧ ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs s ∧ (T ∗ G) r)
      QE DivPost.total :=
  (ltripleL_call_keep (R := St.KeptR) (fun _ h => ⟨h.active.1, h.blkA⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => AddAll.add_all_local_nil writerMod 0 get_add_all (atsArg a s₀ 0) xs hx n k hL tys
      s₁) (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ => ⟨hΦ, by rwa [emp_sep]⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => ⟨hv, hΦ, by rwa [emp_sep] at hr⟩)
    (fun _ _ _ _ h => h)

/-- `sum_call_bytes` at its call site: `b`'s bytes at `π`, `T` beside them. -/
theorem ats_sumBytes (p b : Ptr) (hq : q = b ∨ q = atsArg b s₀ 3) (π : Perm) (m : BitVec 32)
    (hLy : ys.length = m.toNat) (hm : m.msb = false) (hovy : NoOv ys) (T : LProp) (tys : List Ty)
    (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 1, [.ptr (.val q), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => ATSInv s₀ m₀ p q xs ys bs s ∧
        ((T ∗ ownStoredG m₀ 32 b π .read 4 ys.length bs) ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (psum ys ys.length))) ∧
        ATSInv s₀ m₀ p q xs ys bs s ∧ ((T ∗ ownStoredG m₀ 32 b π .read 4 ys.length bs) ∗ G) r)
      QE DivPost.total := by
  rcases hq with rfl | rfl <;>
  exact (ltripleL_call_keep (R := St.KeptR)
    (fun _ h => ⟨h.active.2, h.passB, GuardsKept.of_blocks h.glob, h.reads⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => sum_call_bytes writerMod 1 get_sum _ π bs ys m hLy hm hovy tys m₀ s₁)
    (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ =>
      ⟨hΦ, SepTactic.of_eq (by (try rw [ownStoredG_argRoot]); ac_rfl) hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ =>
      ⟨hv, hΦ, SepTactic.of_eq (by (try rw [ownStoredG_argRoot]); ac_rfl) hr⟩)
    (fun _ _ _ _ h => h)

/-- `sum_call_nil` at its call site: an empty array, `T` passing. -/
theorem ats_sumNil (p : Ptr) (hy : ys = []) (m : BitVec 32) (hLy : ys.length = m.toNat)
    (T : LProp) (tys : List Ty) (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 1, [.ptr (.val q), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => ATSInv s₀ m₀ p q xs ys bs s ∧ (T ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (psum ys ys.length))) ∧
        ATSInv s₀ m₀ p q xs ys bs s ∧ (T ∗ G) r) QE DivPost.total :=
  (ltripleL_call_keep (R := St.KeptR) (fun _ h => ⟨h.active.2, h.blkB⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => sum_call_nil writerMod 1 get_sum q ys hy m hLy tys s₁) (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ => ⟨hΦ, by rwa [emp_sep]⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => ⟨hv, hΦ, by rwa [emp_sep] at hr⟩)
    (fun _ _ _ _ h => h)

end

section
variable {w : Who}

/-- **`add_then_sum` over owned memory, `a` not empty, `b` owned**: total correctness, relative to
its caller. From a caller state `s₀` that gives `ATSPre` (none of the three functions active, the
reads and writes through `a` and the reads through `b` passing its activations), with the array
`a` owned in full by its values `xs` (`ownReadsG`, not empty) and the bytes `bs` stored from `b`
owned at `π` and read as `ys` (`ownStoredG`), both with their guards off the snapshot `m₀`, the
call returns the sum of `ys`, leaves `xs.map (· + k)` in `a`, gives `b`'s bytes back and the
caller its stack and records (`KeptG`); no run has UB or diverges. Any other owned memory passes
the call. Proved with `add_all_local` and `sum_call_bytes` at the call sites, without unfolding
either callee. -/
theorem add_then_sum_local (a b : Ptr) (π : Perm) (bs : List Byte) (xs ys : List (BitVec 32))
    (n k m : BitVec 32) (hx : 0 < xs.length) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : ∀ x ∈ xs, x.saddOverflow k = false) (hLy : ys.length = m.toNat) (hm : m.msb = false)
    (hovy : NoOv ys) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n),
        .int 32 (.val k), .ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ ATSPre m₀ a b xs ys bs s) ∧
        (ownReadsG m₀ 32 a Perm.full .write 4 xs ∗ ownStoredG m₀ 32 b π .read 4 ys.length bs) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum ys ys.length))) ∧ KeptG s₀ s) ∧
        (ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) ∗
          ownStoredG m₀ 32 b π .read 4 ys.length bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => sep_elim_right hp.2 fun _ h => h.1) fun hokB => ?_
  refine ats_call_of a b xs ys bs n k m (fun h => absurd h hokB.1.1) tys m₀ s₀ _ fun q hq =>
    ats_body_of (atsArg a s₀ 0) q n k m (psum ys ys.length) s₀
      (ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs) KeptG _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkA) (fun _ h => ptrArgsOK_of_meta h.blkB)
      (ats_addAll a n k hx hL hn hov _) (ats_sumBytes _ b hq π m hLy hm hovy _)
      (fun F QE => ltripleL_popFrame_keptG s₀ _ (fun _ h => h.toInCallG) F QE _)

/-- **`add_then_sum` over owned memory, `a` not empty, `ys` empty**: `add_then_sum_local` with
nothing owned of `b` (null or not: `sum_call_nil`). -/
theorem add_then_sum_local_nilB (a b : Ptr) (xs ys : List (BitVec 32)) (hy : ys = [])
    (n k m : BitVec 32) (hx : 0 < xs.length) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : ∀ x ∈ xs, x.saddOverflow k = false) (hLy : ys.length = m.toNat) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n),
        .int 32 (.val k), .ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ ATSPre m₀ a b xs ys [] s) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum ys ys.length))) ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ats_call_of a b xs ys [] n k m (fun _ => hy) tys m₀ s₀ _ fun q _ =>
    ats_body_of (atsArg a s₀ 0) q n k m (psum ys ys.length) s₀
      (ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys []) KeptG _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkA) (fun _ h => ptrArgsOK_of_meta h.blkB)
      (ats_addAll a n k hx hL hn hov emp) (ats_sumNil _ hy m hLy _)
      (fun F QE => ltripleL_popFrame_keptG s₀ _ (fun _ h => h.toInCallG) F QE _)).conseq
    (fun _ _ _ _ ⟨hP, hr⟩ => ⟨hP, by rwa [sep_emp]⟩)
    (fun _ _ _ _ _ ⟨hP, hr⟩ => ⟨hP, by rwa [sep_emp] at hr⟩) (fun _ _ _ _ h => h)

/-- **`add_then_sum` over owned memory, `xs` empty, `b` owned**: `add_all_local_nil` writes
nothing, so the caller gets its stack, blocks and bytes back (`St.KeptR`). -/
theorem add_then_sum_local_nilA (a b : Ptr) (π : Perm) (bs : List Byte)
    (xs ys : List (BitVec 32)) (hx : xs = []) (n k m : BitVec 32) (hL : xs.length = n.toNat)
    (hLy : ys.length = m.toNat) (hm : m.msb = false) (hovy : NoOv ys) (tys : List Ty) (m₀ : Mem)
    (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n),
        .int 32 (.val k), .ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ ATSPre m₀ a b xs ys bs s) ∧
        ownStoredG m₀ 32 b π .read 4 ys.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum ys ys.length))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 b π .read 4 ys.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hokB => ?_
  refine (ats_call_of a b xs ys bs n k m (fun h => absurd h hokB.1.1) tys m₀ s₀ _ fun q hq =>
    ats_body_of (atsArg a s₀ 0) q n k m (psum ys ys.length) s₀
      (ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs) St.KeptR _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkA) (fun _ h => ptrArgsOK_of_meta h.blkB)
      (ats_addAllNil a n k hx hL _) (ats_sumBytes _ b hq π m hLy hm hovy emp)
      (fun F QE => ltripleL_popFrame_kept s₀ _ (fun _ h => h.inCallKept hx) F QE _)).conseq
    (fun _ _ _ _ ⟨hP, hr⟩ => ⟨hP, by rwa [emp_sep]⟩)
    (fun _ _ _ _ _ ⟨hP, hr⟩ => ⟨hP, by rwa [emp_sep] at hr⟩) (fun _ _ _ _ h => h)

/-- **`add_then_sum` on two empty arrays**, owning nothing: the caller gets its stack, blocks and
bytes back (`St.KeptR`). -/
theorem add_then_sum_local_nil (a b : Ptr) (xs ys : List (BitVec 32)) (hx : xs = [])
    (hy : ys = []) (n k m : BitVec 32) (hL : xs.length = n.toNat) (hLy : ys.length = m.toNat)
    (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n),
        .int 32 (.val k), .ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ ATSPre m₀ a b xs ys [] s) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum ys ys.length))) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  ats_call_of a b xs ys [] n k m (fun _ => hy) tys m₀ s₀ _ fun q _ =>
    ats_body_of (atsArg a s₀ 0) q n k m (psum ys ys.length) s₀
      (ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys []) St.KeptR _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkA) (fun _ h => ptrArgsOK_of_meta h.blkB)
      (ats_addAllNil a n k hx hL _) (ats_sumNil _ hy m hLy _)
      (fun F QE => ltripleL_popFrame_kept s₀ _ (fun _ h => h.inCallKept hx) F QE _)

end

/-! ### `b` beside `a` in one block

`a`'s array owns its block's record in full, so `b`'s array, in the same block outside `a`'s range,
is owned by its cells alone (`ownCellsG`). At the call of `sum`, half of the record and half of
`b`'s cells make `b`'s array at half permission (`ownArr_sep_cells_split`); the other halves stay
in the frame, and come back together after the call (`ownCellsG`, `ownArr_sep_cells_split`:
`IR/Own/WriterCall.lean`). -/

section
variable {w : Who}

variable {s₀ : St} {m₀ : Mem} {p q : Ptr} {xs ys : List (BitVec 32)} {bs : List Byte}

/-- `sum_call_bytes` at its call site, `b`'s cells beside `a`'s array in `a`'s block: `b`'s array
at half permission, from half of the block's record and half of `b`'s cells. -/
theorem ats_sumSame (a b : Ptr) (hab : b.blk = a.blk) (hq : q = b ∨ q = atsArg b s₀ 3)
    (xs' : List (BitVec 32)) (m : BitVec 32) (hLy : ys.length = m.toNat) (hm : m.msb = false)
    (hovy : NoOv ys) (tys : List Ty) (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 1, [.ptr (.val q), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => ATSInv s₀ m₀ p q xs ys bs s ∧
        ((ownReadsG m₀ 32 a Perm.full .write 4 xs' ∗ ownCellsG m₀ b ys.length bs) ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (psum ys ys.length))) ∧
        ATSInv s₀ m₀ p q xs ys bs s ∧
        ((ownReadsG m₀ 32 a Perm.full .write 4 xs' ∗ ownCellsG m₀ b ys.length bs) ∗ G) r)
      QE DivPost.total := by
  refine (LTriple.exists (A := List Byte) (P := fun cs _ s _ r =>
      (IntsOK m₀ 32 a 4 xs'.length .write ∧ ReadsInts 32 (globOf m₀) a cs xs' ∧
        IntsOK m₀ 32 b 4 ys.length .read) ∧ ATSInv s₀ m₀ p q xs ys bs s ∧
      ((ownArr a Perm.full cs ∗ ownPt (cellsIn b.blk b.off.toNat bs.length) (fun _ => Perm.full)
        (arrCells b bs)) ∗ G) r) fun cs => ?_).pre ?_
  · refine LTriple.pure_pre fun ⟨hokA, hR, hokB⟩ => ?_
    have hF : ∀ r, ownStoredG m₀ 32 q Perm.half .read 4 ys.length bs r ↔
        IntsOK m₀ 32 b 4 ys.length .read ∧ ownArr b Perm.half bs r := by
      rcases hq with rfl | rfl <;> intro _ <;> (try rw [ownStoredG_argRoot]) <;> exact Iff.rfl
    exact (ltripleL_call_keep (Φ := ATSInv s₀ m₀ p q xs ys bs) (R := St.KeptR)
      (fun _ h => ⟨h.active.2, h.passB, GuardsKept.of_blocks h.glob, h.reads⟩)
      (fun _ _ h hk => h.keptR hk)
      (fun s₁ => sum_call_bytes writerMod 1 get_sum q Perm.half bs ys m hLy hm hovy tys m₀ s₁)
      ((blockPt (cellsIn a.blk a.off.toNat cs.length) Perm.full (arrCells a cs) a.blk Perm.half
          .alive ∗ ownPt (cellsIn b.blk b.off.toNat bs.length) (fun _ => Perm.half)
            (arrCells b bs)) ∗ G) QE).conseq
      (fun _ _ _ r ⟨hΦ, hr⟩ => by
        rw [ownArr_sep_cells_split hab cs bs, sep_assoc] at hr
        obtain ⟨r1, r2, hj, h1, h2⟩ := hr
        exact ⟨hΦ, r1, r2, hj, (hF r1).2 ⟨hokB, h1⟩, h2⟩)
      (fun _ _ _ _ r ⟨hv, hΦ, r1, r2, hj, h1, h2⟩ => by
        have hr : ((ownArr b Perm.half bs ∗ (blockPt (cellsIn a.blk a.off.toNat cs.length)
            Perm.full (arrCells a cs) a.blk Perm.half .alive ∗
            ownPt (cellsIn b.blk b.off.toNat bs.length) (fun _ => Perm.half) (arrCells b bs))) ∗
            G) r := by
          rw [sep_assoc]; exact ⟨r1, r2, hj, ((hF r1).1 h1).2, h2⟩
        rw [← ownArr_sep_cells_split hab cs bs] at hr
        obtain ⟨x1, g, hj1, ⟨y1, y2, hj2, h1', h2'⟩, hg⟩ := hr
        exact ⟨hv, hΦ, x1, g, hj1, ⟨y1, y2, hj2, ⟨hokA, cs, hR, h1'⟩, ⟨hokB, h2'⟩⟩, hg⟩)
      (fun _ _ _ _ h => h)
  · rintro _ _ _ _ ⟨hΦ, x1, g, hj, ⟨y1, y2, hj', ⟨hokA, cs, hR, h1⟩, ⟨hokB, h2⟩⟩, hg⟩
    exact ⟨cs, ⟨hokA, hR, hokB⟩, hΦ, x1, g, hj, ⟨y1, y2, hj', h1, h2⟩, hg⟩

/-- **`add_then_sum` over owned memory, `b` beside `a` in its block**: `add_then_sum_local` with
`b`'s array owned by its cells alone (`ownCellsG`), the block's record with `a`'s array. -/
theorem add_then_sum_local_same (a b : Ptr) (hab : b.blk = a.blk) (bs : List Byte)
    (xs ys : List (BitVec 32)) (n k m : BitVec 32) (hx : 0 < xs.length)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (hLy : ys.length = m.toNat) (hm : m.msb = false) (hovy : NoOv ys) (tys : List Ty) (m₀ : Mem)
    (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n),
        .int 32 (.val k), .ptr (.val b), .int 32 (.val m)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ ATSPre m₀ a b xs ys bs s) ∧
        (ownReadsG m₀ 32 a Perm.full .write 4 xs ∗ ownCellsG m₀ b ys.length bs) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum ys ys.length))) ∧ KeptG s₀ s) ∧
        (ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) ∗ ownCellsG m₀ b ys.length bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => sep_elim_right hp.2 fun _ h => h.1) fun hokB => ?_
  exact ats_call_of a b xs ys bs n k m (fun h => absurd h hokB.1.1) tys m₀ s₀ _ fun q hq =>
    ats_body_of (atsArg a s₀ 0) q n k m (psum ys ys.length) s₀
      (ATSInv s₀ m₀ (atsArg a s₀ 0) q xs ys bs) KeptG _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkA) (fun _ h => ptrArgsOK_of_meta h.blkB)
      (ats_addAll a n k hx hL hn hov _) (ats_sumSame a b hab hq _ m hLy hm hovy)
      (fun F QE => ltripleL_popFrame_keptG s₀ _ (fun _ h => h.toInCallG) F QE _)

end

/-! ### The whole-state statements, from the native contracts -/

section
variable [Who]

/-- The arrays `add_then_sum` is called on: the writable `a` and `b` (null if empty). -/
abbrev ArrsAB (a b : Ptr) (xs ys : List (BitVec 32)) (mem : Mem) : Prop :=
  IntArrW mem 32 4 4 a xs ∧ IntArrOrNull mem 32 4 4 b ys

end

section
variable {w : Who}

/-! The caller's arrays, owned: what each native contract asks, from the arrays as loads see them
(`IntArrW`, `IntArr`, not empty) in a memory `m`, the guards read off `m`. -/

/-- **`a`'s array and `b`'s, in another block**, owned together: `a`'s by its values with its write
guards, `b`'s stored bytes with its read guards. -/
theorem own_ats {m : Mem} {a b : Ptr} {xs ys : List (BitVec 32)} (hA : IntArrW m 32 4 4 a xs)
    (hB : IntArr m 32 4 4 b ys) (hx : 0 < xs.length) (hy : 0 < ys.length) (hab : a.blk ≠ b.blk)
    (hfA : NoArgFrag (storedBytes m a (xs.length * 4)))
    (hfB : NoArgFrag (storedBytes m b (ys.length * 4))) :
    own (ownReadsG m 32 a Perm.full .write 4 xs ∗
      ownStoredG m 32 b Perm.full .read 4 ys.length (storedBytes m b (ys.length * 4))) m := by
  have hoA := own_storedInts_of_intArr (wd := 32) (by decide) hA.1 hx hfA
  have hoB := own_storedInts_of_intArr (wd := 32) (by decide) hB hy hfB
  exact own_mono (fun _ ⟨r1, r2, hj, h1, h2⟩ => ⟨r1, r2, hj,
      ⟨intsOK_iff_arrW.2 (ArrW.of_intArrW hA), _, hoA.2, h1⟩, ⟨IntArr.intsOK hB, h2⟩⟩)
    (own_sep_blockPt hab (fun l h1 h2 => hab (h1.1.symm.trans h2.1)) hoA.1 hoB.1)

/-- **`a`'s array and `b`'s, beside it in its block** (outside `a`'s range: `hd`), owned together:
`a`'s by its values with its write guards and the block's record, `b`'s cells alone with its read
guards (`ownCellsG`). -/
theorem own_ats_same {m : Mem} {a b : Ptr} {xs ys : List (BitVec 32)}
    (hA : IntArrW m 32 4 4 a xs) (hB : IntArr m 32 4 4 b ys) (hx : 0 < xs.length)
    (hy : 0 < ys.length) (hab : a.blk = b.blk)
    (hfA : NoArgFrag (storedBytes m a (xs.length * 4)))
    (hfB : NoArgFrag (storedBytes m b (ys.length * 4)))
    (hd : (AddAll.wset a xs).Avoids b.blk b.off.toNat (ys.length * 4)) :
    own (ownReadsG m 32 a Perm.full .write 4 xs ∗
      ownCellsG m b ys.length (storedBytes m b (ys.length * 4))) m := by
  have hoA := own_storedInts_of_intArr (wd := 32) (by decide) hA.1 hx hfA
  have hoB := own_storedInts_of_intArr (wd := 32) (by decide) hB hy hfB
  have hdis : ∀ l, cellsIn a.blk a.off.toNat (storedBytes m a (xs.length * 4)).length l →
      ¬ cellsIn b.blk b.off.toNat (storedBytes m b (ys.length * 4)).length l := by
    rintro ⟨lb, lo⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    simp only [storedBytes, List.length_map, List.length_range] at h2 h3 h2' h3' h1 h1'
    have hc := hd lo h2' h3'
    rw [AddAll.wset, WSet.covers_single_eq_false] at hc
    rcases hc with hc | hc | hc
    · exact hc hab
    · omega
    · omega
  have hoB' : own (blockPt (cellsIn b.blk b.off.toNat (storedBytes m b (ys.length * 4)).length)
      Perm.full (arrCells b (storedBytes m b (ys.length * 4))) a.blk Perm.full .alive) m := by
    rw [hab]; exact hoB.1
  exact own_mono (fun _ ⟨r1, r2, hj, h1, h2⟩ => ⟨r1, r2, hj,
      ⟨intsOK_iff_arrW.2 (ArrW.of_intArrW hA), _, hoA.2, h1⟩, ⟨IntArr.intsOK hB, h2⟩⟩)
    (own_sep_cells hdis hoA.1 hoB')

end

section
variable {w : Who}

/-- **`add_then_sum`, total correctness, relative to its caller, from any caller that lets its
accesses pass**: from a caller state where none of `add_all`, `sum` and `add_then_sum` is active,
whose activations let a read and a write through `a` and (for a non-empty `ys`) a read through `b`
pass (`StG.CallerPasses`) and whose memory is well-formed (`Mem.Wf`), with `a` (it may carry roots)
holding the writable `int`s `xs` and `b` the `int`s `ys` (or null, if `ys` is empty) outside `a`'s
`|xs|` `int`s, the call returns `b`'s sum **as it was before `add_all` ran**, leaves
`xs.map (· + k)` in `a`, and writes nothing else, its caller's stack kept
(`St.WritesOnlyR (AddAll.wset a xs)`). From the native contracts: `add_then_sum_local` (`b` in
another block), `add_then_sum_local_same` (`b` beside `a` in its block), `add_then_sum_local_nilB`,
`add_then_sum_local_nilA` and `add_then_sum_local_nil` (empty arrays). -/
theorem add_then_sum_rel (a b : Ptr) (xs ys : List (BitVec 32)) (n k m : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (hLy : ys.length = m.toNat) (hm : m.msb = false) (hovy : NoOv ys)
    (hd : (AddAll.wset a xs).Avoids b.blk b.off.toNat (ys.length * 4)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ (0 ∉ s.active ∧ 1 ∉ s.active ∧ 3 ∉ s.active) ∧
      ((s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        (0 < ys.length → s.CallerPasses b false)) ∧
      ArrsAB a b xs ys s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem a (xs.length * 4)) ∧
        NoArgFrag (storedBytes s.mem b (ys.length * 4))⦄
      Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
        .ptr (.val b), .int 32 (.val m)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum ys ys.length))) ∧
      St.WritesOnlyR (AddAll.wset a xs) s₀ s ∧ IntArrW s.mem 32 4 4 a (xs.map (· + k)); ET⦄ := by
  refine ⟨fun o s h ⟨hs, ⟨h0, h1, h3⟩, ⟨hca, hcb⟩, ⟨hA, hB⟩, hwf, hfA, hfB⟩ => ?_⟩
  subst hs
  have hpre : ∀ bs, ReadsInts 32 (globOf s.mem) b bs ys → ATSPre s.mem a b xs ys bs s :=
    fun _ hR => ⟨⟨h0, h1, h3⟩, rfl, fun _ => hca, hcb, hA.1.1.1, hA.1.1.blk_isSome, hB.blk_isSome,
      hR⟩
  have hR0 : ReadsInts 32 (globOf s.mem) b [] [] :=
    ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ h => nomatch h⟩
  rcases Nat.eq_zero_or_pos xs.length with hx | hx <;>
    rcases Nat.eq_zero_or_pos ys.length with hy | hy
  · obtain rfl := List.eq_nil_of_length_eq_zero hx
    obtain rfl := List.eq_nil_of_length_eq_zero hy
    refine (triple_of_ltripleL_pure
      (add_then_sum_local_nil a b [] [] rfl rfl n k m hL hLy tys s.mem s)
      (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
      (fun _ _ _ ⟨_, hs', _⟩ => by subst hs'; exact ⟨hwf, ⟨rfl, hpre [] hR0⟩, own_emp _⟩)
      (fun _ _ _ _ _ _ _ _ ⟨hv, hk⟩ =>
        ⟨hv, hk.writesOnlyR _, IntArrW.congr hA hk.blocks hk.contents⟩)).le_wp o s h
      ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.eq_nil_of_length_eq_zero hx
    have hBA := hB.arr hy
    refine (triple_of_ltripleL_pure
      (add_then_sum_local_nilA a b Perm.full (storedBytes s.mem b (ys.length * 4)) [] ys rfl n k m
        hL hLy hm hovy tys s.mem s)
      (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
      (fun _ _ _ ⟨_, hs', _⟩ => by
        subst hs'
        exact ⟨hwf, ⟨rfl, hpre _ (readsInts32_of_intArr hBA hy hfB)⟩,
          own_storedInts32G_of_intArr hBA hy hfB⟩)
      (fun _ _ _ _ _ _ _ _ ⟨hv, hk⟩ =>
        ⟨hv, hk.writesOnlyR _, IntArrW.congr hA hk.blocks hk.contents⟩)).le_wp o s h
      ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.eq_nil_of_length_eq_zero hy
    exact (triple_of_writer32R s (add_then_sum_local_nilB a b xs [] rfl n k m hx hL hn hov hLy tys
        s.mem s) (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
      ⟨fun _ _ _ ⟨_, hs', _⟩ => by subst hs'; exact ⟨rfl, ⟨rfl, hpre [] hR0⟩, hA, hx, hwf, hfA⟩,
        fun _ _ _ _ hv hw hW => ⟨hv, hw, hW⟩⟩).le_wp o s h ⟨rfl, rfl, rfl⟩
  · have hBA := hB.arr hy
    by_cases hab : a.blk = b.blk
    · exact (triple_of_writer32RS s (add_then_sum_local_same a b hab.symm _ xs ys n k m hx hL hn
          hov hLy hm hovy tys s.mem s) (fun _ _ h h' => ownPt_unique h.2 h'.2)
        (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
        ⟨fun _ _ _ ⟨_, hs', _⟩ => by
          subst hs'
          exact ⟨rfl, ⟨rfl, hpre _ (readsInts32_of_intArr hBA hy hfB)⟩, hwf,
            own_ats_same hA hBA hx hy hab hfA hfB hd⟩,
          fun _ _ _ _ hv hw hW => ⟨hv, hw, hW⟩⟩).le_wp o s h ⟨rfl, rfl, rfl⟩
    · exact (triple_of_writer32RS s (add_then_sum_local a b Perm.full _ xs ys n k m hx hL hn hov
          hLy hm hovy tys s.mem s) (fun _ _ h h' => blockPt_unique h.2 h'.2)
        (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
        ⟨fun _ _ _ ⟨_, hs', _⟩ => by
          subst hs'
          exact ⟨rfl, ⟨rfl, hpre _ (readsInts32_of_intArr hBA hy hfB)⟩, hwf, own_ats hA hBA hx hy hab hfA hfB⟩,
          fun _ _ _ _ hv hw hW => ⟨hv, hw, hW⟩⟩).le_wp o s h ⟨rfl, rfl, rfl⟩


/-- **`add_then_sum` from an unattributed caller** (`add_then_sum_rel` with
`StG.CallerPasses.of_untaggedFree`): from a caller state whose activations restrict no unbased
access, whose ids are fresh and whose memory is well-formed (`Mem.Wf`), with `a` and `b` carrying no
root. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem add_then_sum_spec (a b : Ptr) (ha : a.tags = []) (hb : b.tags = [])
    (xs ys : List (BitVec 32)) (n k m : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : ∀ x ∈ xs, x.saddOverflow k = false) (hLy : ys.length = m.toNat) (hm : m.msb = false)
    (hovy : NoOv ys) (hd : (AddAll.wset a xs).Avoids b.blk b.off.toNat (ys.length * 4))
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ (0 ∉ s.active ∧ 1 ∉ s.active ∧ 3 ∉ s.active) ∧
      (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ ArrsAB a b xs ys s.mem ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem a (xs.length * 4)) ∧
        NoArgFrag (storedBytes s.mem b (ys.length * 4))⦄
      Module.call {} writerMod ⟨.fn 3, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k),
        .ptr (.val b), .int 32 (.val m)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (psum ys ys.length))) ∧
      St.WritesOnlyR (AddAll.wset a xs) s₀ s ∧ IntArrW s.mem 32 4 4 a (xs.map (· + k)); ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, harr⟩ =>
    (add_then_sum_rel a b xs ys n k m hL hn hov hLy hm hovy hd tys s₀).le_wp o s h
      ⟨hs, hna, ⟨⟨.of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen),
        .of_untaggedFree hu hids ha true (StG.errnoAt_of_none hen)⟩,
        fun _ => .of_untaggedFree hu hids hb false (StG.errnoAt_of_none hen)⟩, harr⟩⟩

/-- **A disjoint array in another block**: `add_then_sum`'s side condition for `b` in a block other
than `a`'s. -/
example (a b : Ptr) (xs : List (BitVec 32)) (L : Nat) (hab : a.blk ≠ b.blk) :
    (AddAll.wset a xs).Avoids b.blk b.off.toNat L :=
  WSet.avoids_single (Or.inl hab)

end

/-! ## `copy`, then the sums of both arrays -/

section
variable [Who]

/-- The arguments `copy_then_sums`'s body receives. -/
abbrev ctsArgs (d q : Ptr) (n : BitVec 32) : Env :=
  #[.ptr (.val d), .ptr (.val q), .int 32 (.val n)]

end

section
variable {w : Who}

/-- **`copy_then_sums`'s body through contracts of its three calls**, inside the call from `s₀`,
with `d` and `q` the pointers it received: the call of `copy` takes the owned memory from `S₀` to
`S₁` and keeps `Φ`; each call of `sum` returns `x`, keeps `Φ` and `S₁`; the `ret`'s frame pop
gives the caller `Rel s₀`. The body returns `1` (the two sums are equal, in `range(i32 0, 2)`); no
UB; it terminates. -/
theorem cts_body_of (d q : Ptr) (n x : BitVec 32) (s₀ : St) (Φ : St → Prop)
    (Rel : St → St → Prop) (S₀ S₁ : LProp)
    (htop : ∀ s, Φ s → TopFrameEmpty s.mem)
    (hpd : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] d)
    (hpq : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] q)
    (hC : ∀ tys (G : LProp) (QE : OwnQE), LTriple stL
      (Module.call {} writerMod ⟨.fn 2, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => Φ s ∧ (S₀ ∗ G) r) (fun v _ s _ r => v = .ret .unit ∧ Φ s ∧ (S₁ ∗ G) r) QE
      DivPost.total)
    (hSd : ∀ tys (G : LProp) (QE : OwnQE), LTriple stL
      (Module.call {} writerMod ⟨.fn 1, [.ptr (.val d), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => Φ s ∧ (S₁ ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val x)) ∧ Φ s ∧ (S₁ ∗ G) r) QE DivPost.total)
    (hSq : ∀ tys (G : LProp) (QE : OwnQE), LTriple stL
      (Module.call {} writerMod ⟨.fn 1, [.ptr (.val q), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => Φ s ∧ (S₁ ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val x)) ∧ Φ s ∧ (S₁ ∗ G) r) QE DivPost.total)
    (hpop : ∀ (F : LProp) (QE : OwnQE), LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ r => Φ s ∧ F r) (fun _ _ s _ r => Rel s₀ s ∧ F r) QE DivPost.total) :
    LTriple stL (runBM (fnBody {} writerMod (Module.call {} writerMod) 4 writerMod.f4)
        (0, ctsArgs d q n))
      (fun _ s _ r => Φ s ∧ S₀ r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 1)) ∧ Rel s₀ s) ∧ S₁ r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut0 (ctsArgs d q n) Φ S₀) (fun _ => 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hΦ, hS⟩ => ⟨rfl, hΦ, hS⟩
  match l with
  | 0 =>
    llvm_lvcgen [cut0] specs [hC, hSd, hSq, hpop] using htop, hpd, hpq
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

end

section
variable [Who]

/-- The activations `bindRoots` prunes the arguments' roots over, entering `copy_then_sums`. -/
abbrev ctsActs (s₀ : St) : List Act :=
  (writerMod.f4.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `copy_then_sums`'s body receives at parameter `i` for the caller's `p`. -/
abbrev ctsArg (p : Ptr) (s₀ : St) (i : Nat) : Ptr :=
  { p.pruneRoots (ctsActs s₀) with
    tags := .arg s₀.nextAct i .none :: (p.pruneRoots (ctsActs s₀)).tags }

/-- **What `copy_then_sums`'s caller gives** at a state `s`, for the destination `d` and the source
`q` (the bytes `sbs`, read as `xs`), the guards read off the snapshot `m₀`: none of the three
functions active, the snapshot's records, a read and a write through `d` and a read through `q`
passing its activations when `xs` is not empty, both pointers not null with their blocks present,
and the bytes `sbs` read as `xs`. -/
structure CTSPre (m₀ : Mem) (d q : Ptr) (xs : List (BitVec 32)) (sbs : List Byte) (s : St) :
    Prop where
  inact : 1 ∉ s.active ∧ 2 ∉ s.active ∧ 4 ∉ s.active
  glob : (globOf s.mem).blocks = (globOf m₀).blocks
  passD : 0 < xs.length → s.CallerPasses d false ∧ s.CallerPasses d true
  passQ : 0 < xs.length → s.CallerPasses q false
  nn : d.blk ≠ 0 ∧ q.blk ≠ 0
  blkD : (s.mem.meta? d.blk).isSome = true
  blkQ : (s.mem.meta? q.blk).isSome = true
  reads : ReadsInts 32 (globOf s.mem) q sbs xs

/-- **What `copy_then_sums`'s body keeps** inside its call from `s₀`, with `d` and `q` the pointers
it received: `CTSPre`'s facts at them inside the call with the caller's records (`InCallG`), and,
when `copy` has nothing to write, the caller's blocks and bytes. -/
structure CTSInv (s₀ : St) (m₀ : Mem) (d q : Ptr) (xs : List (BitVec 32)) (sbs : List Byte)
    (s : St) : Prop extends InCallG 4 s₀ s where
  glob : (globOf s.mem).blocks = (globOf m₀).blocks
  inact : 1 ∉ s₀.active ∧ 2 ∉ s₀.active
  passD : 0 < xs.length → s.CallerPasses d false ∧ s.CallerPasses d true
  passQ : 0 < xs.length → s.CallerPasses q false
  nn : d.blk ≠ 0 ∧ q.blk ≠ 0
  blkD : (s.mem.meta? d.blk).isSome = true
  blkQ : (s.mem.meta? q.blk).isSome = true
  reads : ReadsInts 32 (globOf s.mem) q sbs xs
  same : xs = [] → s.mem.blocks = s₀.mem.blocks ∧ s.mem.contents = s₀.mem.contents

end

section
variable {w : Who}

variable {s₀ : St} {m₀ : Mem} {d q : Ptr} {xs : List (BitVec 32)} {sbs : List Byte}

/-- The invariant across a callee that leaves `KeptG`, given what it says of the bytes. -/
theorem CTSInv.keptG' {s s' : St} (h : CTSInv s₀ m₀ d q xs sbs s) (hk : KeptG s s')
    (hs : xs = [] → s'.mem.blocks = s₀.mem.blocks ∧ s'.mem.contents = s₀.mem.contents) :
    CTSInv s₀ m₀ d q xs sbs s' :=
  { h.toInCallG.keptG hk with
    glob := hk.blocks.trans h.glob
    inact := h.inact
    passD := fun h0 => ⟨keptGStable_callerPasses d false _ _ (h.passD h0).1 hk,
      keptGStable_callerPasses d true _ _ (h.passD h0).2 hk⟩
    passQ := fun h0 => keptGStable_callerPasses q false _ _ (h.passQ h0) hk
    nn := h.nn
    blkD := hk.meta_isSome h.blkD
    blkQ := hk.meta_isSome h.blkQ
    reads := h.reads.congr hk.blocks
    same := hs }

theorem CTSInv.keptG (hx : 0 < xs.length) {s s' : St} (h : CTSInv s₀ m₀ d q xs sbs s)
    (hk : KeptG s s') : CTSInv s₀ m₀ d q xs sbs s' :=
  h.keptG' hk fun h0 => absurd hx (by simp [h0])

theorem CTSInv.keptR {s s' : St} (h : CTSInv s₀ m₀ d q xs sbs s) (hk : St.KeptR s s') :
    CTSInv s₀ m₀ d q xs sbs s' :=
  h.keptG' (keptG_of_keptR hk) fun h0 =>
    ⟨hk.blocks.trans (h.same h0).1, hk.contents.trans (h.same h0).2⟩

theorem CTSInv.active {s : St} (h : CTSInv s₀ m₀ d q xs sbs s) :
    1 ∉ s.active ∧ 2 ∉ s.active := by
  rw [h.inCall.active_eq]; simpa using h.inact

theorem CTSInv.inCallKept (hx : xs = []) {s : St} (h : CTSInv s₀ m₀ d q xs sbs s) :
    InCallKept 4 s₀ s :=
  h.toInCallG.inCallKept (h.same hx).1 (h.same hx).2

end

section
variable {w : Who}

theorem cts_rootVals (d q : Ptr) (hd : d.blk ≠ 0) (hq : q.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} writerMod.f4 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] s₀ =
      [.ptr (.val (ctsArg d s₀ 0)), .ptr (.val (ctsArg q s₀ 1)), .int 32 (.val n)] := by
  root_simp [hd, hq, ctsActs]

/-- **`copy_then_sums`'s call from its body**, the entry's checks from `CTSPre`: for a body proved
from the state entering it, at the pointers it receives, with the invariant `CTSInv` there. -/
theorem cts_call_of (d q : Ptr) (xs : List (BitVec 32)) (sbs : List Byte) (n : BitVec 32)
    (tys : List Ty) (m₀ : Mem) (s₀ : St) (F : LProp)
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    (hbody : LTriple stL (runBM (fnBody {} writerMod (Module.call {} writerMod) 4 writerMod.f4)
          (0, ctsArgs (ctsArg d s₀ 0) (ctsArg q s₀ 1) n))
        (fun _ s _ r => CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧ F r) Q
        (fun _ _ _ _ => False) DivPost.total) :
    LTriple stL (Module.call {} writerMod ⟨.fn 4, [.ptr (.val d), .ptr (.val q),
        .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ CTSPre m₀ d q xs sbs s) ∧ F r) Q
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_of_body (cfg := {}) (A := fun s => s = s₀ ∧ CTSPre m₀ d q xs sbs s)
    writerMod.get_f4 rfl (fun s ⟨_, h⟩ => ⟨NorecOK.of_not_mem h.inact.2.2,
      .cons (ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta h.blkD rfl rfl rfl rfl))
      (.cons (ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta h.blkQ rfl rfl rfl rfl))
      (.cons (Or.inl rfl) (.nil _ _))), trivial⟩) fun s ⟨hs, h⟩ => ?_
  subst hs
  obtain ⟨hd0, hq0⟩ := h.nn
  have hroot : rootsNeeded {} writerMod.f4 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)] =
      true := by root_simp [hd0]
  have he := EnteredR.enter (f := 4) s hroot
  have hm : (enterR {} 4 writerMod.f4 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)]
      s).2.mem.blocks = s.mem.blocks := by rw [enterR_mem]; rfl
  have hct : (enterR {} 4 writerMod.f4 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)]
      s).2.mem.contents = s.mem.contents := by rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ s.acts, c ∈ ctsActs s := fun c hc => List.mem_cons_of_mem _ hc
  have hgl := globOf_blocks_congr hm
  have hmeta : ∀ c, ((enterR {} 4 writerMod.f4 {} [.ptr (.val d), .ptr (.val q),
      .int 32 (.val n)] s).2.mem.meta? c).isSome = (s.mem.meta? c).isSome := fun c => by
    rw [he.meta_eq]
  have hρ' : (enterR {} 4 writerMod.f4 {} [.ptr (.val d), .ptr (.val q), .int 32 (.val n)]
      s).1.toArray = ctsArgs (ctsArg d s 0) (ctsArg q s 1) n := by
    rw [enterR_of_rooted s hroot]; simp only [cts_rootVals d q hd0 hq0 n s]
  rw [hρ']
  exact hbody.pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸
    { InCallG.enter he hm with
      glob := hgl.trans h.glob
      inact := ⟨h.inact.1, h.inact.2.1⟩
      passD := fun hx => ⟨StG.CallerPasses.ofEntered he (h.passD hx).1 hacts rfl rfl
          (by root_simp [hd0, hq0]),
        StG.CallerPasses.ofEntered he (h.passD hx).2 hacts rfl rfl (by root_simp [hd0, hq0])⟩
      passQ := fun hx => StG.CallerPasses.ofEntered he (h.passQ hx) hacts rfl rfl
        (by root_simp [hd0, hq0])
      nn := ⟨hd0, hq0⟩
      blkD := by rw [hmeta]; exact h.blkD
      blkQ := by rw [hmeta]; exact h.blkQ
      reads := h.reads.congr hgl
      same := fun _ => ⟨hm, hct⟩ }, hr⟩

end

/-! ### The callees' contracts at `copy_then_sums`'s call sites -/

section
variable {w : Who}

variable {s₀ : St} {m₀ : Mem} {xs : List (BitVec 32)} {sbs : List Byte}

/-- `copy_local` at its call site: the destination's slots and the source's bytes, in two blocks
(`copy`'s parameters are `noalias`, checked exactly: `CopyExact.copy_local`). -/
theorem cts_copy (d q : Ptr) (π : Perm) (n : BitVec 32) (hx : 0 < xs.length)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hb : d.blk ≠ q.blk) (tys : List Ty)
    (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 2, [.ptr (.val (ctsArg d s₀ 0)),
        .ptr (.val (ctsArg q s₀ 1)), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        ((ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) ∗ G) r)
      (fun v _ s _ r => v = .ret .unit ∧ CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        ((ownIntsG m₀ 32 d Perm.full .write 4 xs ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) ∗
          G) r) QE DivPost.total :=
  (ltripleL_call_keep (Φ := CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs) (R := KeptG)
    (fun _ h => ⟨h.active.2, ⟨(h.passD hx).2, h.passQ hx⟩, GuardsKept.of_blocks h.glob, h.reads⟩)
    (fun _ _ h hk => h.keptG hx hk)
    (fun s₁ => CopyExact.copy_local writerMod 2 get_copy (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs n hL hn
      hb tys π sbs m₀ s₁) G QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ =>
      ⟨hΦ, SepTactic.of_eq (by rw [ownSlotsG_argRoot, ownStoredG_argRoot]) hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ =>
      ⟨hv, hΦ, SepTactic.of_eq (by rw [ownIntsG_argRoot, ownStoredG_argRoot]) hr⟩)
    (fun _ _ _ _ h => h)

/-- `sum_call_bytes` at its call site on the destination after `copy`: its data bytes, read as
`xs`, at full permission, the source beside them. -/
theorem cts_sumD (d q : Ptr) (π : Perm) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (hokD : IntsOK m₀ 32 d 4 xs.length .write)
    (tys : List Ty) (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 1, [.ptr (.val (ctsArg d s₀ 0)), .int 32 (.val n)],
        tys, {}⟩)
      (fun _ s _ r => CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        ((ownIntsG m₀ 32 d Perm.full .write 4 xs ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) ∗
          G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (psum xs xs.length))) ∧
        CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        ((ownIntsG m₀ 32 d Perm.full .write 4 xs ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) ∗
          G) r) QE DivPost.total := by
  have hR : ∀ g, ReadsInts 32 g (ctsArg d s₀ 0) (intBytes 32 xs) xs := fun g =>
    readsInts_intBytes (by decide) g _ xs
      (Nat.lt_of_lt_of_le hokD.lt (by decide) :
        d.off.toNat + xs.length * (Ty.int 32).storeSize < 2 ^ 64)
  exact (ltripleL_call_keep (Φ := CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs)
    (R := St.KeptR)
    (fun _ h => ⟨h.active.1, fun h0 => (h.passD h0).1, GuardsKept.of_blocks h.glob, hR _⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => sum_call_bytes writerMod 1 get_sum (ctsArg d s₀ 0) Perm.full (intBytes 32 xs) xs n
      hL hn hov tys m₀ s₁) (ownStoredG m₀ 32 q π .read 4 xs.length sbs ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, x1, g, hj, ⟨y1, y2, hj', ⟨_, h1⟩, h2⟩, hg⟩ => by
      refine ⟨hΦ, ?_⟩
      rw [← sep_assoc]
      exact ⟨x1, g, hj, ⟨y1, y2, hj',
        ⟨hokD.toRead.retag rfl rfl (Ptr.masksKept_argRoot d _ _ _ _), h1⟩, h2⟩, hg⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => by
      refine ⟨hv, hΦ, ?_⟩
      rw [← sep_assoc] at hr
      obtain ⟨x1, g, hj, ⟨y1, y2, hj', ⟨_, h1⟩, h2⟩, hg⟩ := hr
      exact ⟨x1, g, hj, ⟨y1, y2, hj', ⟨hokD, h1⟩, h2⟩, hg⟩)
    (fun _ _ _ _ h => h)

/-- `sum_call_bytes` at its call site on the source, the destination beside it. -/
theorem cts_sumQ (d q : Ptr) (π : Perm) (n : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : NoOv xs) (T : LProp) (tys : List Ty) (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 1, [.ptr (.val (ctsArg q s₀ 1)), .int 32 (.val n)],
        tys, {}⟩)
      (fun _ s _ r => CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        ((T ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (psum xs xs.length))) ∧
        CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        ((T ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) ∗ G) r) QE DivPost.total :=
  (ltripleL_call_keep (R := St.KeptR)
    (fun _ h => ⟨h.active.1, h.passQ, GuardsKept.of_blocks h.glob, h.reads⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => sum_call_bytes writerMod 1 get_sum (ctsArg q s₀ 1) π sbs xs n hL hn hov tys m₀ s₁)
    (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ =>
      ⟨hΦ, SepTactic.of_eq (by (try rw [ownStoredG_argRoot]); ac_rfl) hr⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ =>
      ⟨hv, hΦ, SepTactic.of_eq (by (try rw [ownStoredG_argRoot]); ac_rfl) hr⟩)
    (fun _ _ _ _ h => h)

/-- `copy_local_nil` at its call site: empty arrays, `T` passing. -/
theorem cts_copyNil (d q : Ptr) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
    (T : LProp) (tys : List Ty) (G : LProp) (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 2, [.ptr (.val (ctsArg d s₀ 0)),
        .ptr (.val (ctsArg q s₀ 1)), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧ (T ∗ G) r)
      (fun v _ s _ r => v = .ret .unit ∧ CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧
        (T ∗ G) r) QE DivPost.total :=
  (ltripleL_call_keep (R := St.KeptR) (fun _ h => ⟨h.active.2, h.nn, h.blkD, h.blkQ⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => CopyExact.copy_local_nil writerMod 2 get_copy (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs hx n
      hL tys s₁) (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ => ⟨hΦ, by rwa [emp_sep]⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => ⟨hv, hΦ, by rwa [emp_sep] at hr⟩)
    (fun _ _ _ _ h => h)

/-- `sum_call_nil` at its call site, on either pointer: an empty array, `T` passing. -/
theorem cts_sumNil (d q p : Ptr) (hp : p = ctsArg d s₀ 0 ∨ p = ctsArg q s₀ 1) (hx : xs = [])
    (n : BitVec 32) (hL : xs.length = n.toNat) (T : LProp) (tys : List Ty) (G : LProp)
    (QE : OwnQE) :
    LTriple stL (Module.call {} writerMod ⟨.fn 1, [.ptr (.val p), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧ (T ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (psum xs xs.length))) ∧
        CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs s ∧ (T ∗ G) r) QE DivPost.total :=
  (ltripleL_call_keep (R := St.KeptR)
    (fun _ h => ⟨h.active.1, by rcases hp with rfl | rfl; exact h.blkD; exact h.blkQ⟩)
    (fun _ _ h hk => h.keptR hk)
    (fun s₁ => sum_call_nil writerMod 1 get_sum p xs hx n hL tys s₁) (T ∗ G) QE).conseq
    (fun _ _ _ _ ⟨hΦ, hr⟩ => ⟨hΦ, by rwa [emp_sep]⟩)
    (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => ⟨hv, hΦ, by rwa [emp_sep] at hr⟩)
    (fun _ _ _ _ h => h)

end

section
variable {w : Who}

/-- **`copy_then_sums` over owned memory**: total correctness, relative to its caller. From a
caller state `s₀` that gives `CTSPre` (none of the three functions active, the reads and writes
through `dst` and the reads through `src` passing its activations), with `dst`'s `|xs|` `int`
slots owned in full whatever they hold (`ownSlotsG`, `xs` not empty) and the bytes `sbs` stored
from `src` owned at `π` and read as `xs` (`ownStoredG`), both with their guards off the snapshot
`m₀`, in two blocks (`copy`'s `noalias` parameters, checked exactly), the call returns `1` (the
two sums are equal), leaves `xs` in `dst` (`ownIntsG`), gives `src`'s bytes back and the caller its
stack and records (`KeptG`); no run has UB or diverges.
Any other owned memory passes the call. Proved with `copy_local` and `sum_call_bytes` at the call
sites, without unfolding either callee. -/
theorem copy_then_sums_local (d q : Ptr) (π : Perm) (sbs : List Byte) (xs : List (BitVec 32))
    (n : BitVec 32) (hx : 0 < xs.length) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : NoOv xs) (hb : d.blk ≠ q.blk) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 4, [.ptr (.val d), .ptr (.val q),
        .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ CTSPre m₀ d q xs sbs s) ∧
        (ownSlotsG m₀ d xs.length [] ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 1)) ∧ KeptG s₀ s) ∧
        (ownIntsG m₀ 32 d Perm.full .write 4 xs ∗ ownStoredG m₀ 32 q π .read 4 xs.length sbs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => sep_elim_left hp.2 fun _ h => h.1) fun hokD => ?_
  exact cts_call_of d q xs sbs n tys m₀ s₀ _
    (cts_body_of (ctsArg d s₀ 0) (ctsArg q s₀ 1) n (psum xs xs.length) s₀
      (CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs sbs) KeptG _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkD) (fun _ h => ptrArgsOK_of_meta h.blkQ)
      (cts_copy d q π n hx hL hn hb) (cts_sumD d q π n hL hn hov hokD)
      (cts_sumQ d q π n hL hn hov _)
      (fun F QE => ltripleL_popFrame_keptG s₀ _ (fun _ h => h.toInCallG) F QE _))

/-- **`copy_then_sums` on empty arrays**, owning nothing: the call returns `1` and gives the
caller its stack, blocks and bytes back (`St.KeptR`). -/
theorem copy_then_sums_local_nil (d q : Ptr) (xs : List (BitVec 32)) (hx : xs = [])
    (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} writerMod ⟨.fn 4, [.ptr (.val d), .ptr (.val q),
        .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ CTSPre m₀ d q xs [] s) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 1)) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total :=
  cts_call_of d q xs [] n tys m₀ s₀ _
    (cts_body_of (ctsArg d s₀ 0) (ctsArg q s₀ 1) n (psum xs xs.length) s₀
      (CTSInv s₀ m₀ (ctsArg d s₀ 0) (ctsArg q s₀ 1) xs []) St.KeptR _ _ (fun _ h => h.frame)
      (fun _ h => ptrArgsOK_of_meta h.blkD) (fun _ h => ptrArgsOK_of_meta h.blkQ)
      (cts_copyNil d q hx n hL _) (cts_sumNil d q _ (.inl rfl) hx n hL _)
      (cts_sumNil d q _ (.inr rfl) hx n hL _)
      (fun F QE => ltripleL_popFrame_kept s₀ _ (fun _ h => h.inCallKept hx) F QE _))

/-- **`dst`'s slots and `src`'s stored bytes, in two blocks**, owned together, from the arrays as
loads see them (`Copy.Arrs`, not empty): the slots whatever they hold with their write guards
(`ownSlotsG`), the source's bytes with its read guards. -/
theorem own_cts {m : Mem} {d q : Ptr} {xs : List (BitVec 32)} (hA : Copy.Arrs d q xs m)
    (hx : 0 < xs.length) (hb : d.blk ≠ q.blk)
    (hf : NoArgFrag (storedBytes m q (xs.length * 4))) :
    own (ownSlotsG m d xs.length [] ∗
      ownStoredG m 32 q Perm.full .read 4 xs.length (storedBytes m q (xs.length * 4))) m :=
  own_mono (fun _ ⟨a, b, hj, ha, hb'⟩ => ⟨a, b, hj,
      ⟨IntArrU.intsOK hA.2, _, fun _ h => absurd h (by simp), ha⟩, ⟨IntArr.intsOK hA.1, hb'⟩⟩)
    (own_sep_blockPt hb (fun l h1 h2 => hb (h1.1.symm.trans h2.1))
      (own_cells_of_intArrU hA.2 hx) (own_storedInts_of_intArr (wd := 32) (by decide) hA.1 hx hf).1)

/-- **`copy_then_sums`, total correctness, relative to its caller, from any caller that lets its
accesses pass**: from a caller state where none of `sum`, `copy` and `copy_then_sums` is active,
whose activations let a read and a write through `dst` and a read through `src` pass
(`StG.CallerPasses`) and whose memory is well-formed (`Mem.Wf`), with `src` holding the `int`s
`xs` (no partial sum overflowing), `dst` as many writable `int` slots in another block whatever
they hold (`Copy.Arrs`: a fresh `alloca` included; both may carry roots), the source's bytes holding
no fragment of a pointer based on a parameter (`NoArgFrag`: an integer load of one reads an address a
live `captures` may keep private), `n = |xs|`, after `copy`
the sums of `dst` and `src` are equal: the call returns `1`, leaves `xs` in `dst` and writes
nothing else, its caller's stack kept (`St.WritesOnlyR (Copy.wset d xs)`). From the native
contracts: `copy_then_sums_local` (the two-array reading, `triple_of_ltripleL_writer2`) and
`copy_then_sums_local_nil`. -/
theorem copy_then_sums_rel (d q : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hb : d.blk ≠ q.blk) (hov : NoOv xs)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ (1 ∉ s.active ∧ 2 ∉ s.active ∧ 4 ∉ s.active) ∧
      ((s.CallerPasses d false ∧ s.CallerPasses d true) ∧ s.CallerPasses q false) ∧
      Copy.Arrs d q xs s.mem ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call {} writerMod ⟨.fn 4, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 1)) ∧ St.WritesOnlyR (Copy.wset d xs) s₀ s ∧
      IntArrW s.mem 32 4 4 d xs; ET⦄ := by
  refine ⟨fun o s h ⟨hs, ⟨h1, h2, h4⟩, ⟨hcd, hcq⟩, hA, hwf, hf⟩ => ?_⟩
  subst hs
  have hpre : ∀ sbs, ReadsInts 32 (globOf s.mem) q sbs xs → CTSPre s.mem d q xs sbs s :=
    fun _ hR => ⟨⟨h1, h2, h4⟩, rfl, fun _ => hcd, fun _ => hcq, ⟨hA.2.1.1, hA.1.1.1⟩,
      hA.2.1.blk_isSome, hA.1.1.blk_isSome, hR⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    have hW0 : IntArrW s.mem 32 4 4 d [] :=
      ⟨⟨hA.2.1, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    refine (triple_of_ltripleL_pure (copy_then_sums_local_nil d q [] rfl n hL tys s.mem s)
      (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
      (fun _ _ _ ⟨_, hs', _⟩ => by
        subst hs'
        exact ⟨hwf, ⟨rfl, hpre []
          ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ h => nomatch h⟩⟩, own_emp _⟩)
      (fun _ _ _ _ _ _ _ _ ⟨hv, hk⟩ =>
        ⟨hv, hk.writesOnlyR _, IntArrW.congr hW0 hk.blocks hk.contents⟩)).le_wp o s h
      ⟨rfl, rfl, rfl⟩
  · have hown : own ((fun r => ∃ f, blockPt (cellsIn d.blk d.off.toNat (xs.length * 4)) Perm.full f
          d.blk Perm.full .alive r) ∗
        ownStoredG s.mem 32 q Perm.full .read 4 xs.length (storedBytes s.mem q (xs.length * 4)))
        s.mem :=
      own_mono (fun _ ⟨a, b, hj, ⟨_, f, _, ha⟩, hb'⟩ => ⟨a, b, hj, ⟨f, ha⟩, hb'⟩) (own_cts hA hpos hb hf)
    refine (triple_of_ltripleL_writer2 (d := d) (n := xs.length * 4)
      (S := ownStoredG s.mem 32 q Perm.full .read 4 xs.length (storedBytes s.mem q (xs.length * 4)))
      (R := ownIntsG s.mem 32 d Perm.full .write 4 xs)
      (A := fun _ s' _ => (s' = s ∧ CTSPre s.mem d q xs (storedBytes s.mem q (xs.length * 4)) s') ∧
        IntsOK s.mem 32 d 4 xs.length .write)
      (B := fun v _ s' _ => v = .ret (.int 32 (.val 1)) ∧ KeptG s s')
      (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = h) (EΦ := fun _ _ _ => False)
      ((copy_then_sums_local d q Perm.full (storedBytes s.mem q (xs.length * 4)) xs n hpos hL hn hov
        hb tys s.mem s).pre fun _ _ _ _ ⟨⟨hP, hok⟩, a, b, hj, ⟨f, hf⟩, hb'⟩ =>
          ⟨hP, a, b, hj, ⟨hok, f, fun _ h => absurd h (by simp), hf⟩, hb'⟩)
      (fun _ _ h h' => blockPt_unique h.2 h'.2) (fun _ h => ⟨Perm.full, h.2.2.2.1⟩)
      (fun _ s' _ ⟨_, hs', _⟩ => by
        subst hs'
        exact ⟨hwf, ⟨⟨rfl, hpre _ (readsInts32_of_intArr hA.1 hpos hf)⟩, IntArrU.intsOK hA.2⟩, hown⟩)
      (fun _ s' _ ⟨_, hs', _⟩ v _ s'' _ ⟨hv, hk⟩ => by
        subst hs'
        refine ⟨hk.blocks, fun hw' ho hwo => ⟨hv, ⟨hwo, hk.toStackKept⟩, ?_⟩⟩
        have hok := own_elim ho fun _ h => h.1
        exact intArrW_of_own (wd := 32) (by decide) hw' (own_mono (fun _ h => h.2) ho)
          (hok.kept hk.guardsKept) (readsInts_intBytes (by decide) _ _ _ (by
            have := hok.lt; omega)))).le_wp o s h ⟨rfl, rfl, rfl⟩

/-- **`copy_then_sums` from an unattributed caller** (`copy_then_sums_rel` with
`StG.CallerPasses.of_untaggedFree`): from a caller state whose activations restrict no unbased
access, whose ids are fresh and whose memory is well-formed (`Mem.Wf`), `src`'s bytes holding no
fragment of a pointer based on a parameter (`NoArgFrag`), with `dst` and `src`
carrying no root, `dst` holding `|xs|` defined `int`s `ys` (the older statement; its slots are
writable, `IntArrU.of_intArrW`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem copy_then_sums_spec (d q : Ptr) (hd : d.tags = []) (hq : q.tags = [])
    (xs ys : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hy : ys.length = xs.length) (hb : d.blk ≠ q.blk) (hov : NoOv xs) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ (1 ∉ s.active ∧ 2 ∉ s.active ∧ 4 ∉ s.active) ∧
      (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧ IntArr s.mem 32 4 4 q xs ∧
      IntArrW s.mem 32 4 4 d ys ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem q (xs.length * 4))⦄
      Module.call {} writerMod ⟨.fn 4, [.ptr (.val d), .ptr (.val q), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 1)) ∧ St.WritesOnlyR (Copy.wset d xs) s₀ s ∧
      IntArrW s.mem 32 4 4 d xs; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, harr⟩ =>
    (copy_then_sums_rel d q xs n hL hn hb hov tys s₀).le_wp o s h
      ⟨hs, hna, ⟨⟨.of_untaggedFree hu hids hd false (StG.errnoAt_of_none hen),
        .of_untaggedFree hu hids hd true (StG.errnoAt_of_none hen)⟩,
        .of_untaggedFree hu hids hq false
            (StG.errnoAt_of_none hen)⟩, ⟨harr.1, hy ▸ IntArrU.of_intArrW harr.2.1⟩, harr.2.2⟩⟩

end

end BenchProofs.B2.WriterCaller
