import LLVM2Lean.Tests.Bench.B2.Sum
import LLVM2Lean.IR.Own.Globals
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.CallKept.Local
import LLVM2Lean.IR.Spec.Run
import LLVM2Lean.IR.Sem.Harness
import Std.Tactic.Do

/-!
# B2: a whole `-O1` program, `main` calling `sum` on a constant array

```c
__attribute__((noinline)) int sum(const int *a, int n) { … }   // B2's sum
int main(void) {
  int a[4] = {1, 2, 3, 4};
  return sum(a, 4);
}
```
Clang's default `-O1` (Clang 23.1.3, `--target=x86_64-unknown-linux-gnu -std=c11 -S -emit-llvm -O1
-fno-discard-value-names`) of the C above, `sum` as in `bench/b2/src/sum.c`. `sum` is kept out of
line by `noinline` (otherwise `-O1` inlines it and folds `main` to `ret i32 10`); its body is B2's
(`get_sum`). Clang turns the local array into a private constant `@__const.main.a`, gives `main`
`memory(none)` (it touches no memory of its own: reading a constant is exempt,
`LangRef c46feed:2341-2344`) and calls `sum` in a `tail call` with the constant's address, marked
`nonnull` at the call site.

**Contract** (`main_rel`, and `main_spec` from a state with nothing active): `main` returns `10`,
gives its caller its stack, blocks and contents back (`St.KeptR`) and terminates; no UB.

**Proof, over owned memory** (local triples through `stL`, `llvm_lvcgen`, no whole-state proof
underneath): `main_call_bytes` owns the constant's stored bytes with their read guards
(`ownStoredG`) and calls `sum` through `sum`'s native contract (`Sum.sum_call_bytes`), without
unfolding `sum`: the operand `@__const.main.a` through the table of global addresses
(`ltripleL_const_global`, `IR/Own/Globals.lean`), the `nonnull` site check (`PtrArgsOK`), the
call's arguments after it (`triple_checkReturnedArgs_quiet`, `IR/Own/CallBody.lean`, the table's
rule, its condition `Arg.quiet` decided by `rfl`), and `sum`'s reads of the constant
passing `main`'s `memory(none)` activation, which exempts them (`StG.CallerPasses.const`, the
state fact `sum`'s contract asks). `main_rel` and `main_spec` follow with `Mem.Wf` at the call
(`IR/Own/Bridge.lean`): `GlobArr` gives the bytes, owned in full and read as `1, 2, 3, 4`.

**The run** (`main_run`, `main_runAt`): the program's run (`IR.run`: module initialisation, the
call of `main` above the start frame, then the exit processing) returns `10` at every oracle,
from the start of a run, with no assumption. `main_spec` is about the call only; the run adds
initialisation, which establishes `main_spec`'s precondition and cannot fail (`init_pre`: the
global's facts, `GlobArr`, are proved, not assumed; `Mem.Wf` from the empty memory,
`wfK_initModule`), and the exit handlers, of which a module
without declarations registers none (`Module.call_noHandlers`, `LLVM2Lean/IR/Spec/Run.lean`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR
set_option experimental.vcgen true

namespace BenchProofs.B2.Main

open BenchProofs.B2.Sum

ll_def mainMod "; ModuleID = 'main_sum.c'
source_filename = \"main_sum.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@__const.main.a = private unnamed_addr constant [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 16

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable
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

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @sum(ptr noundef nonnull @__const.main.a, i32 noundef 4)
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
variable {w : Who}

/-- The module's `sum` is B2's. -/
theorem get_sum : mainMod.funcs[0]? = some sumMod.f0 := rfl

end

section
variable [Who]

/-- The constant array. -/
abbrev arr : List (BitVec 32) := [1, 2, 3, 4]

end

section
variable {w : Who}

theorem arr_noOv : NoOv arr := by unfold NoOv; decide

end

section
variable [Who]

/-- **What `initModule` gives about `@__const.main.a`** (`init_pre`, at `p1`): global `0`'s address
is `p`, without roots, at offset `0` of a block of kind `const` with a nonzero address, holding
`1, 2, 3, 4`. -/
structure GlobArr (s : St) (p : Ptr) : Prop where
  table : s.addrs.globals[0]? = some p
  tags : p.tags = []
  off : p.off = 0
  blk : ∃ k, s.mem.meta? p.blk = some k ∧ k.kind = .const ∧ k.addr ≠ 0
  arr : IntArr s.mem 32 4 4 p arr
  /-- The stored bytes are data (`NoArgFrag`): an integer load of a fragment of a pointer based on
  a parameter is refused while that parameter's `captures` keeps its address private. -/
  noFrag : Own.NoArgFrag (Own.storedBytes s.mem p (Main.arr.length * 4))

end

/-! ## `main` over owned memory -/

section Native

open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

section
variable [Who]

/-- **What `main`'s caller holds of the constant**, `bs` its stored bytes: global `0`'s address is
`p`, without roots, at offset `0` of a block of kind `const` with a nonzero address; the read
guards of the snapshot `m₀` kept (`GuardsKept`), the bytes read as `1, 2, 3, 4` (`ReadsInts`). -/
structure GlobB (m₀ : Mem) (p : Ptr) (bs : List Byte) (s : St) : Prop where
  table : s.addrs.globals[0]? = some p
  tags : p.tags = []
  off : p.off = 0
  blk : ∃ k, s.mem.meta? p.blk = some k ∧ k.kind = .const ∧ k.addr ≠ 0
  kept : GuardsKept m₀ s.mem
  reads : ReadsInts 32 (globOf s.mem) p bs arr

/-- **The state inside `main`** (entered from `s₀`), what the call of `sum` keeps: inside the call
with the caller's blocks and contents (`InCallKept`), the constant's address nonzero (the `nonnull`
site), `sum`'s reads of it passing `main`'s activation (`StG.CallerPasses.const`: a constant is
exempt from `main`'s `memory(none)`), the snapshot's guards and the bytes read as `1, 2, 3, 4`. -/
structure MFrB (s₀ : St) (m₀ : Mem) (p : Ptr) (bs : List Byte) (s : St) : Prop
    extends InCallKept 1 s₀ s where
  addr : ∃ ad, s.mem.addrOf p = some ad ∧ ad ≠ 0
  pass : s.CallerPasses p false
  kept : GuardsKept m₀ s.mem
  reads : ReadsInts 32 (globOf s.mem) p bs arr

/-- **`main`'s block's state at its entry**: `MFrB` and the table's entry for `@__const.main.a`,
which the operand reads and a call does not promise to keep (`St.KeptR` says nothing of the
table). -/
structure MFrT (s₀ : St) (m₀ : Mem) (p : Ptr) (bs : List Byte) (s : St) : Prop
    extends MFrB s₀ m₀ p bs s where
  table : s.addrs.globals[0]? = some p

/-- The cut map of `main`'s one block: block 0 from the entry, `Φ` on the state, the owned memory
`S`. -/
def cutM (Φ : St → Prop) (S : LProp) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[] ∧ Φ s ∧ S r
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem MFrB.keptR {s₀ : St} {m₀ : Mem} {p : Ptr} {bs : List Byte} (s s' : St)
    (h : MFrB s₀ m₀ p bs s) (hk : St.KeptR s s') : MFrB s₀ m₀ p bs s' :=
  ⟨h.toInCallKept.keptR hk,
    by
      obtain ⟨ad, had, h0⟩ := h.addr
      exact ⟨ad, by simpa [Mem.addrOf, Mem.meta?, hk.blocks] using had, h0⟩,
    h.pass.keptR hk, h.kept.trans (.of_blocks (globOf_blocks_congr hk.blocks)),
    h.reads.congr (globOf_blocks_congr hk.blocks)⟩

/-- **`sum_call_bytes` in the walk's normal form**, at `main`'s call: the guards a hypothesis, the
bytes the owned resource. -/
theorem sum_call_main (p : Ptr) (π : Perm) (bs : List Byte) (tys : List Ty) (m₀ : Mem)
    (hA : IntsOK m₀ 32 p 4 arr.length .read) (s₀ : St) :
    LTriple stL (Module.call {} mainMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val 4#32)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ (0 < arr.length → s.CallerPasses p false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) p bs arr) ∧ ownArr p π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 10)) ∧ St.KeptR s₀ s) ∧ ownArr p π bs r)
      (fun _ _ _ _ => False) DivPost.total :=
  (sum_call_bytes mainMod 0 get_sum p π bs arr 4#32 rfl rfl arr_noOv tys m₀ s₀).conseq
    (fun _ _ _ _ ⟨ha, hr⟩ => ⟨ha, hA, hr⟩) (fun _ _ _ _ _ ⟨⟨hv, hk⟩, _, hr⟩ => ⟨⟨hv, hk⟩, hr⟩)
    (fun _ _ _ _ h => h)

/-- **`main`'s block**, inside the call from `s₀`, over the constant's stored bytes owned at `π`:
the operand `@__const.main.a` (`ltripleL_const_global` at the table's entry), the `tail call` of
`sum` through `sum_call_bytes` (the `nonnull` site check `PtrArgsOK`, the hide and reveal of a frame
that owns no block), the exit. It returns `10`, gives the bytes back and the caller its state
(`St.KeptR s₀`). -/
theorem mainBlk (p : Ptr) (π : Perm) (bs : List Byte) (s₀ : St) (m₀ : Mem)
    (hA : IntsOK m₀ 32 p 4 arr.length .read) (h0 : 0 ∉ s₀.active) :
    LTriple stL (runBM (fnBody {} mainMod (Module.call {} mainMod) 1 mainMod.f1) (0, #[]))
      (fun _ s _ r => MFrT s₀ m₀ p bs s ∧ ownArr p π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 10)) ∧ St.KeptR s₀ s) ∧ ownArr p π bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, MFrT s₀ m₀ p bs s → TopFrameEmpty s.mem := fun _ h => h.frame
  have hB : ∀ s, MFrB s₀ m₀ p bs s → TopFrameEmpty s.mem := fun _ h => h.frame
  have hptr : ∀ s, MFrT s₀ m₀ p bs s →
      PtrArgsOK s.mem [{ noundef := true, nonnull := true }, { noundef := true }] p :=
    fun _ h => by obtain ⟨ad, had, hz⟩ := h.addr; exact PtrArgsOK.of_addr rfl rfl had hz
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} mainMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val 4#32)], tys, {}⟩)
        (fun _ s _ r => MFrT s₀ m₀ p bs s ∧ (ownArr p π bs ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val 10)) ∧ MFrB s₀ m₀ p bs s ∧ (ownArr p π bs ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    (ltripleL_call_keep (fun s (h : MFrB s₀ m₀ p bs s) =>
      ⟨by rw [h.inCall.active_eq]; simpa using h0, fun _ => h.pass, h.kept, h.reads⟩)
      MFrB.keptR (sum_call_main p π bs tys m₀ hA) G QE).pre
      fun _ _ _ _ ⟨h, hr⟩ => ⟨h.toMFrB, hr⟩
  refine (LTriple.runBM_total (cutM (MFrT s₀ m₀ p bs) (ownArr p π bs)) (fun _ => 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hΦ, hS⟩ => ⟨rfl, hΦ, hS⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutM] specs [ltripleL_const_global 0 p (MFrT s₀ m₀ p bs) (fun _ h => h.table),
      hcall, ltripleL_popFrame_kept s₀ (MFrB s₀ m₀ p bs) (fun _ h => h.toInCallKept)]
      using hT, hB, hptr
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`main`'s state at its entry** from a caller state `s₀` that holds the constant (`GlobB`),
whose activation ids are fresh and whose activations mark no parameter `noalias`: `MFrT`, with
`sum`'s reads of the constant passing every activation (`StG.CallerPasses.const`). -/
theorem main_enter (p : Ptr) (m₀ : Mem) (bs : List Byte) (s₀ : St) (hids : s₀.IdsBelow)
    (hna : s₀.acts.all (fun a => a.params.all (!·.noalias)) = true) (hg : GlobB m₀ p bs s₀) :
    MFrT s₀ m₀ p bs (enterR {} 1 mainMod.f1 {} [] s₀).2 := by
  have hroot : rootsNeeded {} mainMod.f1 {} [] = false := by root_simp
  have hi := InCallR.enter {} 1 mainMod.f1 {} [] s₀
  rw [enterR_of_unrooted s₀ hroot] at hi ⊢
  obtain ⟨k, hk, hkc, hka⟩ := hg.blk
  have hm : (enterSt {} 1 (mainMod.f1.attrs.meet {}) s₀).mem.blocks = s₀.mem.blocks := rfl
  have hk' : (enterSt {} 1 (mainMod.f1.attrs.meet {}) s₀).mem.meta? p.blk = some k := by
    simp only [Mem.meta?, hm]; exact hk
  have hacts : (enterSt {} 1 (mainMod.f1.attrs.meet {}) s₀).acts =
      (mainMod.f1.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts := rfl
  refine ⟨⟨⟨hi, enterSt_topFrameEmpty .., hm, rfl⟩,
    ⟨k.addr + p.off, by simp [Mem.addrOf, hk'], by rw [hg.off]; simpa using hka⟩,
    StG.CallerPasses.const (idsBelow_of_enter hacts hi.nextAct hids) hg.tags hk' (Or.inl hkc) ?_
      (St.errnoAt_of_meta hk' (by rw [hkc]; rfl)),
    hg.kept.trans (.of_blocks (globOf_blocks_congr hm)), hg.reads.congr (globOf_blocks_congr hm)⟩,
    hg.table⟩
  rw [hacts]
  simpa [FnAttrs.act] using hna

/-- **`main` over the constant's stored bytes**, total correctness, relative to its caller
(entered as Clang emits it, `memory(none)`, without a root: it has no argument): from a caller
state `s₀` where neither function is active (both `norecurse`), whose activation ids are fresh,
whose activations mark no parameter `noalias` (what lets every activation exempt the constant's
reads), which holds the constant's address in its table and the bytes `bs` stored there read as
`1, 2, 3, 4` (`GlobB`), owned at `π` with their read guards (`ownStoredG`), the call returns `10`,
gives the bytes back and the caller its stack, blocks and contents (`St.KeptR`); no run has UB or
diverges. Any other owned memory passes the call. Proved with `sum`'s contract at its call site,
without unfolding `sum`. -/
theorem main_call_bytes (p : Ptr) (π : Perm) (bs : List Byte) (tys : List Ty) (m₀ : Mem)
    (s₀ : St) :
    LTriple stL (Module.call {} mainMod ⟨.fn 1, [], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ s.IdsBelow ∧
        s.acts.all (fun a => a.params.all (!·.noalias)) = true ∧ GlobB m₀ p bs s) ∧
        ownStoredG m₀ 32 p π .read 4 arr.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 10)) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 p π .read 4 arr.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases h0 : 0 ∈ s₀.active
  · exact LTriple.of_false fun _ s _ _ ⟨⟨hs, h0', _⟩, _⟩ => by subst hs; exact h0' h0
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn mainMod.get_f1 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[] ∧ MFrT s₀ m₀ p bs s ∧ ownStoredG m₀ 32 p π .read 4 arr.length bs r)
    ((ltripleL_enterFn {} mainMod 1 [] {}
      (Ψ := fun ρ _ s _ => ρ = #[] ∧ MFrT s₀ m₀ p bs s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 p π .read 4 arr.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, _, h1, hids, hna, hg⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR mainMod.get_f1 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem h1, .nil _ _, trivial, ?_, main_enter p m₀ bs s hids hna hg⟩
    have hroot : rootsNeeded {} mainMod.f1 {} [] = false := by root_simp
    rw [enterR_of_unrooted s hroot]
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact (mainBlk p π bs s₀ m₀ hA h0).conseq
      (fun _ _ _ _ ⟨hI, _, hr⟩ => ⟨hI, hr⟩) (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, hA, hr⟩)
      (fun _ _ _ _ h => h)

/-! ## The whole-state statements, from the native contract

`GlobArr` holds the constant as loads see it (`IntArr`): its stored bytes, owned in full and read
as `1, 2, 3, 4` (`own_storedInts32G_of_intArr`, `readsInts32_of_intArr`), read off the caller's own
state (the snapshot is `s₀.mem`, so `GuardsKept` holds by reflexivity). The one added hypothesis is
`Mem.Wf` at the call: a local triple says nothing of a memory outside the invariant. -/

/-- **`main`, total correctness, relative to its caller** (entered as Clang emits it,
`memory(none)`, without a root: it has no argument): from a caller state `s₀` with a well-formed
memory where neither function is active (both `norecurse`), whose activation ids are fresh, whose
activations mark no parameter `noalias` (what lets every activation exempt the constant's reads,
`StG.CallerPasses.const`), and where the table and memory hold the constant (`GlobArr`), the call
returns `10` and gives the caller its stack, blocks and contents back (`St.KeptR`); no run has UB
or diverges. From the native contract `main_call_bytes`. -/
theorem main_rel (p : Ptr) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ s.IdsBelow ∧
      s.acts.all (fun a => a.params.all (!·.noalias)) = true ∧ GlobArr s p ∧ s.mem.Wf⦄
      Module.call {} mainMod ⟨.fn 1, [], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 10)) ∧ St.KeptR s₀ s; ET⦄ :=
  triple_of_ltripleL_pure
    (main_call_bytes p Perm.full (storedBytes s₀.mem p (arr.length * 4)) tys s₀.mem s₀)
    (fun _ s _ ⟨hs, h0, h1, hids, hna, hg, hW⟩ => by
      subst hs
      exact ⟨hW, ⟨rfl, h0, h1, hids, hna, ⟨hg.table, hg.tags, hg.off, hg.blk, .refl _,
        readsInts32_of_intArr hg.arr (by decide) hg.noFrag⟩⟩, own_storedInts32G_of_intArr hg.arr (by decide)
        hg.noFrag⟩)
    (fun _ _ _ _ _ _ _ _ h => h)

/-- **`main`'s call contract from a state with nothing active**: total correctness and no UB,
from any state with a well-formed memory, nothing active and no activation (a run's start has
both, and keeps them through `initModule`), whose table and memory hold the constant (`GlobArr`,
which `initModule` establishes: `init_pre`). The run of the program, exit processing included, is
`main_run`. -/
theorem main_spec (p : Ptr) (tys : List Ty) :
    ⦃fun _ s _ => s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ GlobArr s p ∧ s.mem.Wf⦄
      Module.call {} mainMod ⟨.fn 1, [], tys, {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val 10)); ET⦄ :=
  ⟨fun o s h ⟨hac, hacts, hn, hg, hW⟩ => (triple_post_mono (main_rel p tys s)
    (fun _ _ _ _ hq => hq.1)).le_wp o s h
      ⟨rfl, by simp [hac], by simp [hac], StG.IdsBelow.of_acts_nil hacts hn, by simp [hacts], hg,
        hW⟩⟩

end

end Native

/-! ## The run of the program

`IR.run {} mainMod 1 []` initialises the module, calls `main` above the start frame and, when it
returns, runs the exit handlers (`LLVM2Lean/IR/Spec/Run.lean`). Initialisation cannot fail and
gives `main_spec`'s precondition but for `Mem.Wf` at every oracle (`init_pre`, from `init_done`;
`Mem.Wf` from the empty memory is `CallKept.wfK_initModule`'s): the constant is
block `1`, at offset `0`, of kind `const` and `unnamed` (`Mem.allocGlobal` of an `unnamed_addr`
constant; `ConstMeta`), at an address the oracle chose, nonzero (`Mem.place_spec`); allocating
the functions' code blocks keeps that block; the initialiser writes the four `int`s. No allocation
fails: the constant's block has the admissible address `16` in the empty memory, and code blocks
are zero-sized (`Mem.allocFunc_ok`). The module has no declarations, so `main` registers no exit
handler (`Module.call_noHandlers`) and the run returns `main`'s result (`run_of_call`). -/

section
variable [Who]

/-- The module's constant. -/
abbrev g0 : Global := mainMod.globals[0]!
/-- Where `initModule` places it: block `1` (the first block after the null block), offset `0`. -/
abbrev p1 : Ptr := ⟨1, 0, []⟩
/-- The constant's initialiser, as the front end elaborates it. -/
abbrev c0 : Const := .arr (.int 32) [.int 32 1#32, .int 32 2#32, .int 32 3#32, .int 32 4#32]
/-- The initialiser's value (`Const.eval`, `c0_eval`). -/
abbrev V0 : Val := .agg [.int 32 (.val 1#32), .int 32 (.val 2#32), .int 32 (.val 3#32),
  .int 32 (.val 4#32)]
/-- The constant's 16 bytes, as `Mem.initGlobal` writes them. -/
abbrev bytes0 : List Byte := encodeInit g0.ty V0 16

end

section
variable {w : Who}

theorem globals_toList : mainMod.globals.toList = [g0] := rfl
theorem g0_init : g0.init = some c0 := rfl
theorem c0_eval : c0.eval = (pure V0 : M Val) := by simp [Const.eval, Const.evalList]

end

section
variable [Who]

/-- What loads read of block `1`: everything but the address, which the oracle chose (nonzero). -/
def ConstMeta (k : BlockMeta) : Prop :=
  k.size = 16 ∧ k.align = 16 ∧ k.kind = .const ∧ k.live = .alive ∧ k.hidden = false ∧
    k.unnamed = true ∧ k.addr ≠ 0

/-- During initialisation, once the constant's block exists: its metadata, nothing written yet,
nothing active. -/
def InitPlaced (s : St) : Prop :=
  (∃ k, s.mem.meta? 1 = some k ∧ ConstMeta k) ∧ s.mem.contents = ∅ ∧ s.active = [] ∧ s.acts = [] ∧
    0 < s.nextAct

/-- `InitPlaced`, with the address table set. -/
def InitTabled (s : St) : Prop := InitPlaced s ∧ s.addrs.globals = #[p1]

/-- The end of initialisation: `InitTabled`, with the constant's bytes written. -/
def InitDone (s : St) : Prop :=
  (∃ k, s.mem.meta? 1 = some k ∧ ConstMeta k) ∧ s.mem.contents = Mem.writeList ∅ 1 0 bytes0 ∧
    s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ s.addrs.globals = #[p1]

/-- **The start of a run**: an empty memory, nothing active, no activation, no exit handler
(`IR.runAt`'s `{ mem := Mem.empty }`, `start_init`). -/
def Start (s : St) : Prop :=
  s.mem = Mem.empty ∧ s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ s.atexit.handlers = []

end

section
variable {w : Who}

theorem start_init : Start { mem := Mem.empty } := ⟨rfl, rfl, rfl, Nat.one_pos, rfl⟩

theorem InitPlaced.allocFunc {s : St} {c : Nat} {u l : Bool} {p : Ptr} {mm : Mem} (h : InitPlaced s)
    (ha : s.mem.allocFunc c u l = .ok (p, mm)) : InitPlaced (s.setMem mm) := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok ha
  obtain ⟨⟨k, hk, hb⟩, hc, ha', hacts, hn⟩ := h
  have hlt : 1 < s.mem.blocks.size := Mem.meta?_lt hk
  refine ⟨⟨k, ?_, hb⟩, hc, ha', hacts, hn⟩
  simp only [St.mem_setMem, Mem.meta?] at hk ⊢
  simp [Array.getElem?_push, Nat.ne_of_lt hlt, hk]

/-- The address `16` is admissible for the constant's block in the empty memory. -/
theorem adm16 :
    Layout.Admissible Mem.layout (Mem.empty.rivals .alive) g0.ty.allocSize (max g0.blockAlign 1) 16 := by
  decide

/-- **`initModule mainMod` succeeds and ends in `InitDone`**, at every oracle. -/
theorem init_done : TST Start (IR.initModule mainMod) (fun _ s => InitDone s) := by
  unfold IR.initModule
  have hl : mainMod.launchOnly = false := by
    simp only [Module.launchOnly, ← Array.any_toList, globals_toList]; rfl
  rw [ite_eq_right (by simp [hl])]
  dsimp only
  -- the constant's block: block 1, at a nonzero address
  refine TST.bind (R := fun gs s => gs = #[p1] ∧ InitPlaced s) ?_ fun gs => ?_
  · rw [← Array.forIn_toList, globals_toList, List.forIn_cons]
    refine TST.bind (R := fun r s => r = .yield #[p1] ∧ InitPlaced s) ?_ fun r => ?_
    · refine TST.chooseInt.bind fun c => ?_
      refine (TST.liftMem (Q := fun p s => p = p1 ∧ InitPlaced s) fun s hs => ?_).bind fun p =>
        TST.pure _ fun s ⟨hp, hs⟩ => ⟨by rw [hp]; rfl, hs⟩
      obtain ⟨s₀, ⟨hm, ha, hacts, hn, -⟩, rfl⟩ := hs
      have hm' : (HasTicks.bump s₀ ChoiceKind.int).mem = Mem.empty := hm
      rw [hm']
      cases h : Mem.empty.allocGlobal g0.ty.allocSize g0.blockAlign g0.isConst c
        (g0.isConst && g0.unnamedAddr) g0.space with
      | error e =>
        obtain ⟨p, mm, h'⟩ := Mem.alloc_ok_of_admissible (kind := .const) c adm16
        exact absurd (h.symm.trans h') nofun
      | ok pm =>
        obtain ⟨q, mm⟩ := pm
        obtain ⟨x, hx, rfl, rfl⟩ := Mem.alloc_eq_ok h
        have hadm := Mem.place_spec Mem.Wf.empty.placed.marked hx
        refine ⟨rfl, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, ha, hacts, hn⟩
        show BitVec.ofNat 64 x ≠ 0
        intro h0
        have h1 : (BitVec.ofNat 64 x).toNat = 0 := by rw [h0]; rfl
        have h2 := hadm.fits
        have h3 := hadm.nonnull
        have h4 := Mem.layout_top_le
        rw [BitVec.toNat_ofNat] at h1
        omega
    · refine TST.pure_pre fun hr => ?_
      subst hr
      simp only [List.forIn_nil]
      exact TST.pure _ fun s h => ⟨rfl, h⟩
  refine TST.pure_pre fun hgs => ?_
  subst hgs
  -- the functions' and declarations' blocks keep block 1
  have hb : ∀ s k, InitPlaced s → InitPlaced (HasTicks.bump s k) := fun _ _ h => h
  have ha : ∀ s c u p mm, InitPlaced s → s.mem.allocFunc c u = .ok (p, mm) →
      InitPlaced (s.setMem mm) :=
    fun _ _ _ _ _ h hc => h.allocFunc hc
  refine (TST.allocCode hb (fun s c _ p mm => ha s c _ p mm) mainMod.funcs.size).bind
    fun funcs => ?_
  refine TST.pure_pre fun _ => ?_
  refine (TST.allocCode hb (fun s c _ p mm => ha s c _ p mm) mainMod.decls.size).bind
    fun decls => ?_
  refine TST.pure_pre fun _ => ?_
  -- block addresses
  refine TST.bind (R := fun _ s => InitPlaced s) ?_ fun bl => ?_
  · refine TST.forIn_list (fun _ s => InitPlaced s) fun x _ b => ?_
    refine (TST.forIn_list (fun _ s => InitPlaced s) fun l _ b' => ?_).bind fun r =>
      TST.pure _ fun s h => h
    refine TST.chooseInt.bind fun c => ?_
    refine (TST.liftMem (Q := fun _ s => InitPlaced s) fun s hs => ?_).bind fun p =>
      TST.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact InitPlaced.allocFunc (s := HasTicks.bump s₀ .int) h₀ h
  -- the address table
  refine (TST.modify (Q := fun _ s => InitTabled s) fun s hs => ⟨hs, rfl⟩).bind fun _ => ?_
  -- the initialiser
  refine TST.bind (R := fun _ s => InitDone s) ?_ fun _ => TST.pure _ fun _ h => h
  rw [show mainMod.globals.toList.zip (#[p1] : Array Ptr).toList = [(g0, p1)] from rfl,
    List.forIn_cons]
  refine TST.bind (R := fun r s => r = .yield PUnit.unit ∧ InitDone s) ?_ fun r => ?_
  · dsimp only
    rw [g0_init]
    dsimp only
    rw [c0_eval, pure_bind]
    refine (TST.memWrite (Q := fun _ s => InitDone s) fun s hs => ?_).bind fun _ =>
      TST.pure _ fun _ h => ⟨rfl, h⟩
    obtain ⟨⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩, hc, ha', hacts, hn⟩, hgl⟩ := hs
    have hig : s.mem.initGlobal p1.blk g0.ty V0 = .ok (s.mem.writeBytes 1 0 bytes0) := by
      unfold Mem.initGlobal
      simp only [hk, hsz]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rw [hig]
    exact ⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩, by simp [Mem.writeBytes, hc], ha', hacts, hn, hgl⟩
  · refine TST.pure_pre fun hr => ?_
    subst hr
    simp only [List.forIn_nil]
    exact TST.pure _ fun _ h => h

/-- `InitDone` gives `main_spec`'s precondition at `p1`, but for `Mem.Wf` (which
`CallKept.wfK_initModule` gives). -/
theorem InitDone.pre {s : St} (h : InitDone s) :
    s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ GlobArr s p1 := by
  obtain ⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, -, had⟩, hc, ha, hacts, hn, hgl⟩ := h
  have hlen : bytes0.length = 16 := rfl
  have hbyte : ∀ o, o < 16 → s.mem.byteAt 1 o = bytes0[o]! := by
    intro o ho
    have := Mem.getD_writeList_inside ∅ 1 0 bytes0 o (by rw [hlen]; exact ho)
    simp only [Nat.zero_add] at this
    simp only [Mem.byteAt, hc, this]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact ho)]
  refine ⟨ha, hacts, hn, ⟨by rw [hgl]; rfl, rfl, rfl, ⟨k, hk, hkd, had⟩, ?_, ?noFrag⟩⟩
  case noFrag =>
    intro b hb
    simp only [Own.storedBytes, List.mem_map, List.mem_range] at hb
    obtain ⟨o, ho, rfl⟩ := hb
    have ho' : o < 16 := ho
    rw [show BitVec.toNat (0 : BitVec 64) + o = o from Nat.zero_add o, hbyte o ho']
    exact (by decide +kernel : ∀ j, j < 16 → Own.argFragByte bytes0[j]! = false) o ho'
  refine ⟨⟨by decide, k, hk, by simp [hsz], by decide⟩, fun i hi => ?_⟩
  have hi' : i < 4 := hi
  have hoff : (p1.add (i * 4)).off.toNat = i * 4 := by
    simp [Ptr.add, BitVec.toNat_ofNat]; omega
  have hcheck : s.mem.check (p1.add (i * 4)) (Ty.int 32).storeSize 4 .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    have hst : (Ty.int 32).storeSize = 4 := rfl
    refine ⟨by simp [Ptr.add], by simpa [Ptr.add] using hk, by rw [hlv]; decide, hhd,
      (fun h => by cases h), ?_, ⟨by simp [hal], by simp [hal]⟩, ?_,
      fun _ => by simp [Mem.reused, hlv]⟩
    · rw [hoff, hsz, hst]; omega
    · rw [hoff]; omega
  rw [Mem.load_eq rfl hcheck]
  simp only [Mem.bytesOf, hlv, Mem.readBytes, hoff]
  have hst : (Ty.int 32).storeSize = 4 := rfl
  rw [hst]
  rw [ite_eq_right (by decide)]
  simp only [Ptr.add]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil]
  all_goals rw [hbyte _ (by decide), hbyte _ (by decide), hbyte _ (by decide), hbyte _ (by decide)]
  all_goals rfl

/-- **`initModule mainMod` establishes `main_spec`'s precondition but for `Mem.Wf`, at every
oracle**, and cannot fail: what `GlobArr` assumed of the start state is a theorem. `Mem.Wf` is
`CallKept.wfK_initModule`'s; `main_run` joins the two. -/
theorem init_pre : TST Start (IR.initModule mainMod)
    (fun _ s => s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ GlobArr s p1) :=
  init_done.post fun _ _ h => InitDone.pre h

/-- **The whole program: the run of `main` returns `10`**, at every oracle, from the start of a
run (`Start`: `IR.runAt`'s start state, `start_init`): total correctness, no UB, no `oom`, and
the exit processing after `main` included (it finds no handler). From `init_pre`, `main_spec`
(its `Mem.Wf` from the empty memory through `initModule`, `wfK_initModule`) and
`Module.call_noHandlers` (`run_of_call`), at the reference configuration `{}` (no stack budget). -/
theorem main_run :
    ⦃fun _ s _ => Start s⦄
      IR.run {} mainMod 1 []
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val 10)); ET⦄ := by
  have hw : haveI : Who := Who.main; Triple (IR.initModule mainMod) (fun _ s _ => Start s)
      (fun _ _ s _ => s.mem.Wf) anyE :=
    ⟨fun o s hh hs => (CallKept.wfK_initModule (w := Who.main) mainMod).le_wp o s hh
      (show s.mem.Wf by rw [hs.1]; exact Mem.Wf.empty)⟩
  have hh : haveI : Who := Who.main; Triple (IR.initModule mainMod) (fun _ s _ => Start s)
      (fun _ _ s _ => s.atexit.handlers = []) anyE :=
    ⟨fun o s hh hs =>
      (preserves_of_fixes (keeps_initModule mainMod) (·.handlers = [])).triple.le_wp
        o s hh hs.2.2.2.2⟩
  have hi : haveI : Who := Who.main; Triple (IR.initModule mainMod) (fun _ s _ => Start s)
      (fun _ o s h => (fun (_ : Orc) (s : St) (_ : List Event) =>
        (s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ GlobArr s p1) ∧ s.mem.Wf) o s h ∧
        s.atexit.handlers = []) ET :=
    triple_and_anyE (triple_and_anyE init_pre hw) hh
  have hc : haveI : Who := Who.main; Triple (Module.call {} mainMod ⟨.fn 1, [], [], {}⟩)
      (fun _ s _ => (s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ GlobArr s p1) ∧ s.mem.Wf)
      (fun r _ _ _ => ∃ v, r = .ret v ∧ v = .int 32 (.val 10)) ET :=
    ⟨fun o s hh ⟨⟨ha, hacts, hn, hg⟩, hW⟩ => Triple.entails_wp_of_pre_post (main_spec p1 [])
      (fun _ _ _ h => h) (fun r _ _ _ h => ⟨_, h, rfl⟩) o s hh ⟨ha, hacts, hn, hg, hW⟩⟩
  exact ⟨fun o s hh hs => Triple.entails_wp_of_pre_post (run_of_call rfl hi hc)
    (fun _ _ _ h => h) (fun r _ _ _ ⟨v, hv, h⟩ => by rw [hv, h]) o s hh hs⟩

/-- **The reference run returns `10` at every oracle** (`IR.runAt`, from `{ mem := Mem.empty }`). -/
theorem main_runAt (o : Orc) :
    ∃ l s, IR.runAt {} mainMod 1 [] o = .ret l (.ok (.ret (.int 32 (.val 10))), s) := by
  have h := main_run.le_wp o { mem := Mem.empty } [] start_init
  change wp (IR.run {} mainMod 1 []) _ ((fun _ _ _ => False), DivPost.total) o _ [] at h
  rw [SemM.wp_eq] at h
  unfold IR.runAt
  revert h
  cases (IR.run {} mainMod 1 []).run o { mem := Mem.empty } with
  | ret l p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok r => intro h; exact ⟨l, s, by rw [show r = _ from h]⟩
    | error e => exact False.elim
  | div t => exact False.elim

end

/-! ## Executable checks at the zero oracle

`initModule`'s state meets `main_spec`'s activation facts and `GlobArr` (what `init_pre` proves at
every oracle; the `#guard`s do not check `Mem.Wf`, `wfK_initModule`'s), and the reference run (`IR.runAt`, from `{ mem := Mem.empty }`) returns `10` (`main_runAt`). -/

section
variable [Who]

open LLVM2Lean.IR.Harness in
/-- The state `initModule` builds for `mainMod` from the start state (`St.init`'s memory), run by
the main thread. -/
def initSt : Option St :=
  match runAt (haveI : Who := Who.main; initModule mainMod) Orc.zero { mem := Mem.empty } with
  | some (_, .ok _, s) => some s
  | _ => none

/-- `GlobArr`, decided on a state: global `0`'s pointer without roots at offset `0`, its block of
kind `const` with a nonzero address, holding `1, 2, 3, 4`. -/
def globArrB (s : St) : Bool :=
  match s.addrs.globals[0]? with
  | some p => p.tags.isEmpty && p.off == 0 &&
      (match s.mem.meta? p.blk with
       | some k => decide (k.kind = .const) && k.addr != 0
       | none => false) &&
      ((List.range 4).all fun i =>
        match s.mem.load (.int 32) (.val (p.add (i * 4))) 4 with
        | .ok v => v == .int 32 (.val (BitVec.ofNat 32 (i + 1)))
        | _ => false)
  | none => false

end

#guard initSt.map globArrB == some true
#guard initSt.map (fun s => s.active.isEmpty && s.acts.isEmpty && s.nextAct == 1) == some true
#guard (match IR.runAt {} mainMod 1 [] with
  | .ret _ (.ok (.ret v), _) => v == .int 32 (.val 10)
  | _ => false)

end BenchProofs.B2.Main
