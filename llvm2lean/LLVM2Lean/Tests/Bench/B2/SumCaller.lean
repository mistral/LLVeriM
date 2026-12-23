import LLVM2Lean.Tests.Bench.B2.Sum
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Concrete
import Std.Tactic.Do

/-!
# B2 `sum` at a call site: Clang's `-O1` `twice`

```c
__attribute__((noinline)) int sum(const int *a, int n) { … }   // B2's sum
int twice(const int *a, int n) { return sum(a, n) + sum(a, n); }
```

Clang's default `-O1` (Clang 23.1.3, `--target=x86_64-unknown-linux-gnu -std=c11 -S -emit-llvm -O1
-fno-discard-value-names`) of the C above, `sum` as in `bench/b2/src/sum.c`. `sum` is kept out of
line by `noinline` (`-O1` inlines it into `twice` otherwise); its body is B2's (`get_sum`: the
front end drops `noinline`). Clang merges the two identical calls of `sum` into one `tail call`
and doubles the result with `shl nsw` (`twice` returns `range(i32 -2147483648,
2147483647)`: never `INT_MAX`). `twice` itself gets `memory(argmem: read)`, `%a` `nofree readonly
captures(none)`: entering roots a non-null `%a`, and `twice`'s activation then judges `sum`'s reads
(docs: attributes and operand bundles, "Limits on the callee").

**Contract** (`twice_rel`): from any caller state with a well-formed memory (`Mem.Wf`) where neither
function is active and that lets the reads through `a` pass (`StG.CallerPasses`), with `a` pointing
to the `int`s `xs` (or null when `xs` is empty), no partial sum overflowing and the sum doubled not
overflowing (the `shl nsw`): `twice` returns the sum doubled, gives the caller its stack, blocks and
contents back (`St.KeptR`), and terminates; no UB. `twice_spec` is its case of an unattributed
caller.

**Proof, over owned memory** (local triples through `stL`, no whole-state proof underneath).
`twice`'s one block is walked in body mode (`LTriple.runBM_body`, the block `twice_blk0B` walked by
`llvm_bwalk` from its entry in the cut map `cutBody` of `envT`) and calls `sum` through `sum`'s native
contracts (`Sum.lean`), as a body specification at the call (`LTriple.bodySpecCallAtLit`): the
array's bytes, owned at `π`, pass to `sum` and back at their position, and `twice`'s facts inside
its own call come back (`twice_body_of`, for any callee contract that keeps them;
`ltripleL_call_keep` gives one that keeps them by the relation the contract gives, `St.KeptR`).
The call's other steps (the argument checks, the `tail` call's hide and reveal of a frame that owns
no block, the result's checks) and the `range` of `twice`'s result are `IR/Own/CallBody.lean`'s and
`IR/Own/BodyCalls.lean`'s.

- **`twice_call_bytes`**: the array owned as its stored bytes with their read guards
  (`ownStoredG`), read as the `int`s `xs` (`ReadsInts`), through `sum_call_bytes`;
- **`twice_call`**, **`twice_spec_local`**: its corollaries over data bytes (`ownInts`);
- **`twice_call_nil`**: an empty array, null or not, owning nothing, through `sum_call_nil`;
- **the whole-state statements** (`twice_rel`, `twice_spec`), from the two contracts, with
  `Mem.Wf` at the call.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.SumCaller

open BenchProofs.B2.Sum MProp

ll_def twiceMod "; ModuleID = 'twice.c'
source_filename = \"twice.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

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

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local range(i32 -2147483648, 2147483647) i32 @twice(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #1 {
entry:
  %call = tail call i32 @sum(ptr noundef %a, i32 noundef %n)
  %add = shl nsw i32 %call, 1
  ret i32 %add
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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
theorem get_sum : twiceMod.funcs[0]? = some sumMod.f0 := rfl

/-! The `shl nsw i32 %call, 1` and the `range` of the result. -/

theorem shl_one_eq (x : BitVec 32) : x <<< 1 = x + x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  omega

/-- Doubling without signed overflow shifts back: `shl nsw` gives no poison. -/
theorem shl_one_nsw (x : BitVec 32) (h : x.saddOverflow x = false) :
    (x <<< 1).sshiftRight 1 = x := by
  rw [shl_one_eq]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_add_of_not_saddOverflow (by simpa using h)]
  simp [Int.shiftRight_eq_div_pow]
  omega

/-- A doubled value is even, so never `INT_MAX`: it is in `twice`'s `range(i32 -2147483648,
2147483647)` (the front end reads the bound `-2147483648` as the same 32 bits, `2147483648`). -/
theorem inRange_double (x : BitVec 32) : inRange (x <<< 1) 2147483648 2147483647 = true := by
  rw [shl_one_eq]
  simp [inRange, BitVec.toNat_add]
  omega

end

section
variable [Who]

/-- The activations `bindRoots` prunes the argument's roots over, entering `twice` from `s₀`. -/
abbrev twiceActs (s₀ : St) : List Act :=
  (twiceMod.f1.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `twice`'s body receives for the caller's `a`: its roots pruned, under the new root
`arg s₀.nextAct 0 none`. -/
abbrev twiceArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (twiceActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (twiceActs s₀)).tags }

end

section
variable {w : Who}

theorem twice_rootVals (a : Ptr) (hb : a.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] s₀ =
      [.ptr (.val (twiceArg a s₀)), .int 32 (.val n)] := by
  root_simp [hb, twiceActs]

end

section
variable [Who]

/-- The cut map of `twice`'s one block, for `llvm_lvcgen` (`LLVM2Lean/Tests/Bench/OwnTests/TwiceBody.lean`):
block 0 from the entry, `Φ` on the state, the owned memory `S`. -/
def cutL (ρ₀ : Env) (Φ : St → Prop) (S : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = ρ₀ ∧ Φ s ∧ S r
  | _, _, _, _, _ => False

/-- The arguments `twice` receives. -/
abbrev args (a : Ptr) (n : BitVec 32) : Env := #[.ptr (.val a), .int 32 (.val n)]

end

section
variable [Who]

/-- The functional part of `twice`'s cut map: its one block, from the arguments `ρ₀`. -/
def envT (ρ₀ : Env) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = ρ₀ ∧ K
  | _, _ => False

/-- The measure: one block, no jump. -/
def μT (_ : Label × Env) : Nat := 0

/-- **`twice`'s block in body mode** at the frame `R`: from its entry in the cut map `cutBody` of
`envT` (`llvm_bwalk` opens it into the body's state over the literal arguments) to the return of
`x + x`, `S` given back and the caller its state; `runBM_body`'s block, as it states it. -/
abbrev BT (q : Ptr) (n x : BitVec 32) (s₀ : St) (Φ : St → Prop) (S R : LProp) (l : Label)
    (ρ : Env) : Prop :=
  ⦃cutBody stL (envT (args q n)) Φ [S] R (l, ρ)⦄
    fnBody {} twiceMod (Module.call {} twiceMod) 1 twiceMod.f1 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val (x + x))) ∧ St.KeptR s₀ s) ∧ S r) (stL.get s);
    (fun j' => ⌜μT j' < μT (l, ρ)⌝ ⊓ cutBody stL (envT (args q n)) Φ [S] R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- **`twice`'s block in body mode**: the call of `sum` through the callee's contract `hcall` at the
frame `emp` (`LTriple.bodySpecCallAtLit`, the owned `S` at its position), the `shl nsw` and the
`range` of the result, the exit through `body_popFrame_kept`. -/
theorem twice_blk0B (q : Ptr) (n x : BitVec 32) (s₀ : St) (Φ : St → Prop)
    (S : MProp BlockId (BlockId × Nat) (Option Byte) Live) (hov : x.saddOverflow x = false)
    (hkept : ∀ s, Φ s → InCallKept 1 s₀ s)
    (hptr : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] q)
    (hcall : ∀ tys (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} twiceMod ⟨.fn 0, [.ptr (.val q), .int 32 (.val n)], tys, {}⟩)
        (fun _ s _ r => Φ s ∧ (S ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val x)) ∧ Φ s ∧ (S ∗ G) r) QE DivPost.total)
    (R : LProp) (ρ : Env) : BT q n x s₀ Φ S R 0 ρ := by
  have hsh : ((x <<< 1).sshiftRight 1 != x) = false := by simp [shl_one_nsw _ hov]
  -- `@sum` makes no claim about its result that its caller judges (`CalleeLate`).
  have hl0 : CalleeLate.of twiceMod [.ptr (.val q), .int 32 (.val n)] false (.fn 0) = {} := rfl
  llvm_bwalk [LTriple.bodySpecCallAtLit (L := stL) (C := fun _ => True)
      (fun s₀' h₀ _ => (hcall _ emp (fun _ _ _ _ => False)).conseq
        (fun _ s _ _ ⟨hs, hS⟩ => ⟨by subst hs; exact h₀, by rw [sep_emp]; exact hS⟩)
        (fun _ _ _ _ _ ⟨hv, hΦ, hS⟩ => ⟨⟨hv, hΦ⟩, by rw [sep_emp] at hS; exact hS⟩)
        (fun _ _ _ _ h => h))
      R [S] [S] [] [] rfl rfl _ (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_kept (w := w) s₀ Φ hkept DivPost.total) R [S]]
    using hsh, hl0
  all_goals rename_i hb
  case vc1 => exact hptr _ hb.facts
  case vc2 => exact (hkept _ hb.facts).frame
  case vc3 => exact (hkept _ hb.facts).frame
  case vc4 =>
    refine ⟨rfl, fun _ => by simp, fun b hb' => ?_⟩
    cases hb'
    simpa using inRange_double x
  case vc5 => exact hb.toPost1 (by rw [shl_one_eq])

/-- **`twice`'s body through a contract of its call of `sum`**, inside the call from `s₀`: the call
returns `x` from a state of `Φ` (inside the call, `InCallKept`; the pointer argument's check),
keeping `Φ` and the owned memory `S`; `x` doubled does not overflow (`shl nsw`). The body returns
`x + x`, keeps `S` and gives the caller its state (`St.KeptR s₀`); no UB; it terminates. Proved in
body mode (`LTriple.runBM_body`, the block `twice_blk0B`). -/
theorem twice_body_of (q : Ptr) (n x : BitVec 32) (s₀ : St) (Φ : St → Prop)
    (S : MProp BlockId (BlockId × Nat) (Option Byte) Live) (hov : x.saddOverflow x = false)
    (hkept : ∀ s, Φ s → InCallKept 1 s₀ s)
    (hptr : ∀ s, Φ s → PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] q)
    (hcall : ∀ tys (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} twiceMod ⟨.fn 0, [.ptr (.val q), .int 32 (.val n)], tys, {}⟩)
        (fun _ s _ r => Φ s ∧ (S ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val x)) ∧ Φ s ∧ (S ∗ G) r) QE DivPost.total) :
    LTriple stL (runBM (fnBody {} twiceMod (Module.call {} twiceMod) 1 twiceMod.f1)
        (0, #[.ptr (.val q), .int 32 (.val n)]))
      (fun _ s _ r => Φ s ∧ S r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (x + x))) ∧ St.KeptR s₀ s) ∧ S r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutBody stL (envT (args q n)) Φ [S] R) μT _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact twice_blk0B q n x s₀ Φ S hov hkept hptr hcall R ρ
  | _ + 1 => exact ⟨fun _ _ _ h => h.elim⟩

end

section
variable [Who]

/-- **What `twice`'s body keeps** inside the call from `s₀`, with `q` the pointer it received and
`bs` the array's stored bytes: inside the call with the caller's blocks and contents
(`InCallKept`), for a non-empty array what `sum`'s contract asks of its caller
(`StG.CallerPasses`), the guards of the snapshot `m₀` (`GuardsKept`), the bytes read as `xs`. -/
structure TFrB (s₀ : St) (m₀ : Mem) (q : Ptr) (bs : List Byte) (xs : List (BitVec 32)) (s : St) :
    Prop extends InCallKept 1 s₀ s where
  pass : 0 < xs.length → s.CallerPasses q false
  kept : GuardsKept m₀ s.mem
  reads : ReadsInts 32 (globOf s.mem) q bs xs

end

section
variable {w : Who}

theorem TFrB.keptR {s₀ : St} {m₀ : Mem} {q : Ptr} {bs : List Byte} {xs : List (BitVec 32)}
    (s s' : St) (h : TFrB s₀ m₀ q bs xs s) (hk : St.KeptR s s') : TFrB s₀ m₀ q bs xs s' :=
  ⟨h.toInCallKept.keptR hk, fun h0 => (h.pass h0).keptR hk,
    h.kept.trans (.of_blocks (globOf_blocks_congr hk.blocks)),
    h.reads.congr (globOf_blocks_congr hk.blocks)⟩

/-- The pointer argument's check at the call (`noundef`): the array's block exists. -/
theorem TFrB.ptrArgs {s₀ : St} {m₀ : Mem} {q : Ptr} {bs : List Byte} {xs : List (BitVec 32)}
    (hA : IntsOK m₀ 32 q 4 xs.length .read) {s : St} (h : TFrB s₀ m₀ q bs xs s) :
    PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] q := by
  obtain ⟨-, k, hk, -⟩ := h.kept.room hA.1
  exact ptrArgsOK_of_meta (by simp [hk])

/-- **`sum_call_bytes` in the walk's normal form**: the guards a hypothesis, the bytes the owned
resource. -/
theorem sum_call_bytes_nf (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (tys : List Ty) (m₀ : Mem) (hA : IntsOK m₀ 32 p 4 xs.length .read) (s₀ : St) :
    LTriple stL (Module.call {} twiceMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ (0 < xs.length → s.CallerPasses p false) ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) p bs xs) ∧ ownArr p π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length))) ∧ St.KeptR s₀ s) ∧
        ownArr p π bs r)
      (fun _ _ _ _ => False) DivPost.total :=
  (sum_call_bytes twiceMod 0 get_sum p π bs xs n hL hn hov tys m₀ s₀).conseq
    (fun _ _ _ _ ⟨ha, hr⟩ => ⟨ha, hA, hr⟩) (fun _ _ _ _ _ ⟨hv, _, hr⟩ => ⟨hv, hr⟩)
    (fun _ _ _ _ h => h)

/-- **`twice`'s body inside the call from `s₀`**, over the array's stored bytes owned at `π`: the
`tail call` of `sum` through `sum_call_bytes`, the `shl nsw` (no poison: `hov2`), the `range` of
the result, the exit. It returns the sum doubled, gives the bytes back and the caller its state
(`St.KeptR s₀`). -/
theorem twice_body (q : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (s₀ : St) (m₀ : Mem)
    (hA : IntsOK m₀ 32 q 4 xs.length .read) (h0 : 0 ∉ s₀.active) :
    LTriple stL (runBM (fnBody {} twiceMod (Module.call {} twiceMod) 1 twiceMod.f1)
        (0, #[.ptr (.val q), .int 32 (.val n)]))
      (fun _ s _ r => TFrB s₀ m₀ q bs xs s ∧ ownArr q π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ ownArr q π bs r)
      (fun _ _ _ _ => False) DivPost.total :=
  twice_body_of q n _ s₀ (TFrB s₀ m₀ q bs xs) _ hov2 (fun _ h => h.toInCallKept)
    (fun _ h => h.ptrArgs hA) fun tys G QE =>
      ltripleL_call_keep (fun s h => ⟨by rw [h.inCall.active_eq]; simpa using h0, h.pass, h.kept,
        h.reads⟩) TFrB.keptR (sum_call_bytes_nf q π bs xs n hL hn hov tys m₀ hA) G QE

/-- The entry, run from the caller state `s₀`: `%a` rooted (`twiceArg a s₀`), inside the call. -/
theorem enter_tfrB (a : Ptr) (m₀ : Mem) (bs : List Byte) (xs : List (BitVec 32)) (n : BitVec 32)
    (s₀ : St) (hc : 0 < xs.length → s₀.CallerPasses a false) (hK : GuardsKept m₀ s₀.mem)
    (hR : ReadsInts 32 (globOf s₀.mem) a bs xs) (hb : a.blk ≠ 0)
    (hroot : rootsNeeded {} twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] = true) :
    TFrB s₀ m₀ (twiceArg a s₀) bs xs
      (enterR {} 1 twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := 1) s₀ hroot
  have hm : (enterR {} 1 twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] s₀).2.mem.blocks =
      s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} 1 twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] s₀).2.mem.contents =
      s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    fun hx => StG.CallerPasses.ofEntered he (hc hx) (fun c hc' => List.mem_cons_of_mem _ hc')
      rfl rfl (by root_simp [hb]),
    hK.trans (.of_blocks (globOf_blocks_congr hm)), hR.congr (globOf_blocks_congr hm)⟩

/-- **`twice` over the array's stored bytes**, total correctness, relative to its caller: from a
caller state `s₀` where neither function is active (`sum` and `twice` are `norecurse`) and, for a
non-empty array, whose activations let a read through `a` pass (`StG.CallerPasses`), with the
bytes `bs` stored from `a` owned at `π` with the read guards of `|xs|` `int`s (`ownStoredG`, read
off a snapshot `m₀` whose guards the caller's state keeps) and read as the `int`s `xs`
(`ReadsInts`; `n = |xs|`, no partial sum overflowing, the sum doubled not overflowing: `shl nsw`),
the call returns the sum doubled, gives the bytes back and the caller its stack, blocks and bytes
(`St.KeptR`); no run has UB or diverges. Any other owned memory passes the call. Proved with
`sum`'s contract at its call site, without unfolding `sum`. -/
theorem twice_call_bytes (a : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧
        (0 < xs.length → s.CallerPasses a false) ∧ GuardsKept m₀ s.mem ∧
        ReadsInts 32 (globOf s.mem) a bs xs) ∧ ownStoredG m₀ 32 a π .read 4 xs.length bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ ownStoredG m₀ 32 a π .read 4 xs.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases h0 : 0 ∈ s₀.active
  · exact LTriple.of_false fun _ s _ _ ⟨⟨hs, h0', _⟩, _⟩ => by subst hs; exact h0' h0
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn twiceMod.get_f1 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (twiceArg a s₀)), .int 32 (.val n)] ∧ TFrB s₀ m₀ (twiceArg a s₀) bs xs s ∧
        ownStoredG m₀ 32 a π .read 4 xs.length bs r)
    ((ltripleL_enterFn {} twiceMod 1 [.ptr (.val a), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (twiceArg a s₀)), .int 32 (.val n)] ∧
        TFrB s₀ m₀ (twiceArg a s₀) bs xs s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 a π .read 4 xs.length bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, _, h1, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : a.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR twiceMod.get_f1 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem h1, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, enter_tfrB a m₀ bs xs n s hc hK hR hb hroot⟩
    rw [enterR_of_rooted s hroot]
    simp only [twice_rootVals a hb n s]
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact (twice_body (twiceArg a s₀) π bs xs n hL hn hov hov2 s₀ m₀
        (hA.retag rfl rfl (Ptr.masksKept_argRoot a _ _ _ _)) h0).conseq
      (fun _ _ _ _ ⟨hI, _, hr⟩ => ⟨hI, hr⟩) (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, hA, hr⟩)
      (fun _ _ _ _ h => h)

/-- **`twice`, total correctness, relative to its caller, from any caller that lets the reads
through `a` pass, over owned memory**: `twice_call_bytes` with the `int`s' data bytes (`ownInts`)
and the guards in the caller's state (`ArrOK`). From a caller state `s₀` where neither function is
active and, for a non-empty array, whose activations let a read through `a` pass, with the array's
range readable and aligned and room for it, and the `int`s `xs` owned at `π` from `a` (`n = |xs|`,
no partial sum overflowing, the sum doubled not overflowing), the call returns the sum doubled,
gives the array back and the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or
diverges. Any other owned memory passes the call. -/
theorem twice_call (a : Ptr) (π : Perm) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (tys : List Ty)
    (s₀ : St) :
    LTriple stL (Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧
        (0 < xs.length → s.CallerPasses a false) ∧ ArrOK s.mem a (xs.length * 4)) ∧
        ownInts 32 a π xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ ownInts 32 a π xs r)
      (fun _ _ _ _ => False) DivPost.total :=
  (twice_call_bytes a π (intBytes 32 xs) xs n hL hn hov hov2 tys s₀.mem s₀).conseq
    (fun _ s _ _ ⟨⟨hs, h0, h1, hc, hA⟩, hr⟩ => by
      subst hs
      exact ⟨⟨rfl, h0, h1, hc, .refl _, readsInts_intBytes (by decide) _ _ _ (by
        obtain ⟨-, -, -, -, h2⟩ := hA.2.2; simp only [Ty.storeSize_int]; omega)⟩, hA.intsOK, hr⟩)
    (fun _ _ _ _ _ ⟨hv, _, hr⟩ => ⟨hv, hr⟩) (fun _ _ _ _ h => h)

/-- **`twice` from an unattributed caller, over owned memory** (`twice_call` with
`StG.CallerPasses.of_untaggedFree`): from a caller state where neither function is active, whose
activations restrict no unbased access and whose activation ids are fresh, with `a` carrying no
root. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem twice_spec_local (a : Ptr) (ha : a.tags = []) (π : Perm) (xs : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (tys : List Ty)
    (s₀ : St) :
    LTriple stL (Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧
        (s.untaggedFree = true ∧ s.IdsBelow ∧
            s.addrs.errno = none) ∧ ArrOK s.mem a (xs.length * 4)) ∧
        ownInts 32 a π xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ ownInts 32 a π xs r)
      (fun _ _ _ _ => False) DivPost.total :=
  (twice_call a π xs n hL hn hov hov2 tys s₀).pre
    fun _ _ _ _ ⟨⟨hs, h0, h1, ⟨hu, hids, hen⟩, hA⟩, hr⟩ =>
    ⟨⟨hs, h0, h1, fun _ => .of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen), hA⟩, hr⟩

/-! ## The empty array -/

end

section
variable [Who]

/-- **What `twice`'s body keeps on an empty array**: inside the call (`InCallKept`), the pointer's
block present (the argument check of the call of `sum`). -/
structure TFrZ (s₀ : St) (q : Ptr) (s : St) : Prop extends InCallKept 1 s₀ s where
  blk : (s.mem.meta? q.blk).isSome = true

end

section
variable {w : Who}

theorem TFrZ.keptR {s₀ : St} {q : Ptr} (s s' : St) (h : TFrZ s₀ q s) (hk : St.KeptR s s') :
    TFrZ s₀ q s' :=
  ⟨h.toInCallKept.keptR hk, by simpa [Mem.meta?, hk.blocks] using h.blk⟩

theorem TFrZ.ptrArgs {s₀ : St} {q : Ptr} {s : St} (h : TFrZ s₀ q s) :
    PtrArgsOK s.mem [{ noundef := true }, { noundef := true }] q :=
  ptrArgsOK_of_meta h.blk

/-- **`twice` on an empty array**, total correctness, relative to its caller: from a caller state
`s₀` where neither function is active and the pointer's block exists (null or not; no element is
read), owning nothing, the call returns `0` doubled and gives the caller its stack, blocks and bytes
(`St.KeptR`); no run has UB or diverges. Proved with `sum_call_nil` at its call site. -/
theorem twice_call_nil (a : Ptr) (xs : List (BitVec 32)) (hx : xs = []) (n : BitVec 32)
    (hL : xs.length = n.toNat) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧
        (s.mem.meta? a.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧
        St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases h0 : 0 ∈ s₀.active
  · exact LTriple.of_false fun _ s _ _ ⟨⟨hs, h0', _⟩, _⟩ => by subst hs; exact h0' h0
  refine ltripleL_call_fn twiceMod.get_f1 _ _ _ (Ψ := fun ρ _ s _ r =>
      (∃ q, ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ TFrZ s₀ q s) ∧ emp r)
    ((ltripleL_enterFn {} twiceMod 1 [.ptr (.val a), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ∃ q, ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ TFrZ s₀ q s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, _, h1, hp⟩ => ?_⟩
    subst hs
    have hK : InCallKept 1 s (enterR {} 1 twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] s).2 :=
      ⟨InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} 1 (twiceMod.f1.attrs.meet {}) s,
        by rw [enterR_mem]; rfl, by rw [enterR_mem]; rfl⟩
    have hp' : ((enterR {} 1 twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] s).2.mem.meta?
        a.blk).isSome = true := by
      unfold Mem.meta?; rw [hK.blocks]; exact hp
    refine (Spec.enterFnR twiceMod.get_f1 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem h1, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hp rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)), trivial, ?_⟩
    by_cases hb : a.blk = 0
    · have hroot : rootsNeeded {} twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot] at hK hp' ⊢
      exact ⟨a, rfl, hK, hp'⟩
    · have hroot : rootsNeeded {} twiceMod.f1 {} [.ptr (.val a), .int 32 (.val n)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot] at hK hp' ⊢
      simp only [twice_rootVals a hb n s]
      exact ⟨_, rfl, hK, hp'⟩
  · have hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false := by
      subst hx; decide
    refine (LTriple.exists (P := fun q _ s _ r =>
        ρ = #[.ptr (.val q), .int 32 (.val n)] ∧ TFrZ s₀ q s ∧ emp r) fun q => ?_).pre
      fun _ _ _ _ ⟨⟨q, hρ, hT⟩, hr⟩ => ⟨q, hρ, hT, hr⟩
    refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact twice_body_of q n _ s₀ (TFrZ s₀ q) emp hov2 (fun _ h => h.toInCallKept)
      (fun _ h => h.ptrArgs) fun tys G QE =>
        ltripleL_call_keep (fun s h => ⟨by rw [h.inCall.active_eq]; simpa using h0, h.blk⟩)
          TFrZ.keptR (sum_call_nil twiceMod 0 get_sum q xs hx n hL tys) G QE

/-! ## The whole-state statements, from the native contracts

As for `sum` (`Sum.lean`): a non-empty array as loads see it (`IntArr`) gives
`twice_call_bytes` its stored bytes, owned in full and read as its values, and its read guards off
the caller's own state; an empty one, null or not, gives `twice_call_nil` its block. The one added
hypothesis is `Mem.Wf` at the call. -/

/-- **`twice`, total correctness, relative to its caller, from any caller that lets the reads
through `a` pass**: from a caller state `s₀` with a well-formed memory where neither function is
active (`sum` and `twice` are `norecurse`) and, for a non-empty array, whose activations let a read
through `a` pass (`StG.CallerPasses`), with `a` (it may carry roots) pointing to the `int`s `xs` (or
null, if `xs` is empty), no partial sum overflowing and the sum doubled not overflowing (`shl nsw`),
the call returns the sum doubled and gives the caller its stack, blocks and contents back
(`St.KeptR`). From the native contracts: `twice_call_bytes` for a non-empty array, `twice_call_nil`
for an empty one. -/
theorem twice_rel (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧
      (0 < xs.length → s.CallerPasses a false) ∧ IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ =>
      r = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ := by
  refine ⟨fun o s h ⟨hs, h0, h1, hc, hA, hW, hf⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with hz | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero hz
    have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧
          (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ =>
          r = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧ St.KeptR s₀ s;
          ET⦄ := by
      llvm_from_native twice_call_nil a xs hx n hL tys s₀
    exact T.le_wp o s h ⟨hs, h0, h1, hA.blk_isSome, hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ s.CallerPasses a false ∧
          IntArr s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ =>
          r = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧ St.KeptR s₀ s;
          ET⦄ := by
      llvm_from_native fun bs => twice_call_bytes a Perm.full bs xs n hL hn hov hov2 tys s₀.mem s₀
        using hpos
    exact T.le_wp o s h ⟨hs, h0, h1, hc hpos, hA.arr hpos, hW, hf⟩

/-- **`twice` from an unattributed caller** (`twice_rel` with `StG.CallerPasses.of_untaggedFree`):
from a caller state with a well-formed memory where neither function is active, whose activations
restrict no unbased access and whose activation ids are fresh, with `a` carrying no root.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem twice_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : NoOv xs)
    (hov2 : (psum xs xs.length).saddOverflow (psum xs xs.length) = false) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      IntArrOrNull s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} twiceMod ⟨.fn 1, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ =>
      r = .ret (.int 32 (.val (psum xs xs.length + psum xs xs.length))) ∧ St.KeptR s₀ s; ET⦄ :=
  ⟨fun o s h ⟨hs, h0, h1, ⟨hu, hids, hen⟩, harr, hW, hf⟩ =>
    (twice_rel a xs n hL hn hov hov2 tys s₀).le_wp o s h
      ⟨hs, h0, h1, fun _ => .of_untaggedFree hu hids ha false
          (StG.errnoAt_of_none hen), harr, hW, hf⟩⟩

end

/-! ## A concrete caller state

The memory holding the array `[7]` in one global block aligned to 4 (`globalsMem`), no activation:
well-formed, it meets `twice_spec`'s precondition, so the contract is not vacuous. The native
contracts' preconditions hold at concrete states too (`LLVM2Lean/Tests/Bench/OwnTests/Concrete.lean`,
`LLVM2Lean/Tests/Bench/OwnTests/StoredInts.lean`). -/

section
variable [Who]

/-- The array's pointer: block 1, offset 0, no root. -/
def arr7 : Ptr := ⟨1, 0, []⟩

/-- The memory holding `[7]` at `arr7`. -/
def mem7 : Mem := globalsMem [.ints 32 [7#32] 4]

end

section
variable {w : Who}

theorem mem7_wf : mem7.Wf := globalsMem_wf _ _

/-- Memory holding `[7]` at `arr7`. -/
theorem arr7_intArr : IntArr mem7 32 4 4 arr7 [7#32] := by decide +kernel

/-- **`twice` on a concrete state**: the memory holding `[7]` and nothing active; the call returns
`14`. -/
example : ∃ m', ⦃fun _ s _ => s = { mem := m' }⦄
      Module.call {} twiceMod ⟨.fn 1, [.ptr (.val arr7), .int 32 (.val 1#32)], [], {}⟩
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val 14#32)); ET⦄ := by
  refine ⟨mem7, ⟨fun o s h hs => ?_⟩⟩
  subst hs
  exact (triple_post_mono (twice_spec arr7 rfl [7#32] 1#32 rfl rfl
      (by intro k hk; simp at hk; subst hk; decide) (by decide) [] { mem := mem7 })
    (fun _ _ _ _ hp => hp.1.trans (by simp [psum]))).le_wp o _ h
      ⟨rfl, by simp, by simp, ⟨rfl, ⟨Nat.one_pos, by simp⟩, rfl⟩, Or.inl arr7_intArr, mem7_wf,
        by decide +kernel⟩

end

end BenchProofs.B2.SumCaller
