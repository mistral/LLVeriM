import LLVM2Lean.Tests.IR.Logic.Support
import Std.Tactic.Do
import LLVM2Lean.IR.Own.Consts
import LLVM2Lean.IR.Own.BlockExit
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.PtrToInt
import LLVM2Lean.IR.Own.IntOps
import LLVM2Lean.IR.Own.TopFrame
import LLVM2Lean.IR.Own.PtrLoad
import LLVM2Lean.IR.Own.Concrete

/-!
# (i) Specs added for benchmark B2: intrinsic calls, `undef`, pointer loads, `== null`

Every block is walked over owned memory (`llvm_lvcgen`, a body lemma `*_body`); all but
`nextIsNull`'s are read back with `Mem.Wf` added. A block that ends with a `ret` from a frame that may own blocks
(`max2`, `mm`, `small`, `absdiff`: only `frames ≠ []` assumed) owns that frame's block records
(`recsPt`, `TopIs`) and pops them dead (`ltripleL_popFrame_top`); a well-formed memory owns them
(`topIs_of_frames`).

* `max2`: a call to `llvm.smax.i32` (`Spec.beginCall_intrinsic`, `Spec.exec_smax`, `smax_val`);
  the static checks of the call (`intrinsicOK`, `plain` attributes) are decided on the literal call;
* `mm`: calls to `llvm.smin`, `llvm.umax`, `llvm.umin` (`Spec.exec_smin`, `Spec.exec_umax`,
  `Spec.exec_umin`, `smin_val`, `umax_val`, `umin_val`);
* `pick`: a `phi` with an `undef` input (`Spec.const_undef_int`): the path that takes it returns
  poison, the other a value; `pickP`, the same with a `poison` input (`Spec.const_poison_int`);
* `nextIsNull`: `p->next == NULL`, a pointer read from the node's owned bytes
  (`ltripleL_loadPtr_ownArr`) and compared with `null` (`triple_icmp_null`): the block returns
  whether the field holds null; at a concrete state whose node's field holds null, it applies
  (`nextIsNull_body_applies`);
* `small`: a `range` return attribute (Clang's `-O2` `bin_search`): the `ret`'s check is the value
  in the range (`triple_checkAttrsFull_int`), decided;
* `absdiff`: `abs(a - b)`, Clang `-O1`'s `llvm.abs.i32` with `is_int_min_poison` (`Spec.exec_abs`,
  `abs_val`), under its inferred `range(i32 0, -2147483648)`;
* `pdiff` and `span_sum`'s exit block: Clang `-O1`'s pointer difference, `ptrtoint` of both
  pointers then `sub` (`ltripleL_ptrtoint`): the block is neither `unnamed_addr` nor a label, the
  integer is the address (`PPtr.toInt_val_eq`), and the exposure the conversion records (the block
  escaped, the environment holding a pointer based on it) writes nothing, so a reader that computes
  it keeps `InCallWR f []` (`PdSt.expose`) and returns with `St.WritesOnlyR []`
  (`ltripleL_popFrame_wr`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic FVM.Memory LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own MProp
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Specs2
variable {w : Who}

ll_def maxMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @max2(i32 noundef %a, i32 noundef %b) {
  %m = tail call i32 @llvm.smax.i32(i32 %a, i32 %b)
  ret i32 %m
}
declare i32 @llvm.smax.i32(i32, i32)"

/-- **`max2`'s block over owned memory**, from a frame that owns the blocks `bs` (their records at
`lv`): the intrinsic call (`Spec.beginCall_intrinsic`, `Spec.exec_smax`), the `ret`, the frame's
pop (`ltripleL_popFrame_top`: the records then `dead`). -/
theorem max2_body (a b : BitVec 32) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) :
    LTriple stL (fnBody {} maxMod call 0 maxMod.f0 (0, #[.int 32 (.val a), .int 32 (.val b)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun r _ _ _ res => r = .ok (.ret (.int 32 (.val (if a.sle b then b else a)))) ∧
        recsPt bs (fun _ => .dead) res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- **`max2`'s block**: the signed maximum. From `max2_body` with `Mem.Wf` added: a well-formed
memory owns its innermost frame's block records (`topIs_of_frames`). -/
theorem max2_blk (a b : BitVec 32) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} maxMod call 0 maxMod.f0 (0, #[.int 32 (.val a), .int 32 (.val b)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (if a.sle b then b else a))); (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_at
    (fun p : List BlockId × (BlockId → Live) => max2_body a b call p.1 p.2)
    fun _ s _ ⟨hf, hw⟩ => by
      obtain ⟨bs, ht, ho⟩ := topIs_of_frames hw hf
      exact ⟨(bs, s.mem.liveOf), ⟨hw, ht, ho⟩, fun _ _ _ _ hr => by subst hr; rfl⟩)

ll_def mmMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @mm(i32 noundef %a, i32 noundef %b) {
  %x = tail call i32 @llvm.smin.i32(i32 %a, i32 %b)
  %y = tail call i32 @llvm.umax.i32(i32 %a, i32 %b)
  %z = tail call i32 @llvm.umin.i32(i32 %x, i32 %y)
  ret i32 %z
}
declare i32 @llvm.smin.i32(i32, i32)
declare i32 @llvm.umax.i32(i32, i32)
declare i32 @llvm.umin.i32(i32, i32)"

/-- **`mm`'s block over owned memory**, from a frame that owns the blocks `bs`: the three intrinsic
calls, the `ret`, the frame's pop. -/
theorem mm_body (a b : BitVec 32) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) :
    LTriple stL (fnBody {} mmMod call 0 mmMod.f0 (0, #[.int 32 (.val a), .int 32 (.val b)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun r _ _ _ res => r = .ok (.ret (.int 32 (.val
        (if (if a.sle b then a else b).ule (if a.ule b then b else a) then (if a.sle b then a else b)
          else (if a.ule b then b else a))))) ∧ recsPt bs (fun _ => .dead) res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- **`mm`'s block**: the unsigned minimum of the signed minimum and the unsigned maximum. From
`mm_body` with `Mem.Wf` added. -/
theorem mm_blk (a b : BitVec 32) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} mmMod call 0 mmMod.f0 (0, #[.int 32 (.val a), .int 32 (.val b)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val
      (if (if a.sle b then a else b).ule (if a.ule b then b else a) then (if a.sle b then a else b)
        else (if a.ule b then b else a)))); (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_at
    (fun p : List BlockId × (BlockId → Live) => mm_body a b call p.1 p.2)
    fun _ s _ ⟨hf, hw⟩ => by
      obtain ⟨bs, ht, ho⟩ := topIs_of_frames hw hf
      exact ⟨(bs, s.mem.liveOf), ⟨hw, ht, ho⟩, fun _ _ _ _ hr => by subst hr; rfl⟩)

ll_def pickMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @pick(i1 noundef %c) {
entry:
  br i1 %c, label %yes, label %no
yes:
  br label %join
no:
  br label %join
join:
  %r = phi i32 [ 1, %yes ], [ undef, %no ]
  ret i32 %r
}"

/-- The `%no` block over owned memory, owning nothing: the jump to `%join` with the `undef`, read
as poison (`Spec.const_undef_int`, lifted in `IR/Own/Consts.lean`). -/
theorem pick_no_body (c : Val) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} pickMod call 0 pickMod.f0 (1, #[c])).run
      (fun _ _ _ r => True ∧ emp r)
      (fun r _ _ _ res => r = .error (3, #[c, .int 32 .poison]) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen [Env.jump]

/-- The `%no` block (label 1, reverse post-order) jumps to `%join` with the `undef`, read as
poison. From `pick_no_body` with `Mem.Wf` added. -/
theorem pick_no (c : Val) (call : CallTarget → M Ret) (Q : Ret → SemM.Assn St Event)
    (I : Label × Env → SemM.Assn St Event) (hI : ∀ o s h, I (3, #[c, .int 32 .poison]) o s h) :
    ⦃fun _ s _ => True ∧ s.mem.Wf⦄ fnBody {} pickMod call 0 pickMod.f0 (1, #[c]) ⦃Q; (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (pick_no_body c call)
    (fun _ s _ ⟨_, hW⟩ => ⟨hW, trivial, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ hr => by subst hr; exact hI _ _ _))

ll_def pickPMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @pickP(i1 noundef %c) {
entry:
  br i1 %c, label %yes, label %no
yes:
  br label %join
no:
  br label %join
join:
  %r = phi i32 [ 1, %yes ], [ poison, %no ]
  ret i32 %r
}"

/-- The `poison` input of the `phi` over owned memory, owning nothing
(`Spec.const_poison_int`). -/
theorem pickP_no_body (c : Val) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} pickPMod call 0 pickPMod.f0 (1, #[c])).run
      (fun _ _ _ r => True ∧ emp r)
      (fun r _ _ _ res => r = .error (3, #[c, .int 32 .poison]) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen [Env.jump]

/-- The `poison` input of the `phi`, read as poison. From `pickP_no_body` with `Mem.Wf` added. -/
theorem pickP_no (c : Val) (call : CallTarget → M Ret) (Q : Ret → SemM.Assn St Event)
    (I : Label × Env → SemM.Assn St Event) (hI : ∀ o s h, I (3, #[c, .int 32 .poison]) o s h) :
    ⦃fun _ s _ => True ∧ s.mem.Wf⦄ fnBody {} pickPMod call 0 pickPMod.f0 (1, #[c])
      ⦃Q; (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (pickP_no_body c call)
    (fun _ s _ ⟨_, hW⟩ => ⟨hW, trivial, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ hr => by subst hr; exact hI _ _ _))

ll_def nodeMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i1 @nextIsNull(ptr noundef nonnull %p) {
  %q = getelementptr inbounds nuw i8, ptr %p, i64 8
  %n = load ptr, ptr %q, align 8
  %c = icmp eq ptr %n, null
  ret i1 %c
}"

/-- **The state facts of `nextIsNull`'s block**, inside the call of function `g` from `s₀`, the
node at `p`, its `next` field's answer over its owned bytes `bs` (`ptrAns`, over any global part
`g₀`): room for the field's offset, the fast path, the null block, the answer null or at a nonzero
address, no live `captures` keeping whether it is null private (`NullCmpFree`), and its address
defined. -/
def NodeSt (g : FnId) (s₀ : St) (p : Ptr) (g₀ : Glob) (bs : List Byte) (s : St) : Prop :=
  InCallKept g s₀ s ∧ Room s.mem p 8 ∧ s.accessFree = true ∧ NullBlk s.mem ∧
    NullOr s.mem (ptrAns g₀ (p.add 8) (arrCells p bs)) ∧
    NullCmpFree s (ptrAns g₀ (p.add 8) (arrCells p bs)) ∧
    ((ptrAns g₀ (p.add 8) (arrCells p bs)).addr? s.mem).isSome = true

/-- **`nextIsNull`'s block over owned memory** (its run, as `llvm_lvcgen` walks it), function `g` of
any module, inside the call from `s₀`: over the node's 16 bytes `bs` owned at `π`, the `next` field
read as a pointer from them (`ltripleL_loadPtr_ownArr`, the field's access guard from `hG`) and
compared with `null` (`triple_icmp_null`); the block returns whether the field holds null, the
bytes given back and the caller its state (`St.KeptR s₀`, `ltripleL_popFrame_kept`); no UB. -/
theorem nextIsNull_body (g : FnId) (s₀ : St) (p : Ptr) (π : Perm) (bs : List Byte) (g₀ : Glob)
    (hb : 16 ≤ bs.length) (hnw : p.off.toNat + bs.length < 2 ^ 64)
    (hG : ∀ s, NodeSt g s₀ p g₀ bs s → AccessOK (globOf s.mem) (p.add 8) 8 8 .read)
    (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} nodeMod call g nodeMod.f0 (0, #[.ptr (.val p)])).run
      (fun _ s _ r => NodeSt g s₀ p g₀ bs s ∧ ownArr p π bs r)
      (fun r _ s _ res => (r = .ok (.ret (.int 1 (.val (BitVec.ofBool
          (decide (ptrAns g₀ (p.add 8) (arrCells p bs) = .val Ptr.null)))))) ∧ St.KeptR s₀ s) ∧
        ownArr p π bs res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen [NodeSt] specs [ltripleL_loadPtr_ownArr (π := π) (NodeSt g s₀ p g₀ bs) g₀ hG
      (hp := fun _ h => h.2.2.2.2.1.val),
    ltripleL_popFrame_kept s₀ (NodeSt g s₀ p g₀ bs) (fun _ h => h.1)]
  all_goals simp_all

/-! ### `nextIsNull`'s block at a concrete state

A global block of 16 bytes whose second half holds the fragments of the null pointer; `nextIsNull`
entered from the state holding it (no root: its parameter has no "based on" attribute). The node's
bytes are owned in full, the field reads null, and the block returns `1`. -/

/-- The node's bytes: 8 data bytes, then the null pointer's fragments. -/
def nodeBytes : List Byte := List.replicate 8 (.bits 0 0) ++ encode .ptr (.ptr (.val Ptr.null))

/-- One global block of 16 bytes, aligned to 8, holding `nodeBytes`. -/
def nodeMem : Mem := globalsMem [{ size := 16, align := 8, bytes := nodeBytes }]

/-- The caller's state: the node's block, its start as global `0`'s address, nothing active. -/
def sN : St := { mem := nodeMem, addrs := { globals := #[gptr 0] } }

/-- Inside `nextIsNull` called on the node's start. -/
def sNIn : St := (enterR {} 0 nodeMod.f0 {} [.ptr (.val (gptr 0))] sN).2

theorem sNIn_eq : sNIn = enterSt {} 0 (nodeMod.f0.attrs.meet {}) sN := by
  have hroot : rootsNeeded {} nodeMod.f0 {} [.ptr (.val (gptr 0))] = false := by root_simp
  unfold sNIn; rw [enterR_of_unrooted sN hroot]

theorem sNIn_mem : sNIn.mem = pushMem {} 0 nodeMem := by
  unfold sNIn; rw [enterR_mem]; rfl

theorem sNIn_wf : sNIn.mem.Wf := by
  rw [sNIn_mem]; exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial)

theorem sNIn_kept : InCallKept 0 sN sNIn := by
  have hroot : rootsNeeded {} nodeMod.f0 {} [.ptr (.val (gptr 0))] = false := by root_simp
  have hi := InCallR.enter {} 0 nodeMod.f0 {} [.ptr (.val (gptr 0))] sN
  unfold sNIn
  rw [enterR_of_unrooted sN hroot] at hi ⊢
  exact ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩

/-- The field's answer over the owned bytes is the null pointer. -/
theorem nodeAns (g : Glob) : ptrAns g ((gptr 0).add 8) (arrCells (gptr 0) nodeBytes) = .val Ptr.null := by
  rw [ptrAns_indep (globOf nodeMem) _ _ _ (.inl (by decide +kernel))]
  decide +kernel

theorem nodeSt_sNIn : NodeSt 0 sN (gptr 0) (globOf nodeMem) nodeBytes sNIn := by
  refine ⟨sNIn_kept, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sNIn_mem]; decide +kernel
  · rw [sNIn_eq]; rfl
  · rw [sNIn_mem]; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [nodeAns]; exact .inl rfl
  · rw [nodeAns]; exact NullCmpFree.null _
  · rw [nodeAns, sNIn_mem]; decide +kernel

/-- **`nextIsNull_body`'s precondition holds at `sNIn`**, the node's bytes owned in full; its
answer there is `1` (`nodeAns`). -/
theorem nextIsNull_body_applies (call : CallTarget → M Ret) :
    Applies (nextIsNull_body (w := Who.main) 0 sN (gptr 0) Perm.full nodeBytes (globOf nodeMem)
      (by decide) (by decide) (fun s h => AccessOK.congr (g := globOf nodeMem) (by decide +kernel)
        (globOf_blocks_congr h.1.blocks)) call) sNIn :=
  fun _ _ => ⟨sNIn_wf, own_pure_and nodeSt_sNIn (by
    show own _ sNIn.mem; rw [sNIn_mem]; exact own_ownArr_of_holds (by decide +kernel))⟩

ll_def rangeMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define range(i32 0, 8) i32 @small() {
  ret i32 5
}"

-- The return attributes are a literal record with a `range`: not `plain`.
#guard !rangeMod.f0.retAttrs.plain
#guard ({ rangeMod.f0.retAttrs with range := none } : ParamAttrs).plain

/-- A value in its `range` passes the check unchanged. -/
example : checkAttrs "return value" rangeMod.f0.retAttrs (.int 32 (.val 5)) =
    pure (.int 32 (.val 5)) :=
  checkAttrs_int_range _ rfl 5 (by decide)

/-- **`small`'s block over owned memory**, from a frame that owns the blocks `bs`: the `ret`'s
`range` check (`triple_checkAttrsFull_int`, `5 ∈ [0, 8)` decided), the frame's pop. -/
theorem small_body (call : CallTarget → M Ret) (bs : List BlockId) (lv : BlockId → Live) :
    LTriple stL (fnBody {} rangeMod call 0 rangeMod.f0 (0, #[])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun r _ _ _ res => r = .ok (.ret (.int 32 (.val 5))) ∧ recsPt bs (fun _ => .dead) res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_popFrame_top bs lv]

/-- **The `ret` of `small`**: the value in its `range`. From `small_body` with `Mem.Wf` added. -/
theorem small_blk (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} rangeMod call 0 rangeMod.f0 (0, #[])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val 5)); (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_at
    (fun p : List BlockId × (BlockId → Live) => small_body call p.1 p.2)
    fun _ s _ ⟨hf, hw⟩ => by
      obtain ⟨bs, ht, ho⟩ := topIs_of_frames hw hf
      exact ⟨(bs, s.mem.liveOf), ⟨hw, ht, ho⟩, fun _ _ _ _ hr => by subst hr; rfl⟩)

/-! ## `llvm.abs` (Clang `-O1`'s `abs`) -/

ll_def absMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local range(i32 0, -2147483648) i32 @absdiff(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %sub = sub nsw i32 %a, %b
  %0 = tail call i32 @llvm.abs.i32(i32 %sub, i1 true)
  ret i32 %0
}
declare i32 @llvm.abs.i32(i32, i1 immarg) #1
attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable }
attributes #1 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
"

/-- The magnitude of a 32-bit value other than `INT_MIN` is below `2^31`. -/
theorem abs_lt (x : BitVec 32) (h : (x == BitVec.intMin 32) = false) :
    x.abs.toNat < 2147483648 := by
  have hx : x.toNat ≠ 2147483648 := by
    intro h'; have : x = BitVec.intMin 32 := BitVec.eq_of_toNat_eq (by simp [h']); simp [this] at h
  unfold BitVec.abs
  split
  · rename_i hm
    have := (BitVec.msb_eq_true_iff_two_mul_ge).mp hm
    simp [BitVec.toNat_neg]; omega
  · rename_i hm
    have := (BitVec.msb_eq_false_iff_two_mul_lt).mp (by simpa using hm)
    omega

/-- **`absdiff`'s block over owned memory**, from a frame that owns the blocks `bs`: the `sub nsw`
under no overflow, `llvm.abs` under `a - b ≠ INT_MIN`, the `ret`'s `range` (the magnitude is below
`2^31`, `abs_lt`), the frame's pop. -/
theorem abs_body (a b : BitVec 32) (hov : a.ssubOverflow b = false)
    (hmin : (a - b == BitVec.intMin 32) = false) (call : CallTarget → M Ret) (bs : List BlockId)
    (lv : BlockId → Live) :
    LTriple stL (fnBody {} absMod call 0 absMod.f0 (0, #[.int 32 (.val a), .int 32 (.val b)])).run
      (fun _ s _ r => TopIs bs s.mem ∧ recsPt bs lv r)
      (fun r _ _ _ res => r = .ok (.ret (.int 32 (.val (a - b).abs))) ∧
        recsPt bs (fun _ => .dead) res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hr : inRange (a - b).abs 0 2147483648 = true := by
    have := abs_lt _ hmin
    revert this
    generalize (a - b).abs = y
    intro hy
    simp [inRange]
    omega
  have hsub : PVal.poisonIf (a.ssubOverflow b) (a - b) = .val (a - b) := by simp [hov]
  have habs : (IUnIntr.abs true).eval (.val (a - b)) = .val (a - b).abs := by
    rw [Logic.abs_val]; simp [hmin]
  llvm_lvcgen [hsub, habs] specs [ltripleL_popFrame_top bs lv] using hr

/-- `absdiff`'s block: the magnitude of the difference. From `abs_body` with `Mem.Wf` added. -/
theorem absBlk (a b : BitVec 32) (hov : a.ssubOverflow b = false)
    (hmin : (a - b == BitVec.intMin 32) = false) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.Wf⦄
      fnBody {} absMod call 0 absMod.f0 (0, #[.int 32 (.val a), .int 32 (.val b)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val (a - b).abs)); (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_at
    (fun p : List BlockId × (BlockId → Live) => abs_body a b hov hmin call p.1 p.2)
    fun _ s _ ⟨hf, hw⟩ => by
      obtain ⟨bs, ht, ho⟩ := topIs_of_frames hw hf
      exact ⟨(bs, s.mem.liveOf), ⟨hw, ht, ho⟩, fun _ _ _ _ hr => by subst hr; rfl⟩)

/-- The other unary integer intrinsics on a defined operand: their values (`ctpop_val`, …). -/
example (x : BitVec 8) : IUnIntr.ctpop.eval (.val x) = .val x.cpop := Logic.ctpop_val x
example (x : BitVec 32) : (IUnIntr.ctlz true).eval (.val x) = PVal.poisonIf (x == 0) x.clz :=
  Logic.ctlz_val true x

/-! ## A pointer difference (Clang `-O1`: `ptrtoint`, `sub`) -/

ll_def pdMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local i64 @span_sum(ptr noundef %b, ptr noundef %e) local_unnamed_addr #0 {
entry:
  %cmp.not7 = icmp eq ptr %b, %e
  br i1 %cmp.not7, label %for.cond.cleanup, label %for.body

for.cond.cleanup:
  %n.0.lcssa = phi i64 [ 0, %entry ], [ %add, %for.body ]
  %sub.ptr.lhs.cast = ptrtoint ptr %e to i64
  %sub.ptr.rhs.cast = ptrtoint ptr %b to i64
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast
  %sub.ptr.div = ashr exact i64 %sub.ptr.sub, 2
  %add1 = add nsw i64 %n.0.lcssa, %sub.ptr.div
  ret i64 %add1

for.body:
  %p.09 = phi ptr [ %incdec.ptr, %for.body ], [ %b, %entry ]
  %n.08 = phi i64 [ %add, %for.body ], [ 0, %entry ]
  %0 = load i32, ptr %p.09, align 4
  %conv = sext i32 %0 to i64
  %add = add nsw i64 %n.08, %conv
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %p.09, i64 4
  %cmp.not = icmp eq ptr %incdec.ptr, %e
  br i1 %cmp.not, label %for.cond.cleanup, label %for.body
}

define dso_local noundef i64 @pdiff(ptr noundef %a, ptr noundef %b) local_unnamed_addr #1 {
entry:
  %sub.ptr.lhs.cast = ptrtoint ptr %a to i64
  %sub.ptr.rhs.cast = ptrtoint ptr %b to i64
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast
  ret i64 %sub.ptr.sub
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable }
"

-- Labels of `span_sum` (reverse post-order): the exit block is 2.
#guard pdMod.labels_f0 == ["%entry", "%for.body", "%for.cond.cleanup"]

section
variable [Who]

/-- **The state of a reader that converts `a` and `b` to integers**: inside a call that writes
nothing (`InCallWR f []`, which admits the escapes), its frame owning no block, the two addresses,
and neither block `unnamed_addr` nor a label nor a pointer whose address a live activation forbids
capturing (`castVal` stops with `unsupported` there). Every exposure keeps it (`PdSt.expose`). -/
structure PdSt (f : FnId) (s₀ : St) (a b : Ptr) (aa ab : BitVec 64) (s : St) : Prop where
  wr : InCallWR f [] s₀ s
  frame : TopFrameEmpty s.mem
  addrA : s.mem.addrOf a = some aa
  addrB : s.mem.addrOf b = some ab
  ua : s.mem.unnamedAt a.blk = false
  la : s.mem.labelAt a.blk = false
  ub : s.mem.unnamedAt b.blk = false
  lb : s.mem.labelAt b.blk = false
  ca : s.addrCaptureBarred a = false
  cb : s.addrCaptureBarred b = false

end

theorem PdSt.expose {f : FnId} {s₀ : St} {a b : Ptr} {aa ab : BitVec 64} {s : St}
    (h : PdSt f s₀ a b aa ab s) (q : Ptr) : PdSt f s₀ a b aa ab (s.expose q) :=
  ⟨exposeStable_inCallWR s₀ _ q h.wr, exposeStable_topFrameEmpty _ q h.frame,
    exposeStable_addrOf a aa _ q h.addrA, exposeStable_addrOf b ab _ q h.addrB,
    exposeStable_unnamedAt a.blk _ q h.ua, exposeStable_labelAt a.blk _ q h.la,
    exposeStable_unnamedAt b.blk _ q h.ub, exposeStable_labelAt b.blk _ q h.lb, h.ca, h.cb⟩

/-- The conversion of a pointer of `PdSt` with no `inrange` window: its address. -/
theorem PdSt.ptrtoint_a {f : FnId} {s₀ : St} {a b : Ptr} {aa ab : BitVec 64}
    (ha : a.inrFree = true) (s : St) (h : PdSt f s₀ a b aa ab s) :
    s.mem.unnamedAt a.blk = false ∧ s.mem.labelAt a.blk = false ∧ s.addrCaptureBarred a = false ∧
      (PPtr.val a).toInt s.mem 64 = .val aa :=
  ⟨h.ua, h.la, h.ca, by rw [PPtr.toInt_val_eq h.addrA ha]; simp⟩

theorem PdSt.ptrtoint_b {f : FnId} {s₀ : St} {a b : Ptr} {aa ab : BitVec 64}
    (hb : b.inrFree = true) (s : St) (h : PdSt f s₀ a b aa ab s) :
    s.mem.unnamedAt b.blk = false ∧ s.mem.labelAt b.blk = false ∧ s.addrCaptureBarred b = false ∧
      (PPtr.val b).toInt s.mem 64 = .val ab :=
  ⟨h.ub, h.lb, h.cb, by rw [PPtr.toInt_val_eq h.addrB hb]; simp⟩

attribute [local irreducible] castVal in
/-- **`pdiff`'s body over owned memory** (`return a - b;` on `const char *`), owning nothing: the
two `ptrtoint`s (`ltripleL_ptrtoint`, each exposing its block: `PdSt.expose`), the `sub`, the
`noundef` check of the result, the exit (`ltripleL_popFrame_wr`: `St.WritesOnlyR []`). `castVal`
stays folded: unifying the second conversion with the first one's specification would otherwise
unfold both conversions and run them. -/
theorem pdiff_body (a b : Ptr) (aa ab : BitVec 64) (ha : a.inrFree = true) (hb : b.inrFree = true)
    (s₀ : St) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} pdMod call 1 pdMod.f1 (0, #[.ptr (.val a), .ptr (.val b)])).run
      (fun _ s _ r => PdSt 1 s₀ a b aa ab s ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.int 64 (.val (aa - ab)))) ∧ St.WritesOnlyR [] s₀ s) ∧
        emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_ptrtoint {} 64 a aa (PdSt 1 s₀ a b aa ab) (PdSt 1 s₀ a b aa ab)
      (PdSt.ptrtoint_a ha) (fun _ h => h.expose a),
    ltripleL_ptrtoint {} 64 b ab (PdSt 1 s₀ a b aa ab) (PdSt 1 s₀ a b aa ab)
      (PdSt.ptrtoint_b hb) (fun _ h => h.expose b),
    ltripleL_popFrame_wr s₀ (PdSt 1 s₀ a b aa ab) (fun _ h => ⟨h.wr, h.frame⟩)]

/-- **`pdiff`'s body** (`return a - b;` on `const char *`), inside a call that may write nothing
(`InCallWR 1 []`): the address difference, the caller's state up to the escapes
(`St.WritesOnlyR []`). From `pdiff_body` with `Mem.Wf` added. -/
theorem pdiffBlk (a b : Ptr) (aa ab : BitVec 64) (ha : a.inrFree = true) (hb : b.inrFree = true)
    (s₀ : St) (call : CallTarget → M Ret) (J : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => InCallWR 1 [] s₀ s ∧ TopFrameEmpty s.mem ∧ s.mem.addrOf a = some aa ∧
      s.mem.addrOf b = some ab ∧ s.mem.unnamedAt a.blk = false ∧ s.mem.labelAt a.blk = false ∧
      s.mem.unnamedAt b.blk = false ∧ s.mem.labelAt b.blk = false ∧
      s.addrCaptureBarred a = false ∧ s.addrCaptureBarred b = false ∧ s.mem.Wf⦄
      fnBody {} pdMod call 1 pdMod.f1 (0, #[.ptr (.val a), .ptr (.val b)])
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (aa - ab))) ∧ St.WritesOnlyR [] s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (pdiff_body a b aa ab ha hb s₀ call)
    (fun _ s _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hW⟩ =>
      ⟨hW, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

attribute [local irreducible] castVal in
/-- **`span_sum`'s exit block over owned memory** (`return n + (e - b);` on `const int *`), owning
nothing: the two `ptrtoint`s, the difference in `int`s (`ashr exact` by 2: `hex`), the `add nsw`
(`hov`), the exit (`St.WritesOnlyR []`); one VC, the result's value (`ashr exact`, `add nsw`). -/
theorem spanExit_body (b e : Ptr) (ab ae n : BitVec 64) (hb : b.inrFree = true)
    (he : e.inrFree = true) (hex : ((ae - ab).sshiftRight 2) <<< 2 = ae - ab)
    (hov : n.saddOverflow ((ae - ab).sshiftRight 2) = false) (c : Val) (s₀ : St)
    (call : CallTarget → M Ret) :
    LTriple stL
      (fnBody {} pdMod call 0 pdMod.f0 (2, #[.ptr (.val b), .ptr (.val e), c, .int 64 (.val n)])).run
      (fun _ s _ r => PdSt 0 s₀ b e ab ae s ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.int 64 (.val (n + (ae - ab).sshiftRight 2)))) ∧
        St.WritesOnlyR [] s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_ptrtoint {} 64 e ae (PdSt 0 s₀ b e ab ae) (PdSt 0 s₀ b e ab ae)
      (fun s h => (PdSt.ptrtoint_b he s h)) (fun _ h => h.expose e),
    ltripleL_ptrtoint {} 64 b ab (PdSt 0 s₀ b e ab ae) (PdSt 0 s₀ b e ab ae)
      (PdSt.ptrtoint_a hb) (fun _ h => h.expose b),
    ltripleL_popFrame_wr s₀ (PdSt 0 s₀ b e ab ae) (fun _ h => ⟨h.wr, h.frame⟩)]
  simp [IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.lift2,
    hex, hov]

/-- **`span_sum`'s exit block** (`return n + (e - b);` on `const int *`): `n` plus the pointer
difference in `int`s, inside a reader (`InCallWR 0 []`). From `spanExit_body` with `Mem.Wf`
added. -/
theorem spanExitBlk (b e : Ptr) (ab ae n : BitVec 64) (hb : b.inrFree = true)
    (he : e.inrFree = true) (hex : ((ae - ab).sshiftRight 2) <<< 2 = ae - ab)
    (hov : n.saddOverflow ((ae - ab).sshiftRight 2) = false) (c : Val) (s₀ : St)
    (call : CallTarget → M Ret) (J : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => InCallWR 0 [] s₀ s ∧ TopFrameEmpty s.mem ∧ s.mem.addrOf b = some ab ∧
      s.mem.addrOf e = some ae ∧ s.mem.unnamedAt b.blk = false ∧ s.mem.labelAt b.blk = false ∧
      s.mem.unnamedAt e.blk = false ∧ s.mem.labelAt e.blk = false ∧
      s.addrCaptureBarred b = false ∧ s.addrCaptureBarred e = false ∧ s.mem.Wf⦄
      fnBody {} pdMod call 0 pdMod.f0 (2, #[.ptr (.val b), .ptr (.val e), c, .int 64 (.val n)])
    ⦃fun r _ s _ => r = .ret (.int 64 (.val (n + (ae - ab).sshiftRight 2))) ∧
      St.WritesOnlyR [] s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure
    (spanExit_body b e ab ae n hb he hex hov c s₀ call)
    (fun _ s _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hW⟩ =>
      ⟨hW, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

end LLVM2Lean.Tests.IR.Logic.Specs2
