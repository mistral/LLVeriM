import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.Atomic
import LLVM2Lean.IR.Own.Concrete

/-!
# Atomics in body mode

Programs with atomic accesses and their variants, each block walked in body mode
(`llvm_bwalk`) unless said otherwise, each contract a local triple with an `Applies` test:

* `incr`: an `alloca`'d `i32` slot, an atomic `store` (`release`), a `fence seq_cst`, an
  `atomicrmw add 1` (`acq_rel`) and an atomic `load` (`acquire`), returning `x + 1`; each effect
  check by `body_checkInstEffect_atomKeep` (the verdict `AtomAt`, on the fast path with no live
  `nosync` activation, `atomAt_fast`), the atomic store and load by the slot's plain
  specifications, the read-modify-write by `body_rmwInt_slot`;
* `cas`: a strong `cmpxchg` that succeeds; `casw`: a `weak` one, its spurious failure drawn by the
  program and taken by `body_cmpxchgInt_slot` (returns `7` or `x`); `casf`: one that fails
  (`cmpxchgUpd_int_ne`), the plain load's check taken by the same specification (`PolAt`); in each,
  the check of the write after the memory operation (`checkCasWrite`) is nothing on the fast path
  (`body_checkCasWriteKeep`);
* `incm`: `monotonic` accesses in a `nosync` function, off the fast path, at the state its call
  enters from a caller that made a root: the slot's facts are `SlotsU`, each atomic verdict the
  policy's (`atomAt_of_passesPtr`, through `atomPass_store_of` and `atomPass_rmw_of`), the `nosync`
  check passed by the ordering (`syncOK_monotonic`); a `release` store there has no verdict
  (`release_no_verdict`);
* `setr`: a `release` store through a pointer argument over owned memory, walked by `llvm_lvcgen`
  with `lspec_checkInstEffect_atom`, applied at a concrete state (`setr_fast_applies`);
* `ltripleL_rmwInt_ownInts` at element `1` of an owned array `[5, 7]`, applied at a concrete state
  (`rmwInt_elem1_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace Tests.IR.Own.Body.Atomic

ll_def incrMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @incr(i32 noundef %x) {
  %p = alloca i32, align 4
  store atomic i32 %x, ptr %p release, align 4
  fence seq_cst
  %o = atomicrmw add ptr %p, i32 1 acq_rel
  %v = load atomic i32, ptr %p acquire, align 4
  ret i32 %v
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- On entry: the fast path, no live `nosync` activation, the innermost frame owning no block. -/
def Pre (s : St) : Prop :=
  s.accessFree = true ∧ s.acts.any (·.nosync) = false ∧ TopFrameEmpty s.mem

/-- The innermost frame owns exactly block `b`. -/
def TopOwns (b : BlockId) (s : St) : Prop :=
  ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = [b]

/-- After the `alloca` of the slot `p`: the fast path, no live `nosync` activation, the innermost
frame owning exactly `p`'s block, the slot's access guards. -/
def SlotΦ (p : Ptr) (s : St) : Prop :=
  s.accessFree = true ∧ s.acts.any (·.nosync) = false ∧ TopOwns p.blk s ∧
    AccessOK (glob (stL.get s)) p 4 4 .write ∧ AccessOK (glob (stL.get s)) p 4 4 .read

/-- The cut map: the entry only, the body's state with no atom. -/
abbrev cutI (x : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [] Pre s

/-- **`incr`'s block in body mode**, at the frame `R`. -/
abbrev BB (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] Pre s⦄ fnBody {} incrMod call 0 incrMod.f0 (0, #[.int 32 (.val x)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val (x + 1))) ∧ True) ∧ sepList [] r)
          (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ cutI x R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

theorem Pre.frames (s : St) (h : Pre s) : s.mem.frames ≠ [] := by
  obtain ⟨-, -, fr, frs, hf, -⟩ := h
  rw [hf]; exact List.cons_ne_nil _ _

theorem Pre.charge {n : Nat} (s : St) (m' : Mem) (h : Pre s)
    (hg : glob m' = chargedG (glob (stL.get s)) n) : Pre (stL.set m' s) := by
  have hf : m'.frames = s.mem.frames := congrArg Glob.frames hg
  obtain ⟨fr, frs, h1, h2⟩ := h.2.2
  exact ⟨h.1, h.2.1, fr, frs, hf.trans h1, h2⟩

theorem slotΦ_of {size align : Nat} (hsz : 4 ≤ size) (ha : 0 < align) (ha4 : align % 4 = 0)
    (p : Ptr) (s : St) (m' : Mem) (h : Pre s)
    (hA : AllocaG size align .alive p (glob (stL.get s)) (glob m')) : SlotΦ p (stL.set m' s) := by
  have hw := hA.accessOK_new .write hsz ha ha4
  have hr := hA.accessOK_new .read hsz ha ha4
  obtain ⟨rfl, -, x, fr, frs, hf, hg⟩ := hA
  obtain ⟨fr', frs', h1, h2⟩ := h.2.2
  have hf' : s.mem.frames = fr :: frs := hf
  rw [h1] at hf'
  cases hf'
  exact ⟨h.1, h.2.1, ⟨_, frs, congrArg Glob.frames hg, by simp [h2]⟩, hw, hr⟩

theorem SlotΦ.keep (p : Ptr) (s : St) (m : Mem) (h : SlotΦ p s)
    (hg : glob m = glob (stL.get s)) : SlotΦ p (stL.set m s) := by
  obtain ⟨hf, hn, ⟨fr, frs, h1, h2⟩, hw, hr⟩ := h
  have hfr : m.frames = s.mem.frames := congrArg Glob.frames hg
  refine ⟨hf, hn, ⟨fr, frs, hfr.trans h1, h2⟩, ?_, ?_⟩
  · show AccessOK (glob m) _ 4 4 .write
    rw [hg]; exact hw
  · show AccessOK (glob m) _ 4 4 .read
    rw [hg]; exact hr

theorem SlotΦ.sync {p : Ptr} {s : St} (h : SlotΦ p s) (a : Atomic) : SyncOK a s := by
  simp [SyncOK, h.2.1]

/-- `incr`'s block, walked by `llvm_bwalk`. -/
theorem blk0 (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : BB x call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt Pre (fun _ h => h) DivPost.total) R [],
    LTriple.bodySpec0 (body_stackCharge (B := none) Pre Pre (fun _ _ _ h => nomatch h) Pre.charge
      DivPost.total) R [],
    LTriple.bodySpecNew (body_allocaSlot (size := (1#32).toNat * (Ty.int 32).allocSize)
      (align := alignOr (Ty.int 32) 4) (by decide) Pre SlotΦ Pre.frames
      (slotΦ_of (by decide) (by decide) (by decide)) DivPost.total) R [] _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_nosyncLateKeep _ _ (SlotΦ _) (fun _ h => h.2.1) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpec0 (body_nosyncLateKeep _ _ (SlotΦ _) (fun _ h => h.2.1) DivPost.total) R
      [slotI 32 _ (x + 1)],
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotΦ _) DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)],
    LTriple.bodySpecAtLit (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotΦ _) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpecAtLit (body_rmwInt_slot (wd := 32) (by decide) x (by decide)
      (.int 32 (.val x)) (some (x + 1)) (fun rs => rmwIntUpd_int (op := .add) (by decide) 32 x 1#32 rs)
      (SlotΦ _) (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotI 32 _ x] [slotI 32 _ (x + 1)] [] [] rfl rfl,
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotΦ _) DivPost.total) R
      [slotI 32 _ (x + 1)],
    LTriple.bodySpecAtLit (body_loadInt_slot (wd := 32) (by decide) (x + 1) (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.2) DivPost.total) R [slotI 32 _ (x + 1)] [slotI 32 _ (x + 1)] [] []
      rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slot (SlotΦ _) (fun _ => True) (fun _ h => h.2.2.1)
      (fun _ _ _ _ _ => trivial) DivPost.total) R [slotI 32 _ (x + 1)] [] [] [] rfl rfl]
  all_goals rename_i hb
  case vc2 => exact atomAt_fence (hb.facts.sync _) hb.facts
  case vc1 | vc3 | vc4 => exact atomAt_fast rfl rfl hb.facts hb.facts.1 (hb.facts.sync _)
  case vc5 => exact hb.toPost rfl

/-- **`incr`'s body**: from the fast path with no live `nosync` activation and the innermost frame
owning no block, it returns `x + 1`; the slot's block allocated, written atomically, updated by the
read-modify-write, read atomically, then popped with the frame; or `oom`. No UB. -/
theorem incr_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} incrMod call 0 incrMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => Pre s ∧ sepList [] r)
      (fun v _ _ _ r => (v = .ret (.int 32 (.val (x + 1))) ∧ True) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutI x) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0 x call R).le_wp o s hi hb

/-- The state of a call's entry: one frame pushed on the empty memory, every other field at its
start value (no activation, so none is `nosync`). -/
def s₀ : St := { mem := Mem.empty.pushFrame }

theorem pre_s₀ : Pre s₀ := ⟨rfl, rfl, _, _, rfl, rfl⟩

/-- `incr_body`'s precondition holds at `s₀`. -/
theorem incr_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (incr_body (w := w) x call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

end

/-! ## A compare-exchange that succeeds -/

ll_def casMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @cas(i32 noundef %x) {
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  %r = cmpxchg ptr %p, i32 %x, i32 7 seq_cst monotonic
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
"

section
variable [Who]

/-- The cut map of `cas`: the entry only, the body's state with no atom. -/
abbrev cutC (x : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [] Pre s

/-- **`cas`'s block in body mode**, at the frame `R`: the compare-exchange with the stored `x`
succeeds, the block returns `7`. -/
abbrev BC (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] Pre s⦄ fnBody {} casMod call 0 casMod.f0 (0, #[.int 32 (.val x)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val 7)) ∧ True) ∧ sepList [] r)
          (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ cutC x R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

/-- `cas`'s block, walked by `llvm_bwalk`. -/
theorem blkC (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : BC x call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt Pre (fun _ h => h) DivPost.total) R [],
    LTriple.bodySpec0 (body_stackCharge (B := none) Pre Pre (fun _ _ _ h => nomatch h) Pre.charge
      DivPost.total) R [],
    LTriple.bodySpecNew (body_allocaSlot (size := (1#32).toNat * (Ty.int 32).allocSize)
      (align := alignOr (Ty.int 32) 4) (by decide) Pre SlotΦ Pre.frames
      (slotΦ_of (by decide) (by decide) (by decide)) DivPost.total) R [] _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpecAtLit (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpec0 (body_nosyncLateKeep _ _ (SlotΦ _) (fun _ h => h.2.1) DivPost.total) R
      [slotI 32 _ 7#32],
    LTriple.bodySpec0 (body_checkCasWriteKeep _ _ _ (SlotΦ _) (fun _ h => h.1) DivPost.total) R
      [slotI 32 _ 7#32],
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotΦ _) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpecAtLit (body_rmwInt_slot (wd := 32) (a := cmpxchgAlign (.int 32) 4) (by decide)
      x (by decide) (.agg [.int 32 (.val x), .int 1 (.val 1)]) (some 7#32)
      (fun rs => cmpxchgUpd_int_eq 32 rs x 7#32)
      (SlotΦ _) (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotI 32 _ x] [slotI 32 _ 7#32] [] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt_slot (wd := 32) (by decide) 7#32 (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.2) DivPost.total) R [slotI 32 _ 7#32] [slotI 32 _ 7#32] [] []
      rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slot (SlotΦ _) (fun _ => True) (fun _ h => h.2.2.1)
      (fun _ _ _ _ _ => trivial) DivPost.total) R [slotI 32 _ 7#32] [] [] [] rfl rfl]
  all_goals rename_i hb
  case vc1 | vc3 => exact Or.inl hb.facts.1
  case vc2 => exact atomAt_fast rfl rfl hb.facts hb.facts.1 (hb.facts.sync _)
  case vc4 => exact hb.toPost rfl

/-- **`cas`'s body**: the compare-exchange with the stored `x` succeeds and writes `7`, which the
function returns; or `oom`. No UB. -/
theorem cas_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} casMod call 0 casMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => Pre s ∧ sepList [] r)
      (fun v _ _ _ r => (v = .ret (.int 32 (.val 7)) ∧ True) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutC x) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkC x call R).le_wp o s hi hb

/-- `cas_body`'s precondition holds at `s₀`. -/
theorem cas_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (cas_body (w := w) x call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

#print axioms incr_body
#print axioms incr_body_applies
#print axioms cas_body
#print axioms cas_body_applies

end

/-! ## A weak compare-exchange: the spurious failure from the program

`casw` is `cas` with a `weak` `cmpxchg`: the step draws the spurious failure (`spuriousOf` of an
oracle answer), and the slot's specification takes it from the program (`body_cmpxchgInt_slot`, `sp`
left to the walk). The function returns `7` or, after a spurious failure, `x`. -/

ll_def caswMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @casw(i32 noundef %x) {
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  %r = cmpxchg weak ptr %p, i32 %x, i32 7 seq_cst monotonic
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
"

section
variable [Who]

/-- The cut map of `casw`: the entry only. -/
abbrev cutW (x : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [] Pre s

/-- **`casw`'s block in body mode**, at the frame `R`: it returns `7` or `x`. -/
abbrev BW (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] Pre s⦄ fnBody {} caswMod call 0 caswMod.f0 (0, #[.int 32 (.val x)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => ((v = .ret (.int 32 (.val 7)) ∨
          v = .ret (.int 32 (.val x))) ∧ True) ∧ sepList [] r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ cutW x R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

/-- `casw`'s block, walked by `llvm_bwalk`: the oracle draw of the spurious failure under the
slot's facts, the compare-exchange with `sp` from the program. -/
theorem blkW (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : BW x call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt Pre (fun _ h => h) DivPost.total) R [],
    LTriple.bodySpec0V (body_chooseInt (SlotΦ _) (fun _ h => h) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpec0 (body_stackCharge (B := none) Pre Pre (fun _ _ _ h => nomatch h) Pre.charge
      DivPost.total) R [],
    LTriple.bodySpecNew (body_allocaSlot (size := (1#32).toNat * (Ty.int 32).allocSize)
      (align := alignOr (Ty.int 32) 4) (by decide) Pre SlotΦ Pre.frames
      (slotΦ_of (by decide) (by decide) (by decide)) DivPost.total) R [] _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpecAtLit (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpec0 (body_nosyncLateKeep _ _ (SlotΦ _) (fun _ h => h.2.1) DivPost.total) R
      [slotI 32 _ _],
    LTriple.bodySpec0 (body_checkCasWriteKeep _ _ _ (SlotΦ _) (fun _ h => h.1) DivPost.total) R
      [slotI 32 _ _],
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotΦ _) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpecAtLit (body_cmpxchgInt_slot (wd := 32) (a := cmpxchgAlign (.int 32) 4)
      (by decide) x x 7#32 _ (by decide) (SlotΦ _) (fun _ h => h.2.2.2.1) (SlotΦ.keep _)
      DivPost.total) R [slotI 32 _ x] [slotI 32 _ _] [] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt_slot (wd := 32) (by decide) _ (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.2) DivPost.total) R [slotI 32 _ _] [slotI 32 _ _] [] [] rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slot (wd := 32) (SlotΦ _) (fun _ => True)
      (fun _ h => h.2.2.1) (fun _ _ _ _ _ => trivial) DivPost.total) R [slotI 32 _ _] [] [] []
      rfl rfl]
  all_goals rename_i hb
  case vc1 | vc3 => exact Or.inl hb.facts.1
  case vc2 => exact atomAt_fast rfl rfl hb.facts hb.facts.1 (hb.facts.sync _)
  case vc4 => exact hb.toPost (by split <;> simp)

/-- **`casw`'s body**: it returns `7`, or `x` after a spurious failure; or `oom`. No UB. -/
theorem casw_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} caswMod call 0 caswMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => Pre s ∧ sepList [] r)
      (fun v _ _ _ r => ((v = .ret (.int 32 (.val 7)) ∨ v = .ret (.int 32 (.val x))) ∧ True) ∧
        sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutW x) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkW x call R).le_wp o s hi hb

theorem casw_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (casw_body (w := w) x call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

end

/-! ## A compare-exchange that fails

`casf` stores `x`, then compare-exchanges against `y ≠ x`: nothing is written
(`cmpxchgUpd_int_ne`), the result is `{ x, false }`, and the function returns `x`. -/

ll_def casfMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @casf(i32 noundef %x, i32 noundef %y) {
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  %r = cmpxchg ptr %p, i32 %y, i32 7 seq_cst monotonic
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
"

section
variable [Who]

abbrev cutF (x y : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x), .int 32 (.val y)]) ∧ Body stL R [] Pre s

/-- **`casf`'s block in body mode**, at the frame `R`: it returns `x`. -/
abbrev BF (x y : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] Pre s⦄
      fnBody {} casfMod call 0 casfMod.f0 (0, #[.int 32 (.val x), .int 32 (.val y)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val x)) ∧ True) ∧ sepList [] r)
          (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x), .int 32 (.val y)])⌝ ⊓ cutF x y R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

/-- `casf`'s block, walked by `llvm_bwalk`. -/
theorem blkF (x y : BitVec 32) (hne : x ≠ y) (call : CallTarget → M Ret) (R : LProp) :
    BF x y call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt Pre (fun _ h => h) DivPost.total) R [],
    LTriple.bodySpec0 (body_stackCharge (B := none) Pre Pre (fun _ _ _ h => nomatch h) Pre.charge
      DivPost.total) R [],
    LTriple.bodySpecNew (body_allocaSlot (size := (1#32).toNat * (Ty.int 32).allocSize)
      (align := alignOr (Ty.int 32) 4) (by decide) Pre SlotΦ Pre.frames
      (slotΦ_of (by decide) (by decide) (by decide)) DivPost.total) R [] _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpecAtLit (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpec0 (body_nosyncLateKeep _ _ (SlotΦ _) (fun _ h => h.2.1) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpec0 (body_checkCasWriteKeep _ _ _ (SlotΦ _) (fun _ h => h.1) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotΦ _) DivPost.total) R
      [slotI 32 _ x],
    LTriple.bodySpecAtLit (body_rmwInt_slot (wd := 32) (a := cmpxchgAlign (.int 32) 4) (by decide)
      x (by decide) (.agg [.int 32 (.val x), .int 1 (.val 0)]) none
      (fun rs => cmpxchgUpd_int_ne 32 rs hne 7#32 false)
      (SlotΦ _) (fun _ h => h.2.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotI 32 _ x] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt_slot (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2.2) DivPost.total) R [slotI 32 _ x] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slot (SlotΦ _) (fun _ => True) (fun _ h => h.2.2.1)
      (fun _ _ _ _ _ => trivial) DivPost.total) R [slotI 32 _ x] [] [] [] rfl rfl]
  all_goals rename_i hb
  case vc1 => exact Or.inl hb.facts.1
  case vc2 => exact atomAt_fast rfl rfl hb.facts hb.facts.1 (hb.facts.sync _)
  -- the plain load's check, taken by the same specification (`AtomAt`'s catch-all, `PolAt`)
  case vc3 => exact atomAt_plain_fast rfl rfl (fun _ h => nomatch h) rfl hb.facts hb.facts.1
  case vc4 => exact hb.toPost rfl

/-- **`casf`'s body**: with `y ≠ x` the compare-exchange fails and writes nothing; the function
returns `x`; or `oom`. No UB. -/
theorem casf_body (x y : BitVec 32) (hne : x ≠ y) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} casfMod call 0 casfMod.f0)
        (0, #[.int 32 (.val x), .int 32 (.val y)]))
      (fun _ s _ r => Pre s ∧ sepList [] r)
      (fun v _ _ _ r => (v = .ret (.int 32 (.val x)) ∧ True) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutF x y) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkF x y hne call R).le_wp o s hi hb

theorem casf_body_applies (call : CallTarget → M Ret) :
    FVM.Memory.Applies (casf_body (w := w) 1#32 2#32 (by decide) call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

end

/-! ## Off the fast path, under a live `nosync` activation

`incm` is `incr` with `monotonic` accesses in a `nosync` function. Entered from a caller that made a
root (`tagged`), it runs off the fast path, under its own `nosync` activation. The slot's facts are
`SlotsU` (`IR/Own/BodySlots.lean`); each atomic check's verdict is the policy's, which every live
activation passes for the slot (`atomAt_of_passesPtr`: a load's, an atomic write's by
`atomPass_store_of`, the read-modify-write's by `atomPass_rmw_of`), and a `monotonic` ordering may
not synchronise, so the `nosync` check passes (`SyncOK`). A `release` store there has no verdict
(`release_no_verdict`). The contract applies at the state the call's entry makes
(`incm_body_applies`). -/

ll_def incmMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @incm(i32 noundef %x) #0 {
  %p = alloca i32, align 4
  store atomic i32 %x, ptr %p monotonic, align 4
  %o = atomicrmw add ptr %p, i32 1 monotonic, align 4
  %v = load atomic i32, ptr %p monotonic, align 4
  ret i32 %v
}

attributes #0 = { nosync }
"

section
variable [Who]

/-- What the call leaves its caller (`IR/Own/BodySlots.lean`). -/
abbrev KeptA (s₀ s : St) : Prop := St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem

abbrev cutM (s₀ : St) (x : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [] (SlotsU 0 s₀ []) s

/-- **`incm`'s block in body mode**, at the frame `R`, inside the call from `s₀`. -/
abbrev BM (s₀ : St) (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] (SlotsU 0 s₀ []) s⦄
      fnBody {} incmMod call 0 incmMod.f0 (0, #[.int 32 (.val x)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val (x + 1))) ∧ KeptA s₀ s) ∧
          sepList [] r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ cutM s₀ x R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

/-- A `monotonic` access never synchronises: its `nosync` check passes under any activation. -/
theorem syncOK_monotonic (sc : SyncScope) (s : St) : SyncOK ⟨.monotonic, sc⟩ s := by
  simp [SyncOK, Atomic.maySync]

/-- `incm`'s block, walked by `llvm_bwalk`. -/
theorem blkM (s₀ : St) (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) :
    BM s₀ x call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt_u 0 s₀ _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_u 0 s₀ _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_u (w := w) 0 s₀ _ DivPost.total) R _ _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_checkInstEffect_atomKeep _ _ (SlotsU 0 s₀ _) DivPost.total) R _,
    LTriple.bodySpecAtLit (body_storeInt32_slotU_u (f := 0) (s₀ := s₀) x DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpecAtLit (body_rmwInt32_slot_u (f := 0) (s₀ := s₀) x (.int 32 (.val x))
      (some (x + 1)) (fun rs => rmwIntUpd_int (op := .add) (by decide) 32 x 1#32 rs)
      DivPost.total) R [slotI 32 _ x] [slotI 32 _ (x + 1)] [] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt32_slot_u (f := 0) (s₀ := s₀) (x + 1) DivPost.total) R
      [slotI 32 _ (x + 1)] [slotI 32 _ (x + 1)] [] [] rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slots_u 0 s₀ [_] [slotI 32 _ (x + 1)]
      ⟨slotI_rec _ _ _, trivial⟩ DivPost.total) R [slotI 32 _ (x + 1)] [] [] [] rfl rfl]
  all_goals rename_i hb
  case vc1 | vc3 | vc5 =>
    exact atomAt_of_passesPtr rfl rfl hb.facts (syncOK_monotonic _ _)
      (hb.facts.passesPtr (by simp) false) (hb.facts.passesPtr (by simp) true)
  case vc2 | vc4 | vc6 => simp
  case vc7 => exact hb.toPost rfl

/-- **`incm`'s body inside the call from `s₀`**: from the slots' facts with no slot yet, it returns
`x + 1`, and the caller gets its stack and its blocks' guards back; or `oom`. No UB. -/
theorem incm_body (s₀ : St) (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} incmMod call 0 incmMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => SlotsU 0 s₀ [] s ∧ sepList [] r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (x + 1))) ∧ KeptA s₀ s) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutM s₀ x) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkM s₀ x call R).le_wp o s hi hb

/-- The caller: no frame, no activation, a root made earlier in the run (`tagged`). -/
def sT : St := { mem := Mem.empty, tagged := true }

/-- The state the call of `incm` from `sT` enters: a frame pushed, `incm`'s activation pushed. -/
abbrev sM (x : BitVec 32) : St := (enterR {} 0 incmMod.f0 {} [.int 32 (.val x)] sT).2

theorem sM_eq (x : BitVec 32) : sM x = enterSt {} 0 (incmMod.f0.attrs.meet {}) sT :=
  congrArg Prod.snd (enterR_of_unrooted sT rfl)

/-- **The entered state is off the fast path** (a root in the run). -/
theorem sM_not_fast (x : BitVec 32) : (sM x).accessFree = false := by rw [sM_eq]; rfl

/-- **`incm`'s own activation is live and `nosync`.** -/
theorem sM_nosync (x : BitVec 32) : (sM x).acts.any (·.nosync) = true := by rw [sM_eq]; rfl

theorem slotsU_sM (x : BitVec 32) : SlotsU 0 sT [] (sM x) := by
  refine ⟨InCallR.enter {} 0 incmMod.f0 {} _ sT, GuardsKept.of_blocks (by rw [enterR_mem]; rfl),
    ?_, ?_, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · rw [sM_eq]; rfl
  · rw [sM_eq]; exact ⟨_, _, rfl, rfl⟩

/-- **`incm_body` applies at the state its call enters**, off the fast path, under its live
`nosync` activation. -/
theorem incm_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (incm_body (w := w) sT x call) (sM x) :=
  fun _ _ => ⟨show (sM x).mem.Wf by
      rw [enterR_mem]; exact (keptRel_pushMem (cfg := {}) (f := 0) Mem.Wf.empty trivial).2.2,
    own_mono (fun _ h => ⟨slotsU_sM x, h⟩) (own_emp _)⟩

/-- **A `release` store has no verdict at that state**: its ordering may synchronise and a `nosync`
activation is live, so its effect check is UB and no specification steps over it. -/
theorem release_no_verdict (x : BitVec 32) (sc : SyncScope) (hsc : sc ≠ .singleThread) :
    ¬ SyncOK ⟨.release, sc⟩ (sM x) := by
  simp only [SyncOK, Atomic.maySync, sM_nosync]
  cases sc <;> simp_all

#print axioms casw_body
#print axioms casf_body
#print axioms incm_body
#print axioms incm_body_applies

end

/-! ## The atomic check through `llvm_lvcgen`

`setr` stores its argument through its pointer argument with a `release` store, over owned memory.
Its block is walked by `llvm_lvcgen` (engine A), the effect check by `lspec_checkInstEffect_atom`
(`ltripleL_checkInstEffect_atom` with one fact kept, keyed on the literal check), the store by the
plain typed store's specification (`lspec_store`): the contract is the same local triple. -/

ll_def setrMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define void @setr(ptr %p, i32 %x) {
entry:
  store atomic i32 %x, ptr %p release, align 4
  ret void
}
"

/-- The four stored bytes at `r`, owned in full with contents `f`, the block's record at `q`. -/
abbrev cells (r : Ptr) (f : BlockId × Nat → Option Byte) (q : Perm) : LProp :=
  blockPt (cellsIn r.blk r.off.toNat 4) Perm.full f r.blk q .alive

section
variable [Who]

/-- The fast path, no live `nosync` activation, the store's guard, the innermost frame owning no
block. -/
def FastA (r : Ptr) (s : St) : Prop :=
  s.accessFree = true ∧ s.acts.any (·.nosync) = false ∧ AccessOK (glob (stL.get s)) r 4 4 .write ∧
    TopFrameEmpty s.mem

def cutS (r : Ptr) (x : BitVec 32) (f : BlockId × Nat → Option Byte) (q : Perm) (F : LProp) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, res => ρ = #[.ptr (.val r), .int 32 (.val x)] ∧ FastA r s ∧ (cells r f q ∗ F) res
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem FastA.top {r : Ptr} {s : St} (h : FastA r s) : TopFrameEmpty s.mem := h.2.2.2

theorem FastA.keep (r : Ptr) (s : St) (m : Mem) (h : FastA r s)
    (hg : glob m = glob (stL.get s)) : FastA r (stL.set m s) := by
  obtain ⟨hf, hn, ha, ht⟩ := h
  refine ⟨hf, hn, ?_, topFrameEmpty_of_glob hg ht⟩
  show AccessOK (glob m) r 4 4 .write
  rw [hg]; exact ha

/-- **`setr` through `llvm_lvcgen`**: the four bytes at `r` hold `x`; no UB. -/
theorem setr_fast (r : Ptr) (x : BitVec 32) (f : BlockId × Nat → Option Byte) (q : Perm)
    (F : LProp) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} setrMod call 0 setrMod.f0) (0, #[.ptr (.val r), .int 32 (.val x)]))
      (fun _ s _ res => FastA r s ∧ (cells r f q ∗ F) res)
      (fun v _ _ _ res => v = .ret .unit ∧
        (blockPt (cellsIn r.blk r.off.toNat 4) Perm.full
          (fun l => (encode (.int 32) (.int 32 (.val x)))[l.2 - r.off.toNat]?) r.blk q .alive ∗ F)
          res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutS r x f q F) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutS, cells] specs [lspec_checkInstEffect_atom
      (ρ := #[.ptr (.val r), .int 32 (.val x)])
      (i := .store (.int 32) (.loc 1) (.loc 0) 4 false (some ⟨.release, .system⟩)) (FastA r)
      (fun s h => atomAt_fast rfl rfl h h.1 (by simp [SyncOK, h.2.1])),
      lspec_nosyncLate (m := setrMod)
      (i := .store (.int 32) (.loc 1) (.loc 0) 4 false (some ⟨.release, .system⟩)) (FastA r)
      (fun _ h => h.2.1),
      lspec_store (t := .int 32) (r := r) (v := .int 32 (.val x)) rfl rfl q f (FastA r)
        (fun _ h => h.2.2.1) (FastA.keep r)]
      using FastA.top
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

#print axioms setr_fast

end

/-! ## At concrete states: `setr`, and a read-modify-write of an array's second element

A memory with one writable global block of two `i32`s, `[5, 7]`, aligned to 4, and one frame
pushed. `setr_fast` applies there, storing into the first element; `ltripleL_rmwInt_ownInts`
applies at element `1`, the `atomicrmw add 1` answering `7` and leaving `[5, 8]`. -/

/-- The memory: the array's block, one frame pushed. -/
def arrMem : Mem := globalsMem [.ints 32 [5, 7] 4] 1

/-- The array's start. -/
def ga : Ptr := gptr 0

/-- The state: that memory, no activation, no root. -/
def sG : St := { mem := arrMem }

section
variable {w : Who}

theorem fastA_sG : FastA ga sG :=
  ⟨by decide +kernel, rfl, by decide +kernel, ⟨_, _, rfl, rfl⟩⟩

/-- **`setr_fast` applies at `sG`**: the fast path, the store's guard, the first element's four
bytes owned with what they hold. -/
theorem setr_fast_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    Applies (setr_fast (w := w) ga x (arrCells ga (intBytes 32 [5])) Perm.full MProp.emp call) sG :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h => ⟨fastA_sG, by rw [sep_emp]; exact h⟩)
    (show own (ownArr ga Perm.full (intBytes 32 [5#32])) arrMem from
      own_ownArr_of_holds (by decide +kernel))⟩

/-- The array's guards, the fact the element's specification takes. -/
abbrev ΦA (s : St) : Prop := ArrW s.mem ga 2

theorem ΦA_keep (s : St) (m : Mem) (h : ΦA s) (hg : glob m = glob (stL.get s)) :
    ΦA (stL.set m s) :=
  ArrW.of_globBlocks h (congrArg Glob.blocks hg)

/-- **`atomicrmw add 1` on element `1` of the owned array `[5, 7]`** (`ltripleL_rmwInt_ownInts`
at `i = 1`): it answers `7` and leaves `[5, 8]`; its precondition holds at `sG`. -/
theorem rmwInt_elem1_applies :
    Applies (ltripleL_rmwInt_ownInts (wd := 32) (q := ga) (xs := [5#32, 7#32]) (i := 1) (a := 4)
      (u := rmwIntUpd .add (.int 32) (.int 32 (.val 1#32))) (by decide) (by decide) (by decide)
      (.int 32 (.val 7#32)) (some (7#32 + 1#32))
      (fun rs => rmwIntUpd_int (op := .add) (by decide) 32 7#32 1#32 rs)
      ΦA (fun _ h => h.2 1 (by decide)) ΦA_keep MProp.emp (fun _ _ _ _ => False) DivPost.total)
      sG := by
  concrete_applies

/-- The array after it: `[5, 8]`. -/
example : setOpt [5#32, 7#32] 1 (some (7#32 + 1#32)) = [5#32, 8#32] := by decide

#print axioms setr_fast_applies
#print axioms rmwInt_elem1_applies

end

end Tests.IR.Own.Body.Atomic
