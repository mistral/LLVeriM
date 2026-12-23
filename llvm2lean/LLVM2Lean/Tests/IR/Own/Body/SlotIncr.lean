import LLVM2Lean.Tests.IR.Own.Body.Slot

/-!
# A value through an `alloca` slot, then arithmetic on it

`incr` stores its argument into a fresh `alloca` slot, loads it back and returns it plus one,
walked in body mode (`llvm_bwalk`). The slot's steps are
`Slot`'s; the `add` after the load is a pure step the walk takes on its own. The contract is a
local triple (`incr_body`); its precondition holds at a concrete state (`incr_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp
open LLVM2Lean.Tests.IR.Own.Body.Slot

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Own.Body.SlotIncr

ll_def incrMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @incr(i32 noundef %x) {
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  %r = add i32 %v, 1
  ret i32 %r
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- The cut map: the entry only, the body's state with no atom. -/
abbrev cutI (x : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [] Pre s

/-- **`incr`'s block in body mode**, at the frame `R`: it returns `x + 1`, the slot's block freed
and dropped; or the placement finds no address (`oom`). -/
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

/-- `incr`'s block, walked by `llvm_bwalk`. -/
theorem blk0 (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : BB x call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt Pre (fun _ h => h) DivPost.total) R [],
    LTriple.bodySpec0 (body_stackCharge (B := none) Pre Pre (fun _ _ _ h => nomatch h) Pre.charge
      DivPost.total) R [],
    LTriple.bodySpecNew (body_allocaSlot (size := (1#32).toNat * (Ty.int 32).allocSize)
      (align := alignOr (Ty.int 32) 4) (by decide) Pre SlotΦ Pre.frames
      (slotΦ_of (by decide) (by decide) (by decide)) DivPost.total) R [] _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpecAtLit (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.1) (SlotΦ.keep _) DivPost.total) R
      [slotU _ ((1#32).toNat * (Ty.int 32).allocSize)] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt_slot (wd := 32) (by decide) x (by decide) (SlotΦ _)
      (fun _ h => h.2.2.2) DivPost.total) R [slotI 32 _ x] [slotI 32 _ x] [] [] rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slot (SlotΦ _) (fun _ => True) (fun _ h => h.2.1)
      (fun _ _ _ _ _ => trivial) DivPost.total) R [slotI 32 _ x] [] [] [] rfl rfl]
  case vc1 => rename_i hb; exact Or.inl hb.facts.1
  case vc2 => rename_i hb; exact Or.inl hb.facts.1
  case vc3 => rename_i hb; exact hb.toPost rfl

/-- **`incr x = x + 1` through memory**, in body mode: from the fast path with the innermost frame
owning no block, it returns `x + 1`; the slot's block is allocated, written, read, then popped with
the frame; or `oom`. No UB. -/
theorem incr_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} incrMod call 0 incrMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => Pre s ∧ sepList [] r)
      (fun v _ _ _ r => (v = .ret (.int 32 (.val (x + 1))) ∧ True) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutI x) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0 x call R).le_wp o s hi hb

/-- `incr_body`'s precondition holds at `Slot.s₀` (one frame pushed on the empty memory). -/
theorem incr_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (incr_body (w := w) x call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

#print axioms incr_body
#print axioms incr_body_applies

end

end LLVM2Lean.Tests.IR.Own.Body.SlotIncr
