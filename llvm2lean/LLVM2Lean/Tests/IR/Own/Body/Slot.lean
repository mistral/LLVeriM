import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.Concrete

/-!
# An `alloca` slot in body mode: allocate, store, load, return

`slot` allocates an `i32`, stores its argument there, loads it back and returns it: the `-O0`
shape of a parameter's stack slot. Its one block is walked in body mode (`llvm_bwalk`): the
`alloca` puts the new slot in front of the body's atoms (`body_allocaSlot`, by
`LTriple.bodySpecNew`), the store and the load name it by its position (`bodySpecAtLit`), the
`ret`'s pop frees its block and drops it (`body_popFrame_slot`, by `bodySpecDropLit`). The contract is
a local triple, as with `llvm_lvcgen`; its precondition holds at a concrete state
(`slot_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Own.Body.Slot

ll_def slotMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @slot(i32 %x) {
entry:
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- On entry: the fast path, the innermost frame owning no block. -/
def Pre (s : St) : Prop := s.accessFree = true ∧ TopFrameEmpty s.mem

/-- The innermost frame owns exactly block `b`. -/
def TopOwns (b : BlockId) (s : St) : Prop :=
  ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = [b]

/-- After the `alloca` of the slot `p`: the fast path, the innermost frame owning exactly `p`'s
block, the slot's access guards. -/
def SlotΦ (p : Ptr) (s : St) : Prop :=
  s.accessFree = true ∧ TopOwns p.blk s ∧ AccessOK (glob (stL.get s)) p 4 4 .write ∧
    AccessOK (glob (stL.get s)) p 4 4 .read

/-- The cut map: the entry only, the body's state with no atom. -/
abbrev cutI (x : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x)]) ∧ Body stL R [] Pre s

/-- **`slot`'s block in body mode**, at the frame `R`: from the body's state with no atom, it
returns `x`, the slot's block freed and dropped; or the placement finds no address (`oom`). -/
abbrev BB (x : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] Pre s⦄ fnBody {} slotMod call 0 slotMod.f0 (0, #[.int 32 (.val x)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val x)) ∧ True) ∧ sepList [] r)
          (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x)])⌝ ⊓ cutI x R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

theorem live_false : (if false = true then Live.dead else Live.alive) = .alive := rfl

theorem Pre.frames (s : St) (h : Pre s) : s.mem.frames ≠ [] := by
  obtain ⟨-, fr, frs, hf, -⟩ := h
  rw [hf]; exact List.cons_ne_nil _ _

theorem Pre.charge {n : Nat} (s : St) (m' : Mem) (h : Pre s)
    (hg : glob m' = chargedG (glob (stL.get s)) n) : Pre (stL.set m' s) := by
  have hf : m'.frames = s.mem.frames := congrArg Glob.frames hg
  obtain ⟨fr, frs, h1, h2⟩ := h.2
  exact ⟨h.1, fr, frs, hf.trans h1, h2⟩

theorem slotΦ_of {size align : Nat} (hsz : 4 ≤ size) (ha : 0 < align) (ha4 : align % 4 = 0)
    (p : Ptr) (s : St) (m' : Mem) (h : Pre s)
    (hA : AllocaG size align .alive p (glob (stL.get s)) (glob m')) : SlotΦ p (stL.set m' s) := by
  have hw := hA.accessOK_new .write hsz ha ha4
  have hr := hA.accessOK_new .read hsz ha ha4
  obtain ⟨rfl, -, x, fr, frs, hf, hg⟩ := hA
  obtain ⟨fr', frs', h1, h2⟩ := h.2
  have hf' : s.mem.frames = fr :: frs := hf
  rw [h1] at hf'
  cases hf'
  exact ⟨h.1, ⟨_, frs, congrArg Glob.frames hg, by simp [h2]⟩, hw, hr⟩

theorem SlotΦ.keep (p : Ptr) (s : St) (m : Mem) (h : SlotΦ p s)
    (hg : glob m = glob (stL.get s)) : SlotΦ p (stL.set m s) := by
  obtain ⟨hf, ⟨fr, frs, h1, h2⟩, hw, hr⟩ := h
  have hfr : m.frames = s.mem.frames := congrArg Glob.frames hg
  refine ⟨hf, ⟨fr, frs, hfr.trans h1, h2⟩, ?_, ?_⟩
  · show AccessOK (glob m) _ 4 4 .write
    rw [hg]; exact hw
  · show AccessOK (glob m) _ 4 4 .read
    rw [hg]; exact hr

/-- `slot`'s block, walked by `llvm_bwalk`. -/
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

/-- **`slot`'s body**: from the fast path with the innermost frame owning no block, it returns
`x`; the slot's block, allocated, written, read, then popped with the frame; or `oom`. No UB.
The contract is the same local triple an `llvm_lvcgen` proof would give. -/
theorem slot_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} slotMod call 0 slotMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ r => Pre s ∧ sepList [] r)
      (fun v _ _ _ r => (v = .ret (.int 32 (.val x)) ∧ True) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutI x) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0 x call R).le_wp o s hi hb

/-- The state of a call's entry: one frame pushed on the empty memory, every other field at its
start value. -/
def s₀ : St := { mem := Mem.empty.pushFrame }

theorem pre_s₀ : Pre s₀ := ⟨rfl, _, _, rfl, rfl⟩

/-- `slot_body`'s precondition holds at `s₀`. -/
theorem slot_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (slot_body (w := w) x call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

#print axioms slot_body
#print axioms slot_body_applies
#print axioms LTriple.bodySpecV
#print axioms LTriple.bodySpecNew
#print axioms LTriple.bodySpec0V
#print axioms LTriple.bodySpecDrop
#print axioms LTriple.bodySpecCall
#print axioms LTriple.bodySpecCallLit

end

end LLVM2Lean.Tests.IR.Own.Body.Slot
