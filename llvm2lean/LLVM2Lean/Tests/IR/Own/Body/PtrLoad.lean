import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.PtrLoad
import LLVM2Lean.IR.Own.Concrete

/-!
# A pointer loaded from owned bytes and compared with `null`, in body mode

`nextIsNull(ptr noundef nonnull %p)` returns `p->next == NULL`: a `getelementptr` to the `next`
field, a load of a pointer, its comparison with `null` (`Specs2.nextIsNull_body`'s program, there on
`llvm_lvcgen`). Its block is walked by `llvm_bwalk` in body mode, function `g` of any module, inside
the call from `s₀`: the node's bytes owned (`ownArr`), the pointer load through the body form of
`ltripleL_loadPtr_ownArr` (`body_loadPtr_ownArr`), the comparison through `triple_icmp_null`, the
frame pop giving the caller its state (`body_popFrame_kept`). The contract applies inside a call at a
concrete state whose node's field holds null (`nextIsNull_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Own.Body.PtrLoad

ll_def nodeMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i1 @nextIsNull(ptr noundef nonnull %p) {
  %q = getelementptr inbounds nuw i8, ptr %p, i64 8
  %n = load ptr, ptr %q, align 8
  %c = icmp eq ptr %n, null
  ret i1 %c
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable {w : Who}

/-- **A pointer load inside an owned array, in the body view's shape**: `ltripleL_loadPtr_ownArr`,
the array the one atom touched, its answer the pointer the 8 bytes at `q + d` decode to. -/
theorem body_loadPtr_ownArr {q : Ptr} {π : Perm} {bs : List Byte} {d a : Nat} (Φ : St → Prop)
    (g₀ : Glob) (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add d) 8 a .read)
    (hd : d + 8 ≤ bs.length) (hnw : q.off.toNat + bs.length < 2 ^ 64)
    (hp : ∀ s, Φ s → ∃ p, ptrAns g₀ (q.add d) (arrCells q bs) = .val p) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (loadPtr (.val (q.add d)) a)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => (v = .ptr (ptrAns g₀ (q.add d) (arrCells q bs)) ∧ Φ s) ∧
        (ownArr q π bs ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_loadPtr_ownArr (π := π) Φ g₀ hG F _ D hd hnw hp).conseq
    (fun _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ _ ⟨hv, hΦ, hr⟩ => ⟨⟨hv, hΦ⟩, hr⟩)
    (fun _ _ _ _ h => h)

end

section
variable [Who]

/-- **The state facts of `nextIsNull`'s block**, inside the call of function `g` from `s₀`, the
node at `p`, its `next` field's answer over its owned bytes `bs`: room for the field's offset, the
fast path, the null block, the answer null or at a nonzero address, no live `captures` keeping
whether it is null private (`NullCmpFree`), and its address defined. -/
def NodeSt (g : FnId) (s₀ : St) (p : Ptr) (g₀ : Glob) (bs : List Byte) (s : St) : Prop :=
  InCallKept g s₀ s ∧ Room s.mem p 8 ∧ s.accessFree = true ∧ NullBlk s.mem ∧
    NullOr s.mem (ptrAns g₀ (p.add 8) (arrCells p bs)) ∧
    NullCmpFree s (ptrAns g₀ (p.add 8) (arrCells p bs)) ∧
    ((ptrAns g₀ (p.add 8) (arrCells p bs)).addr? s.mem).isSome = true

/-- The cut map: the entry only. -/
abbrev cutN (g : FnId) (s₀ : St) (p : Ptr) (π : Perm) (bs : List Byte) (g₀ : Glob) (R : LProp) :
    Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p)]) ∧ Body stL R [ownArr p π bs] (NodeSt g s₀ p g₀ bs) s

/-- **`nextIsNull`'s block in body mode**, at the frame `R`: it returns whether the field holds
null, the caller its state (`St.KeptR s₀`), the bytes given back; no UB. -/
abbrev BN (mdl : Module) (g : FnId) (s₀ : St) (p : Ptr) (π : Perm) (bs : List Byte) (g₀ : Glob)
    (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownArr p π bs] (NodeSt g s₀ p g₀ bs) s⦄
    fnBody {} mdl call g nodeMod.f0 (0, #[.ptr (.val p)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 1 (.val (BitVec.ofBool
        (decide (ptrAns g₀ (p.add 8) (arrCells p bs) = .val Ptr.null))))) ∧ St.KeptR s₀ s) ∧
        ownArr p π bs r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p)])⌝ ⊓ cutN g s₀ p π bs g₀ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- `nextIsNull`'s block, walked by `llvm_bwalk`. -/
theorem blk0 (mdl : Module) (g : FnId) (s₀ : St) (p : Ptr) (π : Perm) (bs : List Byte)
    (g₀ : Glob) (hb : 16 ≤ bs.length) (hnw : p.off.toNat + bs.length < 2 ^ 64)
    (hG : ∀ s, NodeSt g s₀ p g₀ bs s → AccessOK (globOf s.mem) (p.add 8) 8 8 .read)
    (call : CallTarget → M Ret) (R : LProp) : BN mdl g s₀ p π bs g₀ call R := by
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadPtr_ownArr (π := π) (d := 8) (a := 8)
      (NodeSt g s₀ p g₀ bs) g₀ hG (by omega) hnw (fun _ h => h.2.2.2.2.1.val)
      DivPost.total) R [ownArr p π bs]
      [ownArr p π bs] [] [] rfl rfl,
    LTriple.bodySpec0 (body_popFrame_kept s₀ (NodeSt g s₀ p g₀ bs) (fun _ h => h.1)
      DivPost.total) R [ownArr p π bs]]
  all_goals rename_i hb'
  case vc1 => exact hb'.facts.2.1.mono (by simp [Logic.allocSize_i8])
  case vc2 => exact Or.inl hb'.facts.2.2.1
  case vc3 => exact hb'.facts.2.2.2.2.2.2
  case vc4 => exact ⟨hb'.facts.2.2.2.1, hb'.facts.2.2.2.2.1, hb'.facts.2.2.2.2.2.1⟩
  case vc5 => exact hb'.toPost1 rfl

/-- **`nextIsNull`'s body inside the call from `s₀`**, function `g` of any module: over the node's 16
bytes `bs` owned at `π`, the `next` field read as a pointer from them and compared with `null`, the
block returns whether the field holds null, gives the bytes back and the caller its state; no UB, no
divergence. -/
theorem nextIsNull_body (mdl : Module) (g : FnId) (s₀ : St) (p : Ptr) (π : Perm) (bs : List Byte)
    (g₀ : Glob) (hb : 16 ≤ bs.length) (hnw : p.off.toNat + bs.length < 2 ^ 64)
    (hG : ∀ s, NodeSt g s₀ p g₀ bs s → AccessOK (globOf s.mem) (p.add 8) 8 8 .read)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g nodeMod.f0) (0, #[.ptr (.val p)]))
      (fun _ s _ r => NodeSt g s₀ p g₀ bs s ∧ ownArr p π bs r)
      (fun v _ s _ r => (v = .ret (.int 1 (.val (BitVec.ofBool
          (decide (ptrAns g₀ (p.add 8) (arrCells p bs) = .val Ptr.null))))) ∧ St.KeptR s₀ s) ∧
        ownArr p π bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutN g s₀ p π bs g₀) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb'⟩ => ?_⟩
  cases hj
  exact (blk0 mdl g s₀ p π bs g₀ hb hnw hG call R).le_wp o s hi hb'

/-! ## At a concrete state

A global block of 16 bytes whose second half holds the fragments of the null pointer;
`nextIsNull` entered on its start from the state holding it (no root). -/

/-- The node's bytes: 8 data bytes, then the null pointer's fragments. -/
def nodeBytes : List Byte := List.replicate 8 (.bits 0 0) ++ encode .ptr (.ptr (.val Ptr.null))

/-- One global block of 16 bytes, aligned to 8, holding `nodeBytes`. -/
def nodeMem : Mem := globalsMem [{ size := 16, align := 8, bytes := nodeBytes }]

/-- The caller's state: the node's block, nothing active. -/
def sN : St := { mem := nodeMem }

/-- Inside `nextIsNull` (function 0 of `nodeMod`) called on the node's start. -/
def sNIn : St := (enterR {} 0 nodeMod.f0 {} [.ptr (.val (gptr 0))] sN).2

theorem sNIn_eq : sNIn = enterSt {} 0 (nodeMod.f0.attrs.meet {}) sN := by
  have hroot : rootsNeeded {} nodeMod.f0 {} [.ptr (.val (gptr 0))] = false := by root_simp
  unfold sNIn; rw [enterR_of_unrooted sN hroot]

theorem sNIn_mem : sNIn.mem = pushMem {} 0 nodeMem := by
  unfold sNIn; rw [enterR_mem]; rfl

theorem sNIn_kept : InCallKept 0 sN sNIn := by
  have hroot : rootsNeeded {} nodeMod.f0 {} [.ptr (.val (gptr 0))] = false := by root_simp
  have hi := InCallR.enter {} 0 nodeMod.f0 {} [.ptr (.val (gptr 0))] sN
  unfold sNIn
  rw [enterR_of_unrooted sN hroot] at hi ⊢
  exact ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩

/-- The field's answer over the owned bytes is the null pointer. -/
theorem nodeAns (g : Glob) :
    ptrAns g ((gptr 0).add 8) (arrCells (gptr 0) nodeBytes) = .val Ptr.null := by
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

/-- **`nextIsNull_body`'s precondition holds at `sNIn`**, the node's bytes owned in full; its answer
there is `1` (`nodeAns`). -/
theorem nextIsNull_body_applies (call : CallTarget → M Ret) :
    FVM.Memory.Applies (nextIsNull_body (w := Who.main) nodeMod 0 sN (gptr 0) Perm.full
      nodeBytes (globOf nodeMem) (by decide) (by decide)
      (fun s h => AccessOK.congr (g := globOf nodeMem) (by decide +kernel)
        (globOf_blocks_congr h.1.blocks)) call) sNIn :=
  fun _ _ => ⟨by show sNIn.mem.Wf; rw [sNIn_mem]
                 exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_pure_and nodeSt_sNIn (by
      show own _ sNIn.mem; rw [sNIn_mem]; exact own_ownArr_of_holds (by decide +kernel))⟩

#print axioms nextIsNull_body
#print axioms nextIsNull_body_applies

end

end LLVM2Lean.Tests.IR.Own.Body.PtrLoad
