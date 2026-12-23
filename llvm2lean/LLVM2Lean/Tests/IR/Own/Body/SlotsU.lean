import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodySlots
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.CallOfBody

/-!
# Two `i32` slots under `untaggedFree`, and the contract of a function that allocates

`subs` allocates two slots, stores `x` and `y` there, copies the second into the first and returns
the difference of the first slot's two values, `y - x`. Its one block is walked in body mode with
the slot kit under `untaggedFree` (`IR/Own/BodySlots.lean`): the facts `SlotsU 0 s₀ ps`, inside the
call from `s₀`, hold off the fast path (a root in the run, `tagged`); each plain access's effect
check passes through its untagged slot (`SlotsU.effectOK`).

The contract is what a function that allocates can promise its caller today: its stack
(`St.StackKept s₀`) and the guards of every block the caller had (`GuardsKept s₀.mem`), not
`St.KeptR` (false once the block table grows). `subs_body_applies` checks the precondition at the
state the call's entry makes from a caller that made a root (`sS_not_fast`: off the fast path,
`subs`'s activation live); `subs_keeps_caller` reads what the caller keeps from the contract.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace Tests.IR.Own.Body.SlotsU

ll_def subsMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @subs(i32 %x, i32 %y) {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 %x, ptr %a, align 4
  store i32 %y, ptr %b, align 4
  %u = load i32, ptr %a, align 4
  %v = load i32, ptr %b, align 4
  store i32 %v, ptr %a, align 4
  %r = load i32, ptr %a, align 4
  %s = sub i32 %r, %u
  ret i32 %s
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

/-- The size the `alloca`s ask. -/
abbrev n4 : Nat := (1#32).toNat * (Ty.int 32).allocSize

section
variable [Who]

/-- What the call leaves its caller: its stack and the guards of its blocks. -/
abbrev KeptA (s₀ s : St) : Prop := St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem

/-- The cut map: the entry only, no slot yet. -/
abbrev cutS (s₀ : St) (x y : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 32 (.val x), .int 32 (.val y)]) ∧ Body stL R [] (SlotsU 0 s₀ []) s

/-- **`subs`'s block in body mode**, at the frame `R`. -/
abbrev BS (s₀ : St) (x y : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
    ⦃fun _ s _ => Body stL R [] (SlotsU 0 s₀ []) s⦄
      fnBody {} subsMod call 0 subsMod.f0 (0, #[.int 32 (.val x), .int 32 (.val y)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val (y - x))) ∧ KeptA s₀ s) ∧
          sepList [] r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.int 32 (.val x), .int 32 (.val y)])⌝ ⊓ cutS s₀ x y R j',
        (fun e s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who}

/-- `subs`'s block, walked by `llvm_bwalk`. -/
theorem blk0 (s₀ : St) (x y : BitVec 32) (call : CallTarget → M Ret) (R : LProp) :
    BS s₀ x y call R := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt_u 0 s₀ _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_u 0 s₀ _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_u (w := w) 0 s₀ _ DivPost.total) R _ _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpecAtLit (body_storeInt32_slotU_u (f := 0) (s₀ := s₀) x DivPost.total) R
      [slotU _ n4, slotU _ n4] [slotU _ n4, slotI 32 _ x] [slotU _ n4] [] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slotU_u (f := 0) (s₀ := s₀) y DivPost.total) R
      [slotU _ n4, slotI 32 _ x] [slotI 32 _ y, slotI 32 _ x] [] [slotI 32 _ x] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt32_slot_u (f := 0) (s₀ := s₀) x DivPost.total) R
      [slotI 32 _ y, slotI 32 _ x] [slotI 32 _ y, slotI 32 _ x] [slotI 32 _ y] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt32_slot_u (f := 0) (s₀ := s₀) y DivPost.total) R
      [slotI 32 _ y, slotI 32 _ x] [slotI 32 _ y, slotI 32 _ x] [] [slotI 32 _ x] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slot_u (f := 0) (s₀ := s₀) x y DivPost.total) R
      [slotI 32 _ y, slotI 32 _ x] [slotI 32 _ y, slotI 32 _ y] [slotI 32 _ y] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt32_slot_u (f := 0) (s₀ := s₀) y DivPost.total) R
      [slotI 32 _ y, slotI 32 _ y] [slotI 32 _ y, slotI 32 _ y] [slotI 32 _ y] [] rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slots_u 0 s₀ [_, _] [slotI 32 _ y, slotI 32 _ y]
      ⟨slotI_rec _ _ _, slotI_rec _ _ _, trivial⟩ DivPost.total) R
      [slotI 32 _ y, slotI 32 _ y] [] [] [] rfl rfl]
  all_goals rename_i hb
  all_goals first
    | exact hb.facts.effectOK (by simp) rfl _
    | exact hb.toPost rfl
    | (simp; done)

/-- **`subs`'s body inside the call from `s₀`**: from the slots' facts with no slot yet (inside the
call, the caller's guards kept, `untaggedFree`, the innermost frame owning nothing), it returns
`y - x`, and the caller gets its stack and its blocks' guards back (`KeptA`); or `oom`. No UB. -/
theorem subs_body (s₀ : St) (x y : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} subsMod call 0 subsMod.f0)
        (0, #[.int 32 (.val x), .int 32 (.val y)]))
      (fun _ s _ r => SlotsU 0 s₀ [] s ∧ sepList [] r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (y - x))) ∧ KeptA s₀ s) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutS s₀ x y) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0 s₀ x y call R).le_wp o s hi hb

/-- The caller: no frame, no activation, a root made earlier in the run (`tagged`). -/
def s₀ : St := { mem := Mem.empty, tagged := true }

/-- The state the call of `subs` from `s₀` enters: a frame pushed, `subs`'s activation pushed. -/
abbrev sS (x y : BitVec 32) : St :=
  (enterR {} 0 subsMod.f0 {} [.int 32 (.val x), .int 32 (.val y)] s₀).2

theorem sS_eq (x y : BitVec 32) : sS x y = enterSt {} 0 (subsMod.f0.attrs.meet {}) s₀ :=
  congrArg Prod.snd (enterR_of_unrooted s₀ rfl)

/-- **The entered state is off the fast path**: a root exists in the run, so `StG.accessFree`
fails; `subs`'s own activation is live and judges the slots' accesses. -/
theorem sS_not_fast (x y : BitVec 32) : (sS x y).accessFree = false := by rw [sS_eq]; rfl

theorem sS_acts (x y : BitVec 32) : (sS x y).acts.length = 1 := by rw [sS_eq]; rfl

theorem slotsU_sS (x y : BitVec 32) : SlotsU 0 s₀ [] (sS x y) := by
  refine ⟨InCallR.enter {} 0 subsMod.f0 {} _ s₀, GuardsKept.of_blocks (by rw [enterR_mem]; rfl),
    ?_, ?_, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · rw [sS_eq]; rfl
  · rw [sS_eq]; exact ⟨_, _, rfl, rfl⟩

/-- `subs_body`'s precondition holds at the state its call enters, off the fast path. -/
theorem subs_body_applies (x y : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (subs_body (w := w) s₀ x y call) (sS x y) :=
  fun _ _ => ⟨show (sS x y).mem.Wf by
      rw [enterR_mem]; exact (keptRel_pushMem (cfg := {}) (f := 0) Mem.Wf.empty trivial).2.2,
    own_mono (fun _ h => ⟨slotsU_sS x y, h⟩) (own_emp _)⟩

/-- **What the caller keeps**: after the call, any snapshot whose guards the caller's state kept
is kept (its guarded atoms survive), and the caller's activations restrict what they did. -/
theorem subs_keeps_caller {s₀' s : St} (h : KeptA s₀' s) {m₀ : Mem} (h₀ : GuardsKept m₀ s₀'.mem) :
    GuardsKept m₀ s.mem ∧ s.untaggedFree = s₀'.untaggedFree :=
  ⟨keptA_guards h h₀, keptA_untaggedFree h⟩

#print axioms subs_body
#print axioms subs_body_applies

end

end Tests.IR.Own.Body.SlotsU
