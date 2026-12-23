import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.Concrete

/-!
# Two `i32` slots and a loop, in body mode

`two` keeps `x` in one slot and a counter from `n` in another (two slots of the same shape, which a
search for a slot's witness can confuse), loops `n` times adding one to the second, and returns the
sum of the two: `x + (n + n)`. Every block is walked by `llvm_bwalk` in body mode: the `alloca`s put
their slots in front of the atoms (`body_allocaSlot_k`), the facts are `SlotsΦ ps` for the slots
`ps`, each store and load names its slot by position, the `ret` pops both slots
(`body_popFrame_slots_k`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Own.Body.TwoSlots

ll_def twoMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @two(i32 %x, i32 %n) {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 %x, ptr %a, align 4
  store i32 %n, ptr %b, align 4
  br label %loop

loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %body ]
  %c = icmp ult i32 %i, %n
  br i1 %c, label %body, label %exit

body:
  %bv = load i32, ptr %b, align 4
  %b2 = add i32 %bv, 1
  store i32 %b2, ptr %b, align 4
  %i.next = add i32 %i, 1
  br label %loop

exit:
  %av = load i32, ptr %a, align 4
  %bv2 = load i32, ptr %b, align 4
  %r = add i32 %av, %bv2
  ret i32 %r
}
"

/-- The counter in a loop environment. -/
def ival (ρ : Env) : Nat :=
  match ρ[6]? with
  | some (Val.int _ (PVal.val i)) => i.toNat
  | _ => 0

/-- The measure: down at every jump. -/
def μ (n : Nat) : Label × Env → Nat
  | (0, _) => 2 * n + 3
  | (1, ρ) => 2 * (n - ival ρ) + 2
  | (3, ρ) => 2 * (n - ival ρ) + 1
  | _ => 0

/-- The size the `alloca`s ask. -/
abbrev n4 : Nat := (1#32).toNat * (Ty.int 32).allocSize

section
variable [Who]

/-- The cut map: the body's state over the two slots, newest first. -/
def cutW (x n : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[.int 32 (.val x), .int 32 (.val n)] ∧ Body stL R [] (SlotsΦ []) s
  | (1, ρ), _, s, _ => ∃ pa pb : Ptr, ∃ i : BitVec 32,
      ρ = #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
        .int 32 (.val i)] ∧
      i.toNat ≤ n.toNat ∧ Body stL R [slotI 32 pb (n + i), slotI 32 pa x] (SlotsΦ [pb, pa]) s
  | (3, ρ), _, s, _ => ∃ pa pb : Ptr, ∃ i : BitVec 32, ∃ c : Val,
      ρ = #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
        .int 32 (.val i), c] ∧
      i.toNat < n.toNat ∧ Body stL R [slotI 32 pb (n + i), slotI 32 pa x] (SlotsΦ [pb, pa]) s
  | (2, ρ), _, s, _ => ∃ pa pb : Ptr, ∃ i : BitVec 32, ∃ c : Val,
      ρ = #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
        .int 32 (.val i), c] ∧
      i = n ∧ Body stL R [slotI 32 pb (n + n), slotI 32 pa x] (SlotsΦ [pb, pa]) s
  | _, _, _, _ => False

/-- A block of `two`, at the frame `R`, from the precondition `P`. -/
abbrev BT (x n : BitVec 32) (call : CallTarget → M Ret) (R : LProp) (P : SemM.Assn St Event)
    (l : Label) (ρ : Env) : Prop :=
  ⦃P⦄ fnBody {} twoMod call 0 twoMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧
      FVM.Memory.own (R ∗ fun r => (v = .ret (.int 32 (.val (x + (n + n)))) ∧ True) ∧
        sepList [] r) (stL.get s);
    (fun j' => ⌜μ n.toNat j' < μ n.toNat (l, ρ)⌝ ⊓ cutW x n R j',
      (fun e s _ => MemModel.Wf (stL.get s) ∧
        FVM.Memory.own (R ∗ fun _ => e = .oom) (stL.get s), DivPost.total))⦄

end

section
variable {w : Who} (x n : BitVec 32) (call : CallTarget → M Ret) (R : LProp)

/-- The entry: two `alloca`s, two stores. -/
theorem blk0 : BT x n call R (fun _ s _ => Body stL R [] (SlotsΦ []) s) 0
    #[.int 32 (.val x), .int 32 (.val n)] := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt_k _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_k _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_k (w := w) _ DivPost.total) R _ _
      (fun e _ _ _ => e = .oom) (fun _ _ _ _ h => h),
    LTriple.bodySpecAtLit (body_storeInt32_slotU_k x DivPost.total) R
      [slotU _ n4, slotU _ n4] [slotU _ n4, slotI 32 _ x] [slotU _ n4] [] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slotU_k n DivPost.total) R
      [slotU _ n4, slotI 32 _ x] [slotI 32 _ n, slotI 32 _ x] [] [slotI 32 _ x] rfl rfl]
  all_goals rename_i hb
  case vc1 => exact Or.inl hb.facts.1
  case vc3 => exact Or.inl hb.facts.1
  case vc2 => simp
  case vc4 => simp
  case vc5 => simp [μ, ival, Env.jump]
  case vc6 =>
    simp only [cutW]
    refine ⟨?pa, ?pb, 0#32, ?env, by simp, ?body⟩
    case body => rw [BitVec.add_zero]; exact hb
    case env => simp [Env.jump]

variable (pa pb : Ptr) (i : BitVec 32) (c : Val)

/-- The loop's head: the test `i <u n`. -/
theorem blk1 (hi : i.toNat ≤ n.toNat) : BT x n call R
    (fun _ s _ => Body stL R [slotI 32 pb (n + i), slotI 32 pa x] (SlotsΦ [pb, pa]) s) 1
    #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
      .int 32 (.val i)] := by
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.ult, decide_eq_true_eq] at hc
  case vc1 => simp [μ, ival, Env.jump]
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutW]
    exact ⟨pa, pb, i, Val.int 1 (ICmpPred.ult.eval false (PVal.val i) (PVal.val n)),
      by simp [Env.jump], hc, hb⟩
  case vc4 =>
    have hin : i = n := BitVec.eq_of_toNat_eq (by omega)
    simp only [cutW]
    refine ⟨pa, pb, i, Val.int 1 (ICmpPred.ult.eval false (PVal.val i) (PVal.val n)),
      by simp [Env.jump], hin, ?_⟩
    rw [hin] at hb; exact hb

/-- The loop's body (label 3): the second slot loaded, one added, stored back. -/
theorem blk3 (hi : i.toNat < n.toNat) : BT x n call R
    (fun _ s _ => Body stL R [slotI 32 pb (n + i), slotI 32 pa x] (SlotsΦ [pb, pa]) s) 3
    #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
      .int 32 (.val i), c] := by
  have h1 : (i + 1#32).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := n.isLt; omega
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_k (q := pb) (n + i) DivPost.total) R
      [slotI 32 pb (n + i), slotI 32 pa x] [slotI 32 pb (n + i), slotI 32 pa x] []
      [slotI 32 pa x] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slot_k (q := pb) (n + i) (n + i + 1#32) DivPost.total) R
      [slotI 32 pb (n + i), slotI 32 pa x] [slotI 32 pb (n + i + 1#32), slotI 32 pa x] []
      [slotI 32 pa x] rfl rfl]
  all_goals rename_i hb
  case vc1 => exact Or.inl hb.facts.1
  case vc3 => exact Or.inl hb.facts.1
  case vc2 => simp
  case vc4 => simp
  case vc5 => simp [μ, ival, Env.jump, h1]; omega
  case vc6 =>
    simp only [cutW]
    refine ⟨pa, pb, i + 1#32, by simp [Env.jump], by rw [h1]; omega, ?_⟩
    rw [← BitVec.add_assoc]; exact hb

/-- The exit (label 2): both slots loaded, their sum returned, both popped. -/
theorem blk2 : BT x n call R
    (fun _ s _ => Body stL R [slotI 32 pb (n + n), slotI 32 pa x] (SlotsΦ [pb, pa]) s) 2
    #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
      .int 32 (.val n), c] := by
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_k (q := pa) x DivPost.total) R
      [slotI 32 pb (n + n), slotI 32 pa x] [slotI 32 pb (n + n), slotI 32 pa x]
      [slotI 32 pb (n + n)] [] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt32_slot_k (q := pb) (n + n) DivPost.total) R
      [slotI 32 pb (n + n), slotI 32 pa x] [slotI 32 pb (n + n), slotI 32 pa x] []
      [slotI 32 pa x] rfl rfl,
    LTriple.bodySpecDropLit (body_popFrame_slots_k [pb, pa] [slotI 32 pb (n + n), slotI 32 pa x]
      ⟨slotI_rec _ _ _, slotI_rec _ _ _, trivial⟩ DivPost.total) R
      [slotI 32 pb (n + n), slotI 32 pa x] [] [] [] rfl rfl]
  all_goals rename_i hb
  all_goals first
    | exact Or.inl hb.facts.1
    | exact hb.toPost rfl
    | exact hb.toPost (by simp [Logic.eval_add])
    | simp


/--
error: bwalk: no spec for
  loadInt 32 (PPtr.val pa) 4
(1 candidates; the given specifications' programs: [loadInt 32 (PPtr.val pa) 4])
candidates skipped:
  specification 1: its `Body` does not fit the body's state
-/
#guard_msgs in
/-- **A wrong position fails at its step, never binding the other slot.** The exit block with only
the load of `a`'s slot, named at position 0 where `b`'s slot (same shape) is, the other atom a hole:
the step's atom has `a`'s pointer (the program's operand), so the specification's `Body` fits no
hypothesis; the walk skips it and, with no other candidate, stops at that load with "no spec",
saying why. -/
example : BT x n call R
    (fun _ s _ => Body stL R [slotI 32 pb (n + n), slotI 32 pa x] (SlotsΦ [pb, pa]) s) 2
    #[.int 32 (.val x), .int 32 (.val n), .ptr (.val pa), .ptr (.val pb), .unit, .unit,
      .int 32 (.val n), c] := by
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_k (q := pa) x DivPost.total) R
    [slotI 32 pa x, slotI 32 _ _] [slotI 32 pa x, slotI 32 _ _] [] [slotI 32 _ _] rfl rfl]

end

/-- **`two`'s body**: from the fast path with the innermost frame owning no block, it returns
`x + (n + n)`; its two slots, allocated, written, read in the loop, popped with the frame; or
`oom`. No UB; it terminates. -/
theorem two_body {w : Who} (x n : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} twoMod call 0 twoMod.f0) (0, #[.int 32 (.val x), .int 32 (.val n)]))
      (fun _ s _ r => SlotsΦ [] s ∧ sepList [] r)
      (fun v _ _ _ r => (v = .ret (.int 32 (.val (x + (n + n)))) ∧ True) ∧ sepList [] r)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine LTriple.runBM_body (cutW x n) (μ n.toNat) _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  rcases l with _ | _ | _ | _ | l
  · obtain ⟨hρ, hb⟩ := hI
    subst hρ; exact (blk0 x n call R).le_wp o s hi hb
  · obtain ⟨pa, pb, i, hρ, hi', hb⟩ := hI
    subst hρ; exact (blk1 x n call R pa pb i hi').le_wp o s hi hb
  · obtain ⟨pa, pb, i, c, hρ, hin, hb⟩ := hI
    subst hρ hin; exact (blk2 x i call R pa pb c).le_wp o s hi hb
  · obtain ⟨pa, pb, i, c, hρ, hi', hb⟩ := hI
    subst hρ; exact (blk3 x n call R pa pb i c hi').le_wp o s hi hb
  · exact hI.elim

/-- The state of a call's entry: one frame pushed on the empty memory. -/
def s₀ : St := { mem := Mem.empty.pushFrame }

/-- `two_body`'s precondition holds at `s₀`. -/
theorem two_body_applies {w : Who} (x n : BitVec 32) (call : CallTarget → M Ret) :
    FVM.Memory.Applies (two_body (w := w) x n call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨⟨rfl, ⟨_, _, rfl, rfl⟩,
    List.nodup_nil, fun _ h => nomatch h⟩, h⟩) (own_emp _)⟩

#print axioms two_body
#print axioms two_body_applies

end LLVM2Lean.Tests.IR.Own.Body.TwoSlots
