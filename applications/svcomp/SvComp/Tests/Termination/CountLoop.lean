import SvComp.TotalRules
import SvComp.Canonical

/-!
# Termination: a counting loop

`for (int i = 0; i < 10; i++);` at Clang's `-O0`: the counter lives in an `alloca`, so the measure
(iterations left) is a ghost the cut map ties to the slot's contents (`LTriple.runBM_body_ghost`).
The blocks are walked over owned memory (`llvm_bwalk`): each local is an `i32` slot
(`IR/Own/BodyAlloca.lean`) whose `alloca` finds an address (`SlotsA`, `body_allocaSlot_a`: `oom` is
a bad end for termination). The canonical termination target follows from the native contract of
`main` (`bigStepTerminates_of_ltripleL`, `canonicalProperty_of_bigStepTerminates`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace SvComp.Tests.Termination.CountLoop

svcomp_def countMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define dso_local i32 @main() {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  store i32 0, ptr %2, align 4
  br label %3
3:
  %4 = load i32, ptr %2, align 4
  %5 = icmp slt i32 %4, 10
  br i1 %5, label %6, label %9
6:
  %7 = load i32, ptr %2, align 4
  %8 = add nsw i32 %7, 1
  store i32 %8, ptr %2, align 4
  br label %3
9:
  ret i32 0
}"

set_option experimental.vcgen true

/-- The size each `alloca` asks. -/
abbrev n4 : Nat := (1#32).toNat * (Ty.int 32).allocSize

section
variable [Who]

/-- **The cut map, indexed by the ghost `n`** (the measure), at the frame `R`: the entry with no
slot (`n = 22`); the header with the counter `i` in the slot at `q` (`n = 2 (10 - i) + 1`); the
body with `i < 10` (`n = 2 (10 - i)`); the exit. Two slots, newest first (`SlotsA 0 [q, p]`):
the counter `q`, and `p`, `main`'s return slot, holding 0. -/
def cut (R : LProp) (n : Nat) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => n = 22 ∧ ρ = #[] ∧ Body stL R [] (SlotsA 0 []) s
  | (1, ρ), _, s, _ => ∃ p q : Ptr, ∃ i : BitVec 32,
      ρ = #[.ptr (.val p), .ptr (.val q), .unit, .unit] ∧ 0 ≤ i.toInt ∧
      n = 2 * (10 - i.toInt).toNat + 1 ∧
      Body stL R [slotI 32 q i, slotI 32 p 0] (SlotsA 0 [q, p]) s
  | (3, ρ), _, s, _ => ∃ p q : Ptr, ∃ i : BitVec 32, ∃ c : Val,
      ρ = #[.ptr (.val p), .ptr (.val q), .unit, .unit, .int 32 (.val i), c] ∧ 0 ≤ i.toInt ∧
      i.toInt < 10 ∧ n = 2 * (10 - i.toInt).toNat ∧
      Body stL R [slotI 32 q i, slotI 32 p 0] (SlotsA 0 [q, p]) s
  | (2, _), _, s, _ => ∃ p q : Ptr, ∃ i : BitVec 32,
      Body stL R [slotI 32 q i, slotI 32 p 0] (SlotsA 0 [q, p]) s
  | _, _, _, _ => False

/-- A block of `main` in body mode, from `P`, entered at ghost `n`: it returns, or jumps into the
cut map at a smaller ghost; no error, no divergence. -/
abbrev BB (R : LProp) (n : Nat) (P : SemM.Assn St Event) (l : Label) (ρ : Env) : Prop :=
  ⦃P⦄ fnBody semCfg countMod (call termConfig countMod) 0 countMod.f0 (l, ρ)
  ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (True ∧ True) ∧ sepList [] r) (stL.get s);
    (fun j' o s hi => ∃ n', n' < n ∧ cut R n' j' o s hi,
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄
end

variable {w : Who} (R : LProp)

/-- The entry: two `alloca`s that find an address (`body_allocaSlot_a`, the room decided), two
stores of 0. -/
theorem blk0 : BB R 22 (fun _ s _ => Body stL R [] (SlotsA 0 []) s) 0 #[] := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt_a 0 _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_a 0 _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_a (w := w) 0 _ _ DivPost.total) R _ _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h.elim),
    LTriple.bodySpecAtLit (body_storeInt32_slotU_a 0 DivPost.total) R
      [slotU _ n4, slotU _ n4] [slotU _ n4, slotI 32 _ 0] [slotU _ n4] [] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slotU_a 0 DivPost.total) R
      [slotU _ n4, slotI 32 _ 0] [slotI 32 _ 0, slotI 32 _ 0] [] [slotI 32 _ 0] rfl rfl]
  all_goals rename_i hb
  all_goals first
    | exact Or.inl hb.facts.1.1
    | (simp only [List.length_cons, List.length_nil]; decide)
    | (simp; done)
    | exact ⟨21, by decide, _, _, 0, by simp [Env.jump], by decide, by decide, hb⟩

/-- The header: the counter loaded, the test `i < 10`. -/
theorem blk1 (p q : Ptr) (i : BitVec 32) (h0 : 0 ≤ i.toInt) :
    BB R (2 * (10 - i.toInt).toNat + 1)
      (fun _ s _ => Body stL R [slotI 32 q i, slotI 32 p 0] (SlotsA 0 [q, p]) s) 1
      #[.ptr (.val p), .ptr (.val q), .unit, .unit] := by
  have hlt : i.slt 10#32 = true ↔ i.toInt < 10 := by
    simp [BitVec.slt_iff_toInt_lt]
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_a (q := q) i DivPost.total) R
      [slotI 32 q i, slotI 32 p 0] [slotI 32 q i, slotI 32 p 0] [] [slotI 32 p 0] rfl rfl]
  case vc1 => rename_i hb; exact Or.inl hb.facts.1.1
  case vc2 => simp
  case vc3 =>
    rename_i hb hc
    have h10 := hlt.1 hc
    exact ⟨2 * (10 - i.toInt).toNat, by omega, p, q, i, _, by simp [Env.jump]; rfl, h0, h10, rfl, hb⟩
  case vc4 =>
    rename_i hb hc
    exact ⟨0, by omega, p, q, i, hb⟩

/-- The body: the counter loaded, `add nsw` (no overflow below 10), stored back; the ghost down by
one. -/
theorem blk3 (p q : Ptr) (i : BitVec 32) (c : Val) (h0 : 0 ≤ i.toInt) (hi : i.toInt < 10) :
    BB R (2 * (10 - i.toInt).toNat)
      (fun _ s _ => Body stL R [slotI 32 q i, slotI 32 p 0] (SlotsA 0 [q, p]) s) 3
      #[.ptr (.val p), .ptr (.val q), .unit, .unit, .int 32 (.val i), c] := by
  have h1 : (1#32).toInt = 1 := by decide
  have hov : i.saddOverflow 1#32 = false := by
    simp only [BitVec.saddOverflow, h1, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hadd : (i + 1#32).toInt = i.toInt + 1 := by
    rw [BitVec.toInt_add_of_not_saddOverflow (by simp [hov]), h1]
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_a (q := q) i DivPost.total) R
      [slotI 32 q i, slotI 32 p 0] [slotI 32 q i, slotI 32 p 0] [] [slotI 32 p 0] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slot_a (q := q) i (i + 1#32) DivPost.total) R
      [slotI 32 q i, slotI 32 p 0] [slotI 32 q (i + 1#32), slotI 32 p 0] [] [slotI 32 p 0] rfl rfl]
    using hov
  all_goals rename_i hb
  all_goals first
    | exact Or.inl hb.facts.1.1
    | (simp; done)
    | skip
  refine ⟨2 * (10 - (i + 1#32).toInt).toNat + 1, by omega, p, q, i + 1#32, ?_, by omega, rfl, hb⟩
  simp [Env.jump, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, hov]

/-- The exit: `ret`, both slots popped. -/
theorem blk2 (p q : Ptr) (i : BitVec 32) (n : Nat) (ρ : Env) :
    BB R n (fun _ s _ => Body stL R [slotI 32 q i, slotI 32 p 0] (SlotsA 0 [q, p]) s) 2 ρ := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_a 0 [q, p] [slotI 32 q i, slotI 32 p 0]
      ⟨slotI_rec _ _ _, slotI_rec _ _ _, trivial⟩ DivPost.total) R
      [slotI 32 q i, slotI 32 p 0] [] [] [] rfl rfl]
  rename_i hb; exact hb.toPost trivial

/-- **`main`'s body, total correctness** (`LTriple.runBM_body_ghost`): from the entry with no
slot, it returns; no error (no `oom`, no UB), no divergence. -/
theorem count_body :
    LTriple stL (runBM (fnBody semCfg countMod (call termConfig countMod) 0 countMod.f0) (0, #[]))
      (fun _ s _ r => SlotsA 0 [] s ∧ sepList [] r)
      (fun _ _ _ _ r => (True ∧ True) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body_ghost cut _ (fun R _ _ _ h => ⟨22, rfl, rfl, Body.ofPre h⟩)
    fun R n l ρ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hn, hρ, hb⟩ => subst hn hρ; exact (blk0 R).le_wp o s hi hb
  | 1, ⟨p, q, i, hρ, h0, hn, hb⟩ => subst hρ hn; exact (blk1 R p q i h0).le_wp o s hi hb
  | 3, ⟨p, q, i, c, hρ, h0, h10, hn, hb⟩ =>
    subst hρ hn; exact (blk3 R p q i c h0 h10).le_wp o s hi hb
  | 2, ⟨p, q, i, hb⟩ => exact (blk2 R p q i n ρ).le_wp o s hi hb

/-- **The canonical termination target for the counting loop**, from the native contract of `main`
(`bigStepTerminates_of_ltripleL`): initialisation leaves no alive block of positive size
(`init_noGlobals`), so the two slots find addresses. -/
theorem count_terminates :
    CanonicalProperty { property := .termination, target := "" } countMod :=
  canonicalProperty_of_bigStepTerminates rfl
    (bigStepTerminates_of_ltripleL (I := InitNoGlobals) (admit_of_toOption (by decide +kernel))
      (init_noGlobals rfl rfl)
      (ltripleL_main_of_body (cfg := termConfig) rfl countMod.get_f0 rfl rfl rfl
        (fun _ hs => by simp [hs.active])
        fun s₀ hs₀ => count_body.conseq
          (fun _ s _ r ⟨hs, hr⟩ => ⟨hs ▸ slotsA_enter hs₀.accessFree rfl
            (hs₀.alive.mono (Nat.le_refl _) (by decide)), hr⟩)
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)))

end SvComp.Tests.Termination.CountLoop
