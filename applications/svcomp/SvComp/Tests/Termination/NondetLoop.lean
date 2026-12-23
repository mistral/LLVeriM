import SvComp.TotalRules
import SvComp.Canonical
import Std.Tactic.Do

/-!
# Termination: a loop bounded by a nondeterministic input

`int x = __VERIFIER_nondet_int(); while (x > 0) x--;` at Clang's `-O0`: termination for every
value the oracle chooses. The variable `x` lives in an `alloca` slot, so the measure is a ghost the
cut map ties to the slot's contents (`LTriple.runBM_body_ghost`); the entry's measure is above
every loop state's (`x.toInt < 2 ^ 31`).

The blocks are walked over owned memory (`llvm_bwalk`), the two locals as `i32` slots that find an
address (`SlotsA`, `body_allocaSlot_a`), as in `SvComp.Tests.Termination.CountLoop`; the call of
`__VERIFIER_nondet_int` is the walk's `Spec.call_nondet_wp`, its answer `body_chooseEnv`, stored
as `BitVec.ofNat 32 k`. The canonical termination target follows from the native contract of
`main` (`bigStepTerminates_of_ltripleL`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
set_option experimental.vcgen true

namespace SvComp.Tests.Termination.NondetLoop

svcomp_def nondetMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define dso_local i32 @main() {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  %3 = call i32 @__VERIFIER_nondet_int()
  store i32 %3, ptr %2, align 4
  br label %4
4:
  %5 = load i32, ptr %2, align 4
  %6 = icmp sgt i32 %5, 0
  br i1 %6, label %7, label %10
7:
  %8 = load i32, ptr %2, align 4
  %9 = add nsw i32 %8, -1
  store i32 %9, ptr %2, align 4
  br label %4
10:
  ret i32 0
}
declare i32 @__VERIFIER_nondet_int()"

/-- The size each `alloca` asks. -/
abbrev n4 : Nat := (1#32).toNat * (Ty.int 32).allocSize

/-- The measure at the header and in the body: twice the steps of `x` down to `0`, plus one at
the header. -/
def μ (x : BitVec 32) (hdr : Bool) : Nat := 2 * x.toInt.toNat + (if hdr then 1 else 0)

/-- The entry's measure, above every loop state's (`x.toInt < 2 ^ 31`). -/
abbrev μ₀ : Nat := 2 ^ 33

theorem μ_lt_entry (x : BitVec 32) (b : Bool) : μ x b < μ₀ := by
  have : x.toInt < 2 ^ 31 := BitVec.toInt_lt; simp only [μ, μ₀]; split <;> omega

section
variable [Who]

/-- The slots' state at the frame `R`: `x` in the slot at `q`, `main`'s return slot `p` holding 0
(newest first). -/
abbrev B (R : LProp) (p q : Ptr) (x : BitVec 32) (s : St) : Prop :=
  Body stL R [slotI 32 q x, slotI 32 p 0] (SlotsA 0 [q, p]) s

/-- **The cut map, indexed by the ghost `n`** (the measure), at the frame `R`: the entry with no
slot; the header with `x` in its slot; the body with `0 < x`; the exit. -/
def cut (R : LProp) (n : Nat) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => n = μ₀ ∧ ρ = #[] ∧ Body stL R [] (SlotsA 0 []) s
  | (1, ρ), _, s, _ => ∃ p q : Ptr, ∃ x x₀ : BitVec 32,
      ρ = #[.ptr (.val p), .ptr (.val q), .unit, .int 32 (.val x₀), .unit] ∧ n = μ x true ∧
      B R p q x s
  | (3, ρ), _, s, _ => ∃ p q : Ptr, ∃ x x₀ : BitVec 32, ∃ c : Val,
      ρ = #[.ptr (.val p), .ptr (.val q), .unit, .int 32 (.val x₀), .unit, .int 32 (.val x), c] ∧
      0 < x.toInt ∧ n = μ x false ∧ B R p q x s
  | (2, _), _, s, _ => ∃ p q : Ptr, ∃ x : BitVec 32, B R p q x s
  | _, _, _, _ => False

/-- A block of `main` in body mode, from `P`, entered at ghost `n`: it returns, or jumps into the
cut map at a smaller ghost; no error, no divergence. -/
abbrev BB (R : LProp) (n : Nat) (P : SemM.Assn St Event) (l : Label) (ρ : Env) : Prop :=
  ⦃P⦄ fnBody semCfg nondetMod (call termConfig nondetMod) 0 nondetMod.f0 (l, ρ)
  ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (True ∧ True) ∧ sepList [] r) (stL.get s);
    (fun j' o s hi => ∃ n', n' < n ∧ cut R n' j' o s hi,
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄
end

variable {w : Who} (R : LProp)

/-- The entry: two `alloca`s that find an address, the store of 0 into the return slot, the nondet
call, its answer stored into `x`'s slot. -/
theorem blk0 : BB R μ₀ (fun _ s _ => Body stL R [] (SlotsA 0 []) s) 0 #[] := by
  llvm_bwalk [Spec.call_nondet_wp (wd := 32),
    LTriple.bodySpec0V (body_chooseEnv (SlotsA 0 _) (fun _ h => h.bump _) DivPost.total) R _,
    LTriple.bodySpec0V (body_chooseInt_a 0 _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_a 0 _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_a (w := w) 0 _ _ DivPost.total) R _ _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h.elim),
    LTriple.bodySpecAtLit (body_storeInt32_slotU_a 0 DivPost.total) R
      [slotU _ n4, slotU _ n4] [slotU _ n4, slotI 32 _ 0] [slotU _ n4] [] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slotU_a _ DivPost.total) R
      [slotU _ n4, slotI 32 _ 0] [slotI 32 _ _, slotI 32 _ 0] [] [slotI 32 _ 0] rfl rfl]
    using nondet_late (m := nondetMod) (d := 0) rfl
  all_goals first | rfl | skip
  all_goals rename_i hb
  all_goals first
    | exact Or.inl hb.facts.1.1
    | (simp only [List.length_cons, List.length_nil]; decide)
    | (simp; done)
    | exact ⟨_, μ_lt_entry _ true, _, _, _, _, by simp [Env.jump]; rfl, rfl, hb⟩

/-- The header: `x` loaded, the test `x > 0`. -/
theorem blk1 (p q : Ptr) (x x₀ : BitVec 32) :
    BB R (μ x true) (fun _ s _ => B R p q x s) 1
      #[.ptr (.val p), .ptr (.val q), .unit, .int 32 (.val x₀), .unit] := by
  have hlt : (0#32).slt x = true ↔ 0 < x.toInt := by
    simp [BitVec.slt_iff_toInt_lt]
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_a (q := q) x DivPost.total) R
      [slotI 32 q x, slotI 32 p 0] [slotI 32 q x, slotI 32 p 0] [] [slotI 32 p 0] rfl rfl]
  case vc1 => rename_i hb; exact Or.inl hb.facts.1.1
  case vc2 => simp
  case vc3 =>
    rename_i hb hc
    exact ⟨μ x false, by simp [μ], p, q, x, x₀, _, by simp [Env.jump]; rfl, hlt.1 hc, rfl, hb⟩
  case vc4 => rename_i hb _; exact ⟨0, by simp [μ], p, q, x, hb⟩

/-- The body: `x` loaded, `add nsw x, -1` (no overflow from `0 < x`), stored back. -/
theorem blk3 (p q : Ptr) (x x₀ : BitVec 32) (c : Val) (hx : 0 < x.toInt) :
    BB R (μ x false) (fun _ s _ => B R p q x s) 3
      #[.ptr (.val p), .ptr (.val q), .unit, .int 32 (.val x₀), .unit, .int 32 (.val x), c] := by
  have hm1' : (4294967295#32 : BitVec 32).toInt = -1 := by decide
  have hov : x.saddOverflow 4294967295#32 = false := by
    have : x.toInt < 2 ^ 31 := BitVec.toInt_lt
    simp only [BitVec.saddOverflow, hm1', Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hsub : (x - 1#32).toInt = x.toInt - 1 := by
    have h := BitVec.toInt_add_of_not_saddOverflow (x := x) (y := 4294967295#32) (by simp [hov])
    rw [hm1'] at h
    have he : x + 4294967295#32 = x - 1#32 := by rw [BitVec.sub_eq_add_neg]; rfl
    rw [← he, h]; omega
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_a (q := q) x DivPost.total) R
      [slotI 32 q x, slotI 32 p 0] [slotI 32 q x, slotI 32 p 0] [] [slotI 32 p 0] rfl rfl,
    LTriple.bodySpecAtLit (body_storeInt32_slot_a (q := q) x (x - 1#32) DivPost.total) R
      [slotI 32 q x, slotI 32 p 0] [slotI 32 q (x - 1#32), slotI 32 p 0] []
      [slotI 32 p 0] rfl rfl]
    using hov
  all_goals rename_i hb
  all_goals first
    | exact Or.inl hb.facts.1.1
    | (simp; done)
    | skip
  refine ⟨μ (x - 1#32) true, ?_, p, q, x - 1#32, x₀, by simp [Env.jump], rfl, hb⟩
  simp only [μ, hsub, Bool.false_eq_true, ↓reduceIte]; omega

/-- The exit: `ret`, both slots popped. -/
theorem blk2 (p q : Ptr) (x : BitVec 32) (n : Nat) (ρ : Env) :
    BB R n (fun _ s _ => B R p q x s) 2 ρ := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_a 0 [q, p] [slotI 32 q x, slotI 32 p 0]
      ⟨slotI_rec _ _ _, slotI_rec _ _ _, trivial⟩ DivPost.total) R
      [slotI 32 q x, slotI 32 p 0] [] [] [] rfl rfl]
  rename_i hb; exact hb.toPost trivial

/-- **`main`'s body, total correctness** (`LTriple.runBM_body_ghost`): from the entry with no
slot, it returns; no error (no `oom`, no UB), no divergence. -/
theorem nondet_body :
    LTriple stL
      (runBM (fnBody semCfg nondetMod (call termConfig nondetMod) 0 nondetMod.f0) (0, #[]))
      (fun _ s _ r => SlotsA 0 [] s ∧ sepList [] r)
      (fun _ _ _ _ r => (True ∧ True) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body_ghost cut _ (fun R _ _ _ h => ⟨μ₀, rfl, rfl, Body.ofPre h⟩)
    fun R n l ρ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hn, hρ, hb⟩ => subst hn hρ; exact (blk0 R).le_wp o s hi hb
  | 1, ⟨p, q, x, x₀, hρ, hn, hb⟩ => subst hρ hn; exact (blk1 R p q x x₀).le_wp o s hi hb
  | 3, ⟨p, q, x, x₀, c, hρ, hx, hn, hb⟩ =>
    subst hρ hn; exact (blk3 R p q x x₀ c hx).le_wp o s hi hb
  | 2, ⟨p, q, x, hb⟩ => exact (blk2 R p q x n ρ).le_wp o s hi hb

/-- **The canonical termination target for `while (x > 0) x--;` with `x` nondeterministic**:
every oracle's choice of `x` terminates; from the native contract of `main`
(`bigStepTerminates_of_ltripleL`). -/
theorem nondet_terminates :
    CanonicalProperty { property := .termination, target := "" } nondetMod :=
  canonicalProperty_of_bigStepTerminates rfl
    (bigStepTerminates_of_ltripleL (I := InitNoGlobals) (admit_of_toOption (by decide +kernel))
      (init_noGlobals rfl rfl)
      (ltripleL_main_of_body (cfg := termConfig) rfl nondetMod.get_f0 rfl rfl rfl
        (fun _ hs => by simp [hs.active])
        fun s₀ hs₀ => nondet_body.conseq
          (fun _ s _ r ⟨hs, hr⟩ => ⟨hs ▸ slotsA_enter hs₀.accessFree rfl
            (hs₀.alive.mono (Nat.le_refl _) (by decide)), hr⟩)
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)))

end SvComp.Tests.Termination.NondetLoop
