import FVM.Core.Logic.Measure
import SvComp.TotalRules
import SvComp.Canonical
import Std.Tactic.Do

/-!
# Termination: a two-phase loop with a lexicographic measure

The two-phase loop of SV-COMP's `termination-crafted/Nyala-2lex-2.c` (BSD-2-Clause, University of
Freiburg; `THIRD-PARTY.md`, `LICENSES/termination-crafted-BSD-2-Clause.txt`), in SSA form:

```c
int x = __VERIFIER_nondet_int(), y = __VERIFIER_nondet_int();
while (x >= 0 && y >= 0) { y = y - 1; if (y < 0) { x = x - 1; y = __VERIFIER_nondet_int(); } }
```

Every iteration decreases `y`, except the reset, which decreases `x` and sets `y` to any value the
oracle chooses: no `Nat` measure of the state bounds the remaining iterations. The lexicographic
order on `(x + 1, 3 * (y + 1) + block)` (`μ`) decreases along every jump
(`LTriple.runBM_body_ghost_wf` at `Measure.lexNat`). The loop variables are SSA values here, so
the ghost reads them off the jump's environment; the measure is the same on Clang's `-O0` form,
with the slots of `SvComp.Tests.Termination.NondetLoop`.

The blocks are walked over owned memory (`llvm_bwalk`) with no atom: `main` allocates nothing, its
facts are `SlotsA 0 []` (the fast path, an innermost frame owning no block). Each call of
`__VERIFIER_nondet_int` is the walk's `Spec.call_nondet_wp`, its answer `body_chooseEnv`; the `ret`
pops the empty frame (`body_popFrame_slots_a`). The canonical target follows from `main`'s native
contract (`bigStepTerminates_of_ltripleL`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
set_option experimental.vcgen true

namespace SvComp.Tests.Termination.LexLoop

svcomp_def lexMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
entry:
  %x0 = call i32 @__VERIFIER_nondet_int()
  %y0 = call i32 @__VERIFIER_nondet_int()
  br label %loop
loop:
  %x = phi i32 [ %x0, %entry ], [ %x1, %latch ]
  %y = phi i32 [ %y0, %entry ], [ %y2, %latch ]
  %cx = icmp sge i32 %x, 0
  %cy = icmp sge i32 %y, 0
  %c = and i1 %cx, %cy
  br i1 %c, label %body, label %exit
body:
  %y1 = sub nsw i32 %y, 1
  %neg = icmp slt i32 %y1, 0
  br i1 %neg, label %reset, label %latch
reset:
  %xd = sub nsw i32 %x, 1
  %yn = call i32 @__VERIFIER_nondet_int()
  br label %latch
latch:
  %x1 = phi i32 [ %xd, %reset ], [ %x, %body ]
  %y2 = phi i32 [ %yn, %reset ], [ %y1, %body ]
  br label %loop
exit:
  ret i32 0
}
declare i32 @__VERIFIER_nondet_int()"

/-- The ghost: `none` at the entry; at block `l`, the loop's `x` and `y` there. -/
abbrev G := Option (BitVec 32 × BitVec 32 × Label)

/-- Each block's place in an iteration: header, body, reset, latch, from the latest. -/
def off : Label → Nat
  | 1 => 2
  | 3 => 1
  | 4 => 0
  | _ => 3

/-- The lexicographic measure: `x + 1` first, then three steps per unit of `y + 1` and the
block's place in the iteration. The entry is above every loop state (`x.toInt < 2 ^ 31`), the
exit below all of them. -/
def μ : G → Nat × Nat
  | none => (2 ^ 33, 0)
  | some (_, _, 2) => (0, 0)
  | some (x, y, l) => ((x.toInt + 1).toNat, 3 * (y.toInt + 1).toNat + off l)

section
variable [Who]

/-- The body's state at the frame `R`: no atom, no slot. -/
abbrev B (R : LProp) (s : St) : Prop := Body stL R [] (SlotsA 0 []) s

/-- The cut map at the frame `R`: the entry with no argument; the header reads `x` and `y` from
its phis, the body runs with `0 ≤ x` and `0 ≤ y`, the reset with `0 ≤ x`, the latch holds the next
`x` and `y` in its phis; the exit. -/
def cut (R : LProp) : G → Label × Env → SemM.Assn St Event
  | none, (0, ρ), _, s, _ => ρ = #[] ∧ B R s
  | some (x, y, 1), (1, ρ), _, s, _ =>
    (∃ a b, ρ = #[a, b, .int 32 (.val x), .int 32 (.val y)]) ∧ B R s
  | some (x, y, 3), (3, ρ), _, s, _ =>
    (∃ a b c d e, ρ = #[a, b, .int 32 (.val x), .int 32 (.val y), c, d, e]) ∧
      0 ≤ x.toInt ∧ 0 ≤ y.toInt ∧ B R s
  | some (x, y, 4), (4, ρ), _, s, _ =>
    (∃ a b c d e f g, ρ = #[a, b, .int 32 (.val x), .int 32 (.val y), c, d, e, f, g]) ∧
      0 ≤ x.toInt ∧ B R s
  | some (x, y, 5), (5, ρ), _, s, _ =>
    (∃ l : List Val, l.length = 9 ∧
      ρ = (l ++ [Val.int 32 (.val x), Val.int 32 (.val y)]).toArray) ∧ B R s
  | some (_, _, 2), (2, _), _, s, _ => B R s
  | _, _, _, _, _ => False

/-- A block of `main` in body mode at the frame `R`, entered at ghost `g`: it returns, or jumps
into the cut map at a ghost below `g` in the lexicographic order; no error, no divergence. -/
abbrev BB (R : LProp) (g : G) (P : SemM.Assn St Event) (l : Label) (ρ : Env) : Prop :=
  ⦃P⦄ fnBody semCfg lexMod (call termConfig lexMod) 0 lexMod.f0 (l, ρ)
  ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (True ∧ True) ∧ sepList [] r) (stL.get s);
    (fun j' o s hi => ∃ g', Measure.lexNat.rel (μ g') (μ g) ∧ cut R g' j' o s hi,
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄
end

theorem lt_toNat_succ {x : BitVec 32} : (x.toInt + 1).toNat < 2 ^ 33 := by
  have : x.toInt < 2 ^ 31 := BitVec.toInt_lt
  omega

theorem exit_lt {a b : Nat} (hb : 0 < b) : Measure.lexNat.rel (0, 0) (a, b) := by
  cases a with
  | zero => exact Measure.lexNat_right hb
  | succ a => exact Measure.lexNat_left (Nat.succ_pos a)

variable {w : Who} (R : LProp)

/-- The entry: two nondet calls, the jump into the header. -/
theorem entryBlk : BB R none (fun _ s _ => B R s) 0 #[] := by
  llvm_bwalk [Spec.call_nondet_wp (wd := 32),
    LTriple.bodySpec0V (body_chooseEnv (SlotsA 0 []) (fun _ h => h.bump _) DivPost.total) R []]
    using nondet_late (m := lexMod) (d := 0) rfl
  all_goals first | rfl | skip
  rename_i x₀ _ _ _ y₀ _ _ hb
  exact ⟨some (BitVec.ofNat 32 x₀, BitVec.ofNat 32 y₀, 1), Measure.lexNat_left lt_toNat_succ,
    ⟨.int 32 (.val (BitVec.ofNat 32 x₀)), .int 32 (.val (BitVec.ofNat 32 y₀)), by simp [Env.jump]⟩,
    hb⟩

/-- The header: the test `0 ≤ x ∧ 0 ≤ y`, into the body or out of the loop. -/
theorem hdrBlk (x y : BitVec 32) (a b : Val) :
    BB R (some (x, y, 1)) (fun _ s _ => B R s) 1 #[a, b, .int 32 (.val x), .int 32 (.val y)] := by
  llvm_bwalk
  case vc2 => rename_i hb _; exact ⟨some (x, y, 2), exit_lt (by simp [off]), hb⟩
  case vc1 =>
    rename_i hb hc
    have hx : 0 ≤ x.toInt := by
      cases h : (0#32).sle x <;> cases h' : (0#32).sle y <;> simp_all [BitVec.sle_iff_toInt_le]
    have hy : 0 ≤ y.toInt := by
      cases h : (0#32).sle x <;> cases h' : (0#32).sle y <;> simp_all [BitVec.sle_iff_toInt_le]
    exact ⟨some (x, y, 3), Measure.lexNat_right (by simp [off]),
      ⟨_, _, _, _, _, by simp [Env.jump]; and_intros <;> rfl⟩, hx, hy, hb⟩

/-- The body: `y - 1` (no overflow from `0 ≤ y`), the test `y - 1 < 0`, into the reset or the
latch. -/
theorem bodyBlk (x y : BitVec 32) (a b c d e : Val) (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    BB R (some (x, y, 3)) (fun _ s _ => B R s) 3
      #[a, b, .int 32 (.val x), .int 32 (.val y), c, d, e] := by
  have h1 : (1#32 : BitVec 32).toInt = 1 := by decide
  have hov : y.ssubOverflow 1#32 = false := by
    have : y.toInt < 2 ^ 31 := BitVec.toInt_lt
    simp only [BitVec.ssubOverflow, h1, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsub : (y - 1#32).toInt = y.toInt - 1 := by
    rw [BitVec.toInt_sub_of_not_ssubOverflow (by simp [hov]), h1]
  llvm_bwalk using hov
  case vc1 =>
    rename_i hb _
    exact ⟨some (x, y, 4), Measure.lexNat_right (by simp [off]),
      ⟨_, _, _, _, _, _, _, by simp [Env.jump]; and_intros <;> rfl⟩, hx, hb⟩
  case vc2 =>
    rename_i hb hc
    have hnn : 0 ≤ (y - 1#32).toInt := by
      have : (0#32 : BitVec 32).toInt = 0 := by decide
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq] at hc; omega
    refine ⟨some (x, y - 1#32, 5), Measure.lexNat_right ?_,
      ⟨[a, b, .int 32 (.val x), .int 32 (.val y), c, d, e,
        .int 32 (IBinOp.sub.eval { nsw := true } (.val y) (.val 1#32)),
        .int 1 (ICmpPred.slt.eval false (IBinOp.sub.eval { nsw := true } (.val y) (.val 1#32))
          (.val 0#32))], rfl, ?_⟩, hb⟩
    · simp only [off, hsub]; omega
    · simp [Env.jump, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, hov]

/-- The reset: `x - 1` (no overflow from `0 ≤ x`), a fresh nondet `y`, into the latch. -/
theorem resetBlk (x y : BitVec 32) (a b c d e f g : Val) (hx : 0 ≤ x.toInt) :
    BB R (some (x, y, 4)) (fun _ s _ => B R s) 4
      #[a, b, .int 32 (.val x), .int 32 (.val y), c, d, e, f, g] := by
  have h1 : (1#32 : BitVec 32).toInt = 1 := by decide
  have hov : x.ssubOverflow 1#32 = false := by
    have : x.toInt < 2 ^ 31 := BitVec.toInt_lt
    simp only [BitVec.ssubOverflow, h1, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsub : (x - 1#32).toInt = x.toInt - 1 := by
    rw [BitVec.toInt_sub_of_not_ssubOverflow (by simp [hov]), h1]
  llvm_bwalk [Spec.call_nondet_wp (wd := 32),
    LTriple.bodySpec0V (body_chooseEnv (SlotsA 0 []) (fun _ h => h.bump _) DivPost.total) R []]
    using hov, nondet_late (m := lexMod) (d := 0) rfl
  all_goals first | rfl | skip
  rename_i yn _ _ hb
  refine ⟨some (x - 1#32, BitVec.ofNat 32 yn, 5), Measure.lexNat_left ?_,
    ⟨[a, b, .int 32 (.val x), .int 32 (.val y), c, d, e, f, g], rfl, ?_⟩, hb⟩
  · simp only [hsub]; omega
  · simp [Env.jump, IBinOp.eval, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, hov]

/-- The latch: back to the header with the next `x` and `y`. -/
theorem latchBlk (x y : BitVec 32) (ρ : List Val) (hρ : ρ.length = 9) :
    BB R (some (x, y, 5)) (fun _ s _ => B R s) 5
      (ρ ++ [Val.int 32 (.val x), Val.int 32 (.val y)]).toArray := by
  obtain ⟨a, b, c, d, e, f, g, h, i, rfl⟩ : ∃ a b c d e f g h i,
      ρ = [a, b, c, d, e, f, g, h, i] := by
    match ρ, hρ with
    | [a, b, c, d, e, f, g, h, i], _ => exact ⟨a, b, c, d, e, f, g, h, i, rfl⟩
  llvm_bwalk
  rename_i hb
  exact ⟨some (x, y, 1), Measure.lexNat_right (by simp [off]), ⟨a, b, by simp [Env.jump]⟩, hb⟩

/-- The exit: `ret`, the empty frame popped. -/
theorem exitBlk (g : G) (ρ : Env) : BB R g (fun _ s _ => B R s) 2 ρ := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_slots_a 0 [] [] trivial DivPost.total) R
      [] [] [] [] rfl rfl]
  rename_i hb; exact hb.toPost trivial

/-- **`main`'s body, total correctness** (`LTriple.runBM_body_ghost_wf` at the lexicographic
order through `μ`): from the entry with no slot, it returns; no error, no divergence. -/
theorem lex_body :
    LTriple stL (runBM (fnBody semCfg lexMod (call termConfig lexMod) 0 lexMod.f0) (0, #[]))
      (fun _ s _ r => SlotsA 0 [] s ∧ sepList [] r)
      (fun _ _ _ _ r => (True ∧ True) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body_ghost_wf (rel := fun g g' => Measure.lexNat.rel (μ g) (μ g'))
    (InvImage.wf μ Measure.lexNat_wf) cut _ (fun R _ _ _ h => ⟨none, rfl, Body.ofPre h⟩)
    fun R g l ρ => ⟨fun o s hi hI => ?_⟩
  match g, l, hI with
  | none, 0, ⟨hρ, hb⟩ => subst hρ; exact (entryBlk R).le_wp o s hi hb
  | some (x, y, 1), 1, ⟨⟨a, b, hρ⟩, hb⟩ => subst hρ; exact (hdrBlk R x y a b).le_wp o s hi hb
  | some (x, y, 3), 3, ⟨⟨a, b, c, d, e, hρ⟩, hx, hy, hb⟩ =>
    subst hρ; exact (bodyBlk R x y a b c d e hx hy).le_wp o s hi hb
  | some (x, y, 4), 4, ⟨⟨a, b, c, d, e, f, g, hρ⟩, hx, hb⟩ =>
    subst hρ; exact (resetBlk R x y a b c d e f g hx).le_wp o s hi hb
  | some (x, y, 5), 5, ⟨⟨l, hl, hρ⟩, hb⟩ => subst hρ; exact (latchBlk R x y l hl).le_wp o s hi hb
  | some (x, y, 2), 2, hb => exact (exitBlk R _ ρ).le_wp o s hi hb

/-- **The canonical termination target for the two-phase loop**: every oracle's choice of the
initial `x`, `y` and of each reset of `y` terminates; from the native contract of `main`
(`bigStepTerminates_of_ltripleL`). -/
theorem lex_terminates :
    CanonicalProperty { property := .termination, target := "" } lexMod :=
  canonicalProperty_of_bigStepTerminates rfl
    (bigStepTerminates_of_ltripleL (I := InitNoGlobals) (admit_of_toOption (by decide +kernel))
      (init_noGlobals rfl rfl)
      (ltripleL_main_of_body (cfg := termConfig) rfl lexMod.get_f0 rfl rfl rfl
        (fun _ hs => by simp [hs.active])
        fun s₀ hs₀ => lex_body.conseq
          (fun _ s _ r ⟨hs, hr⟩ => ⟨hs ▸ slotsA_enter hs₀.accessFree rfl
            (hs₀.alive.mono (Nat.le_refl _) (by decide)), hr⟩)
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)))

end SvComp.Tests.Termination.LexLoop
