import Equiv.Whole.ArgvStrLowNewAlloca
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples

/-!
# Rule 6 for F5 (c)'s `alloca` arm

`NewLowAllocaStmt` needs `StrCtx`, whose `fn.ty` is `[i32, ptr] → i32`. The reached instance is on
`align_layout.ll` (`@main(i32 %argc, ptr %argv)`, first instruction
`%x0 = alloca i8, align 1`). It runs at a concrete oracle `oP c`, which has `oracleOf6`'s `argv`
answers (`argvLow` and `argvLow + 2^33` at ticks 2 and 3) and the placement answer `c` at tick 4.
That is the internal tick at the `alloca` frame, the answer `allocaStep`'s `chooseInt` reads. Every
run is evaluated in the kernel (`decide +kernel`).

* **Instance** (`alloca_newLow`): the `"todo"` set-up and 1 machine step reach `@main`'s frame at
  the `alloca` (`ReachL`, `headInst` an `alloca` with a plain count). At `c = 2^20` the answer is
  `PlaceAt` (checked at the count's value), and `newLow_machineT_alloca`, the step-level body of
  `newLowAlloca`, gives `NewLow` across the step. The step adds a block of positive size (`1`), so
  `NewLow` is not vacuous there.
* **Mutation** (`alloca_not_newLow`): at the same reached frame with `c = argvLow + 2^34`, the step
  adds a 1-byte block that ends above `argvLow`, so `NewLow` fails. The placement premise
  (`StrLockV.place.alloca`) is load-bearing.

**Premises.** The instance discharges every premise of `newLow_machineT_alloca`, which quantifies
over the oracle. It is **not** an instance of `NewLowAllocaStmt` itself, which fixes the oracle to
`oracleOf6 p m "todo"` and needs `StrCtx` and `StrLockV`. `oP` is not `oracleOf6`: it answers `0`
for `initModule`'s reads. As for the `malloc` arm, the statement-level instance is owed through
`StrLowStmt`'s instance.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrLowNewAllocaExamples
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)

/-- `align_layout.ll`, LLVM2Lean's front end. -/
def aM : Module := ll_file% "fixtures/memory-layout/align_layout.ll"

/-- `oracleOf6`'s `argv` answers at ticks 2 and 3, and the placement answer `c` at tick 4. -/
def oP (c : Nat) : Orc :=
  ⟨fun n => if n = 2 then argvLow else if n = 3 then argvLow + 2^33 else if n = 4 then c else 0,
    fun _ => 0⟩

/-- The configuration `n` machine steps after the `"todo"` set-up. -/
def cfgAt (o : Orc) (n : Nat) : Option MCfg :=
  match (mainSetupG aM 0 (argcArgsL "todo")).run o St.init with
  | .ret _ (.ok c, s0) => stepsL aM o n (.call c rootStack, s0)
  | _ => none

theorem reachL_of_cfgAt {o : Orc} {n : Nat} {x : MCfg} (h : cfgAt o n = some x) :
    ReachL aM 0 (argcArgsL "todo") o x := by
  unfold cfgAt at h
  split at h
  · rename_i l c s0 hs
    exact reachL_stepsL n (ReachL.start hs) h
  · cases h

/-- `PlaceAt` at the frame's state for the count's value, as a `Bool` (true when the count does
not evaluate to a defined integer). -/
def placeB (o : Orc) (s : St) (ρ : Env) (t : Ty) (count : Opd) (al : Nat) : Bool :=
  match (letI : Who := Who.main; (Opd.eval ρ count : M Val)).run o s with
  | .ret _ (.ok (.int _ (.val n)), _) =>
    decide (Layout.Admissible Mem.layout s.mem.occupied (n.toNat * t.allocSize)
      (max (alignOr t al) 1) (o.int s.ticks.int) ∧
      o.int s.ticks.int + n.toNat * t.allocSize < argvLow)
  | _ => true

/-- The step adds a block of positive size whose end satisfies `ok`. -/
def addsB (s s' : St) (ok : Nat → Bool) : Bool :=
  match s'.mem.meta? s.mem.blocks.size with
  | some k => decide (0 < k.size) && ok (k.addr.toNat + k.size)
  | none => false

/-- A register or an integer constant: a plain count. -/
def plainB : Opd → Bool
  | .loc _ => true
  | .const (.int _ _) => true
  | _ => false

theorem opdPlain_of_plainB {a : Opd} (h : plainB a = true) : OpdPlain a := by
  match a, h with
  | .loc l, _ => exact .inl ⟨l, rfl⟩
  | .const (.int w k), _ => exact .inr ⟨_, rfl, .int w k⟩

/-- The decidable form of the instance and of the mutation. -/
def instB (o : Orc) (ok : Nat → Bool) (place : Bool) : Bool :=
  match cfgAt o 1 with
  | some (.exec (.fn fr) st, s) =>
    match headInst aM fr with
    | some (.alloca t _ count al _) =>
      plainB count && (!place || placeB o s fr.env t count al) &&
      match machineT {} aM o (.exec (.fn fr) st, s) with
      | .ret _ (.inl x') => addsB s x'.2 ok
      | _ => false
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem instB_low : instB (oP (2^20)) (· ≤ argvLow) true = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem instB_high : instB (oP (argvLow + 2^34)) (argvLow < ·) false = true := by decide +kernel

theorem instB_sound {o : Orc} {ok : Nat → Bool} {place : Bool} (h : instB o ok place = true) :
    ∃ fr st s t cw count al sd x' l', ReachL aM 0 (argcArgsL "todo") o (.exec (.fn fr) st, s) ∧
      headInst aM fr = some (.alloca t cw count al sd) ∧ OpdPlain count ∧
      (place = true → placeB o s fr.env t count al = true) ∧
      machineT {} aM o (.exec (.fn fr) st, s) = .ret l' (.inl x') ∧
      ∃ k', x'.2.mem.meta? s.mem.blocks.size = some k' ∧ 0 < k'.size ∧
        ok (k'.addr.toNat + k'.size) = true := by
  unfold instB at h
  split at h
  · rename_i fr st s hc
    split at h
    · rename_i t cw count al sd hi
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hpl, hp⟩, hm⟩ := h
      split at hm
      · rename_i l' x' hx
        unfold addsB at hm
        split at hm
        · rename_i k' hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          refine ⟨fr, st, s, t, cw, count, al, sd, x', l', reachL_of_cfgAt hc, hi,
            opdPlain_of_plainB hpl, fun hq => ?_, hx, k', hk, hm.1, hm.2⟩
          subst hq
          simpa using hp
        · cases hm
      · cases hm
    · cases h
  · cases h

/-- **Instance**: on `align_layout.ll` (`@main(i32 %argc, ptr %argv)`, `alloca i8`), the `"todo"`
set-up and 1 machine step reach `@main`'s frame at the `alloca`. With the placement answer `2^20`
(admissible and below `argvLow`, so `PlaceAt`), `newLow_machineT_alloca` gives `NewLow` across the
step, and the step does add a block of positive size, so the conclusion is not vacuous. -/
theorem alloca_newLow : ∃ fr st s x' l', ReachL aM 0 (argcArgsL "todo") (oP (2^20))
      (.exec (.fn fr) st, s) ∧
    machineT {} aM (oP (2^20)) (.exec (.fn fr) st, s) = .ret l' (.inl x') ∧
    (∃ k', x'.2.mem.meta? s.mem.blocks.size = some k' ∧ 0 < k'.size) ∧
    NewLow s.mem x'.2.mem := by
  obtain ⟨fr, st, s, t, cw, count, al, sd, x', l', hR, hi, hpl, hpb, hm, k', hk, hpos, -⟩ :=
    instB_sound instB_low
  refine ⟨fr, st, s, x', l', hR, hm, ⟨k', hk, hpos⟩, ?_⟩
  refine newLow_machineT_alloca (x := (.exec (.fn fr) st, s)) rfl hi hpl hm fun n hn _ => ?_
  have hb := hpb rfl
  obtain ⟨l1, s1, he⟩ := hn
  unfold placeB at hb
  simp only at he
  rw [he] at hb
  simpa [PlaceAt] using hb

/-- **Mutation**: at the same reached frame, with the placement answer `argvLow + 2^34` (above
`argvLow`, so not `PlaceAt`), the step adds a 1-byte block that ends above `argvLow`: `NewLow`
fails, so the `PlaceAt` premise (F4's `StrPlace.alloca`) is load-bearing. -/
theorem alloca_not_newLow : ∃ fr st s x' l', ReachL aM 0 (argcArgsL "todo")
      (oP (argvLow + 2^34)) (.exec (.fn fr) st, s) ∧
    machineT {} aM (oP (argvLow + 2^34)) (.exec (.fn fr) st, s) = .ret l' (.inl x') ∧
    ¬ NewLow s.mem x'.2.mem := by
  obtain ⟨fr, st, s, -, -, -, -, -, x', l', hR, -, -, -, hm, k', hk, hpos, hhi⟩ :=
    instB_sound instB_high
  refine ⟨fr, st, s, x', l', hR, hm, fun hN => ?_⟩
  have := hN _ k' (Nat.le_refl _) hk hpos
  simp only [decide_eq_true_eq] at hhi
  omega

end Equiv.Whole.ArgvStrLowNewAllocaExamples
