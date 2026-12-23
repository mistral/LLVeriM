import Equiv.Whole.ArgvStrLowNewMalloc
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples

/-!
# Rule 6 for F5 (c)'s `malloc` arm

`NewLowMallocStmt` needs `StrCtx`, whose `fn.ty` is `[i32, ptr] → i32`. heap_gap.ll's `@main()`
takes no arguments, so the reached instance is on `malloc_2p16.ll`
(`@main(i32 %argc, ptr %argv)`, `call ptr @malloc(i64 65536)`), at a concrete oracle `oP c` with
`oracleOf6`'s `argv` answers (`argvLow`, `argvLow + 2^33` at ticks 2 and 3) and the placement answer
`c` at tick 6 (`malloc`'s success read is at tick 5 and answers `0`, not `1`). Every run is evaluated
in the kernel (`decide +kernel`).

* **Instance** (`malloc_newLow`): the `"todo"` set-up and 3 machine steps reach `malloc`'s acting
  environment frame (`ReachL`, not started, declaration `malloc` with `builtin? = some .malloc` and
  empty parameter attributes). At `c = 2^20` the answer is `PlaceAt` (checked), and
  `newLow_machineT_malloc`, the step-level body of `newLowMalloc`, gives `NewLow` across the step.
  The step adds a block of positive size (`65536`), so `NewLow` is not vacuous there.
* **Mutation** (`malloc_not_newLow`): at the same reached frame with `c = argvLow + 2^34`, the step
  adds a `65536`-byte block that ends above `argvLow`, so `NewLow` fails. The placement premise
  (`StrLockV.place.malloc`) is load-bearing.

**Premises.** The instance discharges every premise of `newLow_machineT_malloc`, which quantifies
over the oracle: the frame is `.exec (.env e) st` (`rfl`), `e.exit = none`, the declaration is in
`mallocM.decls` with `builtin? = some .malloc` and empty parameter attributes, the `machineT` step
is the computed one, and the placement premise holds at `oP (2^20)` (`placeB`). It is **not** an
instance of `NewLowMallocStmt` itself, which fixes the oracle to `oracleOf6 p m "todo"` and needs
`StrCtx` (in Lean, `InF6`/`CorrP`/`RunHypF6` of a Vellvm program) and `StrLockV`. `oP` is not
`oracleOf6`: it answers `0` for `initModule`'s reads.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrLowNewMallocExamples
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)

/-- `malloc_2p16.ll`, LLVM2Lean's front end. -/
def mallocM : Module := ll_file% "fixtures/memory-layout/malloc_2p16.ll"

/-- `oracleOf6`'s `argv` answers at ticks 2 and 3, and the placement answer `c` at tick 6. -/
def oP (c : Nat) : Orc :=
  ⟨fun n => if n = 2 then argvLow else if n = 3 then argvLow + 2^33 else if n = 6 then c else 0,
    fun _ => 0⟩

/-- The configuration `n` machine steps after the `"todo"` set-up. -/
def cfgAt (o : Orc) (n : Nat) : Option MCfg :=
  match (mainSetupG mallocM 0 (argcArgsL "todo")).run o St.init with
  | .ret _ (.ok c, s0) => stepsL mallocM o n (.call c rootStack, s0)
  | _ => none

theorem reachL_of_cfgAt {o : Orc} {n : Nat} {x : MCfg} (h : cfgAt o n = some x) :
    ReachL mallocM 0 (argcArgsL "todo") o x := by
  unfold cfgAt at h
  split at h
  · rename_i l c s0 hs
    exact reachL_stepsL n (ReachL.start hs) h
  · cases h

/-- `PlaceAt` at the frame's state for a `malloc` argument, as a `Bool`. -/
def placeB (o : Orc) (s : St) : Val → Bool
  | .int 64 (.val kb) => decide (Layout.Admissible Mem.layout s.mem.occupied kb.toNat 16
      (o.int (HasTicks.tick s .int + 1)) ∧ o.int (HasTicks.tick s .int + 1) + kb.toNat < argvLow)
  | _ => true

/-- An acting, not started `malloc` frame with empty parameter attributes. -/
def frameB (e : EnvFrame) : Bool :=
  e.exit.isNone && !e.started &&
  match mallocM.decls[e.decl]? with
  | some dc => dc.name == "malloc" && dc.builtin? == some .malloc && dc.paramAttrs.all (· == {})
  | none => false

/-- The step adds a block of positive size whose end satisfies `ok`. -/
def addsB (s s' : St) (ok : Nat → Bool) : Bool :=
  match s'.mem.meta? s.mem.blocks.size with
  | some k => decide (0 < k.size) && ok (k.addr.toNat + k.size)
  | none => false

/-- The decidable form of the instance and of the mutation. -/
def instB (o : Orc) (ok : Nat → Bool) (place : Bool) : Bool :=
  match cfgAt o 3 with
  | some (.exec (.env e) st, s) =>
    frameB e && (!place || e.args.head?.all (placeB o s)) &&
    match machineT {} mallocM o (.exec (.env e) st, s) with
    | .ret _ (.inl x') => addsB s x'.2 ok
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem instB_low : instB (oP (2^20)) (· ≤ argvLow) true = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem instB_high : instB (oP (argvLow + 2^34)) (argvLow < ·) false = true := by decide +kernel

theorem instB_sound {o : Orc} {ok : Nat → Bool} {place : Bool} (h : instB o ok place = true) :
    ∃ e st s dc x' l', ReachL mallocM 0 (argcArgsL "todo") o (.exec (.env e) st, s) ∧
      e.exit = none ∧ e.started = false ∧ mallocM.decls[e.decl]? = some dc ∧ dc.name = "malloc" ∧
      dc.builtin? = some .malloc ∧ (∀ a ∈ dc.paramAttrs, a = {}) ∧
      (place = true → ∀ v, e.args.head? = some v → placeB o s v = true) ∧
      machineT {} mallocM o (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      ∃ k', x'.2.mem.meta? s.mem.blocks.size = some k' ∧ 0 < k'.size ∧
        ok (k'.addr.toNat + k'.size) = true := by
  unfold instB at h
  split at h
  · rename_i e st s hc
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hf, hp⟩, hm⟩ := h
    unfold frameB at hf
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hf
    obtain ⟨⟨hex, hst⟩, hdc⟩ := hf
    split at hdc
    · rename_i dc hd
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdc
      obtain ⟨⟨hn, hb⟩, hpa⟩ := hdc
      split at hm
      · rename_i l' x' hx
        unfold addsB at hm
        split at hm
        · rename_i k' hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          refine ⟨e, st, s, dc, x', l', reachL_of_cfgAt hc, hex, hst, hd, hn, hb,
            fun a ha => by simpa using hpa a ha, fun hpl v hv => ?_, hx, k', hk, hm.1, hm.2⟩
          subst hpl
          simp only [Bool.not_true, Bool.false_or, Option.all_eq_true] at hp
          exact hp v hv
        · cases hm
      · cases hm
    · cases hdc
  · cases h

/-- **Instance**: on `malloc_2p16.ll` (`@main(i32 %argc, ptr %argv)`, `malloc(i64 65536)`), the
`"todo"` set-up and 3 machine steps reach `malloc`'s acting environment frame. With the placement
answer `2^20` (admissible and below `argvLow`, so `PlaceAt`), `newLow_machineT_malloc` gives
`NewLow` across the step, and the step does add a block of positive size (`65536` bytes), so the
conclusion is not vacuous. -/
theorem malloc_newLow : ∃ e st s x' l', ReachL mallocM 0 (argcArgsL "todo") (oP (2^20))
      (.exec (.env e) st, s) ∧
    machineT {} mallocM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
    (∃ k', x'.2.mem.meta? s.mem.blocks.size = some k' ∧ 0 < k'.size) ∧
    NewLow s.mem x'.2.mem := by
  obtain ⟨e, st, s, dc, x', l', hR, hex, -, hd, -, hb, hpa, hpl, hm, k', hk, hpos, -⟩ :=
    instB_sound instB_low
  refine ⟨e, st, s, x', l', hR, hm, ⟨k', hk, hpos⟩, ?_⟩
  refine newLow_machineT_malloc (x := (.exec (.env e) st, s)) rfl hex hd hb hpa hm
    fun _ kb hkb _ _ => ?_
  have := hpl rfl _ hkb
  simp only [placeB, decide_eq_true_eq] at this
  exact this

/-- **Mutation**: at the same reached frame, with the placement answer `argvLow + 2^34` (above
`argvLow`, so not `PlaceAt`), the step adds a `65536`-byte block that ends above `argvLow`: `NewLow`
fails, so the `PlaceAt` premise (F4's `StrPlace.malloc`) is load-bearing. -/
theorem malloc_not_newLow : ∃ e st s x' l', ReachL mallocM 0 (argcArgsL "todo")
      (oP (argvLow + 2^34)) (.exec (.env e) st, s) ∧
    machineT {} mallocM (oP (argvLow + 2^34)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
    ¬ NewLow s.mem x'.2.mem := by
  obtain ⟨e, st, s, -, x', l', hR, -, -, -, -, -, -, -, hm, k', hk, hpos, hhi⟩ :=
    instB_sound instB_high
  refine ⟨e, st, s, x', l', hR, hm, fun hN => ?_⟩
  have := hN _ k' (Nat.le_refl _) hk hpos
  simp only [decide_eq_true_eq] at hhi
  omega

end Equiv.Whole.ArgvStrLowNewMallocExamples
