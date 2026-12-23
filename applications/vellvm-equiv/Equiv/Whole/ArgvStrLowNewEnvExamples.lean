import Equiv.Whole.ArgvStrLowNewEnv
import Equiv.Whole.ArgvStrLowNewMallocExamples

/-!
# Rule 6 for the environment class of F5 (c)'s rest arm

The module is `docs/hypotheses/argc-drop-lownew-env/free_putchar.ll`
(`@main(i32 %argc, ptr %argv)`: `malloc(16)`, `free`, `putchar(65)`, `ret 0`). The oracle is
`ArgvStrLowNewMallocExamples.oP (2^20)` (`oracleOf6`'s `argv` answers, placement answer `2^20`).
Every run is evaluated in the kernel (`decide +kernel`). The run reaches
four environment frames: step 3 is the acting `malloc` frame, step 7 `free`, step 11 `putchar`,
and step 15 is `malloc`'s declaration again, this time as the exit-processing frame
(`e.exit = some _`) of `main`'s return.

* **Instances** (`free_size`, `putchar_size`, `exit_size`): at each of the three frames that are
  not an acting `malloc`, `size_machineT_env_rest` gives `blocks.size` unchanged across the step.
  Every premise is discharged: `DeclsBuiltin fM` (`declsBuiltin_fM`), the frame shape (`rfl`), the
  `¬ acting malloc` premise, and the computed `machineT` step. The three instances cover
  `free`, `putchar` and exit processing.
* **Mutation** (`malloc_size_grows`): at the reached acting `malloc` frame (step 3), the step
  takes `blocks.size` from 8 to 9. So the `¬ (e.exit = none ∧ name = "malloc")` premise is
  load-bearing: without it the conclusion fails at a reached frame.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrLowNewEnvExamples
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrLowNewMallocExamples (oP)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)

/-- `free_putchar.ll`, LLVM2Lean's front end. -/
def fM : Module := ll_file% "docs/hypotheses/argc-drop-lownew-env/free_putchar.ll"

/-- The configuration `n` machine steps after the `"todo"` set-up. -/
def cfgAt (o : Orc) (n : Nat) : Option MCfg :=
  match (mainSetupG fM 0 (argcArgsL "todo")).run o St.init with
  | .ret _ (.ok c, s0) => stepsL fM o n (.call c rootStack, s0)
  | _ => none

theorem reachL_of_cfgAt {o : Orc} {n : Nat} {x : MCfg} (h : cfgAt o n = some x) :
    ReachL fM 0 (argcArgsL "todo") o x := by
  unfold cfgAt at h
  split at h
  · rename_i l c s0 hs
    exact reachL_stepsL n (ReachL.start hs) h
  · cases h

/-- `fM`'s declarations are F4's built-ins (`malloc`, `free`, `putchar`). -/
theorem declsBuiltin_fM : Equiv.Corr.DeclsBuiltin fM := by
  intro d dc h
  have hs : fM.decls.size = 3 := by decide +kernel
  have hb : ∀ d < 3, ∃ f, (fM.decls[d]?.map (·.builtin?)) = some (some f) ∧
      (f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar) := by
    intro d hd
    match d, hd with
    | 0, _ => exact ⟨.malloc, by decide +kernel, by simp⟩
    | 1, _ => exact ⟨.free, by decide +kernel, by simp⟩
    | 2, _ => exact ⟨.putchar, by decide +kernel, by simp⟩
  have hd : d < 3 := by
    rcases Nat.lt_or_ge d 3 with hd | hd
    · exact hd
    · rw [Array.getElem?_eq_none (by omega)] at h; cases h
  obtain ⟨f, hf, hf'⟩ := hb d hd
  rw [h] at hf
  exact ⟨f, by simpa using hf, hf'⟩

theorem anyName {o : Option Decl} {n : String} (h : o.any (·.name == n) = true) :
    ∃ dc, o = some dc ∧ dc.name = n := by
  cases o <;> simp_all

/-- An acting `malloc` frame, as a `Bool`. -/
def actMallocB (e : EnvFrame) : Bool :=
  e.exit.isNone && (fM.decls[e.decl]?.any (·.name == "malloc"))

/-- The decidable form: `n` steps reach an environment frame satisfying `sel`, whose step
succeeds, takes the block count to `sz'`, and is (`act = true`) or is not an acting `malloc`. -/
def envB (n : Nat) (sel : EnvFrame → Bool) (act : Bool) (sz' : Nat → Bool) : Bool :=
  match cfgAt (oP (2^20)) n with
  | some (.exec (.env e) st, s) =>
    sel e && actMallocB e == act &&
    match machineT {} fM (oP (2^20)) (.exec (.env e) st, s) with
    | .ret _ (.inl x') => sz' s.mem.blocks.size && decide (x'.2.mem.blocks.size ≠ s.mem.blocks.size) == act
    | _ => false
  | _ => false

theorem envB_sound {n : Nat} {sel : EnvFrame → Bool} {act : Bool} {sz' : Nat → Bool}
    (h : envB n sel act sz' = true) :
    ∃ e st s x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) (.exec (.env e) st, s) ∧
      sel e = true ∧
      ((e.exit = none ∧ ∃ dc, fM.decls[e.decl]? = some dc ∧ dc.name = "malloc") ↔ act = true) ∧
      machineT {} fM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      sz' s.mem.blocks.size = true ∧
      (x'.2.mem.blocks.size ≠ s.mem.blocks.size ↔ act = true) := by
  unfold envB at h
  split at h
  · rename_i e st s hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, ha⟩, hm⟩ := h
    split at hm
    · rename_i l' x' hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨hz, hd⟩ := hm
      refine ⟨e, st, s, x', l', reachL_of_cfgAt hc, hs, ?_, hx, hz, ?_⟩
      · rw [← ha]
        unfold actMallocB
        cases fM.decls[e.decl]? <;> simp [Option.isNone_iff_eq_none]
      · rw [← hd]; simp
    · cases hm
  · cases h

set_option maxRecDepth 100000 in
theorem envB_free : envB 7
    (fun e => e.exit.isNone && fM.decls[e.decl]?.any (·.name == "free")) false (· = 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem envB_putchar : envB 11
    (fun e => e.exit.isNone && fM.decls[e.decl]?.any (·.name == "putchar")) false (· = 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem envB_exit : envB 15 (fun e => e.exit.isSome) false (· = 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem envB_malloc : envB 3 (fun _ => true) true (· = 8) = true := by
  decide +kernel

/-- The instance pattern: a reached environment frame that is not an acting `malloc`, with a
successful step, keeps the block count by `size_machineT_env_rest`. -/
theorem size_of_envB {n : Nat} {sel : EnvFrame → Bool} {sz' : Nat → Bool}
    (h : envB n sel false sz' = true) :
    ∃ e st s x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) (.exec (.env e) st, s) ∧
      sel e = true ∧ sz' s.mem.blocks.size = true ∧
      machineT {} fM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      x'.2.mem.blocks.size = s.mem.blocks.size := by
  obtain ⟨e, st, s, x', l', hR, hs, ha, hm, hz, -⟩ := envB_sound h
  refine ⟨e, st, s, x', l', hR, hs, hz, hm, ?_⟩
  exact size_machineT_env_rest (x := (.exec (.env e) st, s)) declsBuiltin_fM rfl
    (fun h => Bool.false_ne_true (ha.1 h)) hm

/-- **Instance (`free`)**: the reached `free` frame (9 blocks) keeps the block count. -/
theorem free_size :
    ∃ e st s x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) (.exec (.env e) st, s) ∧
      (e.exit = none ∧ ∃ dc, fM.decls[e.decl]? = some dc ∧ dc.name = "free") ∧ s.mem.blocks.size = 9 ∧
      machineT {} fM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      x'.2.mem.blocks.size = s.mem.blocks.size := by
  obtain ⟨e, st, s, x', l', hR, hs, hz, hm, hk⟩ := size_of_envB envB_free
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
  exact ⟨e, st, s, x', l', hR, ⟨hs.1, anyName hs.2⟩, by simpa using hz, hm, hk⟩

/-- **Instance (`putchar`)**: the reached `putchar` frame (9 blocks) keeps the block count. -/
theorem putchar_size :
    ∃ e st s x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) (.exec (.env e) st, s) ∧
      (e.exit = none ∧ ∃ dc, fM.decls[e.decl]? = some dc ∧ dc.name = "putchar") ∧ s.mem.blocks.size = 9 ∧
      machineT {} fM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      x'.2.mem.blocks.size = s.mem.blocks.size := by
  obtain ⟨e, st, s, x', l', hR, hs, hz, hm, hk⟩ := size_of_envB envB_putchar
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hs
  exact ⟨e, st, s, x', l', hR, ⟨hs.1, anyName hs.2⟩, by simpa using hz, hm, hk⟩

/-- **Instance (exit processing)**: the reached exit-processing frame (`e.exit = some _`, 9 blocks)
keeps the block count. -/
theorem exit_size :
    ∃ e st s x' l', ReachL fM 0 (argcArgsL "todo") (oP (2^20)) (.exec (.env e) st, s) ∧
      e.exit.isSome ∧ s.mem.blocks.size = 9 ∧
      machineT {} fM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      x'.2.mem.blocks.size = s.mem.blocks.size := by
  obtain ⟨e, st, s, x', l', hR, hs, hz, hm, hk⟩ := size_of_envB envB_exit
  exact ⟨e, st, s, x', l', hR, by simpa using hs, by simpa using hz, hm, hk⟩

/-- **Mutation**: at the reached acting `malloc` frame (8 blocks), the step changes the block
count, so the premise `¬ (e.exit = none ∧ name = "malloc")` of `size_machineT_env_rest` cannot be
dropped. -/
theorem malloc_size_grows : ∃ e st s x' l',
    ReachL fM 0 (argcArgsL "todo") (oP (2^20)) (.exec (.env e) st, s) ∧
    (e.exit = none ∧ ∃ dc, fM.decls[e.decl]? = some dc ∧ dc.name = "malloc") ∧
    machineT {} fM (oP (2^20)) (.exec (.env e) st, s) = .ret l' (.inl x') ∧
    x'.2.mem.blocks.size ≠ s.mem.blocks.size := by
  obtain ⟨e, st, s, x', l', hR, -, ha, hm, -, hd⟩ := envB_sound envB_malloc
  exact ⟨e, st, s, x', l', hR, ha.2 rfl, hm, hd.2 rfl⟩

end Equiv.Whole.ArgvStrLowNewEnvExamples
