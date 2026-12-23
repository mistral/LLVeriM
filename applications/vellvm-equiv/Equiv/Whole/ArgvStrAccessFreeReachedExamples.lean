import Equiv.Whole.ArgvStrAccessFree
import Equiv.Whole.MemF6InitF6Ext6ArgcExamples

/-!
# `AccessFreeStmt` and `MemStrHyp`: a reached `.mem` instance (rule 6)

`mainargs.ll` (`ret i32 %argc`) has no `.mem` step: its only instruction is a `ret`. So the
reached instance is on `argc_ptrinit.ll` (`MemF6InitF6Ext6ArgcExamples.PC`/`mC`: `@g = global i32
7`, `@p = global ptr @g`, `i32 @main(i32 %argc, ptr %argv)` loads `@g` and returns `@g + argc`),
which is in F6 (`inF6_PC`) and in `CorrP` (`corrP_PC`).

`oC` has `oracleOf6`'s shape at `mC`: `initModule`'s `initTicks mC = 4` answers `0`, then
`argv`'s two at `argvLow` and `argvLow + 2^33` (as `ArgvStrSimExamples.oM` at `mainargs.ll`).
`oracleOf6` itself is noncomputable (it chooses Vellvm's entry), so the kernel runs `oC`.

* **Instance** `memStrHyp_reached_ptrinit`: one machine step after the `"todo"` set-up,
  `@main`'s frame at pc 0 (the `load i32, ptr @g`) is `ReachL`-reached, of kind `.mem`, on the fast
  path (`accessFree`: `AccessFreeStmt`'s conclusion), and both `MemStrHyp` fields hold there at
  `sb = ` the `initModule` block count: the load's address is `@g`'s live block, not `sb`.
* **Mutations** (where the fast path is lost; each is evaluated or cited):
  * a tagged state is off the fast path (`Equiv.Ops.AccessFreeF4Examples.tagged_not_free`);
  * a constant `getelementptr inrange` operand sets `tagged` (`ArgvStrAccessFreeInst`'s
    `not_keepsFree_exec_inrange`, `ArgvStrAccessFreeTermExamples.not_keepsFree_brRun_inr`);
  * a `memory(read)` declaration leaves the fast path (`Equiv.Ops.AccessFreeF4Frames.he_of_meet_read`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAccessFreeReachedExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.MemF6InitF6Ext6ArgcExamples (PC mC inF6_PC corrP_PC)

/-- `initModule mC` takes `initTicks mC` answers. -/
theorem initTicks_mC : Equiv.Whole.F6OracleTick.initTicks mC = 4 := by decide +kernel

/-- `oracleOf6`'s shape at `argc_ptrinit.ll`: `initModule`'s four answers `0`, then `argv`'s two. -/
def oC : Orc :=
  ⟨fun n => if n = 4 then Equiv.Whole.F6.argvLow else if n = 5 then Equiv.Whole.F6.argvLow + 2 ^ 33
    else 0, fun _ => 0⟩

/-- `n` machine steps from `x`, while they continue. -/
def stepsL (m : Module) (o : Orc) : Nat → MCfg → Option MCfg
  | 0, x => some x
  | n + 1, x => match machineT {} m o x with
    | .ret _ (.inl x') => stepsL m o n x'
    | _ => none

theorem reachL_stepsL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} :
    ∀ (n : Nat) {x y : MCfg}, ReachL m f args o x → stepsL m o n x = some y → ReachL m f args o y
  | 0, _, _, hx, h => by cases h; exact hx
  | n + 1, x, _, hx, h => by
    unfold stepsL at h
    split at h
    · rename_i l x' hs
      exact reachL_stepsL n (ReachL.step hx hs) h
    · cases h

/-- The access operand's value at a frame: a pointer with provenance into an alive block other
than `sb`. -/
def accAliveB (o : Orc) (s : St) (ρ : Env) (sb : BlockId) (op : Opd) : Bool :=
  match (letI : Who := Who.main; (Opd.eval ρ op : M Val)).run o s with
  | .ret _ (.ok (.ptr (.val r)), _) =>
    decide (r.blk ≠ sb) && match s.mem.meta? r.blk with
      | some k => decide (k.live = .alive)
      | none => false
  | _ => false

/-- The decidable form of `reached`: `initModule` returns with `sb` blocks; the `"todo"` set-up
returns; one machine step reaches `@main`'s frame at a `.mem` instruction, on the fast path, whose
access operands all evaluate into an alive block other than `sb`. Evaluated by the kernel. -/
def reachedB : Bool :=
  match (letI : Who := Who.main; (IR.initModule mC : M Unit)).run oC St.init with
  | .ret _ (.ok (), s1) =>
    match (mainSetupG mC 0 (argcArgsL "todo")).run oC St.init with
    | .ret _ (.ok c, s0) =>
      match stepsL mC oC 1 (.call c rootStack, s0) with
      | some (.exec (.fn fr) st, s) =>
        decide (strKind mC (.exec (.fn fr) st) = .mem) && s.accessFree &&
          match headInst mC fr with
          | some i => decide (accOpds i ≠ []) &&
              (accOpds i).all (accAliveB oC s fr.env s1.mem.blocks.size)
          | none => false
      | _ => false
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem reachedB_eq : reachedB = true := by decide +kernel

/-- An evaluated access operand into an alive block other than `sb` meets `MemStrHyp.acc`. -/
theorem acc_of_accAliveB {o : Orc} {s : St} {ρ : Env} {sb : BlockId} {op : Opd}
    (h : accAliveB o s ρ sb op = true) (v : Val) (hv : OpdVal o s ρ op v) :
    (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb s.mem r.blk) ∨ v = .ptr .poison := by
  obtain ⟨l, s', hrun⟩ := hv
  unfold accAliveB at h
  rw [hrun] at h
  match v, h with
  | .ptr (.val r), h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hne, hk⟩ := h
    refine .inl ⟨r, rfl, hne, fun k _ hk' _ hd => ?_⟩
    rw [hk'] at hk
    simp only [decide_eq_true_eq] at hk
    rw [hk] at hd
    cases hd

/-- **Instance**: on `argc_ptrinit.ll` (in F6, in `CorrP`), at `oracleOf6`'s shape `oC`, a reached
`.mem` configuration of the `"todo"` run is on the fast path (`AccessFreeStmt`'s conclusion) and
satisfies `MemStrHyp` at `sb` = `initModule`'s block count. -/
theorem memStrHyp_reached_ptrinit : Equiv.Fragment.InF6 PC ∧ Equiv.Corr.CorrP PC mC ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mC : M Unit)).run oC St.init = .ret l (.ok (), s1) ∧
      ReachL mC 0 (argcArgsL "todo") oC x ∧ strKind mC x.1 = .mem ∧ x.2.accessFree = true ∧
      MemStrHyp mC s1.mem.blocks.size oC x := by
  refine ⟨inF6_PC, corrP_PC, ?_⟩
  have h := reachedB_eq
  unfold reachedB at h
  split at h
  · rename_i l1 s1 hi
    split at h
    · rename_i l0 c s0 hs
      split at h
      · rename_i fr st s h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hk, hf⟩, h⟩ := h
        refine ⟨l1, s1, _, hi, reachL_stepsL 1 (ReachL.start hs) h1, hk, hf, ⟨?_, hf⟩⟩
        intro fr' st' i hx hi' op hop v hv
        cases hx
        rw [hi'] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        exact acc_of_accAliveB (h.2 op hop) v hv
      · simp at h
    · simp at h
  · simp at h

end Equiv.Whole.ArgvStrAccessFreeReachedExamples
