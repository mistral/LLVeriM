import Equiv.Whole.ArgvStrAvoidKeep
import Equiv.Whole.ArgvStrSimExamples

/-!
# Rule 6 for `ArgvStrAvoidKeep`

The runs are evaluated in the kernel (`decide +kernel`) at `ArgvStrSimExamples.oM`, which has
`oracleOf6`'s shape at `mainargs.ll` (`argv`'s answers `argvLow`, `argvLow + 2^33`).

**Instances**
* `start_mainargs`: on `mainargs.ll` (`MemPtrsEntryF6Examples.inF6_mainargs`), the set-up
  `mainSetupG mainargsM 0 (argcArgsL "todo")` returns at `sM` with the three `_start` conclusions at
  `sb = s1M.mem.blocks.size = 3`: `sb + 1 < 5`, `StrAddrs 3 sM.addrs` and `StrStack 3 sM.mem`.
  These are evaluated, not derived from the `_start` lemmas: their `AvCtx` premise includes
  `StrLockV` at every reached configuration, which is not proved for `mainargs.ll` yet.
* `step_mainargs`: the first machine step from `(.call c rootStack, sM)` (the call of `@main`)
  continues, and `size_step` and `strStack_step` carry the bound and `StrStack 3` across it.
* `addrs_mainargs`: across the same step, `addrs_step` (the substance of `strAddrs_step`, at
  `DeclsBuiltin mainargsM`: no declarations) keeps the address table, so `StrAddrs 3` holds at `x1M`.
* `alloca_step`: on `align_layout0.ll` (`%p = alloca i32` in `@main(i32, ptr)`), the step after
  the call is the `alloca`. It pushes the fresh block 5 into `@main`'s frame, and `strStack_step`
  gives `StrStack 3` there with a frame that owns a block, so the conclusion is not vacuous.

**Mutations**
* `not_strStack_alloca_sb4`: at the wrong string block `sb = 4` (`argvBlks 4 = [4, 5]`), `StrStack`
  holds before the `alloca` and fails after it, and `strStack_step`'s `hb` (`4 + 1 < 5`) fails. The
  bound premise is what excludes this.
* `not_strAddrs_sb0`: at `sb = 0`, `StrAddrs` fails at `mainargs.ll`'s set-up state (`@main`'s
  function pointer is block 1 ∈ `argvBlks 0`). `strAddrs_start` needs `sb = s1.mem.blocks.size`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAvoidKeepExamples

open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrSimExamples (oM stOfC s1M size_s1M)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole (mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- `mainargs.ll`'s set-up at `oM`. -/
abbrev setupM : FVM.T Event (Except Outcome CallTarget × St) :=
  (mainSetupG mainargsM 0 (argcArgsL "todo")).run oM St.init

/-- The call target of a returned set-up. -/
def ctOf : FVM.T Event (Except Outcome CallTarget × St) → Option CallTarget
  | .ret _ (.ok c, _) => some c
  | _ => none

/-- The set-up's state. -/
abbrev sM : St := stOfC setupM

/-- The set-up returns (kernel evaluation). -/
theorem setupM_eq : ∃ l c, setupM = .ret l (.ok c, sM) := by
  have h : (match setupM with | .ret _ (.ok _, _) => true | _ => false) = true := by decide +kernel
  revert h
  generalize hs : setupM = t
  rcases t with ⟨l, ⟨r, s⟩⟩ | d
  · cases r with
    | ok c => intro _; refine ⟨l, c, ?_⟩; rw [← hs]; simp only [sM, hs, stOfC]
    | error e => intro h; cases h
  · intro h; cases h

theorem size_sM : sM.mem.blocks.size = 5 := by decide +kernel

theorem strAddrs_sM : StrAddrs 3 sM.addrs := by
  unfold StrAddrs argvBlks; decide +kernel

theorem strStack_sM : StrStack 3 sM.mem := by
  unfold StrStack; decide +kernel

/-- **Instance**: the `_start` conclusions at `mainargs.ll`'s set-up, at `sb = s1M`'s block count. -/
theorem start_mainargs : ∃ l c, setupM = .ret l (.ok c, sM) ∧ s1M.mem.blocks.size = 3 ∧
    3 + 1 < sM.mem.blocks.size ∧ StrAddrs 3 sM.addrs ∧ StrStack 3 sM.mem := by
  obtain ⟨l, c, h⟩ := setupM_eq
  exact ⟨l, c, h, size_s1M, by rw [size_sM]; decide, strAddrs_sM, strStack_sM⟩

/-- One machine step from a configuration, if it continues. -/
def next (m : Module) (x : MCfg) : Option (List Event × MCfg) :=
  match machineT {} m oM x with
  | .ret l (.inl x') => some (l, x')
  | _ => none

theorem next_eq {m : Module} {x : MCfg} {l : List Event} {x' : MCfg}
    (h : next m x = some (l, x')) : machineT {} m oM x = .ret l (.inl x') := by
  unfold next at h
  split at h
  · cases h; assumption
  · cases h

/-- The call of `@main` from `mainargs.ll`'s set-up. -/
def x0M : MCfg := ((ctOf setupM).getD ⟨.fn 0, [], [], {}⟩ |> fun c => .call c rootStack, sM)
/-- The configuration after it. -/
def x1M : MCfg := ((next mainargsM x0M).map (·.2)).getD x0M

theorem next_x0M : next mainargsM x0M = some ([], x1M) := by decide +kernel

/-- **Instance**: the bound and `StrStack 3` across the call of `@main`. -/
theorem step_mainargs : machineT {} mainargsM oM x0M = .ret [] (.inl x1M) ∧
    3 + 1 < x1M.2.mem.blocks.size ∧ StrStack 3 x1M.2.mem ∧ x1M.2.mem.frames ≠ [] := by
  have hm := next_eq next_x0M
  have hb : 3 + 1 < x0M.2.mem.blocks.size := by
    show 3 + 1 < sM.mem.blocks.size
    rw [size_sM]; decide
  refine ⟨hm, Nat.lt_of_lt_of_le hb (size_step hm), strStack_step hm hb strStack_sM, ?_⟩
  decide +kernel

/-- **Instance of `strAddrs_step`'s substance**: `mainargs.ll` has no declarations,
so `DeclsBuiltin` holds and `addrs_step` keeps the whole address table across the call of `@main`;
`StrAddrs 3` follows at `x1M`. -/
theorem addrs_mainargs : x1M.2.addrs = x0M.2.addrs ∧ StrAddrs 3 x1M.2.addrs := by
  have hm := next_eq next_x0M
  have hdb : Equiv.Corr.DeclsBuiltin mainargsM := by
    intro d dc h
    have hs : mainargsM.decls.size = 0 := by decide +kernel
    simp [Array.getElem?_eq_none (by rw [hs]; omega : mainargsM.decls.size ≤ d)] at h
  have he := addrs_step hdb hm
  refine ⟨he, ?_⟩
  rw [he]; exact strAddrs_sM

/-- `align_layout0.ll`: `@main(i32 %argc, ptr %argv)` with `%p = alloca i32, align 4`, a store, a
load and `ret`. -/
def alM : LLVM2Lean.IR.Module := ll_file% "fixtures/memory-layout/align_layout0.ll"

abbrev setupA : FVM.T Event (Except Outcome CallTarget × St) :=
  (mainSetupG alM 0 (argcArgsL "todo")).run oM St.init
abbrev sA : St := stOfC setupA
def a0 : MCfg := ((ctOf setupA).getD ⟨.fn 0, [], [], {}⟩ |> fun c => .call c rootStack, sA)
def a1 : MCfg := ((next alM a0).map (·.2)).getD a0
def a2 : MCfg := ((next alM a1).map (·.2)).getD a1

theorem next_a0 : next alM a0 = some ([], a1) := by decide +kernel
theorem next_a1 : next alM a1 = some ([], a2) := by decide +kernel
theorem size_a1 : a1.2.mem.blocks.size = 5 := by decide +kernel
theorem frames_a2 : a2.2.mem.frames.map (·.blks) = [[5]] := by decide +kernel
theorem strStack_a1 : StrStack 3 a1.2.mem := by unfold StrStack; decide +kernel

/-- **Instance**: the `alloca` step pushes block 5 into `@main`'s frame, and `strStack_step` keeps
`StrStack 3`. -/
theorem alloca_step : machineT {} alM oM a1 = .ret [] (.inl a2) ∧
    a2.2.mem.frames.map (·.blks) = [[5]] ∧ StrStack 3 a2.2.mem := by
  have hm := next_eq next_a1
  exact ⟨hm, frames_a2, strStack_step hm (by rw [size_a1]; decide) strStack_a1⟩

/-- **Mutation**: at `sb = 4` the `alloca`'s block 5 is `sb + 1`. `StrStack 4` holds before the
step and fails after it; `strStack_step`'s bound premise `4 + 1 < 5` is false. -/
theorem not_strStack_alloca_sb4 : StrStack 4 a1.2.mem ∧ ¬ StrStack 4 a2.2.mem ∧
    ¬ 4 + 1 < a1.2.mem.blocks.size := by
  refine ⟨by unfold StrStack; decide +kernel, by unfold StrStack; decide +kernel, ?_⟩
  rw [size_a1]; decide

/-- **Mutation**: at `sb = 0`, `StrAddrs` fails at `mainargs.ll`'s set-up state. -/
theorem not_strAddrs_sb0 : ¬ StrAddrs 0 sM.addrs := by
  unfold StrAddrs argvBlks; decide +kernel

end Equiv.Whole.ArgvStrAvoidKeepExamples
