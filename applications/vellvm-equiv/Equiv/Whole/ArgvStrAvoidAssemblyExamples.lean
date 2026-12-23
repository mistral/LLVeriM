import Equiv.Whole.ArgvStrAvoidAssembly
import Equiv.Whole.ArgvStrAvoidStartExamples
import Equiv.Whole.ArgvStrLockExamples

/-!
# Rule 6 for the assembled L side

`strLinkL_of_open` (`ArgvStrAvoidAssembly`) concludes `StrLockL m s1.mem.blocks.size x` at every
`ReachL` configuration `x` of the `"todo"` run, through the induction invariant `StrAvAt`
(`strAvAt_reach`). This file checks both, the invariant and the conclusion, on whole real runs, and
shows that they fail where the fragment's restrictions are broken.

**Instances** (kernel evaluation over a closed list of the run's configurations, as
`ArgvStrLockExamples.onRun_of`):
* `avAt_mainargs`: on `mainargs.ll` (`InF6`, `CorrP`, `RunHypF6` proved elsewhere), at
  `ArgvStrSimExamples.oM` and `sb = 3`, `StrAvAt` and `StrLockL` hold at every `ReachL`
  configuration. The start configuration is `startAvAt_mainargs`'s `x0M`.
* `avAt_store`: on `argc_store.ll` (`store i32 %argc, ptr @g`, then a load and `ret`), at
  `LockEx.oG` and `sb = 4`, the same, across a `store` (`storeCase`'s arm), a `load` and a `ret`.
  `avAt_store_step` names the store step: the reached configuration at the `store`, its successor,
  `StrAvAt` at both, and the memory written.

**Mutations**
* `not_strRegs_argvload`: on `argc_argvstore.ll` (outside F6: it loads `argv[0]`), the run reaches
  a configuration where register `%s` (level 2 of `@main`, not the `argv` level) holds a pointer into
  the string block. F1 (`StrRegs`) fails there, so `StrAvAt` and `StrLockL` fail at a reached
  configuration. F6's `argvUnusedD`, which `storeRel_of`/`termRel_of` read, is what excludes this.
* `not_avAt_mainargs_sb4`: on `mainargs.ll`'s run, at `sb = 4` the invariant fails at a reached
  configuration (the bound), so the string block must be `initModule`'s block count.

**Stand-in oracles.** `oM` and `oG` have `oracleOf6`'s shape (`initModule`'s answers, then `argvLow`
and `argvLow + 2^33`) but are not `oracleOf6 p m "todo"`, which is not computable. So these are
instances of the conclusion and of the invariant on real runs, not of `AvCtx` itself; `AvCtx`'s
open parts are listed in `startAvAt_mainargs`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAvoidAssemblyExamples

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ExamplesRunF1 (mainargsM)
open Equiv.Whole.ArgvStrSimExamples (oM)

/-! ## `StrAvAt` as a check -/

/-- `StrAvAt` as a check (`vec`/`agg` values are not checked: `valOffB`). -/
def avB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  decide (sb + 1 < x.2.mem.blocks.size) && regsB m sb x && memB sb x.2.mem &&
    decide (StrAddrs sb x.2.addrs) && decide (StrStack sb x.2.mem)

theorem strAvAt_of {m : Module} {sb : BlockId} {x : MCfg} (h : avB m sb x = true) :
    StrAvAt m sb x := by
  unfold avB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, strRegs_of h2, strMem_of h3, h4, h5⟩

/-- The run at `"todo"` in at most `fuel` steps is closed under steps, and `StrAvAt` and
`StrLockL` hold at each of its configurations. -/
def runAvB (m : Module) (o : Orc) (sb : BlockId) (fuel : Nat) : Bool :=
  match start? m "todo" o with
  | some x0 => closedB m o (trace m o fuel x0) &&
      (trace m o fuel x0).all fun x => avB m sb x && lockLB m sb x
  | none => false

theorem runAv_of {m : Module} {o : Orc} {sb : BlockId} {fuel : Nat}
    (h : runAvB m o sb fuel = true) :
    ∀ x, ReachL m 0 (argcArgsL "todo") o x → StrAvAt m sb x ∧ StrLockL m sb x := by
  unfold runAvB at h
  split at h
  · rename_i x0 h0
    simp only [Bool.and_eq_true] at h
    intro x hx
    have hm := List.all_eq_true.mp h.2 x (reach_mem h0 (mem_trace fuel x0) h.1 x hx)
    simp only [Bool.and_eq_true] at hm
    exact ⟨strAvAt_of hm.1, strLockL_of hm.2⟩
  · cases h

/-! ## Instances -/

/-- **Instance on `mainargs.ll`**: the invariant and the conclusion at every reached configuration
of the `"todo"` run, at `sb = 3` (`s1M.mem.blocks.size`). -/
theorem avAt_mainargs :
    ∀ x, ReachL mainargsM 0 (argcArgsL "todo") oM x → StrAvAt mainargsM 3 x ∧ StrLockL mainargsM 3 x :=
  runAv_of (fuel := 20) (by decide +kernel)

/-- **Instance on `argc_store.ll`**: the invariant and the conclusion at every reached configuration
of the `"todo"` run, at `sb = 4` (`s1G.mem.blocks.size`, `LockEx.sb_gM`). -/
theorem avAt_store :
    ∀ x, ReachL gM 0 (argcArgsL "todo") oG x → StrAvAt gM 4 x ∧ StrLockL gM 4 x :=
  runAv_of (fuel := 20) (by decide +kernel)

/-- `x`'s head is a `store`. -/
def storeHeadB (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => match headInst m fr with
    | some (.store ..) => true
    | _ => false
  | _ => false

/-- **The store step** of `argc_store.ll`'s run (`storeCase`'s arm): the configuration one step in
has a `store` at its head, `StrAvAt gM 4` holds there and at its successor, and the step writes
memory. -/
theorem avAt_store_step :
    ∃ x y l, ReachL gM 0 (argcArgsL "todo") oG x ∧ storeHeadB gM x = true ∧
      machineT {} gM oG x = .ret l (.inl y) ∧ y.2.mem ≠ x.2.mem ∧
      StrAvAt gM 4 x ∧ StrAvAt gM 4 y := by
  have h : (match at? gM "todo" oG 1 with
      | some x => match step? gM oG x with
        | some (l, y) => storeHeadB gM x && decide (y.2.mem ≠ x.2.mem)
        | none => false
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    split at h
    · rename_i l y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hxr := reach_at hx
      have hm := step?_eq hy
      exact ⟨x, y, l, hxr, h.1, hm, h.2, (avAt_store x hxr).1, (avAt_store y (.step hxr hm)).1⟩
    · cases h
  · cases h

/-! ## Mutations -/

/-- A register of the running frame, not `@main`'s `argv` level, holds a pointer into `sb`. -/
def regIntoB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.fn fr) _ => (List.range fr.env.size).any fun k => match fr.env[k]? with
    | some (.ptr (.val r)) => decide (r.blk = sb) && !argvLvlB m fr.fn k
    | _ => false
  | _ => false

theorem argvLvlB_of {m : Module} {fn : FnId} {k : Nat} (h : ArgvLvl m fn k) :
    argvLvlB m fn k = true := by
  obtain ⟨d, hd, rfl, hn, hl⟩ := h
  simp [argvLvlB, hd, hn, hl]

theorem not_strRegs_of {m : Module} {sb : BlockId} {x : MCfg} (h : regIntoB m sb x = true) :
    ¬ StrRegs m sb x := by
  intro hR
  unfold regIntoB at h
  split at h
  · rename_i fr st hx
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
    split at hk
    · rename_i r hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
      have hfr : CallFrame.fn fr ∈ cfgFrames x.1 := by rw [hx]; exact List.mem_cons_self ..
      rcases hR.env fr hfr k _ hv with h1 | ⟨h1, -⟩
      · cases h1 with
        | ptr _ hp => exact hp (by simp [argvBlks, hk.1])
      · rw [argvLvlB_of h1] at hk; cases hk.2
    · cases hk
  · cases h

/-- **Mutation, F1** (`argc_argvstore.ll`, outside F6: `%s = load ptr, ptr %argv`): two steps into
the `"todo"` run, register `%s` holds `argv[0]`, a pointer into the string block `sb = 3`. `StrRegs`,
hence `StrAvAt` and `StrLockL`, fail at that reached configuration. -/
theorem not_strRegs_argvload :
    ∃ x, ReachL wM 0 (argcArgsL "todo") oW x ∧ ¬ StrAvAt wM 3 x ∧ ¬ StrLockL wM 3 x := by
  have h : (match at? wM "todo" oW 2 with
      | some x => regIntoB wM 3 x
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, fun hA => not_strRegs_of h hA.regs, fun hL => not_strRegs_of h hL.regs⟩
  · cases h

/-- **Mutation, the string block** (`mainargs.ll`): at `sb = 4`, the invariant fails at a reached
configuration of the same run (the bound: 5 blocks). -/
theorem not_avAt_mainargs_sb4 :
    ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ ¬ StrAvAt mainargsM 4 x := by
  have h : (match start? mainargsM "todo" oM with
      | some x => decide (x.2.mem.blocks.size ≤ 5)
      | none => false) = true := by decide +kernel
  split at h
  · rename_i x hx
    simp only [decide_eq_true_eq] at h
    exact ⟨x, reach_start hx, fun hA => absurd (Nat.lt_of_lt_of_le hA.bound h) (by decide)⟩
  · cases h

end Equiv.Whole.ArgvStrAvoidAssemblyExamples
