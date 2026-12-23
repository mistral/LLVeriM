import Equiv.Whole.ArgvStrLowStart
import Equiv.Whole.RunHypF6Mainargs
import Equiv.Whole.ArgvStrAvoidStartExamples
import Equiv.Whole.EntryF6LRetCore
import Equiv.Ops.MemInvInitF4L

/-!
# `strLowStart` at `mainargs.ll`

The reached instance of F5's start: `ArgvStrLowStart.strLowStart`
itself, applied at `mainargsP` / `mainargsM` and the real oracle `oracleOf6 mainargsP mainargsM
"todo"`, with no premise.

* `strCtx_mainargs`: `StrCtx mainargsP mainargsM 0 fn [] s1` for `@main`'s function `fn` and
  `initModule`'s state `s1` at `oracleOf6`. `InF6` is `MemPtrsEntryF6Examples.inF6_mainargs`,
  `CorrP` is `ExamplesRunF1.corrP_mainargs`, `RunHypF6` is `RunHypF6Mainargs.runHypF6_mainargs`,
  and `mainIdx` / `@main`'s type are `ArgvStrAvoidStartExamples`' kernel facts. `initModule`'s run
  returns at any oracle (`EntryF6LRetCore.mainSetupL_ret6`, split by
  `MemF6InitF6.mainSetupL_split`).
* `setup_mainargs`: the set-up `mainSetupG mainargsM 0 (argcArgsL "todo")` returns at `oracleOf6`.
* `strLow_start_reached`: `strLowStart` at these, so the guarded `StrLow s1.mem.blocks.size` holds
  at the state of the start configuration `(.call c rootStack, s)` of `mainargs.ll`'s `"todo"` run.

**Mutation** (`not_strLow_succ_reached`): at the same reached state, `StrLow` at `sb + 1` (the
pointer array taken as the string block) fails. `strSize_of_setup` gives the string block's size
`5` at any oracle; at `sb + 1`, block `sb` is outside `argvBlks (sb + 1)`, so `below` would put its
end at or below `argvLow`, while `StrLow sb` puts its start at `argvLow`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.StartReached

open Equiv.Whole (mainSetupG mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow oracleOf6)
open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP corrP_mainargs)
open Equiv.Whole.MemPtrsEntryF6Examples (inF6_mainargs)
open Equiv.Whole.ArgvStrAvoidStartExamples (mainIdx_mainargs fn_mainargs)

/-- `oracleOf6` of `mainargs.ll` on `"todo"`. -/
noncomputable abbrev oMa : Orc := oracleOf6 mainargsP mainargsM "todo"

/-- **The set-up returns** at `oracleOf6` (`mainSetupL_ret6`; `mainargsM` has no global). -/
theorem setup_mainargs : ∃ pl s, (mainSetupG mainargsM 0 (argcArgsL "todo")).run oMa St.init =
    .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s) :=
  Equiv.Whole.EntryF6LRetCore.mainSetupL_ret6 inF6_mainargs corrP_mainargs 0 "todo"
    (by decide +kernel) (by decide +kernel) _

/-- **`StrCtx` at `mainargs.ll`**, with no premise. -/
theorem strCtx_mainargs : ∃ fn s1, StrCtx mainargsP mainargsM 0 fn [] s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_mainargs
  obtain ⟨pl, s, hrun⟩ := setup_mainargs
  obtain ⟨s1, hi, -⟩ := Equiv.Whole.MemF6InitF6.mainSetupL_split hrun
  exact ⟨fn, s1, inF6_mainargs, corrP_mainargs,
    Equiv.Whole.RunHypF6Mainargs.runHypF6_mainargs, mainIdx_mainargs, hf, hty, hi⟩

/-- **`strLowStart` at `mainargs.ll`**: at `oracleOf6`, `initModule` returns `s1`, the set-up
returns the start state `s`, and the guarded `StrLow s1.mem.blocks.size` holds at `s`. -/
theorem strLow_start_reached : ∃ s1 c s,
    (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run oMa St.init =
      .ret [] (.ok (), s1) ∧
    (mainSetupG mainargsM 0 (argcArgsL "todo")).run oMa St.init = .ret [] (.ok c, s) ∧
    StrLow s1.mem.blocks.size s.mem := by
  obtain ⟨fn, s1, hC⟩ := strCtx_mainargs
  obtain ⟨pl, s, hrun⟩ := setup_mainargs
  exact ⟨s1, _, s, hC.2.2.2.2.2.2, hrun, strLowStart _ _ _ _ _ _ hC _ _ _ hrun⟩

/-- **The string block has size `5`** after the set-up on `"todo"`, at any oracle. -/
theorem strSize_of_setup {m : Module} {f : FnId} {o : Orc} {l1 l : List Event} {s1 s : St}
    {c : CallTarget}
    (hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret l1 (.ok (), s1))
    (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    ∃ k, s.mem.meta? s1.mem.blocks.size = some k ∧ k.size = 5 := by
  letI : Who := Who.main
  obtain ⟨l1', s1', hi', l2, vs, ha⟩ := mainSetupG_split_args hrun
  rw [hi] at hi'
  obtain ⟨-, -, rfl⟩ : l1 = l1' ∧ () = () ∧ s1 = s1' := by
    simp only [T.ret.injEq, Prod.mk.injEq] at hi'; exact ⟨hi'.1, rfl, hi'.2.2⟩
  obtain ⟨l3, v, ha⟩ := argcArgsL_run ha
  have hA := Equiv.Whole.MemF6InitArgvHigh.argvSetupL_oracle o s1 s1 rfl
  rw [ha] at hA
  obtain ⟨str, pl', m1, mB, e1, e2, e3⟩ := hA
  obtain ⟨-, hs1, -, x, hk1⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e1
  obtain ⟨-, -, hold2, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e2
  have h5 : "todo".toUTF8.toList.length + 1 = 5 := by decide +kernel
  have hm : s.mem.meta? s1.mem.blocks.size = m1.meta? s1.mem.blocks.size := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hold2 _ (by
      rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hs1]; exact Nat.lt_succ_self _),
      LLVM2Lean.IR.Mem.meta?_writeBytes]
  rw [hm, hk1]
  exact ⟨_, rfl, h5⟩

/-- `StrLow` at `sb` and at `sb + 1` exclude each other when `sb`'s block has positive size. -/
theorem not_strLow_succ {sb : BlockId} {mem : Mem} (h : StrLow sb mem)
    (hk : ∃ k, mem.meta? sb = some k ∧ 0 < k.size) : ¬ StrLow (sb + 1) mem := by
  intro h'
  obtain ⟨k, hk, hpos⟩ := hk
  obtain ⟨k', hk', ha⟩ := h.sbAddr
  rw [hk] at hk'
  cases hk'
  have hne : sb ∉ argvBlks (sb + 1) := by
    simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have h1 : (sb : Nat) ≠ sb + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
    have h2 : (sb : Nat) ≠ sb + 1 + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
    exact ⟨h1, h2⟩
  have hb := h'.below sb k hne hk hpos
  rw [ha] at hb
  exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right hpos) hb

/-- **Mutation** at the reached start of `mainargs.ll`: `StrLow` fails at `sb + 1`. -/
theorem not_strLow_succ_reached : ∃ s1 c s,
    (letI : Who := Who.main; (IR.initModule mainargsM : M Unit)).run oMa St.init =
      .ret [] (.ok (), s1) ∧
    (mainSetupG mainargsM 0 (argcArgsL "todo")).run oMa St.init = .ret [] (.ok c, s) ∧
    StrLow s1.mem.blocks.size s.mem ∧ ¬ StrLow (s1.mem.blocks.size + 1) s.mem := by
  obtain ⟨s1, c, s, hi, hrun, hL⟩ := strLow_start_reached
  obtain ⟨k, hk, hks⟩ := strSize_of_setup hi hrun
  exact ⟨s1, c, s, hi, hrun, hL, not_strLow_succ hL ⟨k, hk, by omega⟩⟩

end Equiv.Whole.ArgvStrEq.StartReached
