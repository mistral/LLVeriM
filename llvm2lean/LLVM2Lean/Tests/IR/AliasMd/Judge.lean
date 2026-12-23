import LLVM2Lean.IR.Progress.AliasMd
import LLVM2Lean.Frontend.LLDef

/-!
# Tests for `IR/AliasMd/Judge.lean` and the facade `SafeCall`

On `pairMod`, one function: an `alloca` of an `i32`, a `store` to it (position `(0, 0, 1)`) and a
`load` of it (position `(0, 0, 2)`), over hand-built tables that tag the store `!1` and the load
`!2`. The `alloca` reads the oracle, so the runs are computed at the zero oracle (kernel-checked,
`rfl` on each machine step):

* **a module with no tags is `AAOk`** (`noTags_ok`, at every configuration, call and state), and
  its `SafeCallStrip` is `SafeCall` (`noTags_facade`);
* **the run**: five completed steps, then the end, returning 7 (`run`, `halts`);
* **a UB pair** (`tNoalias`): after the load, the state's violations are the pair on each of the
  four bytes of the `alloca`'s block, at the load's position (`noalias_viol`), so the judgement
  fails (`noalias_not_ok`, `noalias_not_okFrom`); an `undecided` pair fails it too
  (`undecided_not_ok`);
* **an alias pair** (`tAlias`, no pair listed): the run ends without a violation, so no state of
  it has one (`alias_okFrom`, through `AAOkFrom.of_halt`);
* **non-vacuity of the facade**: the run returns 7, yet `SafeCall` fails under the `noalias`
  table (`noalias_not_facade`).
-/

namespace LLVM2Lean.Tests.IR.AliasMd.Judge

open LLVM2Lean FVM LLVM2Lean.IR

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

ll_def pairMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f() {
entry:
  %p = alloca i32, align 4
  store i32 7, ptr %p, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}"

/-- The call `f()`. -/
def fCall : CallTarget := { code := .fn 0, args := [] }

def s0 : St := { mem := Mem.empty }

/-- The store at `(0, 0, 1)` tagged `!1`, the load at `(0, 0, 2)` tagged `!2`, and the pair's
relation given by `na` (listed `noalias`), `un` (listed `undecided`) or neither. -/
def tbl (na un : List (Nat × Nat)) : AATable :=
  { tags := [1, 2], noaliasPairs := na, undecidedPairs := un,
    stmts := [((0, 0, 1), { tbaa := some (.tag 1) }), ((0, 0, 2), { tbaa := some (.tag 2) })] }

def tNoalias : AATable := tbl [(1, 2)] []
def tAlias : AATable := tbl [] []
def tUndecided : AATable := tbl [] [(1, 2)]

/-- The tables are well-formed. -/
example : (tNoalias.wf fun _ => true).isOk = true := by decide
example : (tAlias.wf fun _ => true).isOk = true := by decide
example : (tUndecided.wf fun _ => true).isOk = true := by decide

example : tNoalias.rel (.tag 1) (.tag 2) = .noalias := by decide
example : tAlias.rel (.tag 1) (.tag 2) = .alias := by decide
example : tUndecided.rel (.tag 2) (.tag 1) = .undecided := by decide

/-! ## No tags -/

/-- **A module with no tags is `AAOk`**, at every configuration and history without violations. -/
theorem noTags_ok (cfg : SemCfg) (c : CallTarget) (s : St) :
    AAOkAt cfg pairMod {} c s {} :=
  aaOk_of_noTags rfl rfl

/-- **Its exact claim is the facade's.** -/
theorem noTags_facade (c : CallTarget) (s : St) :
    SafeCall pairMod {} c s {} ↔ SafeCallStrip pairMod c s :=
  safeCall_empty_iff

/-! ## The run of `f()` at the zero oracle -/

/-- The step sequence under the exact configuration at the zero oracle (the `alloca` reads the
oracle, so the run is computed at one). -/
abbrev stepZ : TStep Event MCfg MEnd := SemM.machineStep (sem SemCfg.exact pairMod) Orc.zero

/-- The start of the run. -/
abbrev x0 : MCfg := (.call fCall [], s0)

/-- **The run of `f()` at the zero oracle, read with table `T`**: five completed steps (the call,
the `alloca`, the `store`, the `load`, the `ret`), then the end, returning 7; the state at the end
is the one the judgement folds. -/
theorem run (T : AATable) : ∃ x h, AAReach SemCfg.exact pairMod T Orc.zero x0 {} x h ∧
    ∃ es y, stepZ x = (es, .inr y) ∧ y.1 = .ok (.ret (.int 32 (.val 7))) :=
  ⟨_, _, .step (.step (.step (.step (.step .start rfl) rfl) rfl) rfl) rfl, _, _, by exact rfl,
    by exact rfl⟩

/-- Without its alias metadata, the run at the zero oracle is fine: it returns 7. -/
theorem halts : ∃ t s, stepZ.Halts x0 t (.ok (.ret (.int 32 (.val 7))), s) := by
  obtain ⟨x, h, hr, es, ⟨r, s⟩, hs, hr'⟩ := run {}
  obtain ⟨t, ht⟩ := hr.star
  simp only at hr'
  subst hr'
  exact ⟨_, s, TStep.halts_of_star ht hs⟩

/-! ## A UB pair: the store's and the load's tags are `noalias` -/

/-- **The run reaches a violation**: after the call, the `alloca`, the `store` and the `load`, the
state has the pair on each of the four bytes of the `alloca`'s block, at the load's position. -/
theorem noalias_viol : ∃ x h, AAReach SemCfg.exact pairMod tNoalias Orc.zero x0 {} x h ∧
    ∃ b, h.viol = [0, 1, 2, 3].map fun i =>
      ⟨(0, 0, 2), .pair b i (.tag 1) (.tag 2) .noalias⟩ :=
  ⟨_, _, .step (.step (.step (.step .start rfl) rfl) rfl) rfl, _, by exact rfl⟩

theorem noalias_not_ok : ¬ AAOkAt SemCfg.exact pairMod tNoalias fCall s0 {} := by
  obtain ⟨x, h, hr, b, hv⟩ := noalias_viol
  exact not_aaOk_of_reach hr (by simp [hv])

/-- **Non-vacuity**: the run returns 7, and the judgement refutes it, so the facade does not hold
of `f()` under the table that makes its two accesses a `noalias` pair. -/
theorem noalias_not_facade :
    (∃ t s, stepZ.Halts x0 t (.ok (.ret (.int 32 (.val 7))), s)) ∧
      ¬ SafeCall pairMod tNoalias fCall s0 {} :=
  ⟨halts, fun h => noalias_not_ok h.aaOk⟩

/-- An `undecided` pair is a violation too: a safety claim excludes both tiers. -/
theorem undecided_not_ok : ¬ AAOkAt SemCfg.exact pairMod tUndecided fCall s0 {} := by
  obtain ⟨x, h, hr, hv⟩ : ∃ x h, AAReach SemCfg.exact pairMod tUndecided Orc.zero x0 {} x h ∧
      h.viol ≠ [] :=
    ⟨_, _, .step (.step (.step (.step .start rfl) rfl) rfl) rfl, by decide⟩
  exact not_aaOk_of_reach hr hv

/-! ## An alias pair: no pair listed -/

/-- **The alias pair makes no violation**: the run at the zero oracle ends with none, so none of
its states has one (`AAOkFrom.of_halt`). -/
theorem alias_okFrom : AAOkFrom SemCfg.exact pairMod tAlias Orc.zero x0 {} := by
  obtain ⟨x, h, hr, hv, es, y, hs⟩ : ∃ x h, AAReach SemCfg.exact pairMod tAlias Orc.zero x0 {} x h ∧
      h.viol = [] ∧ ∃ es y, stepZ x = (es, .inr y) :=
    ⟨_, _, .step (.step (.step (.step (.step .start rfl) rfl) rfl) rfl) rfl, by decide, _, _,
      by exact rfl⟩
  exact AAOkFrom.of_halt hr hs hv

/-- The same run with the `noalias` table is refuted: the two tables differ only in the pair. -/
theorem noalias_not_okFrom : ¬ AAOkFrom SemCfg.exact pairMod tNoalias Orc.zero x0 {} := by
  obtain ⟨x, h, hr, b, hv⟩ := noalias_viol
  exact not_aaOkFrom_of_reach hr (by simp [hv])

end LLVM2Lean.Tests.IR.AliasMd.Judge
