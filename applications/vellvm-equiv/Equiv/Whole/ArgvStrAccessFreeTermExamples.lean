import Equiv.Whole.ArgvStrAccessFreeTerm
import Equiv.Whole.ArgvStrAccessFreeLeaveExamples
import Equiv.Whole.F6Corpus

/-!
# Rule 6 for the terminator arm of `fnStep`

**Instances.**
- `freeFnStep_term_dangle_load`: `freeFnStep_term` at the F6 corpus program `dangle_load.ll`
  (`inF6_dangle_load`, `corrP_dangle_load`), at its `@main`'s terminator (`ret i32 %v`, `pc = 7`
  past the block's seven instructions).
- `brRun_plain` / `keepsFree_brRun_plain`: a kernel-evaluated run of `fnStep` at a `br` whose
  argument is `null` (plain): it ends with a value on the fast path, and `keepsFree_fnStep_term`
  reads at that run from `St.init`.

**Mutations** (targets `TermPlain`, the premise CorrP supplies).
- `brRun_inr` / `not_keepsFree_brRun_inr`: the same `br` with a constant `gep` whose `inrange` is
  set (`inrC`) as argument: the run ends with a value but off the fast path (`Const.eval` sets
  `tagged`), so `fnStep` does not keep `accessFree`. `not_termPlain_inr`: that terminator is not
  `TermPlain`.
- `not_termPlain_resume`, `not_termPlain_indirectbr`, `not_termPlain_invoke`: the terminators
  outside `TermRel` are not `TermPlain`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.TermExamples

open Equiv.Ops Equiv.Whole.ArgvStrEq.LeaveExamples

local instance : Who := Who.main

/-! ## Instance at an F6 program -/

def dlFn : Func := Equiv.Whole.F6Corpus.dangle_loadM.funcs[0]!
def dlBlk : Block := dlFn.blocks[0]!
def dlFr : FnFrame := { fn := 0, blk := 0, pc := 7, env := #[] }

theorem dl_hfn : Equiv.Whole.F6Corpus.dangle_loadM.funcs[dlFr.fn]? = some dlFn := by rfl
theorem dl_hb : dlFn.blocks[dlFr.blk]? = some dlBlk := by rfl
theorem dl_hi : dlBlk.insts[dlFr.pc]? = none := by rfl

theorem freeFnStep_term_dangle_load :
    KeepsFree (IR.fnStep (H := Mem) {} Equiv.Whole.F6Corpus.dangle_loadM dlFr : M StepRes) ∧
    Rets StepResOk (IR.fnStep (H := Mem) {} Equiv.Whole.F6Corpus.dangle_loadM dlFr : M StepRes) :=
  freeFnStep_term Equiv.Whole.F6Corpus.inF6_dangle_load Equiv.Whole.F6Corpus.corrP_dangle_load
    dl_hfn dl_hb dl_hi

/-! ## Runs -/

/-- A pointer constant with an `inrange` window. -/
def inrC : Const := .gep { inrange := some (0, 8) } (.int 8) (.null 0) []

def b0 (a : Opd) : Block :=
  { idom := none, inherit := 0, params := [], insts := [], term := .br { target := 1, args := [a] } }

def b1 : Block := { idom := some 0, inherit := 0, params := [.ptr 0], insts := [], term := .ret none }

def brFn (a : Opd) : Func :=
  { name := "f", ty := { ret := .void, params := [] }, blocks := #[b0 a, b1] }

def brMod (a : Opd) : Module := { funcs := #[brFn a] }

def fr0 : FnFrame := { fn := 0, blk := 0, pc := 0, env := #[] }

def brRun (a : Opd) : T Event (Except Outcome StepRes × St) :=
  (IR.fnStep (H := Mem) {} (brMod a) fr0 : M StepRes).run Orc.zero St.init

theorem brRun_plain : okAfter? (brRun (.const (.null 0))) = true ∧
    afAfter? (brRun (.const (.null 0))) = true := by
  constructor <;> decide +kernel

theorem brRun_inr : okAfter? (brRun (.const inrC)) = true ∧
    afAfter? (brRun (.const inrC)) = false := by
  constructor <;> decide +kernel

/-- **The lemma at the run**: `keepsFree_fnStep_term` at the plain `br` (its argument is `null`). -/
theorem keepsFree_brRun_plain : afAfter? (brRun (.const (.null 0))) = true :=
  afAfter_of_keepsFree
    (keepsFree_fnStep_term (m := brMod (.const (.null 0))) (fn := brFn (.const (.null 0)))
      (b := b0 (.const (.null 0))) rfl rfl rfl
      (fun a ha => by
        simp only [List.mem_singleton] at ha
        exact ha ▸ Or.inr ⟨_, rfl, .null 0⟩))
    init_free

/-! ## Mutations -/

/-- The `inrange` jump is not plain (`TermPlain` fails at its terminator). -/
theorem not_termPlain_inr : ¬ TermPlain (b0 (.const inrC)).term := fun h => by
  obtain ⟨c, hc, hp⟩ | ⟨l, hl⟩ := (h (.const inrC) (List.mem_singleton_self _)).symm
  · cases hc; cases hp
  · cases hl

/-- **Mutation: without `TermPlain`, the terminator arm leaves the fast path.** A `br` whose
argument is a constant `gep` with `inrange` (not plain; CorrP relates no such operand) sets
`tagged` (`Const.eval`), so `fnStep` does not keep `accessFree`. -/
theorem not_keepsFree_brRun_inr :
    ¬ KeepsFree (IR.fnStep (H := Mem) {} (brMod (.const inrC)) fr0 : M StepRes) := fun h => by
  have := afAfter_of_keepsFree h (o := Orc.zero) init_free
  have h2 : afAfter? (brRun (.const inrC)) = false := brRun_inr.2
  unfold brRun at h2
  rw [h2] at this
  cases this

/-- Mutation: `resume` and `indirectbr` (outside `TermRel`) are not `TermPlain`. -/
theorem not_termPlain_resume (e : Opd) : ¬ TermPlain (.resume e) := nofun
theorem not_termPlain_indirectbr (a : Opd) (ts : List Jump) : ¬ TermPlain (.indirectbr a ts) := nofun
theorem not_termPlain_invoke (c : Call) (n u : Jump) : ¬ TermPlain (.invoke c n u) := nofun

end Equiv.Whole.ArgvStrEq.TermExamples
