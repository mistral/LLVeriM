import Equiv.Whole.ArgvStrAccessFreeCall
import Equiv.Whole.ArgvStrAccessFreeLeaveExamples
import Equiv.Whole.F6Corpus

/-!
# Rule 6 for the call arm of `fnStep`

**Instances.**
- `freeFnStep_call_dangle_load_malloc` / `_free`: `freeFnStep_call` at the F6 corpus program
  `dangle_load.ll` (`inF6_dangle_load`, `corrP_dangle_load`), at its `@main`'s `call @malloc`
  (`pc = 1`) and `call @free` (`pc = 4`).
- `callRun_plain` / `keepsFree_callRun_plain`: a kernel-evaluated run of `fnStep` at a call of an
  external declaration whose argument is `null` (plain): it ends with a value on the fast path, and
  `keepsFree_fnStep_call` reads at that run from `St.init`.

**Mutations.**
- `callRun_inr` / `not_keepsFree_callRun_inr` (targets `CallPlain.args`): the same call with a
  constant `gep` whose `inrange` is set (`inrC`) as argument: the run ends with a value but off the
  fast path (`Const.eval` sets `tagged`), so `fnStep` does not keep `accessFree`.
  `not_callPlain_inr`: that call is not `CallPlain`.
- `not_callPlain_indirect` (targets `CallPlain.direct`): an indirect call is not `CallPlain`.
- `not_callPlain_intr` (targets `CallPlain.intr`): a call of an intrinsic other than the three
  memory ones is not `CallPlain`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.CallExamples

open Equiv.Ops Equiv.Whole.ArgvStrEq.LeaveExamples

local instance : Who := Who.main

/-! ## Instances at an F6 program -/

def dlFn : Func := Equiv.Whole.F6Corpus.dangle_loadM.funcs[0]!
def dlBlk : Block := dlFn.blocks[0]!
def dlMalloc : Call := match dlBlk.insts[1]! with | .call c => c | _ => default
def dlFree : Call := match dlBlk.insts[4]! with | .call c => c | _ => default
def dlFr (pc : Nat) : FnFrame := { fn := 0, blk := 0, pc := pc, env := #[] }

theorem dl_hfn (pc : Nat) :
    Equiv.Whole.F6Corpus.dangle_loadM.funcs[(dlFr pc).fn]? = some dlFn := by rfl
theorem dl_hb (pc : Nat) : dlFn.blocks[(dlFr pc).blk]? = some dlBlk := by rfl
theorem dl_hi_malloc : dlBlk.insts[(dlFr 1).pc]? = some (.call dlMalloc) := by rfl
theorem dl_hi_free : dlBlk.insts[(dlFr 4).pc]? = some (.call dlFree) := by rfl

theorem freeFnStep_call_dangle_load_malloc :
    KeepsFree (IR.fnStep (H := Mem) {} Equiv.Whole.F6Corpus.dangle_loadM (dlFr 1) : M StepRes) ∧
    Rets StepResOk (IR.fnStep (H := Mem) {} Equiv.Whole.F6Corpus.dangle_loadM (dlFr 1) : M StepRes) :=
  freeFnStep_call Equiv.Whole.F6Corpus.inF6_dangle_load Equiv.Whole.F6Corpus.corrP_dangle_load
    (dl_hfn 1) (dl_hb 1) dl_hi_malloc

theorem freeFnStep_call_dangle_load_free :
    KeepsFree (IR.fnStep (H := Mem) {} Equiv.Whole.F6Corpus.dangle_loadM (dlFr 4) : M StepRes) ∧
    Rets StepResOk (IR.fnStep (H := Mem) {} Equiv.Whole.F6Corpus.dangle_loadM (dlFr 4) : M StepRes) :=
  freeFnStep_call Equiv.Whole.F6Corpus.inF6_dangle_load Equiv.Whole.F6Corpus.corrP_dangle_load
    (dl_hfn 4) (dl_hb 4) dl_hi_free

/-! ## Runs -/

/-- A pointer constant with an `inrange` window. -/
def inrC : Const := .gep { inrange := some (0, 8) } (.int 8) (.null 0) []

def gTy : FnTy := { params := [.ptr 0], ret := .void }

def gDecl : Decl := { name := "g", ty := gTy }

def callC (a : Opd) : Call := { callee := .external 0, fty := gTy, args := [{ ty := .ptr 0, val := a }] }

def cb0 (a : Opd) : Block :=
  { idom := none, inherit := 0, params := [], insts := [.call (callC a)], term := .ret none }

def callFn (a : Opd) : Func :=
  { name := "f", ty := { ret := .void, params := [] }, blocks := #[cb0 a] }

def callMod (a : Opd) : Module := { decls := #[gDecl], funcs := #[callFn a] }

def cfr0 : FnFrame := { fn := 0, blk := 0, pc := 0, env := #[] }

def callRun (a : Opd) : T Event (Except Outcome StepRes × St) :=
  (IR.fnStep (H := Mem) {} (callMod a) cfr0 : M StepRes).run Orc.zero St.init

theorem callRun_plain : okAfter? (callRun (.const (.null 0))) = true ∧
    afAfter? (callRun (.const (.null 0))) = true := by
  constructor <;> decide +kernel

theorem callRun_inr : okAfter? (callRun (.const inrC)) = true ∧
    afAfter? (callRun (.const inrC)) = false := by
  constructor <;> decide +kernel

theorem callPlain_null : CallPlain (callC (.const (.null 0))) where
  args a ha := by
    simp only [callC, List.mem_singleton] at ha
    exact ha ▸ Or.inr ⟨_, rfl, .null 0⟩
  direct _ := nofun
  intr _ := nofun

/-- **The lemma at the run**: `keepsFree_fnStep_call` at the plain call (its argument is `null`). -/
theorem keepsFree_callRun_plain : afAfter? (callRun (.const (.null 0))) = true :=
  afAfter_of_keepsFree
    (keepsFree_fnStep_call (m := callMod (.const (.null 0))) (fn := callFn (.const (.null 0)))
      (b := cb0 (.const (.null 0))) rfl rfl rfl callPlain_null)
    init_free

/-! ## Mutations -/

/-- The `inrange` argument is not plain (`CallPlain` fails at the call). -/
theorem not_callPlain_inr : ¬ CallPlain (callC (.const inrC)) := fun h => by
  obtain ⟨c, hc, hp⟩ | ⟨l, hl⟩ := (h.args _ (List.mem_singleton_self _)).symm
  · cases hc; cases hp
  · cases hl

/-- **Mutation: without `CallPlain.args`, the call arm leaves the fast path.** A call whose
argument is a constant `gep` with `inrange` (not plain; CorrP relates no such operand) sets
`tagged` (`Const.eval`), so `fnStep` does not keep `accessFree`. -/
theorem not_keepsFree_callRun_inr :
    ¬ KeepsFree (IR.fnStep (H := Mem) {} (callMod (.const inrC)) cfr0 : M StepRes) := fun h => by
  have := afAfter_of_keepsFree h (o := Orc.zero) init_free
  have h2 : afAfter? (callRun (.const inrC)) = false := callRun_inr.2
  unfold callRun at h2
  rw [h2] at this
  cases this

/-- Mutation: an indirect call is not `CallPlain` (CorrP's `CalleeRel` relates no indirect
callee). -/
theorem not_callPlain_indirect (c : Call) (q : Opd) (h : c.callee = .indirect q) : ¬ CallPlain c :=
  fun hc => hc.direct q h

/-- Mutation: a call of an intrinsic other than `memcpy`/`memmove`/`memset` is not `CallPlain`. -/
theorem not_callPlain_intr (c : Call) (i : Intrinsic) (h : c.callee = .intrinsic i)
    (hi : i ≠ .memcpy ∧ i ≠ .memmove ∧ i ≠ .memset) : ¬ CallPlain c := fun hc => by
  rcases hc.intr i h with h1 | h1 | h1
  · exact hi.1 h1
  · exact hi.2.1 h1
  · exact hi.2.2 h1

end Equiv.Whole.ArgvStrEq.CallExamples
