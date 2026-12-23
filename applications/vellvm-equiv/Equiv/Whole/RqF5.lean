import Equiv.Sim.InstrF5
import Equiv.Whole.WalkLibF5

/-!
# The request function of F5's run (`RqF5`)

`R_F5`'s oracle invariant `OracleFrom (S5 q F) Rq o x` (`GlueF5Step.R_F5`) is generic in `Rq`, the
internal reads of LLVM2Lean's step that matches Vellvm's step from position `x`. The walk, call and
terminator twins take it through a premise `hRq : Rq x = …`. This file fixes the one `Rq` that
`equiv_F5`'s lock uses, by the head instruction of `x`'s code:

* a call of a library intrinsic `n` (`GlueF4.libIntr? i = some n`): `WalkLibF5.libReq n`;
* a user call (`RelF4.isUCall`): `[]` (`WalkCallF5`'s `hRq`);
* any other instruction: `InstrF5.reqI5` at LLVM2Lean's run configuration (`{}`: `reads := .several`,
  as `runL`'s `runSetup {}`), in the locals and globals of `x`'s state;
* no instruction left (a terminator head): `[]` (`WalkCallF5.atTerm_step5`'s `hRq`).

The projections `rqF5_lib`, `rqF5_ucall`, `rqF5_instr` and `rqF5_term` are the `hRq` premises
of the twins.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (VPos VInstrT)
open Equiv.Ops.FOracle (Req)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RqF5

/-- **The reads of one step of F5's run from `x`** (module docstring). -/
def RqF5 (x : VPos) : List Req :=
  match x.top.code with
  | [] => []
  | i :: _ =>
    match GlueF4.libIntr? i with
    | some n => WalkLibF5.libReq n
    | none =>
      if RelF4.isUCall i then [] else
        Equiv.Sim.InstrF5.reqI5 ({} : LLVM2Lean.IR.FpCfg) (locals x.st) (globals x.st) i.1

theorem rqF5_term {x : VPos} (h : x.top.code = []) : RqF5 x = [] := by
  simp [RqF5, h]

theorem rqF5_lib {x : VPos} {i : VInstrT} {c : code dtyp} {n : string} (h : x.top.code = i :: c)
    (hli : GlueF4.libIntr? i = some n) : RqF5 x = WalkLibF5.libReq n := by
  simp [RqF5, h, hli]

theorem rqF5_ucall {x : VPos} {i : VInstrT} {c : code dtyp} (h : x.top.code = i :: c)
    (hli : GlueF4.libIntr? i = none) (hu : RelF4.isUCall i = true) : RqF5 x = [] := by
  simp [RqF5, h, hli, hu]

theorem rqF5_instr {x : VPos} {i : VInstrT} {c : code dtyp} (h : x.top.code = i :: c)
    (hli : GlueF4.libIntr? i = none) (hu : RelF4.isUCall i = false) :
    RqF5 x = Equiv.Sim.InstrF5.reqI5 ({} : LLVM2Lean.IR.FpCfg) (locals x.st) (globals x.st) i.1 := by
  simp [RqF5, h, hli, hu]

/-- A user call is not a library intrinsic call (`isUCall` reads `intrinsic_exp … = none`). -/
theorem libIntr_none_of_ucall {i : VInstrT} (hu : RelF4.isUCall i = true) :
    GlueF4.libIntr? i = none := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins <;> simp_all [RelF4.isUCall, GlueF4.libIntr?]

end Equiv.Whole.RqF5
