import Equiv.Sim.CallF5
import Equiv.Sim.TermF5Edge
import Equiv.Corr.FragmentF5Examples

/-!
# `call_sim5`, `term_sim_edge5`: instances and mutations (rule 6)

The premises `call_sim5` and `term_sim_edge5` add over F4's are `callOkD5`, `termOkD5` and
`phiOkD5` (the operands read by `OpdF5.atomVal5`). Each is exercised on a corpus program, at a
position F4's sims reject:

* **Instances.**
  - `data/f5-corr/double_mem_call.ll` (`dblMemV`): `%a = call double @f(double 2.0)` in `@main`
    is `callOkD5` (a `double` literal argument, a `double` result) and not `callOkD4`; its
    argument is read by `atomVal5` (the `double` 2.0), and `atomVal4` reads nothing there.
    `ret double %z` in `@f` is `termOkD5` and not `termOkD4`.
  - `data/p3d-programs/F5/fcmp_branch.ll` (`F5_fcmp_branchV`):
    `%x = phi double [1.0, %entry], [%y, %loop]` is `phiOkD5` and not `phiOkD4`; `phiVals5` reads
    both incoming values (from `%entry` the literal 1.0, from `%loop` the local `%y`).
* **Mutations.**
  - `data/f5-corr/vec_mem_call.ll` (`vecMemV`, `<2 x float>` for `double`): its call is not
    `callOkD5` and its `ret <2 x float> %y` is not `termOkD5`.
  - `x86_fp80`: not `tyD5`, so a `ret x86_fp80` and an `x86_fp80` φ (built here, the
    `fcmp_branch` φ at `x86_fp80`) are rejected by `termOkD5` and `phiOkD5`.
-/

namespace Equiv.Sim.CallF5Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Equiv.Corr Equiv.Corr.FragmentF5Examples Equiv.Whole.ExamplesRunF5F6
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The call and the `ret` of `double_mem_call.ll` -/

def dblF : VDef := dblMemV.m_definitions.getD 0 default
def dblMain : VDef := dblMemV.m_definitions.getD 1 default
/-- `%a = call double @f(double 2.0)`. -/
def dblCall : instr_id × instr dtyp :=
  ((dblMain.df_instrs.blks.getD 0 default).blk_code.getD 0 default).1
/-- `ret double %z`. -/
def dblRet : terminator dtyp := ((dblF.df_instrs.blks.getD 0 default).blk_term).1.2

theorem dblF_name : dblF.df_prototype.dc_name = Name (string% "f") := by decide +kernel
theorem dblMain_name : dblMain.df_prototype.dc_name = Name (string% "main") := by decide +kernel

theorem dblCall_callOkD5 :
    callOkD5 (defNamesD dblMemV ++ declNamesD dblMemV) (declNamesD dblMemV) (globNamesD dblMemV)
      (hasAllocaD dblMain) dblCall.1 dblCall.2 = true := by decide +kernel
theorem dblCall_not_callOkD4 :
    callOkD4 (defNamesD dblMemV ++ declNamesD dblMemV) (declNamesD dblMemV) (globNamesD dblMemV)
      (hasAllocaD dblMain) dblCall.1 dblCall.2 = false := by decide +kernel

/-- The argument list of `dblCall`. -/
def dblArgs : List ((dtyp × exp dtyp) × List param_attr) :=
  match dblCall.2 with
  | INSTR_Call _ args _ _ => args
  | _ => []

theorem dblArgs_length : dblArgs.length = 1 := by decide +kernel
theorem dblArgs_double : (dblArgs.map (·.1.1)) = [DTYPE_Base (DTYPE_FP FP_double)] := by
  decide +kernel

/-- `atomVal5` reads the argument, the literal `double 2.0`: one `DVALUE_Double` whose IEEE-754
bits (`Float.toBits64`, the LLVM2Lean side of `ValRel.double`) are `0x4000000000000000`, i.e. 2.0
(the value is pinned, not only the length). -/
theorem dblArgs_atomVal5 :
    (dblArgs.mapM fun p => Equiv.Sim.OpdF5.atomVal5 Maps.empty Maps.empty (some p.1.1) p.1.2).map
      (List.map fun v => match v with
        | .DVALUE_Base (.DVALUE_Double f) => some (Equiv.Bridge.Float.toBits64 f)
        | _ => none) = some [some 0x4000000000000000#64] := by
  decide +kernel

/-- `atomVal4` (F4's reader) has no floating-point literal. -/
theorem dblArgs_atomVal4 :
    (dblArgs.mapM fun p => Equiv.Sim.LocalsLive4.atomVal4 Maps.empty Maps.empty (some p.1.1) p.1.2) = none := by
  decide +kernel

theorem dblRet_termOkD5 : termOkD5 (globNamesD dblMemV) dblRet = true := by decide +kernel
theorem dblRet_not_termOkD4 : termOkD4 (globNamesD dblMemV) dblRet = false := by decide +kernel

/-! ## The φ of `fcmp_branch.ll` -/

/-- The `loop` block. -/
def fcbLoop : block dtyp :=
  ((F5_fcmp_branchV.m_definitions.getD 0 default).df_instrs.blks.getD 1 default)
/-- `%x = phi double [1.0, %entry], [%y, %loop]`. -/
def fcbPhi : phi dtyp := ((fcbLoop.blk_phis.getD 0 default).1).2

theorem fcbPhi_phiOkD5 : phiOkD5 (globNamesD F5_fcmp_branchV) fcbPhi = true := by decide +kernel
theorem fcbPhi_not_phiOkD4 : phiOkD4 (globNamesD F5_fcmp_branchV) fcbPhi = false := by
  decide +kernel

/-- Entering `loop` from `entry`, `phiVals5` reads the literal `double 1.0`. -/
theorem fcbPhi_vals_entry :
    (Equiv.Sim.TermF5.phiVals5 Maps.empty Maps.empty (Name (string% "entry")) fcbLoop.blk_phis).map
      (·.map Prod.fst) = some [Name (string% "x")] := by
  decide +kernel

/-- Entering `loop` from itself, `phiVals5` reads the local `%y`. -/
theorem fcbPhi_vals_loop (v : dvalue) :
    Equiv.Sim.TermF5.phiVals5 (Maps.add (Name (string% "y")) v Maps.empty) Maps.empty (Name (string% "loop"))
      fcbLoop.blk_phis = some [(Name (string% "x"), v)] := by
  rfl

/-! ## Mutations -/

def vecF : VDef := vecMemV.m_definitions.getD 0 default
def vecMain : VDef := vecMemV.m_definitions.getD 1 default
/-- `%a = call <2 x float> @f(<2 x float> zeroinitializer)`. -/
def vecCall : instr_id × instr dtyp :=
  ((vecMain.df_instrs.blks.getD 0 default).blk_code.getD 0 default).1
/-- `ret <2 x float> %y`. -/
def vecRet : terminator dtyp := ((vecF.df_instrs.blks.getD 0 default).blk_term).1.2

theorem vecCall_not_callOkD5 :
    callOkD5 (defNamesD vecMemV ++ declNamesD vecMemV) (declNamesD vecMemV) (globNamesD vecMemV)
      (hasAllocaD vecMain) vecCall.1 vecCall.2 = false := by decide +kernel
theorem vecRet_not_termOkD5 : termOkD5 (globNamesD vecMemV) vecRet = false := by decide +kernel

/-- `x86_fp80` is not a register type of F5. -/
theorem fp80_not_tyD5 : tyD5 (DTYPE_Base (DTYPE_FP FP_x86_fp80)) = false := by decide +kernel

/-- The φ of `fcmp_branch.ll` at `x86_fp80`. -/
def fp80Phi : phi dtyp :=
  match fcbPhi with
  | Phi fm _ args => Phi fm (DTYPE_Base (DTYPE_FP FP_x86_fp80)) args

theorem fp80Phi_not_phiOkD5 : phiOkD5 (globNamesD F5_fcmp_branchV) fp80Phi = false := by
  decide +kernel

/-- `dblRet` at `x86_fp80`. -/
def fp80Ret : terminator dtyp :=
  match dblRet with
  | TERM_Ret (_, e) => TERM_Ret (DTYPE_Base (DTYPE_FP FP_x86_fp80), e)
  | t => t

theorem fp80Ret_not_termOkD5 : termOkD5 (globNamesD dblMemV) fp80Ret = false := by decide +kernel

end Equiv.Sim.CallF5Examples
