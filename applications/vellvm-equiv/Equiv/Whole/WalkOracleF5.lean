import Equiv.Whole.RqF5
import Equiv.Whole.RelF5Det
import Equiv.Sim.InstrFloatCorr
import Equiv.Sim.InstrF5Examples

/-!
# The oracle premise of a non-call F5 code step

`InstrF5.instr_sim5A` asks for `hO : OracleAt o s (ansList (reqI5 {} l genv (id, ins)))` *before*
the step. The walk has only `R_F5`'s invariant `OracleFrom (S5 q F) RqF5 o x (tick s .int)`, which
constrains the oracle along the `S5` runs from `x`; `RelF5Reads.oracleFrom_handoff` turns it into
`OracleAt` once an `S5` step from `x` is known to exist.

* **`oracleAt_op5`** (the float arms): at an operation head `%xid = e` with `opOkD5 false`, Vellvm's
  step exists whenever `reqF` reads (`fadd`…`fdiv`, `fneg`, `fpext`, `fptrunc`): `InstrF5Op.instrF5_step`
  gives `opValF5 … e = some (raise_ret v)` (through `InstrFloat.fexp_of_corr`), so
  `InstrF5Op.VRun_instr_opF5` is a `VStep.instr` and `RelF5Det.S5.of_noncall` an `S5` step. When
  `reqF … e = []` the premise is vacuous.
* `alloca` (`reqI5 = [.free]`) is not covered and needs no premise: `walk_step5_instr_gen` calls
  `InstrF5.alloca_sim5T`, which holds at every oracle. `load`/`store` read nothing (`reqI5 = []`).

Consumer: `WalkInstrF5.walk_step5_instr_gen`.

**Status:** proved. Rule 6 is in section `Examples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF5 (S5 OracleFrom)
open Equiv.Whole.RqF5 (RqF5)
open Equiv.Ops.FOracle (ansList OracleAt)

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkOracleF5

/-- **The float arms' oracle premise** (module docstring): at an operation head of F5 (`opOkD5
false`, related to `iL` by `ExpInstRel` in an environment related to the position's locals), the
run's invariant `OracleFrom (S5 q F) RqF5 o x k` answers the operation's reads (`reqF` at LLVM2Lean's
run configuration `{}`) at any LLVM2Lean state whose internal counter is `k`. -/
theorem oracleAt_op5 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {o : FVM.Orc} {x : VPos}
    {xid : local_id} {e : exp dtyp} {md : Equiv.Corr.VMd} {c : code dtyp} {k : Nat}
    {ι : Equiv.Bridge.PtrMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope}
    {Γ : LLVM2Lean.IR.Ctx} {ρ : LLVM2Lean.IR.Env} {iL : LLVM2Lean.IR.Inst} {gl : List global_id}
    (hcode : x.top.code = ((IId xid, INSTR_Op e), md) :: c)
    (hT : OracleFrom (S5 q F) RqF5 o x k)
    (hE : Equiv.Sim.Instr.EnvRel ι sc Γ (locals x.st) ρ) (hER : Equiv.Corr.ExpInstRel m sc e iL)
    (hF : Equiv.Corr.opOkD5 false gl e = true) (hw : LLVM2Lean.IR.Inst.wf m Γ iL = .ok ())
    {s : LLVM2Lean.IR.St} (hk : FVM.HasTicks.tick s .int = k) :
    OracleAt o s (ansList (Equiv.Sim.InstrF5Op.reqF ({} : LLVM2Lean.IR.FpCfg) (locals x.st)
      (globals x.st) e)) := by
  cases hnf : Equiv.Sim.InstrF5.isFOpD e
  · -- not a float operation: no read
    have hr : Equiv.Sim.InstrF5Op.reqF ({} : LLVM2Lean.IR.FpCfg) (locals x.st) (globals x.st) e = [] := by
      cases e
      case OP_Conversion conv _ _ _ =>
        rcases conv with _ | c | c <;> (try cases c) <;>
          simp_all [Equiv.Sim.InstrF5Op.reqF, Equiv.Sim.InstrF5.isFOpD]
      all_goals simp_all [Equiv.Sim.InstrF5Op.reqF, Equiv.Sim.InstrF5.isFOpD]
    rw [hr]; intro j hj; simp [ansList] at hj
  · -- a float operation: Vellvm's step exists (`instrF5_step`), so `OracleFrom` hands off
    have hFI : Equiv.Sim.InstrFloat.FInst iL := by
      cases hER with
      | @cast conv _ _ _ _ _ _ _ _ hc =>
        cases conv with
        | CONV_Pure c => cases c <;> simp_all [Equiv.Sim.InstrF5.isFOpD, Equiv.Corr.convTr]
        | _ => simp_all [Equiv.Sim.InstrF5.isFOpD, Equiv.Corr.convTr]
      | _ => simp_all [Equiv.Sim.InstrF5.isFOpD, Equiv.Sim.InstrFloat.FInst]
    have hFE := Equiv.Sim.InstrFloat.fexp_of_corr hER hFI
    obtain ⟨v, -, -, hval, -, -, -, -⟩ :=
      haveI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
      Equiv.Sim.InstrF5Op.instrF5_step (H := LLVM2Lean.IR.Mem) (genv := globals x.st)
        (l := locals x.st) ({} : LLVM2Lean.IR.FpCfg) rfl LLVM2Lean.IR.I2PSlice.stop hE hFE hF hw
    obtain ⟨fr, cs, st, log⟩ := x
    simp only at hcode hval hT ⊢
    let y : VPos := ⟨{ fr with code := c }, cs, withLocals st (Maps.add xid v (locals st)), log⟩
    have hV : Equiv.Whole.RunHypF3.VStep q F ⟨fr, cs, st, log⟩ y :=
      Equiv.Whole.RunHypF3.VStep.instr fr _ c cs st _ log log hcode rfl
        (fun r _ k => Equiv.Sim.InstrF5Op.VRun_instr_opF5 r xid e md fr.va k st v hval) rfl
    have hS5 : S5 q F ⟨fr, cs, st, log⟩ y := by
      refine Equiv.Whole.RelF5.S5.of_noncall hV ?_ ?_ rfl
      · intro i c' hc; simp only at hc; rw [hcode] at hc; cases hc
        exact ⟨rfl, rfl⟩
      · intro i c' hc; simp only at hc; rw [hcode] at hc; cases hc; rfl
    have h := Equiv.Whole.RelF5.oracleFrom_handoff hT hS5 hk
    rwa [Equiv.Whole.RqF5.rqF5_instr (x := ⟨fr, cs, st, log⟩) hcode rfl rfl] at h

namespace Examples

/-! Rule 6. The instance is `snan.ll`'s `%2 = fadd double %0, %1` at `sNaN(1)`, `3.14`
(`InstrF5Examples`), at any position whose head it is: `OracleFrom` forces the oracle's answer at
the counter to be Vellvm's NaN index 4. The mutation is `Orc.zero`: no run from such a position
is answered by it. -/

open Equiv.Sim.InstrF5Examples (x2 dblL hIF hEF hwF tick_sE)
open Equiv.Sim.InstrF5Op.Examples (gE lN ansList_snan opOk_eAdd)
open Equiv.Sim.InstrFloatEx (x0 x1 eAdd iAdd ρN)

/-- **Instance**: at a position whose head is `snan.ll`'s `fadd` on `lN`, `OracleFrom` at counter
`0` answers the `fadd`'s read with index 4 (`InstrF5Op.Examples.ansList_snan`). -/
theorem oracleAt_op5_snan {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {o : FVM.Orc} {x : VPos}
    {md : Equiv.Corr.VMd} {c : code dtyp}
    (hcode : x.top.code = ((IId x2, INSTR_Op eAdd), md) :: c)
    (hl : locals x.st = lN) (hg : globals x.st = gE)
    (hT : OracleFrom (S5 q F) RqF5 o x 0) : o.int 0 = 4 := by
  have hER : Equiv.Corr.ExpInstRel Equiv.Sim.InstrF3.AllocaSimExamples.mE [some x0, some x1] eAdd iAdd := by
    cases hIF; assumption
  have h := oracleAt_op5 (gl := []) hcode hT (hl ▸ hEF) hER opOk_eAdd hwF tick_sE
  rw [hl, hg, ansList_snan] at h
  simpa [tick_sE] using h 0 (by simp)

/-- **Mutation (the oracle)**: `Orc.zero` answers `0`, not `4`, so it is not `OracleFrom` from
such a position: `oracleAt_op5` does not hold vacuously. -/
example {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {md : Equiv.Corr.VMd}
    {c : code dtyp} (hcode : x.top.code = ((IId x2, INSTR_Op eAdd), md) :: c)
    (hl : locals x.st = lN) (hg : globals x.st = gE) :
    ¬ OracleFrom (S5 q F) RqF5 FVM.Orc.zero x 0 := fun hT => by
  have := oracleAt_op5_snan hcode hl hg hT
  simp [FVM.Orc.zero] at this

/-- **Mutation (`opOkD5`)**: `fadd nnan` is outside F5, so `hF` fails on it. -/
example : Equiv.Corr.opOkD5 false [] Equiv.Sim.InstrF5Op.Examples.eAddN = false :=
  Equiv.Sim.InstrF5Op.Examples.not_opOkD5_nnan

end Examples

end Equiv.Whole.WalkOracleF5
