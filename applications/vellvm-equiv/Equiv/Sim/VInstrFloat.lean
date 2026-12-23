import Equiv.Sim.VInstr

/-!
# Vellvm's floating-point operations, one instruction per step

The F5 counterpart of `Equiv/Sim/VInstr.lean`'s `opVal` / `VRun_op`, for the floating-point
operations that `opVal` does not cover. The F1 glue dispatches to `VRun_opF` for these expressions.

* `bitcastV t₁ v t₂`: `convert`'s `CONV_Bitcast` branch as an `EOU` (`Conversion.lean:253-261`):
  the value itself at equal types, the bytes read back at another type of the same bit size, an
  error otherwise.
* `opValF l e`: the `EOU` result of an F5 operation whose operands are atoms (`atomVal`):
  `OP_FBinop` (`eval_fop`), `OP_Fneg` (`eval_fneg`), `OP_FCmp` (`eval_fcmp`), the pure conversions
  (`convert_pure`; F5 uses `fpext`, `fptrunc`, `uitofp`, `sitofp`, `fptoui`, `fptosi`) and
  `bitcast` (`bitcastV`). Vellvm ignores every fast-math flag (`Denotation.lean:311-325`), so
  `opValF` ignores them too.
* `denote_exp'_fbinop`, `_fneg`, `_fcmp`, `_conv'`, `_bitcast`: the `denote_exp'` equations.
* `VRun_opF`: the operation evaluates its atom operands, then is its `EOU` result (`opValF`), after
  finitely many `Tau`s with the state unchanged, for every `Runner` (as `VRun_op`).
* `VRun_instr_opF`, `VRun_instr_opF_ub`: the instruction `%id = op` (as `VRun_instr_op`).

These are tool equations about Vellvm only, not equivalence statements.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr
set_option autoImplicit false

namespace Equiv.Sim.VInstrFloat

section VRunSec
variable [Pa : Params]
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `convert`'s `CONV_Bitcast` branch (`Conversion.lean:253-261`) as an `EOU`. -/
def bitcastV (t₁ : dtyp) (v : dvalue) (t₂ : dtyp) : EOU dvalue :=
  if dtyp_eqb t₁ t₂ then raise_ret v
  else if N.eqb (@Vellvm.Semantics.Interfaces.Sizeof.bit_sizeof_dtyp Pa.SIZE t₁)
      (@Vellvm.Semantics.Interfaces.Sizeof.bit_sizeof_dtyp Pa.SIZE t₂) then do
    let bytes ← Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t₁ v none
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue bytes t₂
  else raise_error (string% "unequal bitsize in cast")

theorem convert_bitcastV (t₁ t₂ : dtyp) (v : dvalue) :
    (Vellvm.Semantics.Operations.Conversion.convert .CONV_Bitcast t₁ v t₂ : MCFGtop dvalue)
      = EOU_to_itree (bitcastV t₁ v t₂) := by
  simp only [Vellvm.Semantics.Operations.Conversion.convert, bitcastV]
  split
  · rfl
  · rename_i h1
    split <;> rfl

theorem denote_exp'_fbinop (fop : fbinop) (fm : List fast_math) (dt : dtyp) (a b : exp dtyp) :
    denote_exp' none (OP_FBinop fop fm dt a b) =
      ITree.bind (denote_exp' (some dt) a) (fun v1 => ITree.bind (denote_exp' (some dt) b) (fun v2 =>
        EOU_to_itree (eval_fop fop dt v1 v2))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_fneg (fm : List fast_math) (dt : dtyp) (a : exp dtyp) :
    denote_exp' none (OP_Fneg fm (dt, a)) =
      ITree.bind (denote_exp' (some dt) a) (fun v => EOU_to_itree (eval_fneg dt v)) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_fcmp (c : fcmp) (fm : List fast_math) (dt : dtyp) (a b : exp dtyp) :
    denote_exp' none (OP_FCmp c fm dt a b) =
      ITree.bind (denote_exp' (some dt) a) (fun v1 => ITree.bind (denote_exp' (some dt) b) (fun v2 =>
        EOU_to_itree (eval_fcmp c dt v1 v2))) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem denote_exp'_bitcast (dt dt' : dtyp) (a : exp dtyp) :
    denote_exp' none (OP_Conversion .CONV_Bitcast dt a dt') =
      ITree.bind (denote_exp' (some dt) a) (fun v => EOU_to_itree (bitcastV dt v dt')) := by
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, convert_bitcastV, withCall_EOU]

/-- The result of an F5 floating-point operation whose operands are atoms, in the local
environment `l` (`none` when an operand is not an atom with a value, or for another operation;
`VInstr.opVal` covers the F0 ones, the pure integer conversions included). -/
def opValF (l : local_env) : exp dtyp → Option (EOU dvalue)
  | OP_FBinop fop _ dt a b => do
      let v1 ← atomVal l (some dt) a
      let v2 ← atomVal l (some dt) b
      pure (eval_fop fop dt v1 v2)
  | OP_Fneg _ (dt, a) => do
      let v ← atomVal l (some dt) a
      pure (eval_fneg dt v)
  | OP_FCmp c _ dt a b => do
      let v1 ← atomVal l (some dt) a
      let v2 ← atomVal l (some dt) b
      pure (eval_fcmp c dt v1 v2)
  | OP_Conversion (CONV_Pure c) dt a dt' => do
      let v ← atomVal l (some dt) a
      pure (Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt')
  | OP_Conversion .CONV_Bitcast dt a dt' => do
      let v ← atomVal l (some dt) a
      pure (bitcastV dt v dt')
  | _ => none

/-- **An F5 operation evaluates its atom operands, then is its `EOU` result** (`opValF`), after
finitely many `Tau`s, with the state unchanged. -/
theorem VRun_opF {R O : Type} (r : Runner R O) (op : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (res : EOU dvalue) (h : opValF (locals s) op = some res) :
    TauTo (r.run (ITree.bind (denote_exp' none op) k) s) (r.run (ITree.bind (EOU_to_itree res) k) s) := by
  unfold opValF at h
  split at h
  · rename_i fop fm dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_fbinop, bind_bind]
    refine (VRun_atom r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom r _ _ _ s v2 h2
  · rename_i fm dt a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_fneg, bind_bind]
    exact VRun_atom r _ _ _ s v h1
  · rename_i c fm dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_fcmp, bind_bind]
    refine (VRun_atom r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom r _ _ _ s v2 h2
  · rename_i c dt a dt'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_conv, bind_bind]
    exact VRun_atom r _ _ _ s v h1
  · rename_i dt a dt'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_bitcast, bind_bind]
    exact VRun_atom r _ _ _ s v h1
  · cases h

/-- **An F5 instruction `%id = op` whose result is a value writes it to the local environment.** -/
theorem VRun_instr_opF {R O : Type} (r : Runner R O) (id : raw_id) (op : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (v : dvalue)
    (h : opValF (locals s) op = some (raise_ret v)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op op), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add id v (locals s)))) := by
  rw [denote_instr_op, bind_bind]
  refine (VRun_opF r op _ s _ h).trans ?_
  rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-- **An F5 instruction whose result is undefined behaviour is undefined behaviour.** -/
theorem VRun_instr_opF_ub {R O : Type} (r : Runner R O) (id : raw_id) (op : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (m : string)
    (h : opValF (locals s) op = some (raise_ub m)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op op), md) va) k) s) (raiseUB m) := by
  rw [denote_instr_op, bind_bind]
  refine (VRun_opF r op _ s _ h).trans ?_
  rw [VRun_EOU_ub]; exact .refl _

end VRunSec

end Equiv.Sim.VInstrFloat
