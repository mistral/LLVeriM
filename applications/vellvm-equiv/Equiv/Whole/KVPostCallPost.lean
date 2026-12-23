import Equiv.Whole.UBFreeF4VecPadOnlyStmts
import Equiv.Sim.Call

/-!
# `KVPost` of a real caller (`callPost`)

`KVPost F c` (`UBFreeF4VecPadOnlyStmts`) says that a caller's return continuation binds at most
the returned value and keeps the globals. `kvPost_callPost` proves it for every caller whose
continuation is a call instruction's real rest, `Sim.Call.callPost id dt anns md`, under that
instruction's attribute side conditions (no function or return attributes, no `!range`), the
ones `PrefixLockRealCallPrem.realCallPrem_reach4` gives at a `Reach4` call head.

Proof: on `.inr v`, `callPost` runs to `callWrite id v s` (`Sim.Call.VRun_call_post`), and
`RunsTo`'s end is that state (`TauTo_ret_det`); `callWrite` adds only `id ↦ v` to the locals and
keeps `s.2.2`.
-/

namespace Equiv.Whole.KVPostCallPost

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VFrm VCaller RunsTo)
open Equiv.Whole.UBFreeF4VecPadOnly (KVPost)

set_option autoImplicit false

/-- A run of `callPost` on a returned value ends at `callWrite`. -/
theorem runsTo_callPost_inr {F : FTab} (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    {v : dvalue} {s s' : FusedS} (h : RunsTo F (Equiv.Sim.Call.callPost id dt anns md (.inr v)) s () s') :
    s' = Equiv.Sim.Call.callWrite id v s := by
  have h1 := h (VRunner (mcfg_ctx F) Unit) rfl Ret
  have h2 := Equiv.Sim.Call.VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd Ret s v
  simp only [VRunner, VRun_ret] at h1 h2
  have := Equiv.Whole.GlueExamples.TauTo_ret_det h2 h1
  simp only [Prod.mk.injEq, and_true] at this
  exact this.symm

/-- `callWrite` binds at most the returned value and keeps the globals. -/
theorem callWrite_kvPost (id : instr_id) (v : dvalue) (s : FusedS) :
    (Equiv.Sim.Call.callWrite id v s).2.2 = s.2.2 ∧
      ∀ z w, Maps.lookup z (locals (Equiv.Sim.Call.callWrite id v s)) = some w →
        Maps.lookup z (locals s) = some w ∨ w = v := by
  cases id with
  | IVoid n => exact ⟨rfl, fun z w h => .inl h⟩
  | IId x =>
    refine ⟨rfl, fun z w h => ?_⟩
    simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at h
    split at h
    · exact .inr (Option.some.inj h).symm
    · exact .inl h

/-- **`KVPost` of a real caller**: a caller suspended at a call instruction, whose continuation is
the instruction's own rest `callPost`, binds at most the returned value and keeps the globals. -/
theorem kvPost_callPost (F : FTab) (frm : VFrm) (st : FusedS) (id : instr_id) (dt : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none) :
    KVPost F ⟨frm, Equiv.Sim.Call.callPost id dt anns md, st⟩ := by
  intro v s s' h
  rw [runsTo_callPost_inr id dt anns md hfa hra hmd h]
  exact callWrite_kvPost id v s

end Equiv.Whole.KVPostCallPost
