import Equiv.Whole.ArgvSealedPremsF6
import Equiv.Whole.ArgvSealedF6
import Equiv.Whole.CallDefF5Aux

/-!
# the shared base of `OpDeepAids`' arms

`ArgvSealedPremsF6.OpDeepAids` asks, at a reached head `%id = op`, for an operand of `op` that
*evaluates* (`EvalTo`) to a value carrying the deep id. The arms peel `op`'s denotation into the
operands' sub-runs (`TauTo (VRun ..) (Ret (s1, w))`). This file turns such a sub-run into an
`EvalTo`:
* `atomVal5_of_run` / `atomVal5L_of_run`: an F5 atom (`atomD5`) that runs to `w` has
  `atomVal5 = some w` (the converse of `OpdF5.VRun_atom5`), so `evalTo_of_run` follows by
  `WalkCallF5.evalTo_atom5`;
* `opd_atomD5`: every operand of a reached `op` head is an F5 atom (`atomD5_of_opd`);
* `opDeep_of_opd`: one operand's sub-run plus a deep id of its value gives `OpDeepAids`' conclusion.

The arms are in `ArgvSealedOpDeepA` (arithmetic, comparisons, `select`, `freeze`, `shufflevector`)
and `ArgvSealedOpDeepB` (conversions, `getelementptr`, the element and aggregate operations).
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo RunsTo)
open Vellvm.Semantics.EOU
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Equiv.Whole.RelF4
open Equiv.Sim.VInstr Equiv.Whole.AidsDeep
open Equiv.Sim.OpdF5 (atomVal5 atomVal5L)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

mutual
/-- **An F5 atom's run computes `atomVal5`**: the converse of `OpdF5.VRun_atom5`. -/
theorem atomVal5_of_run (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) (s s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) s) (Ret (s1, v))) :
    atomVal5 (locals s) (globals s) (some dt) e = some v := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      simpa [atomVal5] using vrun_gread_ret hev
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      simpa [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal] using vrun_lread_ret hev
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal, hr]
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    simp [atomVal5, hr]
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
      simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
      simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3]
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, hr]
  | EXP_Undef =>
    rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
  | EXP_Poison =>
    rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, atomVal2, atomVal]
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    rw [atomVal5.eq_1, atomVal5L_of_run ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    rw [atomVal5.eq_2, atomVal5L_of_run ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    rw [atomVal5.eq_3, atomVal5L_of_run ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    rw [atomVal5.eq_4, atomVal5L_of_run ctx gl es (by simpa [Equiv.Corr.atomD5] using h) _ _ _ h1]; rfl
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
theorem atomVal5L_of_run (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) (s s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) s)
      (Ret (s1, vs))) :
    atomVal5L (locals s) (globals s) es = some vs := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    simp [atomVal5L]
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := keepS_atom5 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    rw [atomVal5L, atomVal5_of_run ctx gl t e h.1.2 _ _ _ h1, atomVal5L_of_run ctx gl es h.2 _ _ _ h3]
end

/-- **An F5 atom's sub-run is an `EvalTo`**. -/
theorem evalTo_of_run {F : FTab} {gl : List global_id} {dt : dtyp} {e : exp dtyp}
    (h : Equiv.Corr.atomD5 gl e = true) {s s1 : FusedS} {v : dvalue}
    (hev : TauTo (VRun (mcfg_ctx F) (denote_exp' (some dt) e) s) (Ret (s1, v))) :
    EvalTo F (some dt) e s v :=
  Equiv.Whole.WalkCallF5.evalTo_atom5 (atomVal5_of_run _ gl dt e h s s1 v hev)

/-- **The operands of a reached `op` head are F5 atoms** (`atomD5_of_opd` at the head). -/
theorem opd_atomD5 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c) {o : dtyp × exp dtyp}
    (ho : o ∈ Equiv.Corr.opOpdsD op) :
    Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) o.2 = true := by
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    PrefixLockDefBmap.Reach4.head_in_def (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  have hi0 : ((IId id, INSTR_Op op), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  exact atomD5_of_opd hp hd0 (Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0) hi0 ho

/-- **The per-arm conclusion from one operand's sub-run**: if the operand `o` of a reached `op` head
runs from the head's state to `w`, and `k` is a deep id of `w`, then `k` satisfies `OpDeepAids`'
conclusion. -/
theorem opDeep_of_opd {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c) {o : dtyp × exp dtyp}
    (ho : o ∈ Equiv.Corr.opOpdsD op) {s1 : FusedS} {w : dvalue}
    (hr : TauTo (VRun (mcfg_ctx F) (denote_exp' (some o.1) o.2) x.st) (Ret (s1, w)))
    {k : N} (hk : k ∈ dvAidsDeep w) :
    ∃ o ∈ Equiv.Corr.opOpdsD op, ∃ w, EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w :=
  ⟨o, ho, w, evalTo_of_run (opd_atomD5 hp hx hc ho) hr, hk⟩

end Equiv.Whole.ArgvSealedF6
