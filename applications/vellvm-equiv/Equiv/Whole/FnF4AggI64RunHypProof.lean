import Equiv.Whole.FnF4AggI64RunHypRun
import Equiv.Whole.FnF4AggI64RunHypPuts
import Equiv.Whole.FnF4VEnt
import Equiv.Whole.FnF4AggI64RunHypEnt
import Equiv.Whole.FnF4AggI64RunHypBad
import Equiv.Whole.FnF4AggI64RunHypFree
import Equiv.Whole.FnF4AggI64RunHypCtl

/-!
# The run hypothesis of `@h0(i64 7)` in F4ca-14, clause by clause

Each of `RunHypF4Call`'s six clauses over every `Reach4Call` position of the memory-using callee
`@h0` of `data/fn-call/fn_call_agg14.ll`. `FnF4AggI64RunHyp.runHyp_h0_7` assembles them.
-/

namespace Equiv.Whole.FnF4AggI64RunHypProof

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole.FnF4AggI64RunHypRun Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000
set_option autoImplicit false

abbrev R := Reach4Call i64P s64 "h0" argsV7

/-! ## Generic facts of the run -/

theorem decls : i64V.m_declarations = [i64V.m_declarations[0]!, i64V.m_declarations[1]!, i64V.m_declarations[2]!] := rfl

/-- The call's entry state binds none of `@h0`'s callees (`@free`, `@llvm.memcpy`, `@malloc` are
Vellvm intrinsics). -/
theorem entry_unbound {s0 : FusedS} (hV : VPreCall (Equiv.Corr.lower i64P) s0) :
    ∀ d ∈ i64V.m_declarations, Maps.lookup (dc_name d) s0.2.2 = none := by
  have hp := inF4_i64
  have hd := Equiv.Corr.lower_F4 i64P hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp corrP_i64
  have hal : ∀ g ∈ (Equiv.Corr.lower i64P).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower i64P).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hmain : h0Df ∈ (Equiv.Corr.lower i64P).m_definitions := by
    rw [lower_i64, fdefs]; exact List.mem_cons_self
  obtain ⟨F', fv', s0', -, -, -, -, -, -, -, -, hI, -, -, -, -, hV'⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_call_entry_F4_runs (Vellvm.Semantics.TopLevel.link_all [i64P] []) (Equiv.Corr.lower i64P) h0Df rfl
      (Equiv.Whole.BaFX.mcfg_ba_F4 i64P hp) (Equiv.Whole.EntryF4.nodup_of_F4D hd)
      (Equiv.Whole.HniFX.hni_of_F4 i64P hp) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain s64 _ rfl argsV7
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det hV hV'
  intro d hdm
  refine hI d (by rw [lower_i64]; exact hdm) ?_
  rw [decls] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl | rfl <;> decide +kernel

/-- Every `Reach4Call` position of `@h0(i64 7)` is an `H0Pos` from the entry, with the call's entry
global environment. -/
theorem reach_pos {F : FTab} {x : VPos} (h : Reach4Call i64P s64 "h0" argsV7 F x) :
    ∃ va st0 s0, VPreCall (Equiv.Corr.lower i64P) s0 ∧ H0Pos (entryFrm h0Df h0B0 (some va)) st0 x ∧
      x.st.2.2 = s0.2.2 := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, ⟨hV, rfl⟩⟩ := h
  obtain ⟨va, σ2, rfl⟩ := h0_entry hE
  exact ⟨va, _, s0, hV, h0pos_steps (h0pos_entry _ _) hS, hS.genv_eq⟩

/-- A global that evaluates is bound. -/
theorem lookup_of_evalTo {F : FTab} {t : Option dtyp} {g : raw_id} {s : FusedS} {v : dvalue}
    (h : EvalTo F t (EXP_Ident (ID_Global g)) s v) : Maps.lookup g s.2.2 = some v := by
  have := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  rw [Equiv.Sim.Call.denote_exp'_global] at this
  exact Equiv.Whole.RelF4.vrun_gread_ret this

/-- The callees of `@h0`'s calls: `@malloc`, `@llvm.memcpy.p0.p0.i64` and `@free`, all declared. -/
theorem call_heads {va : Option _} {k : Nat} (hk : k ≤ 18) {iid : instr_id} {dt : dtyp} {f : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : (entryFrm h0Df h0B0 va).code.drop k = ((iid, INSTR_Call (dt, f) args anns obs), md) :: c) :
    ∃ d ∈ i64V.m_declarations, f = EXP_Ident (ID_Global (dc_name d)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
    hc0, -, -, -, -, -, hq⟩ := h0_code
  have hc0' : (entryFrm h0Df h0B0 va).code = _ := hc0
  rw [hc0'] at hc
  have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
  have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
  rw [decls]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  all_goals simp only [List.drop, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hc
  all_goals try (obtain ⟨rfl, -⟩ := hc; simp [isCall] at *; done)
  all_goals obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := hc
  all_goals simp only [iH6, iCpy, iFree, instr.INSTR_Call.injEq, Prod.mk.injEq] at h
  all_goals obtain ⟨⟨-, rfl⟩, -⟩ := h
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), congrArg (fun n => EXP_Ident (ID_Global n)) (by decide +kernel)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, congrArg (fun n => EXP_Ident (ID_Global n)) (by decide +kernel)⟩
  · exact ⟨_, List.mem_cons_self, congrArg (fun n => EXP_Ident (ID_Global n)) (by decide +kernel)⟩


/-- **No `Bad`** (`FnF4AggI64RunHypBad.c_bad_of`, over `reach_ipos`). -/
theorem c_bad : ∀ F x, R F x → ¬ Bad F (withLogG (Equiv.Corr.lower i64P) x) :=
  FnF4AggI64RunHypBad.c_bad_of

/-- **No `BadConstWrite`** (`FnF4AggI64RunHypCtl.c_constWrite_of`, over `reach_ipos`). -/
theorem c_constWrite : ∀ F x, R F x → ¬ BadConstWrite (Equiv.Corr.lower i64P) F x :=
  FnF4AggI64RunHypCtl.c_constWrite_of

/-- **No `BadBoundMalloc`** (`FnF4AggI64RunHypFree.c_boundMalloc_of`, over `reach_ipos`). -/
theorem c_boundMalloc : ∀ F x, R F x → ¬ BadBoundMalloc F x :=
  FnF4AggI64RunHypFree.c_boundMalloc_of

/-- **No `BadPutsByte`**: `@h0` calls only `@malloc`, `@llvm.memcpy.p0.p0.i64` and `@free`, which are
Vellvm intrinsics, so the call's entry state binds none of them; the callee of a `call` head does not
evaluate, and no `lookup_defn` applies. -/
theorem c_putsByte : ∀ F x, R F x → ¬ BadPutsByte F x := by
  rintro F x h ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, k, d, hc, hf, -⟩
  obtain ⟨va, st0, s0, hV, ⟨-, -, -, n, hn, hcn, -⟩, hg⟩ := reach_pos h
  obtain ⟨dd, hdd, rfl⟩ := call_heads hn (hcn.symm.trans hc)
  have := lookup_of_evalTo hf
  rw [hg, entry_unbound hV dd hdd] at this
  cases this

/-- **No `BadIntrAccess`** (`FnF4AggI64RunHypCtl.c_intrAccess_of`, over `reach_ipos`). -/
theorem c_intrAccess : ∀ F x, R F x → ¬ BadIntrAccess (Equiv.Corr.lower i64P) F x :=
  FnF4AggI64RunHypCtl.c_intrAccess_of

/-- **No `BadFree`** (`FnF4AggI64RunHypFree.c_free_of`, over `reach_ipos`). -/
theorem c_free : ∀ F x, R F x → ¬ BadFree F x :=
  FnF4AggI64RunHypFree.c_free_of

/-- **The run hypothesis** for `@h0(i64 7)`. -/
theorem runHyp : RunHypF4Call i64P s64 "h0" argsV7 :=
  ⟨c_bad, c_constWrite, c_boundMalloc, c_putsByte, c_intrAccess, c_free⟩

end Equiv.Whole.FnF4AggI64RunHypProof
