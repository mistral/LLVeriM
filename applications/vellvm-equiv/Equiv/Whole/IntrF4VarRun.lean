import Equiv.Whole.IntrF4ConstRun
import Equiv.Whole.RunHypF3Ctl
/-!
# `memsetvar.ll` has no `BadIntrAccess` position (the instance)

The instance side of `GlueF4.IntrAccessOk` (rule 6) on
`docs/hypotheses/f4-examples/memsetvar.ll` (`@c = global [4 x i8] zeroinitializer`, `@main` =
`call void @llvm.memset.p0.i64(ptr @c, i8 7, i64 4, i1 false); ret i32 0`):

* `vpos_steps`: from `@main`'s entry, the reachable positions are the entry itself, or a position
  whose code is empty (after the `memset`). At the `memset` head, `VStep4`'s `NoLibHead` excludes a
  ghost `VStep.call` (`VStep4.lib_of_intr`), so the step is a `LibCallStep` and drops the call; at
  the empty code with a `ret` terminator nothing steps (`RunHypF3Ctl.vstep_ret_nil`).
* `not_bad_entry`: at the entry, the `memset` writes `4` bytes at `@c`'s address `ga`, which
  `Reach4`'s `GenvPin` places in `(0, lowBound]` (so inside `[0, 2^64)`); the empty entry log reads
  `@c`'s allocation through `globalLogE` (base `ga`, `Store_size [4 x i8] = 4`), so the access is
  inside it; and `@c` is not `constant`.
* `intrAccessOk_var`: hence no reachable position is `BadIntrAccess`. Unconditional (every premise
  is a conjunct of `Reach4`); the mutation is `not_intrAccessOk_const` (`memsetconst.ll`).

Standard axioms only.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory
set_option autoImplicit false

namespace Equiv.Whole.IntrF4Examples

def varDf : definition dtyp (cfg dtyp) := varV.m_definitions[0]!
def varB0 : block dtyp := (blks (df_instrs varDf))[0]!
def varG : global dtyp := varV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem var_defs : varV.m_definitions = [varDf] := by unfold varDf varV; rfl
set_option maxRecDepth 10000 in
theorem var_globs : varV.m_globals = [varG] := by unfold varG varV; rfl
set_option maxRecDepth 10000 in
theorem varG_facts : varG.g_ident = cId ∧ varG.g_typ = c4T ∧ varG.g_constant = false := ⟨rfl, rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem var_facts : RM.find (init (df_instrs varDf)) (ocfg_map (blks (df_instrs varDf))) = some varB0 := rfl
set_option maxRecDepth 10000 in
theorem var_code : ∃ i, varB0.blk_code = [i] ∧
    GlueF4.libIntr? i = some (string% "llvm.memset.p0.i64") := ⟨_, rfl, by with_unfolding_all rfl⟩
set_option maxRecDepth 10000 in
theorem var_term : ∃ iid dt op md, varB0.blk_term = ((iid, TERM_Ret (dt, op)), md) := ⟨_, _, _, _, rfl⟩

set_option maxRecDepth 10000 in
theorem var_head (x : VPos) (h : x.top.code = varB0.blk_code) :
    GlueF4.headMemIntr x = some (.memset, memsetArgs) := by
  unfold GlueF4.headMemIntr; rw [h]; with_unfolding_all rfl

set_option maxRecDepth 10000 in
theorem var_low : Equiv.Ops.MemInvInitF4.lowBound varV < 2 ^ 21 := by decide +kernel

theorem c4T_size : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp c4T = 4 := by decide +kernel

/-! ## The reachable positions -/

/-- The positions of `memsetvar.ll`'s run from an entry with frame `fr0`, state `st0` and the empty
log: the entry itself, or (after the `memset`) a frame with empty code and `fr0`'s terminator. -/
def VarPos (fr0 : VFrm) (st0 : FusedS) (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.term = fr0.term ∧
    ((x.top = fr0 ∧ x.st = st0 ∧ x.log = fun _ => none) ∨ x.top.code = [])

theorem vpos_step {q : mcfg dtyp} {F : FTab} {fr0 : VFrm} {st0 : FusedS} {i0 : VInstrT} {n0 : string}
    (hc0 : fr0.code = [i0]) (hn0 : GlueF4.libIntr? i0 = some n0)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : VarPos fr0 st0 x) (h : GlueF4.VStep4 q F x y) : VarPos fr0 st0 y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hk, ht, hx⟩ := hx
  simp only at hk ht hx
  subst hk
  rcases hx with ⟨rfl, -, -⟩ | hc
  · have hl := GlueF4.VStep4.lib_of_intr (x := ⟨fr, [], s, log⟩) hc0 hn0 h
    cases hl with
    | intr _ _ _ _ _ s' _ log' _ hc' _ _ _ =>
      rw [hc0] at hc'; cases hc'; exact ⟨rfl, rfl, .inr rfl⟩
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
      rw [hc0] at hc'; cases hc'; rw [hn0] at hn'; cases hn'
  · rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ (ht.trans ht0))
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem vpos_steps {q : mcfg dtyp} {F : FTab} {fr0 : VFrm} {st0 : FusedS} {i0 : VInstrT} {n0 : string}
    (hc0 : fr0.code = [i0]) (hn0 : GlueF4.libIntr? i0 = some n0)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : VarPos fr0 st0 x) (h : GlueF4.VSteps4 q F x y) : VarPos fr0 st0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (vpos_step hc0 hn0 ht0 hx h1)

/-! ## The entry is not `BadIntrAccess` -/

set_option maxRecDepth 10000 in
/-- At the `memset` head, with the empty log and `@c` bound to `ga` as `GenvPin` places it, the
call is not `BadIntrAccess`: the `4` bytes are inside `[0, 2^64)` and inside `@c`'s `4`-byte
allocation (read through `globalLogE`), and `@c` is not `constant`. -/
theorem not_bad_entry (F : FTab) (x : VPos) (hc : x.top.code = varB0.blk_code)
    (hlog : x.log = fun _ => none) (ga : Z) (gaid : N)
    (hg : Maps.lookup cId (globals x.st) = some (Equiv.Ops.vptr (ga, some [gaid])))
    (h0 : 0 < ga.toInt)
    (hb : ga.toInt + Equiv.Ops.MainEntryF4.SS c4T ≤ Equiv.Ops.MemInvInitF4.lowBound varV) :
    ¬ GlueF4.BadIntrAccess (lower varP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hh, hmem, h2, hev, hlb, hpos, hv, hptr, hd⟩
  rw [var_head x hc] at hh
  cases hh
  simp only [GlueF4.intrAccesses, List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  simp only [memsetArgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hl4 : EvalTo F (some (DTYPE_Base (DTYPE_I 64)))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))) x.st len4 := by
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (atom_len4 _)
  cases RunHypF3Reach.EvalTo.det hev hl4
  have hc' : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global cId)) x.st
      (Equiv.Ops.vptr (ga, some [gaid])) := by
    intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    refine (r.gread _ _ _ _ hg).trans (.of_eq ?_)
    simp only [ITree.bind_ret_l]
  cases RunHypF3Reach.EvalTo.det hv hc'
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hptr
  obtain ⟨rfl, rfl⟩ := hptr
  simp only [len4, dvalue_to_dvalue_base] at hlb
  cases hlb
  have h4 : (dvalue_base_int_unsigned (DVALUE_I 64 (Integers.repr 64 4))).toInt = 4 := by
    decide +kernel
  rw [h4] at hd
  have hss : Equiv.Ops.MainEntryF4.SS c4T = 4 := by
    simp only [Equiv.Ops.MainEntryF4.SS, c4T_size]; rfl
  rw [hss] at hb
  have hlow := var_low
  rcases hd with hd | ⟨le, hle, hin⟩ | ⟨-, g, gv, gaddr, hgm, hgc, -⟩
  · exact hd ⟨by omega, by omega⟩
  · rw [lower_var] at hle
    simp only [GlueF4.logG, hlog, Option.none_or, GlueF4.globalLogE, var_globs,
      List.findSome?_cons, varG_facts.1, hg, ptrOf, Equiv.Bridge.VPtr.aid?,
      Option.map_some, ite_true, Option.some.injEq] at hle
    subst hle
    rw [varG_facts.2.1, c4T_size] at hin
    simp [RunHypF3.inAlloc] at hin
  · rw [lower_var, var_globs, List.mem_singleton] at hgm
    subst hgm
    rw [varG_facts.2.2] at hgc
    cases hgc

/-! ## The instance -/

set_option maxRecDepth 10000 in
/-- **Instance** (rule 6) of `IntrAccessOk`, unconditional: Vellvm's run of `memsetvar.ll` reaches
only `@main`'s entry (the `memset` head, not `BadIntrAccess` by `not_bad_entry`) and the position
after the `memset` (empty code, no memory intrinsic at its head). -/
theorem intrAccessOk_var : GlueF4.IntrAccessOk varP := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, -, he, hs, -, hgp, -⟩ := hR
  rw [lower_var] at he hgp
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, -, -, rfl⟩ := he
  rw [var_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [var_facts] at hfind
  cases hfind
  obtain ⟨ga, gaid, hg, h0, hb⟩ := hgp varG (by rw [var_globs]; exact List.mem_singleton_self _)
  rw [varG_facts.1] at hg
  rw [varG_facts.2.1] at hb
  obtain ⟨i0, hc0, hn0⟩ := var_code
  obtain ⟨iid, dt, op, md, ht0⟩ := var_term
  have hpos := vpos_steps (fr0 := entryFrm varDf varB0 (some va)) (st0 := callStV s0 σ2 bs)
    hc0 hn0 ht0 ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩ hs
  rcases hpos with ⟨-, -, ⟨htop, hst, hlog⟩ | hc⟩
  · exact not_bad_entry F x (by rw [htop]; rfl) hlog ga gaid (by rw [hst]; exact hg) h0 hb hB
  · obtain ⟨i, args, -, -, -, -, -, -, -, -, -, hh, -⟩ := hB
    simp only [GlueF4.headMemIntr, hc] at hh
    cases hh

end Equiv.Whole.IntrF4Examples
