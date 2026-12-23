import Equiv.Whole.UBFreeF4Examples
import Equiv.Whole.AllocF4Off8

/-!
# The `AlignedRunL` control on `global_array.ll`, proved

The residual premise `AlignedRunL` holds on a program, so that the premise is not vacuous.
`UBFreeF4Examples.alignedRunL_global_array_stmt` states it on
`global_array.ll` (`@a = global [3 x i32]`, read by `load i32, ptr %q, align 4` and
`load [3 x i32], ptr @a, align 4`). This file proves it on Vellvm's real run (`Reach4`), with no
assumption.

* `gpos_steps`: from `@main`'s entry, every `VSteps4`-reachable position is in `@main`'s entry
  frame, with the entry's code minus its first `k` instructions, no callers, and an empty log. Each
  of the five heads is a non-call, non-intrinsic, non-`alloca` instruction, so a `VStep4` drops the
  head (`AllocF4Off8.step_shape`) and keeps the log (`logAfter` is the identity off `alloca`;
  `LibCallStep.io` keeps the log, `LibCallStep.intr` has no intrinsic there). At the `ret` nothing
  steps.
* `alignedRunL_global_array`: hence `logG` is `globalLogE` alone, and every entry it gives has the
  alignment of `@a`, `declAlign [3 x i32] [] = 4`. Both loads have access alignment `4`
  (`align 4`), which divides `4`, so `BadAlignL`'s `¬ (k ∣ le.align)` fails at every position. The
  other heads have no access (`headAccess = none`).

The `¬ AlignedRunL` witnesses (`align_bigglobal.ll`, `align_structglobal.ll`, `D-0050.ll`,
`D-0053.ll`) are in `UBFreeF4AlignLExamples`. Standard axioms only.
-/

namespace Equiv.Whole.UBFreeF4AlignGA

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Ctl
open Equiv.Whole.ExamplesRunF4 (F4_global_arrayP F4_global_arrayV lower_F4_global_array)
open Equiv.Whole.GlueF4 (logG withLogG globalLogE Reach4)
open Equiv.Whole.UBFreeF4 (BadAlignL AlignedRunL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

def gaDf : definition dtyp (cfg dtyp) := F4_global_arrayV.m_definitions[0]!
def gaB0 : block dtyp := (blks (df_instrs gaDf))[0]!
def gaG : global dtyp := F4_global_arrayV.m_globals[0]!

set_option maxRecDepth 10000 in
theorem ga_defs : F4_global_arrayV.m_definitions = [gaDf] := by unfold gaDf F4_global_arrayV; rfl
set_option maxRecDepth 10000 in
theorem ga_globs : F4_global_arrayV.m_globals = [gaG] := by unfold gaG F4_global_arrayV; rfl
set_option maxRecDepth 10000 in
theorem ga_find : RM.find (init (df_instrs gaDf)) (ocfg_map (blks (df_instrs gaDf))) = some gaB0 := rfl
theorem ga_da : (declAlign gaG.g_typ []).toNat = 4 := by decide +kernel

abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev gaTy : dtyp := DTYPE_Array false 3 i32
abbrev al4 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev aI : raw_id := Name (string% "a")
abbrev qI : raw_id := Name (string% "q")

/-- `@main`'s code in `global_array.ll`: `gep`, the two `align 4` loads, `extractvalue`, `add`. -/
abbrev gaCode (o1 o4 o5 : exp dtyp) (x1 x2 x3 x4 x5 : raw_id) (m1 m2 m3 m4 m5 : List (metadata dtyp)) :
    code dtyp :=
  [((IId x1, INSTR_Op o1), m1),
    ((IId x2, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qI)) [al4]), m2),
    ((IId x3, INSTR_Load gaTy (ptrT, EXP_Ident (ID_Global aI)) [al4]), m3),
    ((IId x4, INSTR_Op o4), m4), ((IId x5, INSTR_Op o5), m5)]

set_option maxRecDepth 10000 in
theorem ga_code : ∃ o1 o4 o5 x1 x2 x3 x4 x5 m1 m2 m3 m4 m5,
    gaB0.blk_code = gaCode o1 o4 o5 x1 x2 x3 x4 x5 m1 m2 m3 m4 m5 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 10000 in
theorem ga_term : ∃ iid dt op md, gaB0.blk_term = ((iid, TERM_Ret (dt, op)), md) :=
  ⟨_, _, _, _, rfl⟩

/-! ## The reachable positions -/

/-- `@main`'s entry frame with its first `k` instructions run, no callers, and an empty log. -/
def GPos (fr0 : VFrm) (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.term = fr0.term ∧ x.log = (fun _ => none) ∧
    ∃ k, x.top = { fr0 with code := fr0.code.drop k }

/-- At a non-call, non-intrinsic, non-`alloca` head (`hla`), a `VStep4` keeps the log. -/
theorem step_log {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (hli : GlueF4.libIntr? i = none)
    (hla : ∀ s s' (l l' : N → Option LogE), logAfter F i s s' l l' → l' = l)
    (h : GlueF4.VStep4 q F ⟨fr, cs, s, log⟩ y) : y.log = log := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · obtain ⟨s', log', rfl, -, hl'⟩ := RunHypF3Ctl.vstep_instr_inv hc hnc hv
    exact hla _ _ _ _ hl'
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' hn => rw [hc] at hc'; cases hc'; rw [hli] at hn; cases hn
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rfl

set_option maxRecDepth 10000 in
theorem gpos_step {q : mcfg dtyp} {F : FTab} {fr0 : VFrm}
    {o1 o4 o5 : exp dtyp} {x1 x2 x3 x4 x5 : raw_id} {m1 m2 m3 m4 m5 : List (metadata dtyp)}
    (hc0 : fr0.code = gaCode o1 o4 o5 x1 x2 x3 x4 x5 m1 m2 m3 m4 m5)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : GPos fr0 x) (h : GlueF4.VStep4 q F x y) : GPos fr0 y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hk, ht, hl, k, hfr⟩ := hx
  simp only at hk ht hl hfr
  subst hk hl hfr
  have hla : ∀ (i : VInstrT), (∀ t anns x, i.1 ≠ (IId x, INSTR_Alloca t anns)) →
      ∀ s s' (l l' : N → Option LogE), logAfter F i s s' l l' → l' = l := by
    intro i hi s s' l l' h
    unfold logAfter at h
    split at h
    · rename_i x t anns heq; exact absurd heq (hi _ _ _)
    · exact h
  have go : ∀ (i : VInstrT) (c : code dtyp), fr0.code.drop k = i :: c → isCall i = false →
      GlueF4.libIntr? i = none → (∀ t anns x, i.1 ≠ (IId x, INSTR_Alloca t anns)) →
      fr0.code.drop (k + 1) = c → GPos fr0 y := by
    intro i c hc hnc hli hna hc1
    obtain ⟨h1, h2⟩ := AllocF4Off8.step_shape (fr := { fr0 with code := fr0.code.drop k }) hc hnc hli h
    have h3 := step_log (fr := { fr0 with code := fr0.code.drop k }) hc hnc hli (hla i hna) h
    exact ⟨h1, by rw [h2], h3, k + 1, by rw [h2, hc1]⟩
  rw [hc0] at go
  obtain rfl | rfl | rfl | rfl | rfl | hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
  · exact go _ _ rfl rfl rfl (by intros; simp) rfl
  · exact go _ _ rfl rfl rfl (by intros; simp) rfl
  · exact go _ _ rfl rfl rfl (by intros; simp) rfl
  · exact go _ _ rfl rfl rfl (by intros; simp) rfl
  · exact go _ _ rfl rfl rfl (by intros; simp) rfl
  · -- `ret`: nothing steps
    have hc : ({ fr0 with code := fr0.code.drop k } : VFrm).code = [] := by
      show fr0.code.drop k = []; rw [hc0]; exact List.drop_of_length_le (by simp; omega)
    rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ ht0)
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem gpos_steps {q : mcfg dtyp} {F : FTab} {fr0 : VFrm}
    {o1 o4 o5 : exp dtyp} {x1 x2 x3 x4 x5 : raw_id} {m1 m2 m3 m4 m5 : List (metadata dtyp)}
    (hc0 : fr0.code = gaCode o1 o4 o5 x1 x2 x3 x4 x5 m1 m2 m3 m4 m5)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : GPos fr0 x) (h : GlueF4.VSteps4 q F x y) : GPos fr0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (gpos_step hc0 ht0 hx h1)

/-! ## Every logged alignment is `@a`'s -/

/-- With an empty plain log, every `logG` entry is a global's, with that global's declared
alignment. -/
theorem logG_align {q : mcfg dtyp} {x : VPos} (hl : x.log = fun _ => none) {aid : N} {le : LogE}
    (h : logG q x aid = some le) : ∃ g ∈ q.m_globals, le.align = declAlign g.g_typ [] := by
  simp only [logG, hl, Option.none_or, globalLogE] at h
  obtain ⟨g, hg, hf⟩ := List.exists_of_findSome?_eq_some h
  refine ⟨g, hg, ?_⟩
  split at hf
  · split at hf
    · split at hf
      · cases hf; rfl
      · cases hf
    · cases hf
  · cases hf

/-! ## The control -/

set_option maxRecDepth 10000 in
/-- **Rule 6, `AlignedRunL` control**: no position of Vellvm's run of
`global_array.ll` is `BadAlignL`. Its only logged block is `@a`'s (alignment `4`), and both of its
accesses are `align 4`. Unconditional: every premise is a conjunct of `Reach4`. -/
theorem alignedRunL_global_array : UBFreeF4Examples.alignedRunL_global_array_stmt := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -⟩ := hR
  rw [lower_F4_global_array] at he hB
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, -, -, rfl⟩ := he
  rw [ga_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [ga_find] at hfind
  cases hfind
  obtain ⟨o1, o4, o5, x1, x2, x3, x4, x5, m1, m2, m3, m4, m5, hc0⟩ := ga_code
  obtain ⟨iid, dt, op, md, ht0⟩ := ga_term
  rw [lower_F4_global_array] at hs
  have hpos := gpos_steps (fr0 := entryFrm gaDf gaB0 (some va)) hc0 ht0
    ⟨rfl, rfl, rfl, 0, rfl⟩ hs
  obtain ⟨-, -, hl, k, hfr⟩ := hpos
  obtain ⟨t, kk, du, e, v, addr, aid, le, al, hh, -, -, hle, hn, -⟩ := hB
  obtain ⟨g, hg, hal⟩ := logG_align hl hle
  rw [ga_globs, List.mem_singleton] at hg
  subst hg
  rw [hal, ga_da] at hn
  unfold headAccess at hh
  rw [hfr] at hh
  have hc' : (entryFrm gaDf gaB0 (some va)).code = gaCode o1 o4 o5 x1 x2 x3 x4 x5 m1 m2 m3 m4 m5 := hc0
  dsimp only at hh
  rw [hc'] at hh
  have h4 : ∀ t', (accAlign t' [al4]).toNat = 4 := fun _ => rfl
  obtain rfl | rfl | rfl | rfl | rfl | hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
  · cases hh
  · cases hh; exact hn (by rw [h4]; decide)
  · cases hh; exact hn (by rw [h4]; decide)
  · cases hh
  · cases hh
  · rw [List.drop_of_length_le (by simp; omega)] at hh; cases hh

end Equiv.Whole.UBFreeF4AlignGA
