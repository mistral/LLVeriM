import Equiv.Whole.GlueF6FullRet1
import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Whole.EntryF6VEntryPin
import Equiv.Whole.FnF4Examples
import Equiv.Whole.F6Examples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.AAWitnessRetNoObs
import Equiv.Whole.NoFrag4Boundary
import Equiv.Whole.BaFX
import Equiv.Whole.HniFX
import Equiv.Whole.F6Corpus

/-!
# `RunHypF6` on `argc_store_a4.ll`, through the template

`argc_store_a4.ll`
(`docs/hypotheses/argc-drop-lockex/`) is

    @g = global i32 0
    define i32 @main(i32 %argc, ptr %argv) {
      store i32 %argc, ptr @g, align 4
      %v = load i32, ptr @g, align 4
      ret i32 %v }

the program of `ArgvStrAccInstReached.as_strAcc_inst_reached`,
whose `hrun : RunHypF6 asP` premise this file discharges. The route is
`RunHypTplF6.runHypF6_of_tpl`, as in `RunHypF6Mainargs.runHypF6_mainargs`, with a per-index table:

* `asLayout`: `@main`'s single block `asB0`, with no call (`nouser`).
* `GA x a aid`: `@g` is bound to `(a, some [aid])`, the 4 bytes at `a` are owned by `aid`,
  `a + 4 ≤ 2^64`, and the run's log has no entry for `aid`. This fact holds for any
  single-global program whose code does not free or reallocate the global.
* `asI`: at index 0 (the `store`), `%argc` is an `i32`; at indices 0 and 1, `GA`. `as_entry` reads
  `@g`'s slot from `interpreter_main_entry_runs6`'s table `AInv` and its bound from
  `EntryPin4.bounds` (below `lowBound < 100`); `%argc` is `mainArgs`' first value. `as_instr`
  keeps `GA` across the `store` (`RelF4.store_run_inv`, `KeepsOwn`). `TplJump` is void (`ret`).
* `headOk_st` / `headOk_ld`: both accesses are `i32`, `align 4`, through `@g` at offset 0, so
  they are not `Bad` (`FnF4Examples.FnCallRH.access_bad_okE`), not wild or dangling (`ga_wd`). The
  stored value is an integer and the load type is pointer-free (`BadPtrMix` fails). `@g` is not
  `constant`, and there is no call, malloc, free, alloca or gep. The empty tail is
  `GlueF6FullRet1.headOk_nil`.
* `notBadPlaceInit_as`: `NotBadPlaceInitGen.notBadPlaceInit_gen6` with `globalsSized_as`.
* `runHypF6_as : RunHypF6 asP`. Three standard axioms.

The unconditional corollary is `ArgvStrAccInstReached.as_strAcc_inst_reached'`
(`as_strAcc_inst_reached` with `hrun := runHypF6_as`). That file opens this
file's program declarations, so there is one `asP`.
-/

namespace Equiv.Whole.RunHypF6ArgcStore
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.RunHypF3Reach (ptrT i32 al4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section corpus
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Sim

def asP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-lockex/argc_store_a4.ll.v.ast"
def asV : VProg := vellvm_prog% "docs/hypotheses/argc-drop-lockex/argc_store_a4.ll.v.ast"
def asM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-lockex/argc_store_a4.ll"

theorem inF6_as : Equiv.Fragment.InF6 asP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_as : lower asP = asV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [asP, asV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩ <;> (rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option])

theorem corrP_as : CorrP asP asM :=
  ⟨lower_as ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end corpus

/-! ## The program -/

/-- `@g`. -/
abbrev gId : raw_id := Name (string% "g")
abbrev gE : exp dtyp := EXP_Ident (ID_Global gId)
abbrev argcId : raw_id := Name (string% "argc")
abbrev vId : raw_id := Name (string% "v")

def asDf : definition dtyp (cfg dtyp) := asV.m_definitions[0]!
def asB0 : block dtyp := (blks (df_instrs asDf))[0]!
def asG : global dtyp := asV.m_globals[0]!

set_option maxRecDepth 10000 in
theorem as_facts : asV.m_definitions = [asDf] ∧ asV.m_globals = [asG] ∧
    RM.find (init (df_instrs asDf)) (ocfg_map (blks (df_instrs asDf))) = some asB0 ∧
    (df_args asDf).length = 2 ∧ dc_name (df_prototype asDf) = Name (string.ofString "main") ∧
    (∃ m1 m2, asB0.blk_code =
      [((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local argcId)) (ptrT, gE) [al4]), m1),
       ((IId vId, INSTR_Load i32 (ptrT, gE) [al4]), m2)]) ∧
    ∃ iid t op md, asB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨by unfold asDf asV; rfl, by unfold asG asV; rfl, rfl, by unfold asDf asV; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold asDf asV; rfl, ⟨_, _, by unfold asB0 asDf asV; rfl⟩,
    _, _, _, _, by unfold asB0 asDf asV; rfl⟩

theorem asG_facts : asG.g_ident = gId ∧ asG.g_typ = i32 ∧ asG.g_constant = false ∧
    asG.g_alias = false ∧ g_align asG = none ∧ (g_unnamed_addr asG).isSome = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> decide +kernel


/-! ## The layout and the table -/

theorem as_code : ∃ m1 m2, asB0.blk_code =
    [((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local argcId)) (ptrT, gE) [al4]), m1),
     ((IId vId, INSTR_Load i32 (ptrT, gE) [al4]), m2)] := as_facts.2.2.2.2.2.1

/-- `argc_store_a4.ll`'s layout: one block, `asB0`, with no call. -/
def asLayout : Layout asP where
  df := asDf
  b0 := asB0
  bs := [asB0]
  defs := by rw [lower_as]; exact as_facts.1
  find0 := as_facts.2.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨m1, m2, hc⟩ := as_code
    rw [hc] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact .inl rfl

/-- **`@g`'s slot**: `@g` is bound to `(a, some [aid])` in `[0, 2^64 - 4]`, its 4 bytes are owned by
`aid`, and `aid` has no entry in the run's log (so `logG` reads `@g`'s `globalLogE` entry). -/
def GA (x : VPos) (a : Z) (aid : N) : Prop :=
  Maps.lookup gId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
  0 ≤ a.toInt ∧ a.toInt + 4 ≤ 2 ^ 64 ∧
  (∀ i : Nat, i < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) ∧
  x.log aid = none

/-- **The table**: index `k ≤ 2`; `%argc` is an `i32` at the `store` (`k = 0`); `@g`'s slot at the
`store` and the `load` (`k ≤ 1`). -/
def asI (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k ≤ 2 ∧ (k = 0 → ∃ n, Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 n))) ∧
    (k ≤ 1 → ∃ a aid, GA x a aid)

theorem as_jump : TplJump asLayout asI := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [asB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := as_facts.2.2.2.2.2.2
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

theorem lowBound_as : Equiv.Ops.MemInvInitF4.lowBound (lower asP) < 100 := by
  rw [lower_as]; decide +kernel

set_option maxRecDepth 100000 in
/-- **The entry**: `interpreter_main_entry_runs6`'s table `AInv` binds `@g` to a positive address
whose 4 bytes its id owns, below `lowBound` (`EntryPin4.bounds`); `@main` has exactly two
parameters, so the varargs block is empty and keeps the memory; the entry log is empty; `%argc` is
`mainArgs`' first value. -/
theorem as_entry : TplEntry asLayout asI := by
  intro F fv a s0 x0 he _ hP
  obtain ⟨hdf, hglob, hfind, hlen, -, -, -⟩ := as_facts
  have hnd := Equiv.Whole.EntryF6.nodup_of_F6 inF6_as
  have hal := Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 inF6_as
  have hv : ∀ g ∈ (lower asP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    rw [lower_as]; decide +kernel
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_as corrP_as
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 asP inF6_as
  have hni := Equiv.Whole.HniFX.hni_of_F6 asP inF6_as
  have hmain : asDf ∈ (lower asP).m_definitions := by
    rw [lower_as, hdf]; exact List.mem_singleton_self _
  obtain ⟨-, -, a1, s0', -, -, -, -, -, -, -, -, -, -, -, -, hA, s1, ra, rb⟩ :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 (link_all [asP] []) (lower asP) asDf rfl
      hba hnd hni hal hv hgi hmain (by rw [Equiv.Sim.VMainF1.main_str]; unfold asDf asV; rfl)
  have hV' : Equiv.Ops.MemInvInitF4.VPre (lower asP) s0' := ⟨s1, a1, ra, rb⟩
  obtain rfl := GlueF4.vpre_det hV' hP.1
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hP.1).bounds.1
  have hm : (gId, i32) ∈ Equiv.Ops.MainEntryF4.declTab ((lower asP).m_declarations ++
      (lower asP).m_definitions.map df_prototype) ++ Equiv.Ops.MainEntryF4.globTab (lower asP).m_globals := by
    apply List.mem_append_right
    rw [lower_as, hglob]
    simp [Equiv.Ops.MainEntryF4.globTab, asG_facts.1, asG_facts.2.1]
  obtain ⟨ga, gaid, hl, hpos, -, -, how⟩ := hA.2.2.1 _ hm
  simp only at hl how
  rw [AAWitnessRetNoObs.ss32] at how
  obtain ⟨mb3, h3⟩ := how 3 (by omega)
  have hlt := (hK _ _ h3).2
  simp only [Z.toInt_ofInt] at hlt
  have hlb := lowBound_as
  -- the varargs block
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hVa, hVs, rfl⟩ := he
  rw [lower_as, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _
    (by rw [hP.2.2.2]; simp [Equiv.Sim.VInstr.mainArgs, hlen])] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hVa.symm.trans (Equiv.Sim.VInstr.alloca_ok _))
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hVs.symm.trans (Equiv.Sim.VInstr.store_ok _ _))
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  refine ⟨by omega, fun _ => ⟨Vellvm.Numeric.Integers.repr 32 1, ?_⟩, fun _ => ⟨ga, gaid, hl, by omega, by omega, how, rfl⟩⟩
  rw [hP.2.2.2]
  unfold asDf asV
  rfl

/-- **The `store` keeps `@g`'s slot**: the globals and the log are unchanged, and a `store` keeps
every byte's owner (`KeepsOwn`). -/
theorem ga_store {F : FTab} {m1 : List (metadata dtyp)} {x : VPos} {c : code dtyp} {s' : FusedS}
    {log' : N → Option LogE} {n : Vellvm.Numeric.Integers.bit_int 32} {a : Z} {aid : N}
    (hn : Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 n))) (hG : GA x a aid)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local argcId)) (ptrT, gE) [al4]),
      m1) x.top.va) x.st () s')
    (hla : logAfter F ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local argcId)) (ptrT, gE) [al4]), m1)
      x.st s' x.log log') :
    GA ⟨{ x.top with code := c }, [], s', log'⟩ a aid := by
  obtain ⟨hl, h0, h1, hown, hlog⟩ := hG
  have hla' : log' = x.log := hla
  obtain ⟨σ', hR, rfl⟩ := Equiv.Whole.RelF4.store_run_inv F 0 i32 ptrT
    (EXP_Ident (ID_Local argcId)) gE [al4] m1 x.top.va x.st s' _ _ rfl
    (by rw [Equiv.Whole.NoFrag4Boundary.atomVal4_local]; exact hn) hl hr
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store i32 (DVALUE_Base (DVALUE_Pointer (a, some [aid])))
      (DVALUE_Base (DVALUE_I 32 n)))) := by
    simp only [handle_memoryM]; keeps_own
  have hown' := (hk x.st.1 σ' () hR).2
  refine ⟨hl, h0, h1, fun i hi => ?_, by rw [hla']; exact hlog⟩
  obtain ⟨mb, hmb⟩ := hown i hi
  have e := hown' (Z.ofInt (a.toInt + i))
  rw [hmb] at e
  cases h : read_byte_raw_mem (Equiv.Ops.memV σ') (Z.ofInt (a.toInt + i)) with
  | none => rw [h] at e; cases e
  | some q =>
    rw [h] at e
    obtain ⟨q1, q2⟩ := q
    simp only [Option.map_some, Option.some.injEq] at e
    subst e
    exact ⟨q1, rfl⟩

theorem as_instr : TplInstr asLayout asI := by
  intro F b k x i c s' log' hb _ _ hd hI hr hla _
  have hb : b ∈ [asB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨hk, h0, h1⟩ := hI
  obtain ⟨m1, m2, hblk⟩ := as_code
  rw [hblk] at hd
  rcases k with _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨n, hn⟩ := h0 rfl
    obtain ⟨a, aid, hG⟩ := h1 (by omega)
    exact ⟨by omega, fun h => absurd h (by omega), fun _ => ⟨a, aid, ga_store hn hG hr hla⟩⟩
  · exact ⟨by omega, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · simp at hd

/-- **Every reached position of `argc_store_a4.ll` satisfies the table.** -/
theorem reach_asI : ∀ F x, Reach6 asP F x → TInv asLayout asI x :=
  reach6_tpl asLayout asI as_entry as_instr (tplLib_of_callFree asLayout (fun b hb i hi => by
    have hb : b ∈ [asB0] := hb
    rw [List.mem_singleton] at hb; subst hb
    obtain ⟨m1, m2, hc⟩ := as_code
    rw [hc] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl) asI) as_jump

/-! ## Heads -/

/-- `@g`'s entry in the log with globals: `x.log` has none, so `globalLogE`'s (4 bytes, align 4). -/
theorem ga_logG {x : VPos} {a : Z} {aid : N} (h : GA x a aid) :
    GlueF4.logG (lower asP) x aid = some ⟨a, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32,
      declAlign i32 []⟩ := by
  obtain ⟨hl, -, -, -, hlog⟩ := h
  unfold GlueF4.logG GlueF4.globalLogE
  rw [hlog, lower_as, as_facts.2.1]
  simp only [List.findSome?_cons, List.findSome?_nil, Option.none_or, asG_facts.1, asG_facts.2.1]
  rw [show Maps.lookup gId (globals x.st) = _ from hl]
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, ↓reduceIte]

/-- An `i32`, `align 4` access through `@g`'s slot is not `Bad` over `withLogG`. -/
theorem ga_notBad {F : FTab} {x : VPos} {a : Z} {aid : N}
    (hA : headAccess (GlueF4.withLogG (lower asP) x) = some (i32, accAlign i32 [al4], ptrT, gE))
    (hG : GA x a aid) : ¬ Bad F (GlueF4.withLogG (lower asP) x) := by
  refine Equiv.Whole.FnF4Examples.FnCallRH.access_bad_okE a aid _ hA
    (Equiv.Whole.FnF4Examples.SetpH.evalTo_global hG.1) (ga_logG hG) hG.2.1
    (by rw [AAWitnessRetNoObs.ss32]; exact hG.2.2.1) ?_ ?_
  · simp only [Int.sub_self]; decide +kernel
  · simp only [Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩

/-- An access through `@g` only, at `@g`'s slot, is neither wild nor dangling. -/
theorem ga_wd {F : FTab} {x : VPos} {a : Z} {aid : N} (hO : headAccessOps x = [(ptrT, gE)])
    (hG : GA x a aid) : ¬ BadWild F x ∧ ¬ BadDangling F x := by
  have hev : EvalTo F (some ptrT) gE x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
    Equiv.Whole.FnF4Examples.SetpH.evalTo_global hG.1
  refine ⟨?_, ?_⟩
  · rintro ⟨o, p, ho, he, hw⟩
    rw [hO, List.mem_singleton] at ho; subst ho
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det he hev
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this; cases hw
  · rintro ⟨o, v, c, aid', ho, he, hp, hnl⟩
    rw [hO, List.mem_singleton] at ho; subst ho
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det he hev] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨mb, hb⟩ := hG.2.2.2.1 0 (by omega)
    exact hnl ⟨_, mb, hb⟩

set_option maxRecDepth 100000 in
theorem unnamed_as (F : FTab) (x : VPos) : ¬ BadUnnamedObs (lower asP) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [lower_as]; decide +kernel)
    (by rw [lower_as]; decide +kernel) F x

theorem constWrite_as (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower asP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, hc, -⟩
  rw [lower_as, as_facts.2.1, List.mem_singleton] at hg
  subst hg
  rw [asG_facts.2.2.1] at hc
  cases hc

set_option maxRecDepth 10000 in
/-- **`HeadOk` at `store i32 %argc, ptr @g, align 4`**: an in-range, aligned access to `@g`'s slot
of an integer (no pointer leaf). -/
theorem headOk_st {F : FTab} {x : VPos} {m : List (metadata dtyp)} {c : code dtyp}
    {n : Vellvm.Numeric.Integers.bit_int 32} {a : Z} {aid : N}
    (hc : x.top.code = ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local argcId)) (ptrT, gE) [al4]), m) :: c)
    (hn : Maps.lookup argcId (locals x.st) = some (DVALUE_Base (DVALUE_I 32 n))) (hG : GA x a aid) :
    HeadOk (lower asP) F x := by
  have hcw : (GlueF4.withLogG (lower asP) x).top.code =
      ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local argcId)) (ptrT, gE) [al4]), m) :: c := hc
  have hO : headAccessOps x = [(ptrT, gE)] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  obtain ⟨hW, hD⟩ := ga_wd (F := F) hO hG
  refine HeadOk.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    (ga_notBad (by unfold headAccess; rw [hcw]) hG) (constWrite_as F x) ?_ ?_ ?_ hW (unnamed_as F x) hD ?_ ?_
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a', h, hev, hav, -⟩
    rw [hc] at h
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at h
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := h
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (F6RunHypInstClauses.evalTo_local hn)] at hav
    cases hav
  · rintro ⟨id, t, e, sz, md, c', a', h, -⟩
    rw [hc] at h; cases h
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a', vs, steps, h, -⟩
    rw [hc] at h; cases h

set_option maxRecDepth 10000 in
/-- **`HeadOk` at `%v = load i32, ptr @g, align 4`**: an in-range, aligned access to `@g`'s slot,
of a pointer-free type. -/
theorem headOk_ld {F : FTab} {x : VPos} {m : List (metadata dtyp)} {c : code dtyp} {a : Z} {aid : N}
    (hc : x.top.code = ((IId vId, INSTR_Load i32 (ptrT, gE) [al4]), m) :: c) (hG : GA x a aid) :
    HeadOk (lower asP) F x := by
  have hcw : (GlueF4.withLogG (lower asP) x).top.code =
      ((IId vId, INSTR_Load i32 (ptrT, gE) [al4]), m) :: c := hc
  have hO : headAccessOps x = [(ptrT, gE)] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  obtain ⟨hW, hD⟩ := ga_wd (F := F) hO hG
  refine HeadOk.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    (ga_notBad (by unfold headAccess; rw [hcw]) hG) ?_ ?_ ?_ ?_ hW (unnamed_as F x) hD
    (not_badPtrMix_of_ptrFree F x vId i32 ptrT _ [al4] m c hc (by decide +kernel)) ?_
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, h, -⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a', h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, t, e, sz, md, c', a', h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a', vs, steps, h, -⟩
    rw [hc] at h; cases h

/-- **`HeadOk` at every index of the table**: the `store`, the `load`, and the empty tail. -/
theorem headOk_asI : ∀ F x (b : block dtyp) (k : Nat), Reach6 asP F x → b ∈ asLayout.bs →
    x.callers = [] → x.top.code = b.blk_code.drop k → asI b k x → HeadOk (lower asP) F x := by
  intro F x b k _ hb _ hcode hI
  have hb : b ∈ [asB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨m1, m2, hblk⟩ := as_code
  rw [hblk] at hcode
  obtain ⟨hk, h0, h1⟩ := hI
  rcases k with _ | _ | _ | k
  · obtain ⟨n, hn⟩ := h0 rfl
    obtain ⟨a, aid, hG⟩ := h1 (by omega)
    exact headOk_st hcode hn hG
  · obtain ⟨a, aid, hG⟩ := h1 (by omega)
    exact headOk_ld hcode hG
  · exact GlueF6FullRet1.headOk_nil hcode
  · omega

/-! ## Module initialisation -/

open Equiv.Whole.NotBadPlaceInitGen (GlobalsSized) in
set_option maxRecDepth 100000 in
/-- `@g` (an `i32` global, no `align`) is `GlobalsSized`: alloc size 4 = store size 4, alignment
4 ∣ 4. -/
theorem globalsSized_as : GlobalsSized (lower asP) := by
  intro g hg tl htl
  rw [lower_as, as_facts.2.1, List.mem_singleton] at hg
  subst hg
  obtain ⟨-, hty, -, -, hga, -⟩ := asG_facts
  rw [hty] at htl ⊢
  have h0 : Equiv.Bridge.toTy? i32 = some (.int 32) := rfl
  rw [h0] at htl
  cases htl
  unfold globalAlignL
  rw [hga]
  exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `argc_store_a4.ll`**
(`NotBadPlaceInitGen.notBadPlaceInit_gen6` with `globalsSized_as`). -/
theorem notBadPlaceInit_as (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower asP) F s0 a) : ¬ BadPlaceInit (lower asP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen6 (by rw [lower_as]; decide +kernel)
    (by rw [lower_as]; decide +kernel) (by rw [lower_as]; decide +kernel)
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_as corrP_as)
    (by rw [lower_as]; decide +kernel) (by rw [lower_as]; decide +kernel) _ asDf rfl
    (by rw [lower_as, as_facts.1]; simp) as_facts.2.2.2.2.1
    (by have := lowBound_as; unfold argvLow; omega) globalsSized_as F s0 a hP

/-! ## `RunHypF6` -/

/-- **`RunHypF6` on `argc_store_a4.ll`**, by the template: the table `asI` (`reach_asI`), its heads
(`headOk_asI`) and the initialisation arm `notBadPlaceInit_as`. -/
theorem runHypF6_as : RunHypF6 asP :=
  runHypF6_of_tpl asLayout asI reach_asI headOk_asI
    (fun F _ a s0 _ _ _ hP => notBadPlaceInit_as F s0 a hP)

end Equiv.Whole.RunHypF6ArgcStore
