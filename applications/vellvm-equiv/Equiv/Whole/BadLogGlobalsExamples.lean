import Equiv.Whole.GlueF4
import Equiv.Whole.RunHypF3Reach

/-!
# Rule 6 for `logG`

`GlueF4.RunF3On4` and `Bad4`'s first disjunct read F3's `Bad` over `logG`, the log overlaid with
each global's entry `⟨addr, Store_size g_typ, declAlign g_typ []⟩` (`GlueF4.withLogG`). Without the
overlay a global's block is never in the log, so `BadAlign`/`BadAllocEnd`/`BadInboundsLog` never
fire on a global (D-0009's global variant).

* **Mutation**: `global_i8arr_i32.ll`
  (`@g = global [4 x i8]`, `load i32, ptr @g, align 4`; Vellvm returns a value, LLVM2Lean is UB).
  At its first instruction, with `@g` bound to `(addr, [aid])` and `aid` not logged:
  `Bad` over the plain log fails for an address in range (`not_bad_plain_gP`), and `Bad` over
  `logG` holds (`bad_logG_gP`: `4 ∤ 1`, `@g`'s declared alignment). So the new `RunF3On4` excludes the
  program and the old one did not (`runF3On4_excludes_gP`).
* **Control**: `global_rw.ll` (`@g = global i32 5`, `load i32 … align 4`),
  at its first instruction with `@g` in range: `Bad` over `logG` fails (`not_bad_logG_rP`), so
  the overlay does not exclude an aligned, in-bounds global access. The generic lemma
  `bad_ldG_iff` says exactly when such a load is `Bad`: the log's entry at `@g`'s aid is too small
  or misaligned.

The positions are stated from what the run gives at `@main`'s entry (the code, `@g`'s binding,
an empty log). The `Reach4` instance on the real entry state needs F4's entry pin
(F3's `EntryPin` excludes every entry state with a global). Standard axioms only.
-/

namespace Equiv.Whole.BadLogGlobalsExamples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (logG withLogG globalLogE RunF3On4 Reach4)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_arr : typ_to_dtyp [] (TYPE_Array 4 (TYPE_I 8)) =
    DTYPE_Array false 4 (DTYPE_Base (DTYPE_I 8)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev a4i8 : dtyp := DTYPE_Array false 4 (DTYPE_Base (DTYPE_I 8))
abbrev gName : raw_id := Name (string% "g")
abbrev vId : raw_id := Name (string% "v")
abbrev xId : raw_id := Name (string% "x")
abbrev gOp : exp dtyp := EXP_Ident (ID_Global gName)
abbrev al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
/-- `load i32, ptr @g, align 4` with result `%r`. -/
abbrev ldG (r : raw_id) : instr_id × instr dtyp :=
  (IId r, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, gOp) [al4])

theorem acc4 : accAlign i32 [al4] = 4 := by decide +kernel
theorem ss_i32 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
theorem ss_a4i8 : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp a4i8 = 4 := by decide +kernel
theorem da_a4i8 : declAlign a4i8 [] = 1 := by decide +kernel
theorem ss_i32N : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32 = 4 := by decide +kernel
theorem da_i32 : declAlign i32 [] = 4 := by decide +kernel

/-! ## The two programs -/

def gP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f34probe/global_i8arr_i32.v.ast"
def gV : VProg := vellvm_prog% "fixtures/f34probe/global_i8arr_i32.v.ast"
def rP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F4/global_rw.ll.v.ast"
def rV : VProg := vellvm_prog% "data/p3d-programs/F4/global_rw.ll.v.ast"

theorem inF4_gP : Equiv.Fragment.InF4 gP := by decide +kernel
theorem inF4_rP : Equiv.Fragment.InF4 rP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_gP : lower gP = gV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [gP, gV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

set_option maxRecDepth 10000 in
theorem lower_rP : lower rP = rV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [rP, rV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find]

def gG : global dtyp := gV.m_globals[0]!
def rG : global dtyp := rV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem gV_globals : gV.m_globals = [gG] := by unfold gG gV; rfl
set_option maxRecDepth 10000 in
theorem rV_globals : rV.m_globals = [rG] := by unfold rG rV; rfl
/-- `@g = global [4 x i8]`: store size 4, declared alignment 1. -/
theorem gG_facts : gG.g_ident = gName ∧ gG.g_typ = a4i8 := ⟨rfl, rfl⟩
/-- `@g = global i32`: store size 4, declared alignment 4. -/
theorem rG_facts : rG.g_ident = gName ∧ rG.g_typ = i32 := ⟨rfl, rfl⟩

set_option maxRecDepth 10000 in
/-- `global_i8arr_i32.ll`'s `@main` starts with `%v = load i32, ptr @g, align 4`. -/
theorem gV_head : ∃ md c, (blks (df_instrs gV.m_definitions[0]!))[0]!.blk_code = (ldG vId, md) :: c :=
  ⟨_, _, rfl⟩
set_option maxRecDepth 10000 in
/-- `global_rw.ll`'s `@main` starts with `%x = load i32, ptr @g, align 4`. -/
theorem rV_head : ∃ md c, (blks (df_instrs rV.m_definitions[0]!))[0]!.blk_code = (ldG xId, md) :: c :=
  ⟨_, _, rfl⟩

/-! ## Generic: `Bad` at a load of `@g` -/

/-- A bound global evaluates to its binding. -/
theorem evalTo_global {F : FTab} {t : Option dtyp} {x : raw_id} {s : FusedS} {v : dvalue}
    (h : Maps.lookup x (globals s) = some v) : EvalTo F t (EXP_Ident (ID_Global x)) s v := by
  intro T O r _ k
  rw [Equiv.Sim.Call.denote_exp'_global]
  simp only [bind_vis, bind_ret_l]
  exact r.gread x _ s v h

/-- **`Bad` at `load i32, ptr @g, align 4`** with `@g` bound to `(addr, [aid])` and `addr` in
range: exactly the log's entry at `aid` is misaligned or too small for 4 bytes. -/
theorem bad_ldG_iff (F : FTab) (x : VPos) (r : raw_id) (md : List (metadata dtyp)) (c : code dtyp)
    (addr : Z) (aid : N) (hc : x.top.code = (ldG r, md) :: c)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hr : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64) :
    Bad F x ↔ ∃ le, x.log aid = some le ∧
      (inAlloc (addr.toInt - le.base.toInt) 4 le.size.toNat = false ∨
        ¬ (4 ∣ le.align.toNat ∧ (4 : Int) ∣ addr.toInt - le.base.toInt)) := by
  have hhead : headAccess x = some (i32, 4, DTYPE_Base DTYPE_Pointer, gOp) := by
    rw [headAccess, hc]; show some (i32, accAlign i32 [al4], _, gOp) = _; rw [acc4]
  have hev : ∀ du e v, headAccess x = some (i32, 4, du, e) → EvalTo F (some du) e x.st v →
      ∀ t k, headAccess x = some (t, k, du, e) → t = i32 ∧ k = 4 ∧
        v = Equiv.Ops.vptr (addr, some [aid]) := by
    intro du e v hh he t k hh'
    rw [hhead] at hh hh'
    simp only [Option.some.injEq, Prod.mk.injEq] at hh hh'
    obtain ⟨-, -, rfl, rfl⟩ := hh
    obtain ⟨rfl, rfl, -, -⟩ := hh'
    exact ⟨rfl, rfl, Equiv.Whole.RunHypF3Reach.EvalTo.det he (evalTo_global hg)⟩
  have hdu : ∀ t k du e, headAccess x = some (t, k, du, e) →
      t = i32 ∧ k = 4 ∧ du = DTYPE_Base DTYPE_Pointer ∧ e = gOp := by
    intro t k du e hh; rw [hhead] at hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hh; exact ⟨rfl, rfl, rfl, rfl⟩
  have hptr : ∀ a' aid', ptrOf (Equiv.Ops.vptr (addr, some [aid])) = some (a', aid') → a' = addr ∧ aid' = aid := by
    intro a' aid' h
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have hptr' : ptrOf (Equiv.Ops.vptr (addr, some [aid])) = some (addr, aid) := rfl
  have hev' : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) gOp x.st (Equiv.Ops.vptr (addr, some [aid])) :=
    evalTo_global hg
  constructor
  · rintro ((⟨t, k, du, e, v, a, aid', hh, he, hp, hb⟩ | ⟨t, k, du, e, v, a, aid', le, hh, he, hp, hle, hb⟩) |
      (h | h) | ⟨t, k, du, e, v, a, aid', le, hh, he, hp, hle, hb⟩ |
      ⟨_, _, _, _, _, _, hcode, -⟩)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hdu _ _ _ _ hh
      obtain ⟨-, -, rfl⟩ := hev _ _ _ hh he _ _ hh
      obtain ⟨rfl, rfl⟩ := hptr _ _ hp
      exact absurd ⟨hr.1, by rw [ss_i32]; exact_mod_cast hr.2⟩ hb
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hdu _ _ _ _ hh
      obtain ⟨-, -, rfl⟩ := hev _ _ _ hh he _ _ hh
      obtain ⟨rfl, rfl⟩ := hptr _ _ hp
      exact ⟨le, hle, .inl (by rw [ss_i32] at hb; exact hb)⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hcode⟩ := badInbounds_head (.inl h)
      rw [hc] at hcode; cases hcode
    · obtain ⟨_, _, _, _, _, _, _, _, hcode⟩ := badInbounds_head (.inr h)
      rw [hc] at hcode; cases hcode
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hdu _ _ _ _ hh
      obtain ⟨-, -, rfl⟩ := hev _ _ _ hh he _ _ hh
      obtain ⟨rfl, rfl⟩ := hptr _ _ hp
      exact ⟨le, hle, .inr hb⟩
    · rw [hc] at hcode; cases hcode
  · rintro ⟨le, hle, h | h⟩
    · exact .inl (.inr ⟨i32, 4, _, _, _, addr, aid, le, hhead, hev', hptr', hle, by rw [ss_i32]; exact h⟩)
    · exact .inr (.inr (.inl ⟨i32, 4, _, _, _, addr, aid, le, hhead, hev', hptr', hle, h⟩))

/-! ## Mutation: `global_i8arr_i32.ll` -/

/-- `logG`'s entry at `@g`'s allocation in `global_i8arr_i32.ll`: size 4, alignment 1. -/
theorem logG_gP (x : VPos) (addr : Z) (aid : N)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) :
    logG (lower gP) x aid = some ⟨addr, 4, 1⟩ := by
  simp only [logG, hl, Option.none_or, globalLogE, lower_gP, gV_globals, List.findSome?_cons,
    gG_facts.1, gG_facts.2, hg]
  simp [ptrOf, Equiv.Bridge.VPtr.aid?, ss_a4i8, da_a4i8]

/-- **Mutation, new clause**: at `global_i8arr_i32.ll`'s load, `Bad` over `logG` holds: `@g`'s
alignment is 1 and the load asks for 4. -/
theorem bad_logG_gP (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp) (addr : Z) (aid : N)
    (hc : x.top.code = (ldG vId, md) :: c)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) (hr : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64) :
    Bad F (withLogG (lower gP) x) :=
  (bad_ldG_iff F (withLogG (lower gP) x) vId md c addr aid hc hg hr).2
    ⟨_, logG_gP x addr aid hg hl, .inr fun h => absurd h.1 (by show ¬ 4 ∣ (1 : N).toNat; decide +kernel)⟩

/-- **Mutation, old clause**: at the same position, `Bad` over the plain log fails: a global's
allocation is never in the alloca/malloc log, so the misaligned load was not excluded. -/
theorem not_bad_plain_gP (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp) (addr : Z) (aid : N)
    (hc : x.top.code = (ldG vId, md) :: c)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) (hr : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64) :
    ¬ Bad F x := by
  rw [bad_ldG_iff F x vId md c addr aid hc hg hr]
  rintro ⟨le, hle, -⟩; rw [hl] at hle; cases hle

/-- **The new `RunF3On4` excludes `global_i8arr_i32.ll`** once its load is reached with `@g`
bound in range and unlogged, as at `@main`'s entry. -/
theorem runF3On4_excludes_gP (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp)
    (addr : Z) (aid : N) (hR : Reach4 gP F x) (hc : x.top.code = (ldG vId, md) :: c)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) (hr : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64) :
    ¬ RunF3On4 gP :=
  fun h => h F x hR (bad_logG_gP F x md c addr aid hc hg hl hr)

/-! ## Control: `global_rw.ll` -/

/-- `logG`'s entry at `@g`'s allocation in `global_rw.ll`: size 4, alignment 4. -/
theorem logG_rP (x : VPos) (addr : Z) (aid : N)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) :
    logG (lower rP) x aid = some ⟨addr, 4, 4⟩ := by
  simp only [logG, hl, Option.none_or, globalLogE, lower_rP, rV_globals, List.findSome?_cons,
    rG_facts.1, rG_facts.2, hg]
  simp [ptrOf, Equiv.Bridge.VPtr.aid?, ss_i32N, da_i32]

/-- **Control**: at `global_rw.ll`'s first load, `@g` in range at a 4-aligned address, `Bad` over
`logG` fails: the overlay admits an aligned, in-bounds access to a global. -/
theorem not_bad_logG_rP (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp) (addr : Z) (aid : N)
    (hc : x.top.code = (ldG xId, md) :: c)
    (hg : Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) (hr : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64) :
    ¬ Bad F (withLogG (lower rP) x) := by
  rw [bad_ldG_iff F (withLogG (lower rP) x) xId md c addr aid hc hg hr]
  rintro ⟨le, hle, h⟩
  have : (withLogG (lower rP) x).log aid = some ⟨addr, 4, 4⟩ := logG_rP x addr aid hg hl
  rw [this] at hle; cases hle
  rcases h with h | h
  · simp [inAlloc] at h
  · exact h ⟨by show 4 ∣ (4 : N).toNat; decide +kernel, by simp⟩

end Equiv.Whole.BadLogGlobalsExamples
