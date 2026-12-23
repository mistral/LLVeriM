import Equiv.Whole.IntrF4ConstRun

/-!
# rule 6 for `BadIntrAccess` over `logG`

`GlueF4.BadIntrAccess`'s allocation-end disjunct reads `logG` (`x.log` overlaid with each global's
entry `⟨addr, Store_size g_typ, declAlign g_typ []⟩`), as `RunF3On4`/`Bad4` do for `load`/`store`.
Plain `x.log` never holds a global's allocation.

* **Mutation**: `docs/hypotheses/f4-examples/memsetover.ll`, `memsetvar.ll` with the length `8`:
  `memset` of `8` bytes into `@c = global [4 x i8]` (in F4 with `CorrP`; LLVM2Lean at `Orc.zero` is
  UB "out-of-bounds access", Vellvm is UB too). At its `memset`, with `@c` bound to `(addr, [aid])`
  and `aid` unlogged (as at `@main`'s entry), `BadIntrAccess` holds by its allocation-end disjunct
  over `logG` (`bad_over_at`: `8 > Store_size [4 x i8] = 4`), while the same disjunct over the plain
  log has no entry to read (`over_no_plain`); none of the plain-log disjuncts excuses the access
  (in range, not `constant`).
* **Control**: `memsetvar.ll` (length `4`): `logG`'s entry for `@c` has size `4`, and the access
  stays inside it (`var_logG_inAlloc`).

The overlay matters where LLVM2Lean's block is larger than `Store_size` (an over-aligned or padded
global): there LLVM2Lean is ok and Vellvm UB, and only this disjunct excuses the access
(`IntrRestX`). The mutation holds at a reachable position: `over_reach_bad` gives a
`Reach4` instance at the real entry, as `IntrF4ConstRun.const_reach_bad` does, and
`not_intrAccessOk_over` concludes `¬ GlueF4.IntrAccessOk overP`.

Standard axioms only.
-/

open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv Equiv.Corr Equiv.Whole Equiv.Whole.RunHypF3
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit
attribute [local instance] IPZ IPZTheory
attribute [local simp] ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Equiv.Whole.IntrLogGExamples

open Equiv.Whole.IntrF4Examples (cId c4T varP varV lower_var)

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def overP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/memsetover.v.ast"
def overM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/memsetover.ll"
def overV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/memsetover.v.ast"

theorem inF4_over : Equiv.Fragment.InF4 overP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_over : lower overP = overV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs overP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "llvm.memset.p0.i64")) (callee_attrs overP) = some ([], [[], [], [], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs overP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, overP, overV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_over : CorrP overP overM :=
  ⟨lower_over ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩


/-! ## The clause at `memsetover.ll`'s `memset` -/

open ITree Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Equiv.Sim Equiv.Sim.VInstr

def overDf : definition dtyp (cfg dtyp) := overV.m_definitions[0]!
def overB0 : block dtyp := (blks (df_instrs overDf))[0]!
def overG : global dtyp := overV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem over_globs : overV.m_globals = [overG] := by unfold overG overV; rfl
set_option maxRecDepth 10000 in
theorem overG_facts : overG.g_ident = cId ∧ overG.g_typ = c4T ∧ overG.g_constant = false :=
  ⟨rfl, rfl, rfl⟩
def varG : global dtyp := varV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem var_globs : varV.m_globals = [varG] := by unfold varG varV; rfl
set_option maxRecDepth 10000 in
theorem varG_facts : varG.g_ident = cId ∧ varG.g_typ = c4T := ⟨rfl, rfl⟩

theorem ss_c4T : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp c4T = 4 := by decide +kernel
theorem da_c4T : declAlign c4T [] = 1 := by decide +kernel

abbrev overArgs : List (dtyp × exp dtyp) :=
  [(DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global cId)),
   (DTYPE_Base (DTYPE_I 8), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D7 Decimal.Nil)))),
   (DTYPE_Base (DTYPE_I 64), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D8 Decimal.Nil)))),
   (DTYPE_Base (DTYPE_I 1), EXP_Bool false)]

set_option maxRecDepth 10000 in
theorem over_head (x : VPos) (h : x.top.code = overB0.blk_code) :
    GlueF4.headMemIntr x = some (.memset, overArgs) := by
  unfold GlueF4.headMemIntr; rw [h]; with_unfolding_all rfl

def len8 : dvalue := DVALUE_Base (DVALUE_I 64 (Integers.repr 64 8))

theorem atom_len8 (l) : atomVal l (some (DTYPE_Base (DTYPE_I 64)))
    (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D8 Decimal.Nil)))) = some len8 := by
  with_unfolding_all rfl

/-- `logG`'s entry at `@c`'s allocation in `memsetover.ll`: size `4`, alignment `1`. -/
theorem logG_over (x : VPos) (addr : Z) (aid : N)
    (hg : Maps.lookup cId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hl : x.log aid = none) :
    GlueF4.logG (lower overP) x aid = some ⟨addr, 4, 1⟩ := by
  simp only [GlueF4.logG, hl, Option.none_or, GlueF4.globalLogE, lower_over, over_globs,
    List.findSome?_cons, overG_facts.1, overG_facts.2.1, hg]
  simp [ptrOf, Equiv.Bridge.VPtr.aid?, ss_c4T, da_c4T]

/-- **Mutation, new clause**: at `memsetover.ll`'s `memset`, with `@c` bound in range and
unlogged, the call is `BadIntrAccess` by its allocation-end disjunct over `logG`: `8` bytes at
offset `0` of `@c`'s `4`-byte allocation. -/
theorem bad_over_at (F : FTab) (x : VPos) (h : x.top.code = overB0.blk_code) (addr : Z) (aid : N)
    (hg : Maps.lookup cId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hl : x.log aid = none) :
    GlueF4.BadIntrAccess (lower overP) F x := by
  refine ⟨.memset, overArgs, (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global cId)), true,
    DTYPE_Base (DTYPE_I 64), _, len8, _, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), addr, aid,
    over_head x h, by simp [GlueF4.intrAccesses], rfl, ?_, rfl, by decide +kernel, ?_, rfl, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ _ (atom_len8 _)
  · intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    refine (r.gread _ _ _ _ hg).trans (.of_eq ?_)
    simp only [ITree.bind_ret_l]
  · refine Or.inr (Or.inl ⟨_, logG_over x addr aid hg hl, ?_⟩)
    simp only [inAlloc, Int.sub_self]; decide +kernel

/-- **Mutation, old clause**: over the plain log (`x.log`, which never holds a global's
allocation), the allocation-end disjunct at the same access fails. -/
theorem over_no_plain (x : VPos) (aid : N) (hl : x.log aid = none) :
    ¬ ∃ le, x.log aid = some le ∧ inAlloc 0 8 le.size.toNat = false := by
  rintro ⟨le, hle, -⟩; rw [hl] at hle; cases hle

/-- **Control**: `memsetvar.ll`'s `memset` of `4` bytes at offset `0` of `@c` stays inside `logG`'s
entry (size `4`), so the allocation-end disjunct does not fire. -/
theorem var_logG_inAlloc (x : VPos) (addr : Z) (aid : N)
    (hg : Maps.lookup cId (globals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hl : x.log aid = none) :
    ∃ le, GlueF4.logG (lower varP) x aid = some le ∧ le.base = addr ∧
      inAlloc (addr.toInt - le.base.toInt) 4 le.size.toNat = true := by
  refine ⟨⟨addr, 4, 1⟩, ?_, rfl, by simp only [Int.sub_self]; decide +kernel⟩
  simp only [GlueF4.logG, hl, Option.none_or, GlueF4.globalLogE, lower_var, var_globs,
    List.findSome?_cons, varG_facts.1, varG_facts.2, hg]
  simp [ptrOf, Equiv.Bridge.VPtr.aid?, ss_c4T, da_c4T]

/-! ## The mutation on `memsetover.ll`'s real entry (rule 6)

`bad_over_at` at a reachable position, as `const_reach_bad` does for `memsetconst.ll`.
-/

open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxRecDepth 10000 in
theorem over_defs : overV.m_definitions = [overDf] := by unfold overDf overV; rfl
set_option maxRecDepth 10000 in
theorem over_facts : RM.find (init (df_instrs overDf)) (ocfg_map (blks (df_instrs overDf))) = some overB0 ∧
    (df_args overDf).length = 0 := ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem overG_exp : overG.g_exp = some EXP_Zero_initializer := rfl

set_option maxRecDepth 10000 in
theorem over_hgi : ∀ g ∈ overV.m_globals,
    Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 := by
  have hr := (corrP_over.1.choose_spec).globals
  rw [lower_over] at hr
  refine Equiv.Ops.GInitF4.ginit_iniOf (gl := []) hr ?_
  rw [over_globs]; intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
  refine .inl ⟨fun e he => ?_, by decide +kernel⟩
  rw [overG_exp] at he; cases he; decide +kernel

theorem hba_over : mcfg_block_addresses (lower overP) = [] := by rw [lower_over]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_over : Equiv.Ops.MemInvInitF4.ModF4 (lower overP) overM where
  globals := lower_over ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_over]; decide +kernel
  nodup := by rw [lower_over]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`memsetover.ll`'s real entry is a `Reach4` position that is `BadIntrAccess`**: Vellvm's own
run of `overP` reaches `@main`'s entry `x0` (`interpreter_main_entry_F4_pre`, then
`GlueF4.reach4_entry`). There `@c` is bound to `(addr, [aid])`, `x0`'s log is empty, and the head
`memset` is `BadIntrAccess` by the allocation-end disjunct over `logG` (`bad_over_at`). -/
theorem over_reach_bad : ∃ F x, GlueF4.Reach4 overP F x ∧ GlueF4.BadIntrAccess (lower overP) F x := by
  have hrv : Equiv.Whole.runV overP = interpreter [string.ofString "todo"] (link_all [overP] []) :=
    congrArg (fun a => interpreter [a] (link_all [overP] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, -, hgl⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [overP] []) overV overDf lower_over
      (by rw [← lower_over]; exact hba_over) (by decide +kernel)
      (by rw [over_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [over_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [over_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) over_hgi
      (by rw [over_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := over_facts
  obtain ⟨addr, aid, hsl, -⟩ := hgl overG (by rw [over_globs]; exact List.mem_singleton_self _)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args overDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args overDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm overDf overB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower overP) F fv (mainArgs pa) s0 x0 := by
    rw [lower_over]
    exact ⟨overDf, overB0, [], mainArgs pa, σ1, σ2, va, by rw [over_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 overP F x0 :=
    GlueF4.reach4_entry modF4_over hba_over (hrv ▸ h1) he (lower_over ▸ hV) (lower_over ▸ ⟨hnull_, htab_⟩)
      (lower_over ▸ hlib_) rfl
  exact ⟨F, x0, hR, bad_over_at F x0 rfl addr aid (overG_facts.1 ▸ hsl) rfl⟩

/-- **Mutation** (rule 6): `memsetover.ll` violates `IntrAccessOk`. Its `memset` is `main`'s first
instruction, reachable at the real entry, and it writes `8` bytes into `@c`'s `4`-byte allocation
(`BadIntrAccess`, the allocation-end disjunct over `logG`). -/
theorem not_intrAccessOk_over : ¬ GlueF4.IntrAccessOk overP := fun h =>
  let ⟨F, x, hR, hB⟩ := over_reach_bad
  h F x hR hB

end Equiv.Whole.IntrLogGExamples
