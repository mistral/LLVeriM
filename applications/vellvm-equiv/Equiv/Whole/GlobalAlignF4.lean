import Equiv.Whole.BadLogGlobalsReach

/-!
# D-0053 in F4: a global's access past its declared alignment is `BadAlign` over `logG`

D-0053 (`DIFFERENCES.md`): Vellvm packs globals, allocating each one as an `alloca` of `g_typ`
with no `align`, at `declAlign g_typ []`. LLVM2Lean places a global at `Ty.globalAlign`
(`Run.lean:55-58`, `DataLayout.lean:160`). In `differences/D-0053.ll` (`@a = global i8`,
`@g = global {i8}`, `load i8, ptr @g, align 8`), Vellvm's `@g` is at `@a + 1`, so its load is UB
("Load with overestimated alignment"), and LLVM2Lean returns 5.

F4 excludes the program through `RunF3On4`'s `BadAlign` disjunct, read over `GlueF4.logG`:

* `badAlign_logG_global` (generic; the shared lemma for every global-misalignment mutation): at a
  position whose head accesses `@g` with alignment `k`, where `@g ∈ q.m_globals` is bound to
  `(addr, [aid])` and `aid` is not in the plain log, `BadAlign` holds over `withLogG q x` as soon as
  no global of `q` has a `declAlign` that `k` divides. `logG`'s entry at `aid` is some global's
  (`globalLogE` is `findSome?`), so the hypothesis is stated over all globals and the proof does not
  have to decide which global the `aid` belongs to.
* `not_runF3On4_d53`: on Vellvm's real run of `D-0053.ll`, `@main`'s entry
  (`BadLogGlobalsReach.reach4_main0_entry`) is a `Reach4` position at the `load i8, ptr @g, align 8`.
  `declAlign i8 [] = declAlign {i8} [] = 1`, and `8 ∤ 1`.
* `d53_pos` (exported for `UBFreeF4.AlignedRunL`'s mutation): the same position with
  `logG`'s entry at `@g`'s aid shown to be `@g`'s own (base = `@g`'s address, so offset 0;
  `declAlign {i8} [] = 1`), using `GlobalsAidInj` (`aidInj_d53`) to rule out `@a`'s entry.

No F4 definition is changed. Standard axioms only.
-/

namespace Equiv.Whole.GlobalAlignF4

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (logG withLogG globalLogE RunF3On4 Reach4 GenvPin)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Generic: an access to a global whose alignment no global's `declAlign` meets -/

/-- `logG`'s entry at an unlogged `aid` that some global of `q` is bound to: it exists, and it is
the entry of some global `g'` of `q`, with alignment `declAlign g'.g_typ []`. -/
theorem logG_global (q : mcfg dtyp) (x : VPos) (g : global dtyp) (hg : g ∈ q.m_globals)
    (addr : Z) (aid : N)
    (hb : Maps.lookup g.g_ident (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none) :
    ∃ le g', logG q x aid = some le ∧ g' ∈ q.m_globals ∧ le.align = declAlign g'.g_typ [] := by
  have hne : globalLogE q x aid ≠ none := by
    intro h
    have := List.findSome?_eq_none_iff.1 h g hg
    simp [hb, ptrOf, Equiv.Bridge.VPtr.aid?] at this
  obtain ⟨le, hle⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨g', hg', hf⟩ := List.exists_of_findSome?_eq_some hle
  refine ⟨le, g', by simp only [logG, hl, Option.none_or]; exact hle, hg', ?_⟩
  revert hf
  split
  · split
    · split
      · intro h; cases h; rfl
      · intro h; cases h
    · intro h; cases h
  · intro h; cases h

/-- **The shared lemma.** At a position whose head is a `load`/`store` of `@g` with access alignment
`k`, with `@g` a global of `q` bound to `(addr, [aid])` and `aid` not in the plain log, `BadAlign`
holds over `logG` when `k` divides no global's declared alignment. -/
theorem badAlign_logG_global (q : mcfg dtyp) (F : FTab) (x : VPos) (t : dtyp) (k : N) (du : dtyp)
    (g : global dtyp) (hg : g ∈ q.m_globals) (addr : Z) (aid : N)
    (hh : headAccess x = some (t, k, du, EXP_Ident (ID_Global g.g_ident)))
    (hb : Maps.lookup g.g_ident (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hl : x.log aid = none)
    (hk : ∀ g' ∈ q.m_globals, ¬ k.toNat ∣ (declAlign g'.g_typ []).toNat) :
    BadAlign F (withLogG q x) := by
  obtain ⟨le, g', hle, hg', hal⟩ := logG_global q x g hg addr aid hb hl
  refine ⟨t, k, du, _, _, addr, aid, le, hh,
    BadLogGlobalsExamples.evalTo_global hb, rfl, hle, ?_⟩
  rintro ⟨h, -⟩
  exact hk g' hg' (hal ▸ h)

/-! ## `D-0053.ll` -/

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_struct : typ_to_dtyp [] (TYPE_Struct [TYPE_I 8]) =
    DTYPE_Struct false [DTYPE_Base (DTYPE_I 8)] := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, Vellvm.Utils.ListUtil.map_In]

def d53P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0053.v.ast"
def d53V : VProg := vellvm_prog% "differences/D-0053.v.ast"
def d53M : LLVM2Lean.IR.Module := ll_file% "differences/D-0053.ll"

theorem inF4_d53 : Equiv.Fragment.InF4 d53P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_d53 : lower d53P = d53V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d53P, d53V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

set_option maxRecDepth 100000 in
theorem modF4_d53 : Equiv.Ops.MemInvInitF4.ModF4 (lower d53P) d53M where
  globals := by rw [lower_d53]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_d53]; decide +kernel
  nodup := by rw [lower_d53]; decide +kernel
  noKernel := by decide +kernel

abbrev gName : raw_id := Name (string% "g")
abbrev vId : raw_id := Name (string% "v")
abbrev al8 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D8 Decimal.Nil)))
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
/-- `%v = load i8, ptr @g, align 8`. -/
abbrev ld8 : instr_id × instr dtyp :=
  (IId vId, INSTR_Load i8 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global gName)) [al8])

def d53A : global dtyp := d53V.m_globals[0]!
def d53G : global dtyp := d53V.m_globals[1]!
set_option maxRecDepth 10000 in
theorem d53_defs : d53V.m_definitions = [d53V.m_definitions[0]!] := by unfold d53V; rfl
set_option maxRecDepth 10000 in
theorem d53V_globals : d53V.m_globals = [d53A, d53G] := by unfold d53A d53G d53V; rfl
theorem d53G_mem : d53G ∈ d53V.m_globals := by rw [d53V_globals]; simp
theorem d53G_ident : d53G.g_ident = gName := rfl
/-- `@a : i8`, `@g : {i8}`. -/
theorem d53_typs : d53A.g_typ = i8 ∧ d53G.g_typ = DTYPE_Struct false [i8] := ⟨rfl, rfl⟩
theorem da_i8 : declAlign i8 [] = 1 := by decide +kernel
theorem da_si8 : declAlign (DTYPE_Struct false [i8]) [] = 1 := by decide +kernel
/-- Both globals have declared alignment 1, and `8 ∤ 1`. -/
theorem d53_declAlign : ∀ g' ∈ d53V.m_globals, ¬ (8 : N).toNat ∣ (declAlign g'.g_typ []).toNat := by
  rw [d53V_globals]; intro g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl
  · rw [d53_typs.1, da_i8]; decide
  · rw [d53_typs.2, da_si8]; decide
set_option maxRecDepth 10000 in
theorem d53_head : ∃ md c, (blks (df_instrs d53V.m_definitions[0]!))[0]!.blk_code = (ld8, md) :: c :=
  ⟨_, _, rfl⟩
theorem acc8 : accAlign i8 [al8] = 8 := by decide +kernel

set_option maxRecDepth 100000 in
/-- `D-0053.ll`'s entry: a `Reach4` position at `%v = load i8, ptr @g, align 8`, with `GenvPin`
and an empty log. -/
theorem entry_d53 : ∃ F x md c, Reach4 d53P F x ∧ x.top.code = (ld8, md) :: c ∧
    GenvPin (lower d53P) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨md, c, hc⟩ := d53_head
  obtain ⟨F, x, hR, hx, hG, hl⟩ := BadLogGlobalsReach.reach4_main0_entry d53P d53M d53V.m_definitions[0]!
    (blks (df_instrs d53V.m_definitions[0]!))[0]! modF4_d53
    (by rw [lower_d53]; decide +kernel) (by rw [lower_d53]; decide +kernel)
    (by rw [lower_d53]; decide +kernel) (by rw [lower_d53]; decide +kernel)
    (by rw [lower_d53, d53_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold d53V; rfl) (by unfold d53V; rfl) (by unfold d53V; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl⟩

/-- **Mutation** (rule 6, D-0053): Vellvm's real run of `D-0053.ll` reaches a `BadAlign` over
`logG`: the load asks for 8, and `@g`'s (and `@a`'s) declared alignment is 1. -/
theorem not_alignedOn4_d53 : ∃ F x, Reach4 d53P F x ∧ BadAlign F (withLogG (lower d53P) x) := by
  obtain ⟨F, x, md, c, hR, hc, hG, hl⟩ := entry_d53
  have hg : d53G ∈ (lower d53P).m_globals := by rw [lower_d53]; exact d53G_mem
  obtain ⟨addr, aid, hb, -, -⟩ := hG d53G hg
  refine ⟨F, x, hR, badAlign_logG_global (lower d53P) F x i8 8 (DTYPE_Base DTYPE_Pointer) d53G hg addr aid ?_ hb (hl aid)
    (by rw [lower_d53]; exact d53_declAlign)⟩
  rw [headAccess, hc]; show some (i8, accAlign i8 [al8], _, _) = _; rw [acc8, d53G_ident]

/-- **`D-0053.ll` fails `RunF3On4`**, through its `BadAlign` disjunct. -/
theorem not_runF3On4_d53 : ¬ RunF3On4 d53P := fun h =>
  let ⟨F, x, hR, hB⟩ := not_alignedOn4_d53
  h F x hR (.inr (.inr (.inl hB)))

/-! ## The position, with `@g`'s own `logG` entry (for `UBFreeF4.AlignedRunL`) -/

open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory in
set_option maxRecDepth 100000 in
/-- `entry_d53` with the entry's `VPre` state, whose global environment is the position's. -/
theorem entry_d53_V : ∃ F x md c s0, Reach4 d53P F x ∧ x.top.code = (ld8, md) :: c ∧
    GenvPin (lower d53P) x.st ∧ (∀ aid, x.log aid = none) ∧
    Equiv.Ops.MemInvInitF4.VPre (lower d53P) s0 ∧ globals x.st = s0.2.2 := by
  obtain ⟨md, c, hc⟩ := d53_head
  have hM := modF4_d53
  have hba : mcfg_block_addresses (lower d53P) = [] := by rw [lower_d53]; decide +kernel
  have hmain : d53V.m_definitions[0]! ∈ (lower d53P).m_definitions := by
    rw [lower_d53, d53_defs]; exact List.mem_singleton_self _
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [d53P] []) (lower d53P)
      d53V.m_definitions[0]! rfl hba hM.nodup (by rw [lower_d53]; decide +kernel)
      (by rw [lower_d53]; decide +kernel) (by rw [lower_d53]; decide +kernel) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain
      (by rw [Equiv.Sim.VMainF1.main_str]; unfold d53V; rfl)
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := Equiv.Sim.VInstr.va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV d53P = interpreter [string.ofString "todo"] (link_all [d53P] []) :=
    congrArg (fun a => interpreter [a] (link_all [d53P] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args d53V.m_definitions[0]!)
      (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    have : df_args d53V.m_definitions[0]! = [] := by unfold d53V; rfl
    rw [this]; rfl
  let b0 := (blks (df_instrs d53V.m_definitions[0]!))[0]!
  let x0 : VPos := ⟨entryFrm d53V.m_definitions[0]! b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower d53P) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨d53V.m_definitions[0]!, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain,
      (by rw [Equiv.Sim.VMainF1.main_str]; unfold d53V; rfl), hfv, (by unfold d53V; rfl), hcomb,
      hal', hst, rfl⟩
  have hR : Reach4 d53P F x0 :=
    Equiv.Whole.GlueF4.reach4_entry hM hba (hrv ▸ h1) he hV ⟨hnull_, htab_⟩ hlib_ rfl
  have hG : GenvPin (lower d53P) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  exact ⟨F, x0, md, c, s0, hR, hc, hG, fun _ => rfl, hV, rfl⟩

set_option maxRecDepth 100000 in
/-- Distinct globals of `D-0053.ll` carry distinct aids (`GlobalsAidInj`, from `initModule`'s run at
the zero oracle). -/
theorem aidInj_d53 {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower d53P) s0) :
    Equiv.Ops.MemInvInitF4.GlobalsAidInj (lower d53P) s0.2.2 := by
  have hM := modF4_d53
  have hba : mcfg_block_addresses (lower d53P) = [] := by rw [lower_d53]; decide +kernel
  have hD : Equiv.Corr.InF4D (lower d53P) := by rw [lower_d53]; decide +kernel
  obtain ⟨sL, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 inF4_d53) (Equiv.Corr.globalsSmallD_of_inF4D hD)
    FVM.Orc.zero
  have H := Equiv.Ops.MemInvInitF4.memInv_init_F4_main0_blk hM hba hV
    (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hV hD) FVM.Orc.zero sL hrun
  obtain ⟨_, -, -, -, -, -, -, -, -, hB⟩ := H
  exact Equiv.Ops.MemInvInitF4.globalsAidInj_of_blk hB

set_option maxRecDepth 100000 in
/-- **The D-0053 position, exported** (for `UBFreeF4.AlignedRunL`'s mutation):
a `Reach4` position of `D-0053.ll`'s real run whose head is `load i8, ptr @g, align 8` (access
alignment 8), with `@g` a global bound to `(addr, [aid])`, `aid` not in the plain log, and `logG`'s
entry at `aid` being `@g`'s own: base `addr` (offset 0), `Store_size {i8}`, `declAlign {i8} [] = 1`. -/
theorem d53_pos : ∃ F x addr aid, Reach4 d53P F x ∧
    headAccess x = some (i8, 8, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global d53G.g_ident)) ∧
    d53G ∈ (lower d53P).m_globals ∧
    Maps.lookup d53G.g_ident (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    x.log aid = none ∧
    logG (lower d53P) x aid = some ⟨addr,
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp d53G.g_typ, declAlign d53G.g_typ []⟩ ∧
    declAlign d53G.g_typ [] = 1 := by
  obtain ⟨F, x, md, c, s0, hR, hc, hG, hl, hV, hgx⟩ := entry_d53_V
  have hg : d53G ∈ (lower d53P).m_globals := by rw [lower_d53]; exact d53G_mem
  have ha : d53A ∈ (lower d53P).m_globals := by rw [lower_d53, d53V_globals]; simp
  obtain ⟨addr, aid, hb, -, -⟩ := hG d53G hg
  obtain ⟨addrA, aidA, hbA, -, -⟩ := hG d53A ha
  have hI := aidInj_d53 hV
  have hgx' : x.st.2.2 = s0.2.2 := hgx
  have hbA' := hbA; have hb' := hb
  simp only [hgx'] at hbA' hb'
  have hne : aidA ≠ aid := by
    intro h; subst h
    have h01 := hI 0 1 d53A d53G _ _ aidA (by rw [lower_d53, d53V_globals]; rfl)
      (by rw [lower_d53, d53V_globals]; rfl) hbA' hb' rfl rfl
    cases h01
  refine ⟨F, x, addr, aid, hR, ?_, hg, hb, hl aid, ?_, da_si8⟩
  · rw [headAccess, hc]; show some (i8, accAlign i8 [al8], _, _) = _; rw [acc8, d53G_ident]
  · simp only [logG, hl, Option.none_or, globalLogE]
    rw [lower_d53, d53V_globals]
    simp [globals, hbA, hb, ptrOf, Equiv.Bridge.VPtr.aid?, hne]

end Equiv.Whole.GlobalAlignF4
