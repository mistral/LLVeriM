import Equiv.Whole.GlobalAlignF4
import Equiv.Whole.PutsF4Global

/-!
# D-0053 in F4, `g_two_arr.ll`: a misaligned global access after a store

The D-0053 follow-up (`GlobalAlignF4` covers `D-0053.ll`). In
`g_two_arr.ll` (`@a = global i8 1`,
`@g = global [32 x i8] zeroinitializer`; `@main` runs `store i8 5, ptr @g, align 1`, then
`%v = load i32, ptr @g, align 4`), Vellvm packs `@g` at `declAlign [32 x i8] [] = 1`, right after
`@a`, so the load is UB in Vellvm, and LLVM2Lean returns 5.

* `entry_arr`: `@main`'s entry is a `Reach4` position at the `store`, with `@g` bound to
  `(addr, [aid])` and `@g`'s first byte owned by `aid` in the entry's memory (its initialiser
  bytes, `PutsF4Examples.holds_of_vpre`, kept across `@main`'s varargs block by `byte_keep_va`).
* `arr_pos`: one `VStep.instr` past the store (`align 1` always passes; the store writes into
  `@g`'s own byte), a `Reach4` position at the `load i32 … align 4`, with the globals unchanged and
  the log still empty.
* `not_alignedOn4_arr` / `not_runF3On4_arr`: `GlobalAlignF4.badAlign_logG_global` there, with
  `accAlign i32 [align 4] = 4` and `declAlign i8 [] = declAlign [32 x i8] [] = 1`, so `4 ∤ 1`.
* The control: `not_badAlign_logG_own`, the converse of
  `badAlign_logG_global` when `logG`'s entry is `@g`'s own and `k ∣` its alignment; and
  `d53_align1_not_badAlign`: at `GlobalAlignF4.d53_pos`'s real position, a `load i8, ptr @g, align 1`
  head is not `BadAlign` over `logG`.

No F4 definition is changed. Standard axioms only.
-/

namespace Equiv.Whole.GlobalAlignF4Arr

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (logG withLogG globalLogE RunF3On4 Reach4 GenvPin)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory (memM_interp)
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
@[local simp] theorem t2d_arr : typ_to_dtyp [] (TYPE_Array 32 (TYPE_I 8)) =
    DTYPE_Array false 32 (DTYPE_Base (DTYPE_I 8)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def arrP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0053/g_two_arr.v.ast"
def arrV : VProg := vellvm_prog% "fixtures/d0053/g_two_arr.v.ast"
def arrM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0053/g_two_arr.ll"

theorem inF4_arr : Equiv.Fragment.InF4 arrP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_arr : lower arrP = arrV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [arrP, arrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find]

set_option maxRecDepth 100000 in
theorem modF4_arr : Equiv.Ops.MemInvInitF4.ModF4 (lower arrP) arrM where
  globals := by rw [lower_arr]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_arr]; decide +kernel
  nodup := by rw [lower_arr]; decide +kernel
  noKernel := by decide +kernel

abbrev gName : raw_id := Name (string% "g")
abbrev vId : raw_id := Name (string% "v")
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev a32i8 : dtyp := DTYPE_Array false 32 i8
abbrev al1 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
abbrev al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev c5 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil)))
abbrev gOp : exp dtyp := EXP_Ident (ID_Global gName)
/-- `store i8 5, ptr @g, align 1`. -/
abbrev st5 : instr_id × instr dtyp :=
  (IVoid 0, INSTR_Store (i8, c5) (DTYPE_Base DTYPE_Pointer, gOp) [al1])
/-- `%v = load i32, ptr @g, align 4`. -/
abbrev ld4 : instr_id × instr dtyp :=
  (IId vId, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, gOp) [al4])

def arrA : global dtyp := arrV.m_globals[0]!
def arrG : global dtyp := arrV.m_globals[1]!
set_option maxRecDepth 10000 in
theorem arr_defs : arrV.m_definitions = [arrV.m_definitions[0]!] := by unfold arrV; rfl
set_option maxRecDepth 10000 in
theorem arrV_globals : arrV.m_globals = [arrA, arrG] := by unfold arrA arrG arrV; rfl
theorem arrG_mem : arrG ∈ arrV.m_globals := by rw [arrV_globals]; simp
theorem arrG_ident : arrG.g_ident = gName := rfl
/-- `@a : i8`, `@g : [32 x i8]`. -/
theorem arr_typs : arrA.g_typ = i8 ∧ arrG.g_typ = a32i8 := ⟨rfl, rfl⟩
theorem da_i8 : declAlign i8 [] = 1 := by decide +kernel
theorem da_a32i8 : declAlign a32i8 [] = 1 := by decide +kernel
/-- Both globals have declared alignment 1, and `4 ∤ 1`. -/
theorem arr_declAlign : ∀ g' ∈ arrV.m_globals, ¬ (4 : N).toNat ∣ (declAlign g'.g_typ []).toNat := by
  rw [arrV_globals]; intro g' hg'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl
  · rw [arr_typs.1, da_i8]; decide
  · rw [arr_typs.2, da_a32i8]; decide
set_option maxRecDepth 10000 in
theorem arr_head : ∃ md1 md2 c, (blks (df_instrs arrV.m_definitions[0]!))[0]!.blk_code =
    (st5, md1) :: (ld4, md2) :: c :=
  ⟨_, _, _, rfl⟩
theorem acc4 : accAlign i32 [al4] = 4 := by decide +kernel
set_option maxRecDepth 10000 in
theorem arrG_SS : Equiv.Ops.MainEntryF4.SS arrG.g_typ = 32 := by with_unfolding_all rfl

/-- `align 1` always passes Vellvm's check. -/
theorem hal1 (addr : Z) (aid : N) (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al1] msg = raise_ret () := by
  have ha : Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to ((addr, some [aid]) : Vellvm.Semantics.Interfaces.Pointer.ptr) 1 = true := by
    unfold Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to
    simp only [Bool.or_eq_true]; right
    rw [Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide)]
    show addr.toInt % (Z.of_N 1).toInt = (0 : Z).toInt
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    exact Int.emod_eq_zero_of_dvd (Int.one_dvd _)
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  simp only [Vellvm.Utils.ListUtil.find_option, ann_align]
  show (if _ then _ else _) = _
  have e1 : (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))).to_N = 1 := rfl
  rw [e1]; simp only [ha, ite_true]; rfl

/-- The store's run: `5` (an `i8` constant), `@g` read from the global environment, the `align 1`
check, then Vellvm's `store`. -/
theorem st5_run (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (addr : Z) (aid : N)
    (σ' : state) (hg : Maps.lookup gName (globals s) = some (Equiv.Ops.vptr (addr, some [aid])))
    (v : dvalue) (hv : atomVal (locals s) (some i8) c5 = some v)
    (h : memM_interp (E := Vellvm.Semantics.LLVMEvents.MCFGEbot)
      (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store i8 (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) v)) s.1 = Ret (σ', ())) :
    RunsTo F (denote_instr (st5, md) va) s () (σ', s.2) := by
  intro T O r _ k
  simp only [denote_instr, ITree.bind_eq, ITree.pure_eq, bind_bind]
  refine (VRun_atom r _ _ _ s v hv).trans ?_
  rw [Equiv.Sim.Call.denote_exp'_global, bind_vis]
  refine (r.gread gName _ s _ hg).trans ?_
  rw [bind_ret_l, hal1, VRun_EOU_ret]
  rw [store_eq]
  refine (Run_vis_mem r _ _ s σ' () h).trans (.of_eq ?_)
  simp only [bind_ret_l]

set_option maxRecDepth 100000 in
/-- `g_two_arr.ll`'s entry: a `Reach4` position at `store i8 5, ptr @g, align 1` (then the load),
with an empty log, `@g` bound to `(addr, [aid])`, and `@g`'s first byte owned by `aid`. -/
theorem entry_arr : ∃ F x md1 md2 c addr aid mb, Reach4 arrP F x ∧
    x.top.code = (st5, md1) :: (ld4, md2) :: c ∧ (∀ a, x.log a = none) ∧
    Maps.lookup gName (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (addr.toInt + ((0 : Nat) : Int))) = some (mb, some aid) := by
  obtain ⟨md1, md2, c, hc⟩ := arr_head
  have hM := modF4_arr
  have hba : mcfg_block_addresses (lower arrP) = [] := by rw [lower_arr]; decide +kernel
  have hmain : arrV.m_definitions[0]! ∈ (lower arrP).m_definitions := by
    rw [lower_arr, arr_defs]; exact List.mem_singleton_self _
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [arrP] []) (lower arrP)
      arrV.m_definitions[0]! rfl hba hM.nodup (by rw [lower_arr]; decide +kernel)
      (by rw [lower_arr]; decide +kernel) (by rw [lower_arr]; decide +kernel) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain
      (by rw [Equiv.Sim.VMainF1.main_str]; unfold arrV; rfl)
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := Equiv.Sim.VInstr.va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV arrP = interpreter [string.ofString "todo"] (link_all [arrP] []) :=
    congrArg (fun a => interpreter [a] (link_all [arrP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args arrV.m_definitions[0]!)
      (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    have : df_args arrV.m_definitions[0]! = [] := by unfold arrV; rfl
    rw [this]; rfl
  let b0 := (blks (df_instrs arrV.m_definitions[0]!))[0]!
  let x0 : VPos := ⟨entryFrm arrV.m_definitions[0]! b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower arrP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨arrV.m_definitions[0]!, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain,
      (by rw [Equiv.Sim.VMainF1.main_str]; unfold arrV; rfl), hfv, (by unfold arrV; rfl), hcomb,
      hal', hst, rfl⟩
  have hR : Reach4 arrP F x0 :=
    Equiv.Whole.GlueF4.reach4_entry hM hba (hrv ▸ h1) he hV ⟨hnull_, htab_⟩ hlib_ rfl
  -- `@g`'s initialiser bytes at the entry
  have hg : arrG ∈ (lower arrP).m_globals := by rw [lower_arr]; exact arrG_mem
  obtain ⟨hH, hAB⟩ := PutsF4Examples.holds_of_vpre hM hba hV
  obtain ⟨addr, aid, hb, hbytes⟩ := hH arrG hg
  obtain ⟨_, -, -, -, hlen⟩ := Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok arrG hg
  have h0 : 0 < (Equiv.Ops.GInitF4.iniOf arrG).2.length := by
    rw [hlen, show arrG.g_typ = a32i8 from rfl]; decide +kernel
  have hz := hbytes 0 h0
  have hz' := PutsF4Examples.byte_keep_va s0 _ _ (PutsF4Examples.dt_nv _) hal' hst _ _ _ hz (hAB _ _ _ hz)
  exact ⟨F, x0, md1, md2, c, addr, aid, _, hR, hc, fun _ => rfl, hb, hz'⟩

set_option maxRecDepth 100000 in
/-- **The `g_two_arr.ll` position**: one step past the `store` (`VStep.instr`, a non-call head; the
store writes `@g`'s own first byte), a `Reach4` position at `%v = load i32, ptr @g, align 4`, with
`@g` still bound to `(addr, [aid])` and the log still empty. -/
theorem arr_pos : ∃ F y md2 c addr aid, Reach4 arrP F y ∧ y.top.code = (ld4, md2) :: c ∧
    (∀ a, y.log a = none) ∧
    Maps.lookup gName (globals y.st) = some (Equiv.Ops.vptr (addr, some [aid])) := by
  obtain ⟨F, x, md1, md2, c, addr, aid, mb, hR, hc, hl, hb, hz⟩ := entry_arr
  obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals x.st) (some i8) c5 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  obtain ⟨σ', hst⟩ := RunHypF3Reach.store_base (DTYPE_I 8) dv5 x.st.1 addr aid (fun i hi => by
    have : i = 0 := by
      have e : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8))).toNat = 1 := by
        with_unfolding_all rfl
      omega
    subst this; exact ⟨mb, hz⟩)
  have hrun : RunsTo F (denote_instr (st5, md1) x.top.va) x.st () (σ', x.st.2) := st5_run F md1 x.top.va x.st addr aid σ' hb _ hv5 hst
  let y : VPos := ⟨{ x.top with code := (ld4, md2) :: c }, x.callers, (σ', x.st.2), x.log⟩
  have hstep : GlueF4.VSteps4 (lower arrP) F x y := by
    obtain ⟨fr, cs, s0, lg⟩ := x
    have hNL : GlueF4.NoLibHead (lower arrP) ⟨fr, cs, s0, lg⟩ := fun i c' h => by
      rw [hc] at h; cases h; exact ⟨rfl, rfl⟩
    exact .step ⟨.inl ⟨VStep.instr fr (st5, md1) _ cs s0 _ lg lg hc rfl hrun rfl, hNL⟩, rfl⟩ (.refl _)
  exact ⟨F, y, md2, c, addr, aid, hR.steps hstep, rfl, hl, hb⟩

/-- **Mutation** (rule 6, D-0053, `g_two_arr.ll`): Vellvm's real run reaches a `BadAlign` over
`logG`: past the `store`, the `load i32 … align 4` asks for 4, and `@g`'s (and `@a`'s) declared
alignment is 1. -/
theorem not_alignedOn4_arr : ∃ F x, Reach4 arrP F x ∧ BadAlign F (withLogG (lower arrP) x) := by
  obtain ⟨F, y, md2, c, addr, aid, hR, hc, hl, hb⟩ := arr_pos
  have hg : arrG ∈ (lower arrP).m_globals := by rw [lower_arr]; exact arrG_mem
  refine ⟨F, y, hR, GlobalAlignF4.badAlign_logG_global (lower arrP) F y i32 4 (DTYPE_Base DTYPE_Pointer)
    arrG hg addr aid ?_ hb (hl aid) (by rw [lower_arr]; exact arr_declAlign)⟩
  rw [headAccess, hc]; show some (i32, accAlign i32 [al4], _, _) = _; rw [acc4, arrG_ident]

/-- **`g_two_arr.ll` fails `RunF3On4`**, through its `BadAlign` disjunct. -/
theorem not_runF3On4_arr : ¬ RunF3On4 arrP := fun h =>
  let ⟨F, x, hR, hB⟩ := not_alignedOn4_arr
  h F x hR (.inr (.inr (.inl hB)))

/-! ## Control: an access within `@g`'s declared alignment is not `BadAlign` -/

/-- **Generic control**, the converse direction of `GlobalAlignF4.badAlign_logG_global`: at a
position whose head accesses `@g` with alignment `k`, where `@g` is bound to `(addr, [aid])` and
`logG`'s entry at `aid` is `@g`'s own (base `addr`, alignment `al`), `BadAlign` over `logG` fails
as soon as `k ∣ al`. -/
theorem not_badAlign_logG_own (q : mcfg dtyp) (F : FTab) (x : VPos) (t : dtyp) (k : N) (du : dtyp)
    (gid : raw_id) (addr : Z) (aid : N) (sz al : N)
    (hh : headAccess x = some (t, k, du, EXP_Ident (ID_Global gid)))
    (hb : Maps.lookup gid (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])))
    (hle : logG q x aid = some ⟨addr, sz, al⟩) (hk : k.toNat ∣ al.toNat) :
    ¬ BadAlign F (withLogG q x) := by
  rintro ⟨t', k', du', e', v, a', aid', le, hh', he, hp, hl, hn⟩
  have hh'' : headAccess x = some (t', k', du', e') := hh'
  rw [hh] at hh''
  simp only [Option.some.injEq, Prod.mk.injEq] at hh''
  obtain ⟨-, rfl, rfl, rfl⟩ := hh''
  have hv := Equiv.Whole.RunHypF3Reach.EvalTo.det he (BadLogGlobalsExamples.evalTo_global hb)
  subst hv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have hl' : logG q x aid = some le := hl
  rw [hle] at hl'; cases hl'
  exact hn ⟨hk, by simp⟩

/-- `load i8, ptr @g, align 1` (`al1` is the store's `align 1` above). -/
abbrev ld1 : instr_id × instr dtyp :=
  (IId GlobalAlignF4.vId, INSTR_Load GlobalAlignF4.i8
    (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global GlobalAlignF4.gName)) [al1])
theorem acc1 : accAlign GlobalAlignF4.i8 [al1] = 1 := by decide +kernel

/-- **Non-vacuity control for D-0053**: at
`GlobalAlignF4.d53_pos`'s real `Reach4` position of `D-0053.ll`, the same state with the head
replaced by `load i8, ptr @g, align 1` (`1 ∣ declAlign {i8} [] = 1`) is not `BadAlign` over
`logG`. So `not_alignedOn4_d53` turns on the load's alignment 8, not on `logG` alone. -/
theorem d53_align1_not_badAlign : ∃ F x, Reach4 GlobalAlignF4.d53P F x ∧
    ∀ md c, ¬ BadAlign F (withLogG (lower GlobalAlignF4.d53P)
      { x with top := { x.top with code := (ld1, md) :: c } }) := by
  obtain ⟨F, x, addr, aid, hR, -, -, hb, -, hle, hda⟩ := GlobalAlignF4.d53_pos
  refine ⟨F, x, hR, fun md c => ?_⟩
  rw [hda] at hle
  refine not_badAlign_logG_own (lower GlobalAlignF4.d53P) F _ GlobalAlignF4.i8 1 (DTYPE_Base DTYPE_Pointer)
    GlobalAlignF4.d53G.g_ident addr aid _ 1 ?_ hb hle (by simp)
  rw [headAccess]; show some (GlobalAlignF4.i8, accAlign GlobalAlignF4.i8 [al1], _, _) = _
  rw [acc1, GlobalAlignF4.d53G_ident]

end Equiv.Whole.GlobalAlignF4Arr
