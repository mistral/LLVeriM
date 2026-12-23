import Equiv.Whole.PrefixLockRetSpecExamples
import Equiv.Whole.PrefixLockLibLegExamples
import Equiv.Whole.EntryPinReal
import Equiv.Whole.CallPremData
import Equiv.Whole.UBFreeF4ConversePuts

/-!
# `frame_callSpec` with output in the callee

The second instance of `PrefixLockRetSpec.frame_callSpec`, after `PrefixLockRetSpecExamples`'
`puts_defined.ll` one: here the callee's frame run crosses a library output call, so
`CallSpecOut`'s output word is the byte `'O'` rather than empty.

The program is `data/runhyp/putchar_callee.ll`: `@main` calls the defined `@f(i32 79)`, whose body
is `%a = call i32 @putchar(i32 %x)` then `ret i32 %x`. Its `.v.ast` is Vellvm's own dump:
Vellvm 7f0610c on the `.ll` reproduces it byte for byte, and
`vellvm -i` prints `O` and returns `i32 79`. `lower_pc` identifies the lowered fragment program
with the Vellvm module read from that dump.

* `putchar_ne_def`: `putchar_denotation` is no defined function's denotation (it emits
  `IO_stdout` first; a body pushes a memory frame first).
* `frameSteps_retTerm_only`, `frameSteps_pc`: the callee frame has two positions, `@f`'s head and
  its `ret` (the head's `VStep` alternative is refuted by `NoLibHead`, a declared `@putchar` being a
  `libIO?` head).
* `callSide_fHead`: `CallSide` at the head holds because its call's callee value is `@putchar`'s,
  bound to `putchar_denotation` (the one-call walk, as `CallPremData.callPrem_data`).
* `pc_frame_callSpec`: the instance, from a `Reach4` position at `@f`'s entry with one caller; the
  frame run is one `LibCallStep.io` (guarded by `LibHeadOK.of_io`) and the `ret`.
* `pc_not_callSpec_80`, `pc_callSpec_state`: the mutations (return value and return state pinned).

`frame_callSpec` still rests on the open lemmas of `PrefixLockLocalsStep`,
so `#print` of the dependencies lists those stubs.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Equiv.Whole.PrefixLockRetSpecExamplesIO

open Equiv.Whole.RunHypF3Reach
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead libIntr? libIO? LibCallStep LibHeadOK OutTo)
open Equiv.Whole.PrefixLockRetSpec (CallSpecOut CallSide FrameSteps calleeEntry frame_callSpec OutTo_ret_det)
open Equiv.Whole.PrefixLockLocalsStep (isInvoke)

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def pcP : Equiv.Fragment.Prog := vellvm_ast% "data/runhyp/putchar_callee.ll.v.ast"
def pcV : VProg := vellvm_prog% "data/runhyp/putchar_callee.ll.v.ast"

theorem lower_pc : lower pcP = pcV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs pcP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs pcP) = some ([], [[], []]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs pcP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs pcP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, pcP, pcV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def fDf : definition dtyp (cfg dtyp) := pcV.m_definitions[0]!
def mainDf : definition dtyp (cfg dtyp) := pcV.m_definitions[1]!
def fB0 : block dtyp := (blks (df_instrs fDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!
theorem pcdefs : pcV.m_definitions = [fDf, mainDf] := by unfold fDf mainDf pcV; rfl


/-- `@f`'s head: `%a = call i32 @putchar(i32 %x)`. -/
def fHead (md : List (metadata dtyp)) : VInstrT :=
  ((IId (Name (string% "a")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "putchar"))))
    [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "x")))), [])] [] []), md)

theorem pcfacts : RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    RM.find (init (df_instrs fDf)) (ocfg_map (blks (df_instrs fDf))) = some fB0 ∧
    (df_args mainDf).length = 2 ∧ dc_name (df_prototype fDf) = Name (string% "f") ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧ (∃ md,
    blk_code mainB0 = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "f"))))
      [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D9.D7)))), [])] [] []), md)]) ∧
    (∃ md, blk_code fB0 = [fHead md] ∧ metadata_range md = none) ∧
    (∃ tid md, fB0.blk_term = ((tid, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "x"))))), md)) ∧
    fB0.blk_phis = [] ∧ df_args fDf = [Name (string% "x")] :=
  ⟨rfl, rfl, rfl, rfl, by rw [Equiv.Sim.VMainF1.main_str]; rfl, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl⟩

/-- The value `i32 79` (`'O'`). -/
def v79 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 79))

theorem pc_not_io (md : List (metadata dtyp)) :
    libIO? (lower pcP) ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "f"))))
      [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D9.D7)))), [])] [] []), md) = false := by
  rw [lower_pc]; unfold libIO?
  have h : (string.eqb (string% "f") (string.ofString "puts") || string.eqb (string% "f") (string.ofString "putchar")) = false := by decide +kernel
  simp only [h, Bool.false_and]

theorem putchar_vis32 (cc : cconv) (dt t : dtyp) (x : Integers.bit_int 32) :
    ∃ (k : Unit → CFGtop (exc ⊕ dvalue)) (e : CFGEtop Unit),
      Vellvm.Semantics.Libraries.putchar_denotation cc dt [(t, DVALUE_Base (DVALUE_I 32 x))] = Vis e k := by
  rw [Equiv.Whole.LibIOF4.V.putchar_tree]
  simp only [io_stdout, ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis]
  exact ⟨_, _, rfl⟩

theorem vis_unit_ne {X : Type} {e e' : CFGEtop Unit} {k k' : Unit → CFGtop X}
    (h : Vis e k = Vis e' k') : e = e' := by
  have := congrArg observe h
  simp only [observe_Vis] at this
  cases this; rfl

theorem putchar_ne_def (df : definition dtyp (cfg dtyp))
    (hA : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true) :
    Vellvm.Semantics.Libraries.putchar_denotation ≠ denote_function df := by
  intro h
  have h2 := congrFun (congrFun (congrFun h .CC_Ccc) (DTYPE_Base (DTYPE_I 32))) [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 0)))]
  rw [Equiv.Whole.LibIOF4.V.putchar_tree] at h2
  simp only [io_stdout, ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h2
  rw [denote_function_eq, Equiv.Sim.VInstr.apply_args_attrs_nil _ hA] at h2
  generalize Vellvm.Semantics.Attributes.check_cconv _ _ _ = c at h2
  cases c with
  | raise_ub s =>
    simp only [EOU_to_itree, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h2
    have := Equiv.Whole.UBFreeF4Converse4.vis_ty h2
    exact (cast this ()).elim
  | raise_error s =>
    simp only [EOU_to_itree, raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h2
    have := Equiv.Whole.UBFreeF4Converse4.vis_ty h2
    exact (cast this ()).elim
  | raise_oom s =>
    simp only [EOU_to_itree, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis] at h2
    have := Equiv.Whole.UBFreeF4Converse4.vis_ty h2
    exact (cast this ()).elim
  | raise_ret u =>
    simp only [EOU_to_itree, ITree.pure_eq, ITree.bind_eq, bind_ret_l, push_call_frame] at h2
    generalize combine_lists_varargs _ _ = c2 at h2
    cases c2 with
    | raise_ret p =>
      simp only [EOU_to_itree, ITree.pure_eq, ITree.bind_eq, bind_ret_l, bind_bind, Equiv.Sim.VInstr.mem_push_eq, bind_vis] at h2
      have := vis_unit_ne h2
      cases this
    | _ =>
      simp only [EOU_to_itree, raise, raiseOOM, raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_eq, bind_vis, fmap_eq, map_vis, bind_bind] at h2
      have := Equiv.Whole.UBFreeF4Converse4.vis_ty h2
      exact (cast this ()).elim

/-! ## The callee frame's run -/

/-- A frame at an empty code with a `ret` terminator takes no step at its own depth (as
`PrefixLockRetSpecExamples.frameSteps_ret_only`, from the terminator's shape rather than a run). -/
theorem frameSteps_retTerm_only {q : mcfg dtyp} {F : FTab} {c : VCaller} {cs : List VCaller}
    {x0 x : VPos} {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (hc : x0.top.code = []) (ht : x0.top.term = ((iid, TERM_Ret (dt, op)), md))
    (hcs : x0.callers = c :: cs) (h : FrameSteps q F (c :: cs) x0 x) : x = x0 := by
  cases h with
  | refl => rfl
  | step h1 h2 _ =>
    obtain ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩ := h1
    · cases hv with
      | instr fr i c' cs' s s' log log' hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode
      | call fr i c' cs' s s1 log dt cc fv args kV dfg b0 hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode
      | jump fr cs' s s' s'' log tgt b _ hj =>
        simp only at ht; rw [ht] at hj
        exact (ret_term_not_jump (F := F) _ _ _ _ _ _ _ hj).elim
      | ret fr c' cs' s s2' s3 log v' fm _ _ _ _ =>
        simp only at hcs h2
        obtain ⟨-, rfl⟩ := List.cons.inj hcs
        obtain ⟨ext, he⟩ := h2
        have := congrArg List.length he
        simp at this; omega
    · cases hl with
      | intr fr i c' cs' s s' log log' n hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode
      | io fr i c' cs' s s1 s' log dt cc fv args kV ld bs hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode

theorem libIntr?_fHead (md : List (metadata dtyp)) : libIntr? (fHead md) = none := by
  simp only [libIntr?, fHead]; decide +kernel

theorem libIO?_fHead (md : List (metadata dtyp)) : libIO? (lower pcP) (fHead md) = true := by
  rw [lower_pc]; simp only [libIO?, fHead]; decide +kernel

/-- **The callee frame of `@f` has two positions**: from a position at `@f`'s head (`%a = call
@putchar`) over one caller, every `FrameSteps` target is that position or one with empty code and
the same terminator. The head's `VStep` alternative is refuted by `NoLibHead` (a `@putchar` that the
module declares is a `libIO?` head), its intrinsic alternative by `libIntr?`. -/
theorem frameSteps_pc {F : FTab} {c0 : VCaller} {x0 x : VPos} {md : List (metadata dtyp)}
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {mdT : List (metadata dtyp)}
    (hc : x0.top.code = [fHead md]) (ht : x0.top.term = ((iid, TERM_Ret (dt, op)), mdT))
    (hcs : x0.callers = [c0]) (h : FrameSteps (lower pcP) F [c0] x0 x) :
    x = x0 ∨ (x.top.code = [] ∧ x.top.term = x0.top.term) := by
  cases h with
  | refl => exact .inl rfl
  | step h1 h2 h3 =>
    obtain ⟨⟨hv, hn⟩ | ⟨hl, -⟩, -⟩ := h1
    · have := (hn _ _ hc).2
      rw [libIO?_fHead] at this; cases this
    · cases hl with
      | intr fr i c' cs' s s' log log' n hcode hn =>
        simp only at hc; rw [hc] at hcode; cases hcode
        rw [libIntr?_fHead] at hn; cases hn
      | io fr i c' cs' s s1 s' log dt' cc fv args kV ld bs hcode =>
        simp only at hc ht hcs; rw [hc] at hcode; cases hcode
        refine .inr ?_
        rw [frameSteps_retTerm_only (x0 := ⟨{ fr with code := [] }, cs', s', log⟩) rfl ht hcs h3]
        exact ⟨rfl, rfl⟩

/-- **`@f`'s head calls no defined function**: at a position whose head is `@f`'s `call @putchar`,
every `CallPrem` is at the global `@putchar`'s value (the one-call walk, as in
`CallPremData.callPrem_data`), which `F` binds to `putchar_denotation`, not to a definition's body
(`putchar_ne_def`). So `CallSide` holds vacuously there. -/
theorem callSide_fHead {F : FTab} {x : VPos} {md : List (metadata dtyp)} {fvP : dvalue}
    (hc : x.top.code = [fHead md])
    (hfvP : Maps.lookup (Name (string% "putchar")) (globals x.st) = some fvP)
    (hlkP : lookup_defn fvP F = some Vellvm.Semantics.Libraries.putchar_denotation) :
    CallSide (lower pcP) F x := by
  intro i c s1 dt cc fv args kV dfg hcode _ hP hlk hdfg _
  exfalso
  rw [hc] at hcode
  injection hcode with hi; subst hi
  have hok : Equiv.Corr.instrOkD4 false [Name (string% "putchar")] [] [] false (fHead md).1 = true := by
    simp only [fHead]; decide +kernel
  have hNW : Equiv.Whole.VNormRunner.NWalkOneCall F (denote_instr (fHead md) x.top.va) x.st :=
    Equiv.Whole.UBFreePrefixLockCallRet.nwalkOneCall_of_okD4 F rfl hok _ _
  obtain ⟨q, hr, hcd, -⟩ := Equiv.Whole.VNormRunner.ghost_on_walk_of_prem
    (Equiv.Whole.VNormRunner.wfin_of_walkLe _ hNW) hP
  obtain ⟨c', fv', dvs, hrc, hcd', -, -, hfv⟩ := Equiv.Whole.CallPremData.callInstr_callData (mcfg_ctx F) []
    (IId (Name (string% "a"))) (DTYPE_Base (DTYPE_I 32)) (Name (string% "putchar"))
    [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "x")))), [])] [] md x.top.va x.st
    (by decide +kernel) q hr (Equiv.Whole.VNormRunner.callData_isCall hcd)
  have := Equiv.Whole.VNormRunner.call_unique (mcfg_ctx F) hNW hr hrc
    (Equiv.Whole.VNormRunner.callData_isCall hcd) (Equiv.Whole.VNormRunner.callData_isCall hcd')
  subst this
  rw [hcd] at hcd'
  simp only [Option.some.injEq, Prod.mk.injEq] at hcd'
  obtain ⟨-, -, rfl, -⟩ := hcd'
  rw [hfvP] at hfv
  cases hfv
  rw [hlkP] at hlk
  injection hlk with he
  have hA : (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true := by
    rw [lower_pc, pcdefs] at hdfg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdfg
    rcases hdfg with rfl | rfl <;> decide +kernel
  exact putchar_ne_def dfg hA he

/-- `putchar`'s result `i8 79`, written to `%a`. -/
def v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 79))))

/-- `@f`'s state after `%a = call @putchar(i32 %x)`, from its entry at the call from `s`. -/
def pcRetSt (s : FusedS) : FusedS :=
  Equiv.Sim.Call.callWrite (IId (Name (string% "a"))) v8 (callSt s fDf [(DTYPE_Base (DTYPE_I 32), v79)])

/-- **The puts-in-callee instance of `frame_callSpec`** on `putchar_callee.ll`: at the entry of `@f`
after `@main`'s `call @f(i32 79)` (a `Reach4` position, one caller), the call returns `79` into
`retSt s s2 initial_frame`, where `s2` is `@f`'s entry state after `%a = call @putchar(i32 %x)`
wrote `%a`. The callee frame's run is one `LibCallStep.io` (output `'O'`), then the `ret`. -/
theorem pc_frame_callSpec : ∃ (F : FTab) (fv : dvalue) (s : FusedS) (c : VCaller),
    Reach4 pcP F (calleeEntry fDf fB0 c [] s [(DTYPE_Base (DTYPE_I 32), v79)] (fun _ => none)) ∧
    c.st = s ∧
    CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), v79)]) s (.inr v79)
      (retSt s (pcRetSt s) initial_frame) := by
  have hrv : runV pcP = interpreter [string.ofString "todo"] (link_all [pcP] []) :=
    congrArg (fun a => interpreter [a] (link_all [pcP] [])) (by decide +kernel)
  obtain ⟨hfindM, hfindS, hlen, hnS, hnM, ⟨md, hcode⟩, ⟨mdf, hcf, hmdr⟩, ⟨tid, mdt, hterm⟩, -, -⟩ := pcfacts
  have hnd : ((pcV.m_declarations ++ pcV.m_definitions.map df_prototype).map dc_name ++
      pcV.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, hds, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [pcP] []) pcV mainDf lower_pc
      (by decide +kernel) hnd
      (by rw [pcdefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [pcdefs]; simp) hnM
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin4 : Equiv.Whole.GlueF4.EntryPin4 pcV s0 :=
    Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
  obtain ⟨fvS, hfvS, hlkS⟩ := hds fDf (by rw [pcdefs]; simp)
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  let va := allocaPtr σp
  let bs := List.zip (df_args mainDf) (mainArgs pa)
  let s := callStV s0 (allocaSt σp) bs
  have hx0 : VMainEntry pcV F fv (mainArgs pa) s0 ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨mainDf, mainB0, bs, [], allocaSt σp, allocaSt σp, va, by rw [pcdefs]; simp, hnM, hfv, hfindM,
      combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "f") = none := by decide +kernel
  have hfv' : Maps.lookup (Name (string% "f")) (globals s) = some fvS := by
    rw [← hnS]; exact hfvS
  have hdvs : ([((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D9.D7)))), [])] :
      List ((dtyp × exp dtyp) × List param_attr)).mapM
      (fun p => atomVal (locals s) (some p.1.1) p.1.2) = some [v79] := rfl
  have st1 := VStep.call (q := pcV) (F := F) (entryFrm mainDf mainB0 (some va)) _ [] [] s s (fun _ => none)
    _ _ _ _ _ fDf fB0 (by show mainB0.blk_code = _; rw [hcode]) rfl
    (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) (string% "f") _ [] md
      (some va) hint rfl rfl k s [v79] fvS hdvs hfv') hlkS (by rw [pcdefs]; simp) hfvS hfindS
  have hn0 : NoLibHead pcV ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ := by
    intro i c' h
    have h' : mainB0.blk_code = i :: c' := h
    rw [hcode] at h'
    injection h' with h1; subst h1
    exact ⟨by with_unfolding_all rfl, lower_pc ▸ pc_not_io md⟩
  have st4 : VStep4 pcV F _ _ := ⟨.inl ⟨st1, hn0⟩, rfl⟩
  have hR : Reach4 pcP F (calleeEntry fDf fB0
      ⟨{ (entryFrm mainDf mainB0 (some va)) with code := [] }, Equiv.Sim.Call.callPost (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) [] md, s⟩ [] s
      [(DTYPE_Base (DTYPE_I 32), v79)] (fun _ => none)) :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_pc ▸ hx0,
      (by rw [lower_pc]; exact Equiv.Whole.GlueF4.VSteps4.step st4 (.refl _)), lower_pc ▸ .inr ⟨hpin4, hV⟩,
      Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_pc ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩
  refine ⟨F, fvS, s, _, hR, rfl, ?_⟩
  -- `@putchar`'s library entry, bound at `fvP`
  have hmemL : (Name (string.ofString "putchar"), Vellvm.Semantics.Libraries.putchar_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions pcV.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton.2 (Prod.ext (by decide +kernel) rfl)), ?_⟩
    decide +kernel
  obtain ⟨fvP, hfvP, hlkP⟩ := hlib _ hmemL
  let c0 : VCaller := ⟨{ (entryFrm mainDf mainB0 (some va)) with code := [] }, Equiv.Sim.Call.callPost (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) [] md, s⟩
  let es := callSt s fDf [(DTYPE_Base (DTYPE_I 32), v79)]
  let fr := entryFrm fDf fB0 (some (callVa s))
  have hfr : fr.code = [fHead mdf] := hcf
  have hgP : Maps.lookup (Name (string% "putchar")) (globals es) = some fvP := by
    rw [show (string% "putchar") = string.ofString "putchar" from by decide +kernel]; exact hfvP
  have hintP : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "putchar") = none := by decide +kernel
  have hdvsP : ([((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "x")))), [])] :
      List ((dtyp × exp dtyp) × List param_attr)).mapM
      (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals es) (globals es) (some p.1.1) p.1.2) = some [v79] := rfl
  -- the frame's run: `%a = call @putchar(i32 %x)` as one `LibCallStep.io`
  have hio : LibCallStep F ⟨fr, [c0], es, fun _ => none⟩ ⟨{ fr with code := [] }, [c0], pcRetSt s, fun _ => none⟩ := by
    refine LibCallStep.io fr (fHead mdf) [] [c0] es es (pcRetSt s) (fun _ => none) (DTYPE_Base (DTYPE_I 32))
      (anns_cconv ([] : List (annotation dtyp))) fvP [(DTYPE_Base (DTYPE_I 32), v79)]
      (Equiv.Sim.Call.callPost (IId (Name (string% "a"))) (DTYPE_Base (DTYPE_I 32)) [] mdf)
      Vellvm.Semantics.Libraries.putchar_denotation [Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 79))]
      hfr ?_ (libIntr?_fHead mdf) hlkP (.inr rfl)
    intro T O r hr hlaw k
    refine ⟨Equiv.Sim.CallF4.VRun_call_to_event4 r (IId (Name (string% "a"))) (DTYPE_Base (DTYPE_I 32)) (string% "putchar")
      _ [] mdf fr.va hintP rfl rfl k es [v79] fvP hdvsP hgP, ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fvP
        [(DTYPE_Base (DTYPE_I 32), v79)]) _ es _ (.inr v8) es (by
      rw [hr]; exact Equiv.Whole.RelF4.putchar_spec F fvP hlkP hnull _ _ _ (Integers.repr 32 79) es)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r _ _ [] mdf rfl rfl hmdr k es v8)⟩
  have hS : FrameSteps (lower pcP) F [c0] (calleeEntry fDf fB0 c0 [] s [(DTYPE_Base (DTYPE_I 32), v79)] (fun _ => none))
      ⟨{ fr with code := [] }, [c0], pcRetSt s, fun _ => none⟩ :=
    .step ⟨.inr ⟨hio, LibHeadOK.of_io hfr (libIO?_fHead mdf)⟩, rfl⟩ ⟨[], rfl⟩ (.refl _)
  have hside : ∀ x, FrameSteps (lower pcP) F [c0]
      (calleeEntry fDf fB0 c0 [] s [(DTYPE_Base (DTYPE_I 32), v79)] (fun _ => none)) x → CallSide (lower pcP) F x := by
    intro x hx
    rcases frameSteps_pc hfr hterm rfl hx with rfl | ⟨hc', -⟩
    · exact callSide_fHead hfr hgP hlkP
    · intro i c' _ _ _ _ _ _ _ hc
      rw [hc'] at hc; cases hc
  have hinv : ∀ x, FrameSteps (lower pcP) F [c0]
      (calleeEntry fDf fB0 c0 [] s [(DTYPE_Base (DTYPE_I 32), v79)] (fun _ => none)) x →
      isInvoke x.top.term = false := by
    intro x hx
    rcases frameSteps_pc hfr hterm rfl hx with rfl | ⟨-, ht'⟩
    · show isInvoke fB0.blk_term = false
      rw [hterm]; rfl
    · rw [ht']; show isInvoke fB0.blk_term = false
      rw [hterm]; rfl
  -- the callee's `ret i32 %x`: `%x` is still `79` after `%a`'s write
  have hr : RunsTo F (denote_terminator fB0.blk_term) (pcRetSt s) (.inr v79) (pcRetSt s) := by
    rw [hterm]; exact ResumeMemLogExamples.runsTo_ret F _ _ _ mdt _ _ rfl
  intro T k
  exact frame_callSpec (dt := DTYPE_Base (DTYPE_I 32)) (cc := anns_cconv ([] : List (annotation dtyp)))
    hlkS (CallGlue.check_callee_of_lookup hlkS hnull) (by decide +kernel) rfl rfl rfl rfl hfindS rfl
    hS hside hinv (Equiv.Whole.PrefixLockRetResume.reach4_libTable hR) rfl rfl hr rfl k


/-! ## Mutations -/

/-- `i32 80` (`'P'`), the mutated return value. -/
def v80 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 80))

theorem v79_ne_v80 : v79 ≠ v80 := by
  intro h; unfold v79 v80 at h
  injection h with h; injection h with _ h
  exact absurd h (by decide +kernel)

/-- **The returned value is pinned**: at the same call and start state, no `CallSpecOut` specifies
`@f(79)` as returning `80`. -/
theorem pc_not_callSpec_80 {F : FTab} {fv : dvalue} {s s' : FusedS}
    (h : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), v79)]) s (.inr v79) (retSt s (pcRetSt s) initial_frame)) :
    ¬ CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), v79)]) s (.inr v80) s' := by
  intro h'
  have e := (PrefixLockRetSpecExamples.callSpecOut_det h h').1
  injection e with e
  exact v79_ne_v80 e

/-- **The return state is pinned**: any `CallSpecOut` of the same call returns into exactly
`retSt s (pcRetSt s) initial_frame`; in particular the caller's locals come back, without the
callee's `%x` or `%a`. -/
theorem pc_callSpec_state {F : FTab} {fv : dvalue} {s s' : FusedS} {y : exc ⊕ dvalue}
    (h : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), v79)]) s (.inr v79) (retSt s (pcRetSt s) initial_frame))
    (h' : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), v79)]) s y s') :
    y = .inr v79 ∧ s' = retSt s (pcRetSt s) initial_frame ∧ s'.2.1 = s.2.1 := by
  obtain ⟨e1, e2⟩ := PrefixLockRetSpecExamples.callSpecOut_det h h'
  subst e2
  exact ⟨e1.symm, rfl, rfl⟩

end Equiv.Whole.PrefixLockRetSpecExamplesIO
