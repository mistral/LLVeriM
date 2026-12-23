import Equiv.Corr.Lower
import Equiv.Differences.Vellvm.D0035SpinCpp
import Equiv.Ops.MemInvInitF4V
import Equiv.Sim.VNoundefCall
import Equiv.Sim.VOutDiv
import Equiv.Whole.RelF4
import Equiv.Whole.Defs
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr
set_option linter.unusedSimpArgs false
open ITree Vellvm.Numeric Vellvm.Syntax.CFG Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.Attributes Vellvm.Semantics.TopLevel Vellvm.Utils.IntMaps Equiv.Sim Equiv.Sim.VInstr
open Equiv.Differences.Vellvm.D0035SpinCpp
attribute [local instance] IPZ IPZTheory
set_option warn.classDefReducibility false
attribute [local instance] dvalue_eq_dec

/-!
# D-0035, `spin_cpp_nt.O0`: Vellvm's composed run

`spin_cpp_nt.O0` (`bench/cases/f5/ll/spin_cpp_nt.O0.ll`): `@main(argc, argv)` returns
`@_Z4spinj(argc)`, which prints `putchar(48 + k)` and then loops on `while (k != 0) k ^= 2;`. With
the driver's `argc = 1`, it prints `'1'` and never ends (`k` takes `1, 3, 1, …`). LLVM2Lean reports
UB for the loop (`mustprogress` silent cycle, `D0035Corpus.spinCppNt_llvm2lean`); this file is
Vellvm's side. Its setup follows `D0035SpinCRun` (`spin_c_cond.O0`) for this program: the
callee is `@_Z4spinj` (with a `noundef` return attribute, twice, as clang emits it), `@main`'s call
binds `%call` and its second parameter is unnamed.

- `lower_q`: the lowered `.v.ast` literal (`vellvm_ast%`, what `runV` runs) is
  `D0035SpinCpp.q` (the `vellvm_prog%` literal).
- `spin_body`: from `@_Z4spinj`'s `entry` at `k = 1`, under any runner with `LibCallLaw`, Vellvm
  reaches `IO_stdout [49]` and then spins (`VCallDiv.Spins`, through `D0035SpinCpp.spin_loopSpins`).
- `spin_enter`, `main_enter`: the call of `@_Z4spinj(i32 1)` and the call of `@main(1, argv)`
  (`VNoundefCall.Run_function_enter_nu`, `VRun_call_to_event_nu`).
- `obs_spincpp`: `ObsV (runV qP) (.div c)` with `c` total and the same limit as the output
  `{out := V.bytes [49]}` (`VOutDiv.ObsV_out_div`), from `@main`'s entry
  (`MemInvInitF4.interpreter_main_entry_F4_pre`). `bs49_bytes`: that output is `[49]`.
- `obs_spincpp_not_fin`: no finite observation (`ObsV.unique`).

Rule 6: the loop's dependence on `k` is `D0035SpinCpp.spin_k1_stays`/`cmp_k3` (instance: at
`k.addr.0 = 1` and `3` the branch stays) and the mutations `spin_k0_exits` (`k = 0`) and
`spin_k2_exits` (`k = 2`: `2 xor 2 = 0`); `entry_add` checks the printed byte.

The axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Differences.Vellvm.D0035SpinCppRun
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

theorem im_lookup_add {a : Type} (x m : Vellvm.Utils.IntMaps.IM.key) (v : a) (M : Vellvm.Utils.IntMaps.IntMap a) :
    Vellvm.Utils.IntMaps.lookup x (Vellvm.Utils.IntMaps.add m v M) =
      if m = x then some v else Vellvm.Utils.IntMaps.lookup x M := by
  have := Std.TreeMap.getElem?_insert (t := M) (k := m) (a := x) (v := v)
  simp only [Equiv.Corr.Lower.im_cmp_eq] at this
  exact this

theorem im_lookup_empty {a : Type} (x : Vellvm.Utils.IntMaps.IM.key) :
    Vellvm.Utils.IntMaps.lookup x (Vellvm.Utils.IntMaps.empty : Vellvm.Utils.IntMaps.IntMap a) = none := rfl

theorem im_get_insert {a : Type} (x m : Vellvm.Utils.IntMaps.IM.key) (v : a) (M : Vellvm.Utils.IntMaps.IM.t a) :
    Std.TreeMap.get? (Std.TreeMap.insert M m v) x =
      if m = x then some v else Std.TreeMap.get? M x := im_lookup_add x m v M

theorem im_get_empty {a : Type} (x : Vellvm.Utils.IntMaps.IM.key) :
    Std.TreeMap.get? (Vellvm.Utils.IntMaps.IM.empty : Vellvm.Utils.IntMaps.IM.t a) x = none := rfl

theorem ftm_id (f : typ → dtyp) (i : raw_id) : ft_metadata f (METADATA_Id i) = METADATA_Id i := by
  rw [ft_metadata]; rfl
theorem ftm_pair (f : typ → dtyp) (a b : metadata typ) :
    ft_metadata f (METADATA_Pair a b) = METADATA_Pair (ft_metadata f a) (ft_metadata f b) := by
  rw [ft_metadata]
theorem ftm_node (f : typ → dtyp) (l : List (metadata typ)) :
    ft_metadata f (METADATA_Node l) = METADATA_Node (l.map (ft_metadata f)) := by
  rw [ft_metadata]

def qP : Equiv.Fragment.Prog :=
  vellvm_ast% "data/vellvm-ocaml/third_party/llvm2lean/bench/cases/f5/ll/spin_cpp_nt.O0.ll.v.ast"

set_option maxRecDepth 20000 in
theorem lower_q : lower qP = Equiv.Differences.Vellvm.D0035SpinCpp.q := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "_Z4spinj")) (callee_attrs qP) = some ([PARAMATTR_Noundef], [[PARAMATTR_Noundef]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs qP) = some ([PARAMATTR_Noundef], [[PARAMATTR_Noundef], [PARAMATTR_Noundef]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "putchar")) (callee_attrs qP) = some ([], [[PARAMATTR_Noundef]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs qP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, qP, Equiv.Differences.Vellvm.D0035SpinCpp.q, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, im_lookup_add, im_lookup_empty, im_get_insert, im_get_empty, List.any_nil, List.filter_cons]
  all_goals simp (config := {decide := true})
  all_goals simp only [ftm_id, ftm_pair, ftm_node, List.map]
  all_goals (first | rfl | skip)

def mainDf : definition dtyp (cfg dtyp) := q.m_definitions[1]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!
theorem qdefs : q.m_definitions = [dS, mainDf] := by unfold dS mainDf q; rfl
theorem mfind : RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 := rfl
theorem mcode : ∃ md, blk_code mainB0 = [((IId (Name (string% "call")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "_Z4spinj"))))
   [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "argc")))), [PARAMATTR_Noundef, PARAMATTR_Noundef])] [ANN_ret_attribute PARAMATTR_Noundef, ANN_ret_attribute PARAMATTR_Noundef] []), md)] := ⟨_, rfl⟩
theorem mphis : blk_phis mainB0 = [] := rfl
set_option maxRecDepth 100000 in
theorem sinit : init (df_instrs dS) = nm "entry" := by decide +kernel
set_option maxRecDepth 100000 in
theorem sentry : (bAt "entry").isSome = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem sphis : blk_phis (blk "entry") = [] := by decide +kernel
def md0 := ((blk_code (blk "entry"))[0]!).2
def md1 := ((blk_code (blk "entry"))[1]!).2
set_option maxRecDepth 100000 in
theorem scode : blk_code (blk "entry") = [((IId (Name (string% "add")), INSTR_Op (OP_IBinop (ibinop.Add false true) (DTYPE_Base (DTYPE_I 32))
     (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D8 Decimal.uint.Nil))))) (EXP_Ident (ID_Local (Name (string% "k")))))), md0),
   ((IId (Name (string% "call")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "putchar"))))
   [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "add")))), [PARAMATTR_Noundef, PARAMATTR_Noundef])] [] []), md1)] := by
  with_unfolding_all rfl
def sB0 : block dtyp := (blks (df_instrs dS))[0]!
theorem sB0code : blk_code sB0 = [((IId (Name (string% "add")), INSTR_Op (OP_IBinop (ibinop.Add false true) (DTYPE_Base (DTYPE_I 32))
     (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D8 Decimal.uint.Nil))))) (EXP_Ident (ID_Local (Name (string% "k")))))), ((blk_code sB0)[0]!).2),
   ((IId (Name (string% "call")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "putchar"))))
   [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "add")))), [PARAMATTR_Noundef, PARAMATTR_Noundef])] [] []), ((blk_code sB0)[1]!).2)] := rfl

theorem nm_eq (s : String) : nm s = Name (string.ofString s) := rfl
set_option maxRecDepth 100000 in
theorem putchar_str : string.ofString "putchar" = string% "putchar" := by unfold string.ofString; decide +kernel
set_option maxRecDepth 100000 in
theorem spin_str : string.ofString "_Z4spinj" = string% "_Z4spinj" := by unfold string.ofString; decide +kernel

set_option maxRecDepth 100000 in
theorem L0_n : Maps.lookup (Name (string% "k")) (L0 1) = some (i32v 1) := by decide +kernel

def LA : local_env := Maps.add (nm "add") (i32v 49) (L0 1)
set_option maxRecDepth 100000 in
theorem add_chk : (match instrLocals (L0 1) ((blk_code (blk "entry"))[0]!) with
    | some l => implBeq l.inner.inner LA.inner.inner | none => false) = true := by decide +kernel
theorem add_instr : instrLocals (L0 1) ((blk_code (blk "entry"))[0]!) = some LA := by
  have h := add_chk
  split at h
  · rename_i l hl; rw [hl, rmap_eq_of_beq _ _ h]
  · cases h
theorem add_instr' : instrLocals (L0 1) ((IId (Name (string% "add")), INSTR_Op (OP_IBinop (ibinop.Add false true) (DTYPE_Base (DTYPE_I 32))
     (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 (Decimal.uint.D8 Decimal.uint.Nil))))) (EXP_Ident (ID_Local (Name (string% "k")))))), md0) = some LA := by
  have h := add_instr; rw [scode] at h; exact h
set_option maxRecDepth 100000 in
theorem LA_add' : Maps.lookup (Name (string% "add")) LA = some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 49))) := by decide +kernel
set_option maxRecDepth 100000 in
theorem LA_add : Maps.lookup (Name (string% "add")) LA = some (i32v 49) := by decide +kernel
set_option maxRecDepth 100000 in
theorem Lc_eq : Maps.add (Name (string% "call")) (pcRet (Integers.repr 32 49)) LA = Lc 1 :=
  rmap_eq_of_beq _ _ (by decide +kernel)

abbrev bs49 : List Vellvm.Semantics.VellvmIntegers.int8 := [Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 49))]

set_option maxRecDepth 100000 in
theorem md1_range : metadata_range ((blk_code (blk "entry"))[1]!).2 = none := by decide +kernel

theorem ex_trans {O : Type} {a b : MCFGbot O}
    (h : TauTo a b) (h' : ∃ k' : Unit → MCFGbot O, TauTo b (Vis (.inl1 (IO_stdout bs49)) k' : MCFGbot O) ∧ Spins (k' ())) :
    ∃ k' : Unit → MCFGbot O, TauTo a (Vis (.inl1 (IO_stdout bs49)) k' : MCFGbot O) ∧ Spins (k' ()) := by
  obtain ⟨k, h1, h2⟩ := h'; exact ⟨k, h.trans h1, h2⟩

theorem ex_trans' {O : Type} {a b : MCFGbot O} {bs : List Vellvm.Semantics.VellvmIntegers.int8}
    (h : TauTo a b) (h' : ∃ k' : Unit → MCFGbot O, TauTo b (Vis (.inl1 (IO_stdout bs)) k' : MCFGbot O) ∧ Spins (k' ())) :
    ∃ k' : Unit → MCFGbot O, TauTo a (Vis (.inl1 (IO_stdout bs)) k' : MCFGbot O) ∧ Spins (k' ()) := by
  obtain ⟨k, h1, h2⟩ := h'; exact ⟨k, h.trans h1, h2⟩

theorem spin_body (F : IntMap function_denotation) (fvP : dvalue)
    (hl : lookup_defn fvP F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (S0 : FusedS) (hS : locals S0 = L0 1) (hg : Maps.lookup (Name (string% "putchar")) (globals S0) = some fvP)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    {R O : Type} (r : Runner R O) (hr : @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F)) (hlaw : LibCallLaw r)
    (K : (block_id × block_id) ⊕ dvalue → CFGtop R) :
    ∃ k' : Unit → MCFGbot O, TauTo (r.run (ITree.bind (denote_ocfg_map bmap va (nm "entry", nm "entry")) K) S0)
      (Vis (.inl1 (IO_stdout bs49)) k' : MCFGbot O) ∧ Spins (k' ()) := by
  rw [denote_ocfg_map_some bmap va _ _ _ (find_blk "entry" sentry), bind_bind,
    denote_block_eq, bind_bind, sphis]
  simp only [denote_phis, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_bind]
  rw [scode, denote_code_cons, denote_code_cons, denote_code_nil, bind_bind, bind_bind]
  refine ex_trans (VRun_instr r _ va _ S0 LA (by rw [hS]; exact add_instr')) ?_
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "putchar") = none := by decide +kernel
  refine ex_trans (Equiv.Sim.VNoundefCall.VRun_call_to_event_nu r (IId (Name (string% "call"))) (DTYPE_Base (DTYPE_I 32)) (string% "putchar")
    _ [] md1 va hint rfl rfl _ (withLocals S0 LA) [i32v 49] fvP (by simp only [locals_withLocals]; decide +kernel) (by decide +kernel) hg) ?_
  have hspec : CallOutSpec r.ctx (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fvP [(DTYPE_Base (DTYPE_I 32), i32v 49)])
      (withLocals S0 LA) bs49
      (.inr (DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 49)))))) (withLocals S0 LA) := by
    rw [hr]; exact Equiv.Whole.RelF4.putchar_spec F fvP hl hnull _ _ _ _ _
  obtain ⟨k', h3, h4⟩ := hlaw _ _ _ _ _ _ hspec
  refine ⟨k', h3, Spins.tauTo h4 ?_⟩
  refine Spins.tauTo (Equiv.Sim.Call.VRun_call_post r _ _ _ md1 rfl rfl md1_range _ _ _) ?_
  have hw : Equiv.Sim.Call.callWrite (IId (Name (string% "call"))) (pcRet (Integers.repr 32 49)) (withLocals S0 LA) =
      withLocals S0 (Lc 1) := by
    simp only [Equiv.Sim.Call.callWrite, locals_withLocals, withLocals_withLocals, Lc_eq]
  rw [show (DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 49))))) =
      pcRet (Integers.repr 32 49) from rfl, hw]
  obtain ⟨iid, md, ht⟩ := br1Of_spec term_entry
  simp only [bind_ret_l]
  rw [ht, VRun_term_br1]
  rw [bind_tau, r.tau]
  exact Spins.tauTo (TauTo.tau_left (.refl _)) (spin_loopSpins S0 va r K)


theorem spin_enter (F : IntMap function_denotation) (fvP fvS : dvalue)
    (hl : lookup_defn fvP F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (hfvS : lookup_defn fvS F = some (denote_function dS))
    (s : FusedS) (hg : Maps.lookup (Name (string% "putchar")) s.2.2 = some fvP)
    (dt : dtyp) (cc : cconv) (hcc : cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dS))) = true)
    {T : Type} (k : exc ⊕ dvalue → CFGtop T) :
    ∃ k' : Unit → MCFGbot (FusedS × T),
      TauTo (VRun (mcfg_ctx F) (Vis (.inl1 (Call dt cc fvS [(DTYPE_Base (DTYPE_I 32), i32v 1)])) k) s)
        (Vis (.inl1 (IO_stdout bs49)) k') ∧ Spins (k' ()) := by
  rw [VRun_call_event, mcfg_ctx_internal _ _ _ _ _ _ hfvS, bind_bind,
    Equiv.Whole.CallGlue.check_callee_of_lookup hfvS hnull]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
  have he := Equiv.Sim.VNoundefCall.Run_function_enter_nu (VRunner (mcfg_ctx F) T) dS cc dt
    [(DTYPE_Base (DTYPE_I 32), i32v 1)] s hcc (by decide +kernel) (by decide +kernel) (by decide +kernel) k
  refine ex_trans' (.tau he) ?_
  rw [denote_cfg_map_eq, sinit]
  exact spin_body F fvP hl hnull (callSt s dS [(DTYPE_Base (DTYPE_I 32), i32v 1)]) rfl hg (some (callVa s))
    (excRunner (VRunner (mcfg_ctx F) T) (retK dS dt [(DTYPE_Base (DTYPE_I 32), i32v 1)] k)) rfl
    ((libCallLaw_VRunner _ _).exc _) _


set_option maxRecDepth 100000 in
theorem margs : df_args mainDf = [Name (string% "argc"), Anon 0] := by decide +kernel

theorem margc (s0 : FusedS) (pa : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    Maps.lookup (Name (string% "argc")) (locals (callSt s0 mainDf (Equiv.Sim.VInstr.mainArgs pa))) = some (i32v 1) := by
  show Maps.lookup _ (argFrame mainDf _).stack_vars = _
  simp only [argFrame, margs, Equiv.Sim.VInstr.mainArgs, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.foldr_cons, List.foldr_nil]
  exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

theorem main_enter (F : IntMap function_denotation) (fv fvP fvS : dvalue) (s0 : FusedS)
    (pa : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hfv : lookup_defn fv F = some (denote_function mainDf))
    (hchk : check_callee fv = raise_ret ())
    (hl : lookup_defn fvP F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (hfvS : lookup_defn fvS F = some (denote_function dS))
    (hgS : Maps.lookup (Name (string% "_Z4spinj")) s0.2.2 = some fvS)
    (hgP : Maps.lookup (Name (string% "putchar")) s0.2.2 = some fvP)
    (hwd : (Equiv.Sim.VInstr.mainArgs pa).all (fun a => dvalue_well_defined a.2) = true) :
    ∃ k' : Unit → MCFGbot (FusedS × (exc ⊕ dvalue)),
      TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv
          (Equiv.Sim.VInstr.mainArgs pa))) Ret) s0)
        (Vis (.inl1 (IO_stdout bs49)) k') ∧ Spins (k' ()) := by
  rw [mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk]
  simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l]
  have he := Equiv.Sim.VNoundefCall.Run_function_enter_nu (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainDf CC_Ccc
    (DTYPE_Base (DTYPE_I 32)) (Equiv.Sim.VInstr.mainArgs pa) s0 (by decide +kernel) (by decide +kernel) hwd
    (by rw [show (Equiv.Sim.VInstr.mainArgs pa).length = 2 from rfl]; decide +kernel) Ret
  refine ex_trans' he ?_
  obtain ⟨md, hmc⟩ := mcode
  show ∃ k', TauTo ((excRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue))
    (retK mainDf (DTYPE_Base (DTYPE_I 32)) (Equiv.Sim.VInstr.mainArgs pa) Ret)).run
    (denote_cfg_map _ _ _) (callSt s0 mainDf (Equiv.Sim.VInstr.mainArgs pa))) _ ∧ _
  rw [denote_cfg_map_eq, denote_ocfg_map_some _ _ _ _ _ mfind, bind_bind, denote_block_eq, bind_bind, mphis]
  simp only [denote_phis, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_bind]
  rw [hmc, denote_code_cons, denote_code_nil, bind_bind]
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "_Z4spinj") = none := by decide +kernel
  refine ex_trans' (Equiv.Sim.VNoundefCall.VRun_call_to_event_nu
    (excRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) _) (IId (Name (string% "call"))) (DTYPE_Base (DTYPE_I 32)) (string% "_Z4spinj")
    _ [ANN_ret_attribute PARAMATTR_Noundef, ANN_ret_attribute PARAMATTR_Noundef] md _ hint (by decide +kernel) rfl _ _ [i32v 1] fvS (by simp only [List.mapM_cons, List.mapM_nil, atomVal, margc]; rfl) (by decide +kernel) hgS) ?_
  show ∃ k', TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (Vis _ _)) _) _) _ ∧ _
  rw [run_exc_vis]
  simp only [exc_of_event, bind_vis]
  exact spin_enter F fvP fvS hl hnull hfvS (callSt s0 mainDf (Equiv.Sim.VInstr.mainArgs pa)) hgP (DTYPE_Base (DTYPE_I 32))
    (anns_cconv [ANN_ret_attribute PARAMATTR_Noundef, ANN_ret_attribute PARAMATTR_Noundef]) (by decide +kernel) _

set_option maxRecDepth 20000 in
/-- **`spin_cpp_nt.O0` in Vellvm**: prints `1` (byte 49), then diverges. -/
theorem obs_spincpp : ∃ c, ObsV (Equiv.Whole.runV qP) (.div c) ∧ (∀ n, ∃ o, c n = .ok o) ∧
    Out.SameLimit c (fun _ => .ok { out := V.bytes bs49 }) := by
  have hrv : Equiv.Whole.runV qP = interpreter [string.ofString "todo"] (link_all [qP] []) :=
    congrArg (fun a => interpreter [a] (link_all [qP] [])) (by decide +kernel)
  have hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, hchk, -, -, -, hnull, hds, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [qP] []) q mainDf lower_q
      (by decide +kernel) hnd
      (by rw [qdefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [qdefs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; decide +kernel)
  obtain ⟨fvS, hgS, hfvS⟩ := hds dS (by rw [qdefs]; simp)
  have hm : (Name (string.ofString "putchar"), Vellvm.Semantics.Libraries.putchar_denotation) ∈
      Vellvm.Semantics.Libraries._LIBRARIES := by
    rw [putchar_str]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  obtain ⟨fvP, hgP, hl⟩ := hlib _ (List.mem_filter.2 ⟨by with_unfolding_all exact hm, by decide +kernel⟩)
  rw [dS_name, nm_eq, spin_str] at hgS
  rw [putchar_str] at hgP
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
      (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv
        (Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1])))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he] at h1
  obtain ⟨k', h2, X, h3, h4⟩ := main_enter F fv fvP fvS s0 (Z.ofInt 8, some [N.ofNat 1]) hfv hchk hl hnull hfvS hgS hgP (by decide +kernel)
  have h5 := TauTo.bind_left h2 mainK
  rw [bind_vis] at h5
  exact ObsV_out_div (hrv ▸ h1.trans h5) (fun i => ITree.bind (X i) mainK)
    (TauTo.bind_left h3 mainK) (fun i => by have := TauTo.bind_left (h4 i) mainK; rwa [bind_tau] at this)

/-- The byte `obs_spincpp` prints is `'1'`. -/
theorem bs49_bytes : V.bytes bs49 = [49] := by decide +kernel

/-- **No finite observation**: Vellvm's run of `spin_cpp_nt.O0` does not end (`ObsV.unique`). -/
theorem obs_spincpp_not_fin (o : Out) (e : End dvalue) : ¬ ObsV (Equiv.Whole.runV qP) (.fin o e) := by
  intro h
  obtain ⟨c, hc, -⟩ := obs_spincpp
  cases ObsV.unique h hc

end Equiv.Differences.Vellvm.D0035SpinCppRun
