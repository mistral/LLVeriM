import Equiv.Whole.F6Dangle
import Equiv.Whole.GlueF6Step
import Equiv.Whole.WildPairsF6Reached

/-!
# Rule 6 for `RetValOk6V … true` at a reached `ret`

The reached instance of the ret arm's key
`GlueF6Step.RetValOkAt6 … true` uses the G8 probe `g8_ret.ll`:

```
define ptr @g(i64 %x) { %p = inttoptr i64 %x to ptr  ret ptr %p }
define i32 @main() { %a = alloca i32  %x = ptrtoint ptr %a to i64  %p = call ptr @g(i64 %x) ... }
```

* `gr_entry`: `@main`'s entry is reached (`F6Dangle.ds_entry`'s construction).
* `gr_ret_reach`: `alloca`, `ptrtoint`, `call @g` and `@g`'s `inttoptr` are `VStep6` steps, and at
  `@g`'s `ret` Vellvm returns the wildcard pointer `(A, none)`.
* `retValOkAt6_g8_ret_reached`: at that `ret`, the instance (`.noprov`, `PtrRel.noprovWild`) and two
  mutations (the `false` text refutes the `.noprov`; the null block's `.val`, `PtrRel.nullBlockWild`,
  is `ValRel`-related and meets the `false` text but fails `true`).

Only Vellvm's side is reached; LLVM2Lean's returned value is quantified, as in
`WildPairsF6.Reached`. All proofs use only the three standard axioms.

The G8.vmem tap
pairs every returned pointer leaf at the caller's resume and finds 0 `WildPair` failures on the
all-premise rows. The population's `ret` none-noprov pairs (90 and 259) and the probes' 3 are
the reached side. Its `--mutate ret` control on `g8_ret.ll`, which flips Vellvm's `none` to an
allocation id (`wp|ret|aid-noprov` fires), is `not_retValOk6V_aidNoprov` below.
-/

namespace Equiv.Whole.RetValOk6VReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Numeric
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option autoImplicit false
set_option linter.unusedSimpArgs false

def g8_retP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/g8_ret.v.ast"
def g8_retV : VProg := vellvm_prog% "fixtures/f6/g8_ret.v.ast"
def g8_retM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/g8_ret.ll"
theorem inF6_g8_ret : Equiv.Fragment.InF6 g8_retP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g8_ret : lower g8_retP = g8_retV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "g")) (callee_attrs g8_retP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs g8_retP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, g8_retP, g8_retV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 100000 in
theorem modF4_g8r : Equiv.Ops.MemInvInitF4.ModF4 (lower g8_retP) g8_retM where
  globals := by rw [lower_g8_ret]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_g8_ret]; decide +kernel
  nodup := by rw [lower_g8_ret]; decide +kernel
  noKernel := by decide +kernel

open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 alloca_step alloca_al)

def grF : definition dtyp (cfg dtyp) := g8_retV.m_definitions[0]!
def grM : definition dtyp (cfg dtyp) := g8_retV.m_definitions[1]!
def grFB0 : block dtyp := (blks (df_instrs grF))[0]!
def grMB0 : block dtyp := (blks (df_instrs grM))[0]!
abbrev aId : raw_id := Name (string% "a")
abbrev i64T : dtyp := DTYPE_Base (DTYPE_I 64)

set_option maxRecDepth 10000 in
theorem gr_facts : g8_retV.m_definitions = [grF, grM] ∧ g8_retV.m_globals = [] ∧
    g8_retV.m_declarations = [] ∧
    RM.find (init (df_instrs grF)) (ocfg_map (blks (df_instrs grF))) = some grFB0 ∧
    RM.find (init (df_instrs grM)) (ocfg_map (blks (df_instrs grM))) = some grMB0 ∧
    df_args grM = [] ∧ df_args grF = [xId] ∧ dc_name (df_prototype grF) = Name (string% "g") ∧
    dc_name (df_prototype grM) = Name (string.ofString "main") ∧
    (∃ mdI mdT, grFB0.blk_code =
      [((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdI)] ∧
      grFB0.blk_term = ((IVoid 0, TERM_Ret (ptrT, EXP_Ident (ID_Local pId))), mdT)) ∧
    ∃ mdA mdX mdC c, grMB0.blk_code =
      ((IId aId, INSTR_Alloca i32 [al4]), mdA) ::
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX) ::
      ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "g"))))
        [((i64T, EXP_Ident (ID_Local xId)), [])] [] []), mdC) :: c ∧ metadata_range mdC = none :=
  ⟨by unfold grF grM g8_retV; rfl, rfl, rfl, rfl, rfl, by unfold grM g8_retV; rfl,
    by unfold grF g8_retV; rfl, by unfold grF g8_retV; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold grM g8_retV; rfl,
    ⟨_, _, rfl, rfl⟩, _, _, _, _, rfl, by decide⟩

theorem hint_g : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "g") = none := by decide +kernel

theorem hni_g : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global (Name (string% "g"))) : exp dtyp) = none := by decide +kernel

set_option maxRecDepth 100000 in
/-- `@main`'s entry of `g8_ret.ll` is reached, with `@g` bound in the global environment
(`F6Dangle.ds_entry`'s construction, without its `AidBound`). -/
theorem gr_entry : ∃ F x fv, Reach6 g8_retP F x ∧ x.top.code = grMB0.blk_code ∧
    Maps.lookup (Name (string% "g")) (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function grF) := by
  obtain ⟨hdf, hgl, -, -, hfM, hargs, -, hnF, hnM, -, -⟩ := gr_facts
  have hM := modF4_g8r
  have hba : mcfg_block_addresses (lower g8_retP) = [] := by rw [lower_g8_ret]; decide +kernel
  have hmain : grM ∈ (lower g8_retP).m_definitions := by rw [lower_g8_ret, hdf]; simp
  have hfmem : grF ∈ (lower g8_retP).m_definitions := by rw [lower_g8_ret, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [g8_retP] []) (lower g8_retP) grM rfl hba
      hM.nodup (by rw [lower_g8_ret]; decide +kernel) (by rw [lower_g8_ret, hgl]; decide)
      (by rw [lower_g8_ret, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨fvf, hfvf, hlkf⟩ := htab_ grF hfmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV g8_retP = interpreter [string.ofString "todo"] (link_all [g8_retP] []) :=
    congrArg (fun a => interpreter [a] (link_all [g8_retP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args grM) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm grM grMB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower g8_retP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨grM, grMB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GlueF4.GenvPin (lower g8_retP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 g8_retP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, fvf, hR, rfl, by rw [← hnF]; exact hfvf, hlkf⟩

set_option maxRecDepth 100000 in
/-- **`@g`'s `ret ptr %p` is reached with `%p` the wildcard pointer.** `@main`'s `alloca`,
`ptrtoint` and `call @g(i64 %x)` and `@g`'s `inttoptr` are `VStep6` steps; at the `ret` that follows,
Vellvm's terminator returns `(A, none)`. -/
theorem gr_ret_reach : ∃ F y A, Reach6 g8_retP F y ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr (DVALUE_Base (DVALUE_Pointer (A, none)))) y.st := by
  obtain ⟨hdf, -, hdecl, hfF, -, -, hargF, hnF, -, ⟨mdI, mdT, hcF, htF⟩, ⟨mdA, mdX, mdC, c, hcM, hmdC⟩⟩ :=
    gr_facts
  obtain ⟨F, x, fv, hR, hx, hfv, hlk⟩ := gr_entry
  have hfmem : grF ∈ (lower g8_retP).m_definitions := by rw [lower_g8_ret, hdf]; simp
  have hdecl' : (lower g8_retP).m_declarations = [] := by rw [lower_g8_ret]; exact hdecl
  let iX : VInstrT :=
    ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX)
  let args : List ((dtyp × exp dtyp) × List param_attr) := [((i64T, EXP_Ident (ID_Local xId)), [])]
  let iC : VInstrT := ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "g")))) args [] []), mdC)
  -- the alloca of `%a`
  let s := x.st
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pa : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add aId pa (locals s))
  have hrunA : RunsTo F (denote_instr ((IId aId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F aId i32 [al4] mdA x.top.va rfl s σ1 pa hAl
  have hla : Maps.lookup aId (locals s1) = some pa := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := vstep6_instr (q := lower g8_retP) x.top _ (iX :: iC :: c) x.callers s s1 x.log log1
    (by rw [hx, hcM]) rfl hrunA ⟨1, pa, addr, aid, rfl, hla, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the ptrtoint of `%a` into `%x`
  obtain ⟨i, hrunX⟩ := ptrtoint_local_step F xId aId mdX x.top.va s1 (addr, some [aid]) hla
  let s2 := withLocals s1 (Maps.add xId (DVALUE_Base (DVALUE_I 64 i)) (locals s1))
  have st2 := vstep6_instr (q := lower g8_retP) { x.top with code := iX :: iC :: c } _ (iC :: c) x.callers
    s1 s2 log1 log1 rfl rfl hrunX rfl ⟨rfl, rfl⟩ rfl
  -- the call of `@g`
  let x2 : VPos := ⟨{ x.top with code := iC :: c }, x.callers, s2, log1⟩
  have hlx : Maps.lookup xId (locals s2) = some (DVALUE_Base (DVALUE_I 64 i)) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hdvs : args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals x2.st) (some p.1.1) p.1.2) =
      some [DVALUE_Base (DVALUE_I 64 i)] := by
    have h3 : Equiv.Sim.InstrF3.atomVal3 (locals s2) (some i64T) (EXP_Ident (ID_Local xId)) =
        some (DVALUE_Base (DVALUE_I 64 i)) := hlx
    simp only [args, List.mapM_cons, List.mapM_nil]
    show (do let a ← Equiv.Sim.InstrF3.atomVal3 (locals s2) (some i64T) (EXP_Ident (ID_Local xId)); _) = _
    rw [h3]; rfl
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower g8_retP) F x2 (IId pId) ptrT args [] mdC c grF grFB0
    (string% "g") fv [DVALUE_Base (DVALUE_I 64 i)] rfl hnF hint_g rfl rfl hdvs hfv hlk hfmem hfF
  have st3 := (⟨.inl ⟨hc.1, fun i' c' h => by
      have h' : iC :: c = i' :: c' := h
      injection h' with h1; subst h1; exact ⟨hni_g, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower g8_retP) F x2 _)
  -- `@g`'s inttoptr of `%x` into `%p`
  let fr1 := entryFrm grF grFB0 (some (callVa x2.st))
  let caller : VCaller := ⟨{ x2.top with code := c }, Equiv.Sim.Call.callPost (IId pId) ptrT [] mdC, x2.st⟩
  let s3 := callSt x2.st grF (Equiv.Sim.Call.callArgs args [DVALUE_Base (DVALUE_I 64 i)])
  have hx3 : Maps.lookup xId (locals s3) = some (DVALUE_Base (DVALUE_I 64 i)) := by
    simp only [s3, locals, callSt, argFrame, hargF, args, Equiv.Sim.Call.callArgs, List.map, List.zip,
      List.zipWith, List.foldr]
    exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let s4 := withLocals s3 (Maps.add pId pv (locals s3))
  have st4 := vstep6_instr (q := lower g8_retP) fr1 _ [] (caller :: x2.callers) s3 s4 log1 log1
    (by show grFB0.blk_code = _; rw [hcF]) rfl
    (inttoptr_step F pId (EXP_Ident (ID_Local xId)) mdI fr1.va s3 i hx3) rfl ⟨rfl, rfl⟩ rfl
  let y : VPos := ⟨{ fr1 with code := [] }, caller :: x2.callers, s4, log1⟩
  have hR4 : Reach6 g8_retP F y :=
    Reach6.steps hR (.step st1 (.step st2 (.step st3 (.step st4 (.refl _)))))
  have hlp : Maps.lookup pId (locals s4) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  refine ⟨F, y, A, hR4, ?_⟩
  intro T O r _ k
  show TauTo (r.run (ITree.bind (denote_terminator grFB0.blk_term) k) s4) _
  rw [htF]
  exact VRun_term_ret r _ _ _ _ k s4 pv hlp

/-- **Rule 6 for `RetValOk6V … true` at a reached `ret`** (G8 probes).
At `@g`'s `ret ptr %p` in `g8_ret.ll`, Vellvm returns the wildcard pointer
`(A, none)` from `%p = inttoptr i64 %x to ptr`. There:
- **instance**: `RetValOkAt6 … true` holds against every `.noprov` (`PtrRel.noprovWild`, the value
  LLVM2Lean's `inttoptr` makes), so the ret arm's key is satisfiable at a reached state;
- **mutation** (`wild` load-bearing): `RetValOkAt6 … false` refutes the same `.noprov`
  (unstamped: `PtrRel.noprovWild` at `st = none`);
- **mutation** (`nullBlockWild`): the null block's `.val` is `ValRel`-related to the returned pointer
  at every `ι` and meets the `false` text, but `RetValOkAt6 … true` refutes it. -/
theorem retValOkAt6_g8_ret_reached : ∃ F y A, Reach6 g8_retP F y ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr (DVALUE_Base (DVALUE_Pointer (A, none)))) y.st ∧
    (∀ x res sole st, GlueF6Step.RetValOkAt6 F y (.ptr (.noprov x res sole st)) true) ∧
    (∀ x res sole, ¬ GlueF6Step.RetValOkAt6 F y (.ptr (.noprov x res sole)) false) ∧
    (∀ ι, Equiv.Bridge.ValRel ι ptrT (DVALUE_Base (DVALUE_Pointer (A, none)))
        (.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩))) ∧
    GlueF6Step.RetValOkAt6 F y (.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)) false ∧
    ¬ GlueF6Step.RetValOkAt6 F y (.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)) true := by
  obtain ⟨F, y, A, hR, hret⟩ := gr_ret_reach
  refine ⟨F, y, A, hR, hret, ?_, ?_, fun ι => .ptr _ _ (.nullBlockWild A), rfl, ?_⟩
  · intro x res sole st v st' h
    obtain ⟨e, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hret
    cases e
    exact GlueF6Step.retValOk6V_noprovWild A x res sole st
  · intro x res sole h
    simp [GlueF6Step.RetValOkAt6, GlueF6Step.RetValOk6, RelF3.valNoprov] at h
  · intro h
    exact (WildPairsF6.not_wildPair_nullBlockWild Equiv.Bridge.PtrMap.empty A).2 (h _ _ hret)

/-- **Mutation** (the G8.vmem tap's `--mutate ret` control on `g8_ret.ll`):
Vellvm returning an allocation's pointer `(A, some [aid])` where LLVM2Lean returns `.noprov` fails
`RetValOk6V … true` (`wp|ret|aid-noprov`). -/
theorem not_retValOk6V_aidNoprov (A : Z) (aid : N) (x : BitVec 64) (res : Option LLVM2Lean.IR.Ptr)
    (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    ¬ GlueF6Step.RetValOk6V (DVALUE_Base (DVALUE_Pointer ((A, some [aid]) : Equiv.Bridge.VPtr)))
      (.ptr (.noprov x res sole st)) true := by
  simp [GlueF6Step.RetValOk6V, WildPairsF6.WildPairV, WildPairsF6.WildPair]

end Equiv.Whole.RetValOk6VReached
