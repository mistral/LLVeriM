import Equiv.Whole.RetValOk6VReached
import Equiv.Whole.WildPairsF6Callee

/-!
# Rule 6 for `EnvRel6 true` at a reached callee entry

A reached, stamped instance of
`WildPairsF6.callee_entry_wild_pair` on a call uses the G8 probe `g8_call.ll`, which is
the G8.vmem tap's call-argument witness, with its `.v.ast`:

```
define i32 @f(ptr %p, i64 %x) { %y = ptrtoint ptr %p to i64  %c = icmp eq i64 %y, %x  br ... }
define i32 @main() { %a = alloca i32  %x = ptrtoint ptr %a to i64  %p = inttoptr i64 %x to ptr
                     %r = call i32 @f(ptr %p, i64 %x)  ret i32 %r }
```

* `gc_entry`: `@main`'s entry is reached (`RetValOk6VReached.gr_entry`'s construction).
* `gc_callee_reach`: `@main`'s `alloca`, `ptrtoint`, `inttoptr` and `call @f` are `VStep6` steps; the
  position after the call is `@f`'s entry, whose locals are `callSt` of the arguments
  `[(ptr, (A, none)), (i64, i)]`.
* `envRel6_g8_call_entry_reached`, at that entry:
  - **instance**: `EnvRel6 true` holds against `.noprov` at **every** `I2PStamp` (`st`), so in
    particular at the stamped `.noprov` LLVM2Lean's `inttoptr` makes (`PPtr.stampIn`);
  - **mutation**: against the null block's `.val` (`PtrRel.nullBlockWild`) `ArgsRel` holds, but the
    entry is not in `EnvRel6 true`.

Only Vellvm's side is reached; LLVM2Lean's argument values are quantified, as in
`WildPairsF6.Reached` and `RetValOk6VReached`. All proofs use only the three standard axioms.
-/

namespace Equiv.Whole.WildPairsF6CalleeReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Numeric
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.WildPairsF6 (EnvRel6 WildPairV WildPair envRel6_callee_entry)
open Equiv.Whole.RelEntry (ArgsRel lookup_argFrame)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option autoImplicit false
set_option linter.unusedSimpArgs false

def g8_callP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/g8_call.v.ast"
def g8_callV : VProg := vellvm_prog% "fixtures/f6/g8_call.v.ast"
def g8_callM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/g8_call.ll"
theorem inF6_g8_call : Equiv.Fragment.InF6 g8_callP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g8_call : lower g8_callP = g8_callV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs g8_callP) =
      some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs g8_callP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, g8_callP, g8_callV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 100000 in
theorem modF4_g8c : Equiv.Ops.MemInvInitF4.ModF4 (lower g8_callP) g8_callM where
  globals := by rw [lower_g8_call]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_g8_call]; decide +kernel
  nodup := by rw [lower_g8_call]; decide +kernel
  noKernel := by decide +kernel

open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 alloca_step alloca_al)
open Equiv.Whole.RetValOk6VReached (aId i64T)

def gcF : definition dtyp (cfg dtyp) := g8_callV.m_definitions[0]!
def gcM : definition dtyp (cfg dtyp) := g8_callV.m_definitions[1]!
def gcFB0 : block dtyp := (blks (df_instrs gcF))[0]!
def gcMB0 : block dtyp := (blks (df_instrs gcM))[0]!

/-- The callee's argument list at the reached call: the wildcard pointer `%p` and the integer `%x`. -/
def gcArgs (A : Z) (i : Vellvm.Numeric.Integers.bit_int 64) : List (dtyp × dvalue) :=
  [(ptrT, DVALUE_Base (DVALUE_Pointer (A, none))), (i64T, DVALUE_Base (DVALUE_I 64 i))]

set_option maxRecDepth 10000 in
theorem gc_facts : g8_callV.m_definitions = [gcF, gcM] ∧ g8_callV.m_globals = [] ∧
    g8_callV.m_declarations = [] ∧
    RM.find (init (df_instrs gcF)) (ocfg_map (blks (df_instrs gcF))) = some gcFB0 ∧
    RM.find (init (df_instrs gcM)) (ocfg_map (blks (df_instrs gcM))) = some gcMB0 ∧
    df_args gcM = [] ∧ df_args gcF = [pId, xId] ∧ dc_name (df_prototype gcF) = Name (string% "f") ∧
    dc_name (df_prototype gcM) = Name (string.ofString "main") ∧
    ∃ mdA mdX mdP mdC c, gcMB0.blk_code =
      ((IId aId, INSTR_Alloca i32 [al4]), mdA) ::
      ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdP) ::
      ((IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f"))))
        [((ptrT, EXP_Ident (ID_Local pId)), []), ((i64T, EXP_Ident (ID_Local xId)), [])] [] []), mdC) ::
        c :=
  ⟨by unfold gcF gcM g8_callV; rfl, rfl, rfl, rfl, rfl, by unfold gcM g8_callV; rfl,
    by unfold gcF g8_callV; rfl, by unfold gcF g8_callV; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold gcM g8_callV; rfl,
    _, _, _, _, _, rfl⟩

theorem hint_f : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "f") = none := by
  decide +kernel

theorem hni_f : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel

set_option maxRecDepth 100000 in
/-- `@main`'s entry of `g8_call.ll` is reached, with `@f` bound in the global environment
(`RetValOk6VReached.gr_entry`'s construction). -/
theorem gc_entry : ∃ F x fv, Reach6 g8_callP F x ∧ x.top.code = gcMB0.blk_code ∧
    Maps.lookup (Name (string% "f")) (globals x.st) = some fv ∧
    Vellvm.Semantics.Denotation.lookup_defn fv F = some (denote_function gcF) := by
  obtain ⟨hdf, hgl, -, -, hfM, hargs, -, hnF, hnM, -⟩ := gc_facts
  have hM := modF4_g8c
  have hba : mcfg_block_addresses (lower g8_callP) = [] := by rw [lower_g8_call]; decide +kernel
  have hmain : gcM ∈ (lower g8_callP).m_definitions := by rw [lower_g8_call, hdf]; simp
  have hfmem : gcF ∈ (lower g8_callP).m_definitions := by rw [lower_g8_call, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [g8_callP] []) (lower g8_callP) gcM rfl hba
      hM.nodup (by rw [lower_g8_call]; decide +kernel) (by rw [lower_g8_call, hgl]; decide)
      (by rw [lower_g8_call, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨fvf, hfvf, hlkf⟩ := htab_ gcF hfmem
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV g8_callP = interpreter [string.ofString "todo"] (link_all [g8_callP] []) :=
    congrArg (fun a => interpreter [a] (link_all [g8_callP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args gcM) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm gcM gcMB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower g8_callP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨gcM, gcMB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GlueF4.GenvPin (lower g8_callP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 g8_callP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, fvf, hR, rfl, by rw [← hnF]; exact hfvf, hlkf⟩

set_option maxRecDepth 100000 in
/-- **`@f`'s entry is reached with the wildcard pointer as its first argument.** `@main`'s `alloca`,
`ptrtoint`, `inttoptr` and `call @f(ptr %p, i64 %x)` are `VStep6` steps; the position after the call
is `@f`'s entry block, with locals `callSt s gcF (gcArgs A i)`, `A` the unsigned value of `%x`. -/
theorem gc_callee_reach : ∃ (F : FTab) (y : VPos) (s : FusedS) (A : Z) (i : Vellvm.Numeric.Integers.bit_int 64), Reach6 g8_callP F y ∧ y.top.code = gcFB0.blk_code ∧
    y.st = callSt s gcF (gcArgs A i) := by
  obtain ⟨hdf, -, hdecl, hfF, -, -, -, hnF, -, mdA, mdX, mdP, mdC, c, hcM⟩ := gc_facts
  obtain ⟨F, x, fv, hR, hx, hfv, hlk⟩ := gc_entry
  have hfmem : gcF ∈ (lower g8_callP).m_definitions := by rw [lower_g8_call, hdf]; simp
  have hdecl' : (lower g8_callP).m_declarations = [] := by rw [lower_g8_call]; exact hdecl
  let iX : VInstrT :=
    ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX)
  let iP : VInstrT :=
    ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdP)
  let args : List ((dtyp × exp dtyp) × List param_attr) :=
    [((ptrT, EXP_Ident (ID_Local pId)), []), ((i64T, EXP_Ident (ID_Local xId)), [])]
  let iC : VInstrT :=
    ((IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f")))) args [] []), mdC)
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
  have st1 := vstep6_instr (q := lower g8_callP) x.top _ (iX :: iP :: iC :: c) x.callers s s1 x.log log1
    (by rw [hx, hcM]) rfl hrunA ⟨1, pa, addr, aid, rfl, hla, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the ptrtoint of `%a` into `%x`
  obtain ⟨i, hrunX⟩ := ptrtoint_local_step F xId aId mdX x.top.va s1 (addr, some [aid]) hla
  let iv : dvalue := DVALUE_Base (DVALUE_I 64 i)
  let s2 := withLocals s1 (Maps.add xId iv (locals s1))
  have st2 := vstep6_instr (q := lower g8_callP) { x.top with code := iX :: iP :: iC :: c } _ (iP :: iC :: c)
    x.callers s1 s2 log1 log1 rfl rfl hrunX rfl ⟨rfl, rfl⟩ rfl
  have hx2 : Maps.lookup xId (locals s2) = some iv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  -- the inttoptr of `%x` into `%p`
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let s3 := withLocals s2 (Maps.add pId pv (locals s2))
  have st3 := vstep6_instr (q := lower g8_callP) { x.top with code := iP :: iC :: c } _ (iC :: c)
    x.callers s2 s3 log1 log1 rfl rfl
    (inttoptr_step F pId (EXP_Ident (ID_Local xId)) mdP x.top.va s2 i hx2) rfl ⟨rfl, rfl⟩ rfl
  -- the call of `@f`
  let x3 : VPos := ⟨{ x.top with code := iC :: c }, x.callers, s3, log1⟩
  have hp3 : Maps.lookup pId (locals s3) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hx3 : Maps.lookup xId (locals s3) = some iv := by
    rw [show locals s3 = Maps.add pId pv (locals s2) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hx2
  have hdvs : args.mapM (fun p => Equiv.Sim.InstrF3.atomVal3 (Equiv.Sim.VInstr.locals x3.st) (some p.1.1) p.1.2) =
      some [pv, iv] := by
    have h1 : Equiv.Sim.InstrF3.atomVal3 (locals s3) (some ptrT) (EXP_Ident (ID_Local pId)) = some pv := hp3
    have h2 : Equiv.Sim.InstrF3.atomVal3 (locals s3) (some i64T) (EXP_Ident (ID_Local xId)) = some iv := hx3
    simp only [args, List.mapM_cons, List.mapM_nil]
    show (do let a ← Equiv.Sim.InstrF3.atomVal3 (locals s3) (some ptrT) (EXP_Ident (ID_Local pId))
             let as ← (do let b ← Equiv.Sim.InstrF3.atomVal3 (locals s3) (some i64T) (EXP_Ident (ID_Local xId))
                          let bs ← pure []; pure (b :: bs))
             pure (a :: as)) = _
    rw [h1, h2]; rfl
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower g8_callP) F x3 (IId (Name (string% "r"))) i32 args [] mdC
    c gcF gcFB0 (string% "f") fv [pv, iv] rfl hnF hint_f rfl rfl hdvs hfv hlk hfmem hfF
  have st4 := (⟨.inl ⟨hc.1, fun i' c' h => by
      have h' : iC :: c = i' :: c' := h
      injection h' with h1; subst h1
      exact ⟨hni_f, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower g8_callP) F x3 _)
  have hR4 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.step st4 (.refl _)))))
  exact ⟨F, _, s3, A, i, hR4, rfl, rfl⟩

/-- **Rule 6 for `EnvRel6 true` at a reached callee entry** (the G8.vmem tap's call-argument
witness). At `@f`'s entry in `g8_call.ll`, reached through
`@main`'s `inttoptr` and `call @f(ptr %p, i64 %x)`, Vellvm's `%p` is the wildcard pointer `(A, none)`:
- **instance**: `EnvRel6 true` holds against `.noprov` at every `I2PStamp` `st` (so also at the
  stamped `.noprov` LLVM2Lean's `inttoptr` produces), via `envRel6_callee_entry`;
- **mutation**: against the null block's `.val` (`PtrRel.nullBlockWild`) `ArgsRel` holds, but the
  entry is not in `EnvRel6 true`: `ArgsRel` does not imply the pairing clause at a reached entry. -/
theorem envRel6_g8_call_entry_reached : ∃ (F : FTab) (y : VPos) (s : FusedS) (A : Z) (i : Vellvm.Numeric.Integers.bit_int 64), Reach6 g8_callP F y ∧
    y.top.code = gcFB0.blk_code ∧ y.st = callSt s gcF (gcArgs A i) ∧
    (∀ ι res sole st, EnvRel6 true ι ((df_args gcF).map some) #[.ptr 0, .int 64] (locals y.st)
      #[.ptr (.noprov (BitVec.ofInt 64 A.toInt) res sole st), .int 64 (.val (Equiv.Bridge.Int.toBV 64 i))]) ∧
    (∀ ι, ArgsRel ι (gcArgs A i) [.ptr 0, .int 64]
        [.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩), .int 64 (.val (Equiv.Bridge.Int.toBV 64 i))] ∧
      ¬ EnvRel6 true ι ((df_args gcF).map some) #[.ptr 0, .int 64] (locals y.st)
        #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩), .int 64 (.val (Equiv.Bridge.Int.toBV 64 i))]) := by
  obtain ⟨-, -, -, -, -, -, hargF, -⟩ := gc_facts
  obtain ⟨F, y, s, A, i, hR, hc, hy⟩ := gc_callee_reach
  have hN : (df_args gcF).Nodup := by rw [hargF]; decide
  have hlen : (df_args gcF).length = [LLVM2Lean.IR.Ty.ptr 0, .int 64].length := by rw [hargF]; rfl
  have hArel : ∀ ι (q : LLVM2Lean.IR.PPtr), Equiv.Bridge.PtrRel ι (A, none) q →
      ArgsRel ι (gcArgs A i) [.ptr 0, .int 64] [.ptr q, .int 64 (.val (Equiv.Bridge.Int.toBV 64 i))] := by
    intro ι q hq
    refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
    match j, ha, ht, hv with
    | 0, ha, ht, hv =>
      simp only [gcArgs, List.getElem?_cons_zero, Option.some.injEq] at ha ht hv
      subst ha ht hv
      exact ⟨.ptr, .ptr _ _ hq⟩
    | 1, ha, ht, hv =>
      simp only [gcArgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha ht hv
      subst ha ht hv
      exact ⟨.int 64, .int 64 i⟩
  refine ⟨F, y, s, A, i, hR, hc, hy, fun ι res sole st => ?_, fun ι => ⟨hArel ι _ (.nullBlockWild A), ?_⟩⟩
  · rw [hy]
    refine envRel6_callee_entry (wild := true) ι s gcF hN hlen
      (hArel ι _ (.noprovWild A res sole st)) (fun _ j a v ha hv => ?_)
    match j, ha, hv with
    | 0, ha, hv =>
      simp only [gcArgs, List.getElem?_cons_zero, Option.some.injEq] at ha hv
      subst ha hv
      exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
    | 1, ha, hv =>
      simp only [gcArgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha hv
      subst ha hv
      trivial
  · intro h
    rw [hy] at h
    have hx0 : (df_args gcF)[0]? = some pId := by rw [hargF]; rfl
    have hl := lookup_argFrame s gcF (gcArgs A i) hN (by rw [hargF]; rfl) hx0 rfl
    have := h.2 0 pId _ _ (by rw [List.getElem?_map, hx0]; rfl) hl rfl
    simp [WildPairV, WildPair] at this

end Equiv.Whole.WildPairsF6CalleeReached
