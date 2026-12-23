import Equiv.Whole.WildPairsF6CalleeReached
import Equiv.Whole.TermStepF6

/-!
# Rule 6 for `wildPairs6_jump` at a reached jump

`WildPairsF6Jump.wildPairs6_jump` carries the pairing clause `WildPairs6` (Vellvm's `none`
provenance against LLVM2Lean's `.noprov`, at `wild := true`) across a jump into a block with φs.
This file gives it a reached instance. The program is the G8 probe `g8_phi.ll`, with its
`.v.ast`:

```
entry: %a = alloca i32, align 4   %x = ptrtoint ptr %a to i64   %p = inttoptr i64 %x to ptr
       br label %next
next:  %q = phi ptr [ %p, %entry ]   %y = ptrtoint ptr %q to i64   ...
```

* `gp_entry`: `@main`'s entry is reached (`WildPairsF6CalleeReached.gc_entry`'s construction).
* `gp_jump_reach`: the `alloca`, `ptrtoint` and `inttoptr` are `VStep6` steps, then the jump
  `entry → next` with `%q`'s φ (`VStep.jump`) is a `VStep6` step. At the source `%p = (A, none)`,
  and after the φ `%q = (A, none)`.
* `gp_llvm2lean_jump` (`jumpShape`): in LLVM2Lean's module, `entry` ends in `br 1 [loc 2]` (the φ is block 1's
  only parameter, fed by slot 2, `%p`) and `next` inherits 3 slots, so its environment after the
  jump is `Env.jump ρ 3 [ρ[2]]`.
* `wildPairs6_g8_phi_jump_reached`, at that jump:
  - **instance**: for every LLVM2Lean source environment `#[.ptr (.val qa), .int 64 vx,
    .ptr (.noprov a res sole st)]` (any `qa`, `vx`, `a`, `res`, `sole`, `st`), the source clause
    and `JumpSrc` hold, and `wildPairs6_jump` gives `WildPairs6` on the target scope
    `[%a, %x, %p, %q]` after the φ, with the wild leaf `%q = (A, none)` against `.noprov`;
  - **mutation (a)**: if Vellvm's φ value carries an aid (`(A, some [aid'])`, any `aid'`), the
    target clause fails; so does the original value against the null block's `.val`
    (`PtrRel.nullBlockWild`) at the φ slot;
  - **mutation (b)**: the φ reading the other value `%a` (g8_phi2's `%prov` edge, here as a mutated
    φ on the same edge): `phiVals5` gives `%a`'s pointer `(addr, some [aid])`. Against the slot
    LLVM2Lean's jump writes (`.noprov`, from `%p`) the target clause fails; against `%a`'s slot
    (`.val qa`) it holds, so the pairing changes from the wild leaf to the provenance leaf.

Only Vellvm's side is reached. LLVM2Lean's environment is quantified, as in `RetValOk6VReached`,
`WildPairsF6CalleeReached`; only the jump's shape is read from `g8_phi.ll`'s
LLVM2Lean module. The quantified `qa`/`vx` are not tied to Vellvm's `%a`/`%x`, so this is a
`WildPairs6` instance, not an `EnvRel6` one. The φ's only operand is the
local `%p`, so `wildPairs6_jump`'s constant premise `hK` is vacuous and only its local arm is
exercised; the constant arm's rule 6 is `wildPairV_constEval`.
g8_phi2.ll, with two predecessors, is reached in `WildPairsF6JumpPhi2Reached`
All proofs use only the three standard axioms.
-/

namespace Equiv.Whole.WildPairsF6JumpReached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Numeric
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.WildPairsF6 (WildPairs6 WildPairV WildPair wildPairs6_jump)
open Equiv.Sim.TermF4Edge (JumpSrc)
open Equiv.Sim.TermF5 (phiVals5)
open LLVM2Lean.IR (Env Val PPtr)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.ExamplesRunCommon (vagg map_In_const EOU_map_ret)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP
set_option autoImplicit false
set_option linter.unusedSimpArgs false

def g8_phiP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/g8_phi.v.ast"
def g8_phiV : VProg := vellvm_prog% "fixtures/f6/g8_phi.v.ast"
def g8_phiM : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/g8_phi.ll"
theorem inF6_g8_phi : Equiv.Fragment.InF6 g8_phiP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g8_phi : lower g8_phiP = g8_phiV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [g8_phiP, g8_phiV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 100000 in
theorem modF4_g8p : Equiv.Ops.MemInvInitF4.ModF4 (lower g8_phiP) g8_phiM where
  globals := by rw [lower_g8_phi]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_g8_phi]; decide +kernel
  nodup := by rw [lower_g8_phi]; decide +kernel
  noKernel := by decide +kernel

open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 alloca_step alloca_al)
open Equiv.Whole.RetValOk6VReached (aId i64T)

abbrev entryId : block_id := Name (string% "entry")
abbrev nextId : block_id := Name (string% "next")

def gpDf : definition dtyp (cfg dtyp) := g8_phiV.m_definitions[0]!
def gpB0 : block dtyp := (blks (df_instrs gpDf))[0]!
def gpBn : block dtyp := (blks (df_instrs gpDf))[1]!

/-- `%q`'s φ on the edge from `entry`, with operand `e`. -/
def phiQ (e : exp dtyp) (md : List (metadata dtyp)) : Equiv.Corr.VPhis :=
  [((qId, Phi [] ptrT [(entryId, e)]), md)]

/-- The scope of `entry`'s terminator: `%a`, `%x`, `%p`. -/
def scE : Equiv.Corr.Scope := [some aId, some xId, some pId]
/-- The scope of `next` after its φ: the inherited `%a`, `%x`, `%p`, then `%q`. -/
def scN : Equiv.Corr.Scope := [some aId, some xId, some pId, some qId]

set_option maxRecDepth 10000 in
theorem gp_facts : g8_phiV.m_definitions = [gpDf] ∧ g8_phiV.m_globals = [] ∧
    g8_phiV.m_declarations = [] ∧
    RM.find (init (df_instrs gpDf)) (ocfg_map (blks (df_instrs gpDf))) = some gpB0 ∧
    init (df_instrs gpDf) = entryId ∧
    df_args gpDf = [] ∧ dc_name (df_prototype gpDf) = Name (string.ofString "main") ∧
    (∃ mdA mdX mdP, gpB0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), mdA),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX),
       ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdP)]) ∧
    (∃ iid md, gpB0.blk_term = ((iid, TERM_Br_1 nextId), md)) ∧
    RM.find nextId (ocfg_map (blks (df_instrs gpDf))) = some gpBn ∧
    ∃ mdq, gpBn.blk_phis = phiQ (EXP_Ident (ID_Local pId)) mdq :=
  ⟨by unfold gpDf g8_phiV; rfl, rfl, rfl, rfl, rfl, by unfold gpDf g8_phiV; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold gpDf g8_phiV; rfl,
    ⟨_, _, _, rfl⟩, ⟨_, _, rfl⟩, rfl, ⟨_, rfl⟩⟩

/-- The shape `gp_llvm2lean_jump` checks: block 0 ends in `br 1 [loc 2]`, block 1 inherits 3 slots
and has one parameter. -/
def jumpShape (m : LLVM2Lean.IR.Module) : Bool :=
  (match (m.funcs[0]!.blocks[0]!).term with
    | .br ⟨1, [.loc 2]⟩ => true
    | _ => false) &&
  (m.funcs[0]!.blocks[1]!).inherit == 3 && (m.funcs[0]!.blocks[1]!).params.length == 1

/-- **LLVM2Lean's jump** in `g8_phi.ll`: `entry` (block 0) ends in `br 1 [loc 2]` and `next`
(block 1) inherits 3 slots and has one parameter (`%q`). -/
theorem gp_llvm2lean_jump : jumpShape g8_phiM = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `@main`'s entry of `g8_phi.ll` is reached (`WildPairsF6CalleeReached.gc_entry`'s construction). -/
theorem gp_entry : ∃ F x, Reach6 g8_phiP F x ∧ x.top = entryFrm gpDf gpB0 x.top.va := by
  obtain ⟨hdf, hgl, -, hfM, -, hargs, hnM, -⟩ := gp_facts
  have hM := modF4_g8p
  have hba : mcfg_block_addresses (lower g8_phiP) = [] := by rw [lower_g8_phi]; decide +kernel
  have hmain : gpDf ∈ (lower g8_phiP).m_definitions := by rw [lower_g8_phi, hdf]; simp
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [g8_phiP] []) (lower g8_phiP) gpDf rfl hba
      hM.nodup (by rw [lower_g8_phi]; decide +kernel) (by rw [lower_g8_phi, hgl]; decide)
      (by rw [lower_g8_phi, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV g8_phiP = interpreter [string.ofString "todo"] (link_all [g8_phiP] []) :=
    congrArg (fun a => interpreter [a] (link_all [g8_phiP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args gpDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm gpDf gpB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower g8_phiP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨gpDf, gpB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GlueF4.GenvPin (lower g8_phiP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 g8_phiP F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, hR, rfl⟩

theorem assoc_entry (e : exp dtyp) : Vellvm.Utils.Assoc.assoc entryId [(entryId, e)] = some e := by
  unfold Vellvm.Utils.Assoc.assoc
  rw [ite_eq_left (by decide +kernel)]

/-- `phiVals5` of `%q`'s φ fed by a local `y` on the edge from `entry`. -/
theorem phiVals5_phiQ (l : Vellvm.Semantics.Handlers.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) (y : raw_id) (v : dvalue) (md : List (metadata dtyp))
    (h : Maps.lookup y l = some v) :
    phiVals5 l g entryId (phiQ (EXP_Ident (ID_Local y)) md) = some [(qId, v)] := by
  have ha : Equiv.Sim.TermF5.atomValT5 l g (some ptrT) (EXP_Ident (ID_Local y)) = some v := by
    rw [Equiv.Whole.WildPairsF6.atomValT5_local]; exact h
  simp only [phiQ, phiVals5, assoc_entry, ha]

set_option maxRecDepth 100000 in
/-- **The jump into `next` is reached.** `entry`'s `alloca`, `ptrtoint` and `inttoptr` are `VStep6`
steps to `x`, and the jump `entry → next` with `%q`'s φ is a `VStep6` step from `x` to `y`. At `x`,
`%a = (addr, some [aid])`, `%x = i` and `%p = (A, none)`, `A` the unsigned value of `i`; at `y`
the locals are `x`'s with `%q := (A, none)`. -/
theorem gp_jump_reach : ∃ (F : FTab) (x y : VPos) (addr A : Z) (aid : N) (i : Integers.bit_int 64) (mdq : List (metadata dtyp)),
    Reach6 g8_phiP F x ∧ x.top.code = [] ∧ x.top.cur = entryId ∧
    RM.find nextId x.top.bmap = some gpBn ∧ gpBn.blk_phis = phiQ (EXP_Ident (ID_Local pId)) mdq ∧
    Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) ∧
    Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    phiVals5 (locals x.st) (globals x.st) entryId gpBn.blk_phis =
      some [(qId, DVALUE_Base (DVALUE_Pointer (A, none)))] ∧
    VStep6 (lower g8_phiP) F x y ∧ Reach6 g8_phiP F y ∧ y.top.cur = nextId ∧
    y.top.code = gpBn.blk_code ∧
    locals y.st = addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (A, none)))] := by
  obtain ⟨-, -, hdecl, -, hinit, -, -, ⟨mdA, mdX, mdP, hcode⟩, ⟨iid, md, hterm⟩, hfn, mdq, hphis⟩ :=
    gp_facts
  obtain ⟨F, x, hR, htop⟩ := gp_entry
  have hx : x.top.code = gpB0.blk_code := by rw [htop]; rfl
  let iX : VInstrT :=
    ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX)
  let iP : VInstrT :=
    ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdP)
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
  have st1 := vstep6_instr (q := lower g8_phiP) x.top _ [iX, iP] x.callers s s1 x.log log1
    (by rw [hx, hcode]) rfl hrunA ⟨1, pa, addr, aid, rfl, hla, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the ptrtoint of `%a` into `%x`
  obtain ⟨i, hrunX⟩ := ptrtoint_local_step F xId aId mdX x.top.va s1 (addr, some [aid]) hla
  let iv : dvalue := DVALUE_Base (DVALUE_I 64 i)
  let s2 := withLocals s1 (Maps.add xId iv (locals s1))
  have st2 := vstep6_instr (q := lower g8_phiP) { x.top with code := [iX, iP] } _ [iP]
    x.callers s1 s2 log1 log1 rfl rfl hrunX rfl ⟨rfl, rfl⟩ rfl
  have hx2 : Maps.lookup xId (locals s2) = some iv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have ha2 : Maps.lookup aId (locals s2) = some pa := by
    rw [show locals s2 = Maps.add xId iv (locals s1) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hla
  -- the inttoptr of `%x` into `%p`
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let s3 := withLocals s2 (Maps.add pId pv (locals s2))
  have st3 := vstep6_instr (q := lower g8_phiP) { x.top with code := [iP] } _ []
    x.callers s2 s3 log1 log1 rfl rfl
    (inttoptr_step F pId (EXP_Ident (ID_Local xId)) mdP x.top.va s2 i hx2) rfl ⟨rfl, rfl⟩ rfl
  have hp3 : Maps.lookup pId (locals s3) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hx3 : Maps.lookup xId (locals s3) = some iv := by
    rw [show locals s3 = Maps.add pId pv (locals s2) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hx2
  have ha3 : Maps.lookup aId (locals s3) = some pa := by
    rw [show locals s3 = Maps.add pId pv (locals s2) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact ha2
  -- the jump `entry → next` and `%q`'s φ
  let fr : VFrm := { x.top with code := [] }
  let x3 : VPos := ⟨fr, x.callers, s3, log1⟩
  have hR3 : Reach6 g8_phiP F x3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  have hcur : fr.cur = entryId := by
    show x.top.cur = entryId
    rw [htop]; exact hinit
  have hbmap : RM.find nextId fr.bmap = some gpBn := by
    show RM.find nextId x.top.bmap = some gpBn
    rw [htop]; exact hfn
  have hrun : RunsTo F (denote_terminator fr.term) s3 (.inl nextId) s3 := by
    intro T O r _ k
    have ht : fr.term = ((iid, TERM_Br_1 nextId), md) := by
      show x.top.term = _
      rw [htop]; exact hterm
    rw [ht, Equiv.Sim.VInstr.VRun_term_br1]
    exact .refl _
  have hvs : phiVals5 (locals s3) (globals s3) entryId gpBn.blk_phis = some [(qId, pv)] := by
    rw [hphis]; exact phiVals5_phiQ _ _ pId pv mdq hp3
  have hphi : RunsTo F (denote_phis fr.cur gpBn.blk_phis) s3 ()
      (withLocals s3 (addAll (locals s3) [(qId, pv)])) := by
    rw [hcur]
    exact fun r _ k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k s3 _ hvs
  let y : VPos := ⟨⟨fr.bmap, fr.va, nextId, gpBn.blk_code, gpBn.blk_term⟩, x.callers,
    withLocals s3 (addAll (locals s3) [(qId, pv)]), log1⟩
  have hstep : VStep (lower g8_phiP) F x3 y :=
    VStep.jump (q := lower g8_phiP) (F := F) fr x.callers s3 s3 _ log1 nextId gpBn rfl hrun hbmap hphi
  have hS6 : VStep6 (lower g8_phiP) F x3 y := by
    refine ⟨.inl ⟨hstep, ?_, ?_⟩, rfl⟩
    · intro i c hc; cases hc
    · intro i c hc _; cases hc
  exact ⟨F, x3, y, addr, A, aid, i, mdq, hR3, rfl, hcur, hbmap, hphis, ha3, hx3, hp3, hvs, hS6,
    Reach6.steps hR3 (.step hS6 (.refl _)), rfl, rfl, rfl⟩

/-! ## The pairing clause at the jump -/

/-- `%q`'s lookup after the φ. -/
theorem lookup_q_addAll (l : Vellvm.Semantics.Handlers.local_env) (v : dvalue) :
    Maps.lookup qId (addAll l [(qId, v)]) = some v := Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-- **The source clause** at `entry`'s terminator, for LLVM2Lean's source environment
`#[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)]`. -/
theorem src_pairs (l : Vellvm.Semantics.Handlers.local_env) (addr A : Z) (aid : N)
    (i : Integers.bit_int 64)
    (hla : Maps.lookup aId l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hlp : Maps.lookup pId l = some (DVALUE_Base (DVALUE_Pointer (A, none))))
    (qa : LLVM2Lean.IR.Ptr) (vx : LLVM2Lean.IR.PVal 64) (a : BitVec 64) (res : Option LLVM2Lean.IR.Ptr)
    (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    WildPairs6 scE l #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] := by
  intro lvl y dv w hy hl hw
  match lvl, hy, hw with
  | 0, hy, hw =>
    simp only [scE, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hla] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.ptr (.val qa)) = some w from hw)
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, h⟩ => (by cases h)⟩
  | 1, hy, hw =>
    simp only [scE, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlx] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.int 64 vx) = some w from hw)
    trivial
  | 2, hy, hw =>
    simp only [scE, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlp] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.ptr (.noprov a res sole st)) = some w from hw)
    exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
  | n + 3, hy, _ => simp [scE] at hy

/-- `JumpSrc` for `%q`'s φ fed by `%p` (level 2): LLVM2Lean writes `ρ[2]`. -/
theorem jumpSrc_p (ρ : Env) (w : Val) (hw : ρ[2]? = some w) (md : List (metadata dtyp)) :
    JumpSrc scE ρ entryId 3 (phiQ (EXP_Ident (ID_Local pId)) md) (Env.jump ρ 3 [w]) := by
  refine ⟨[w], rfl, rfl, fun j y fm dt args md' z hj ha => ?_⟩
  match j, hj with
  | 0, hj =>
    simp only [phiQ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hj
    obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hj
    rw [assoc_entry] at ha
    cases ha
    exact ⟨2, rfl, by rw [hw]; rfl⟩
  | j + 1, hj => simp [phiQ] at hj

/-- The target clause from `wildPairs6_jump`, at any `l` whose `%a`, `%x`, `%p` are as at the
jump's source, for LLVM2Lean's source environment `#[.ptr (.val qa), .int 64 vx, .ptr (.noprov …)]`
and its jump `Env.jump ρ 3 [ρ[2]]`. -/
theorem tgt_pairs (l : Vellvm.Semantics.Handlers.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) (addr A : Z) (aid : N)
    (i : Integers.bit_int 64) (md : List (metadata dtyp))
    (hla : Maps.lookup aId l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hlp : Maps.lookup pId l = some (DVALUE_Base (DVALUE_Pointer (A, none))))
    (qa : LLVM2Lean.IR.Ptr) (vx : LLVM2Lean.IR.PVal 64) (a : BitVec 64) (res : Option LLVM2Lean.IR.Ptr)
    (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    WildPairs6 scN (addAll l [(qId, DVALUE_Base (DVALUE_Pointer (A, none)))])
      (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3
        [.ptr (.noprov a res sole st)]) := by
  have hvs := phiVals5_phiQ l g pId _ md hlp
  have h := wildPairs6_jump (genv := g) (k := 3) (src_pairs l addr A aid i hla hlx hlp qa vx a res sole st)
    (jumpSrc_p _ _ rfl md) (Equiv.Whole.TermStepF6.phiVals5_fst l g entryId _ _ hvs)
    (Equiv.Whole.TermStepF6.phiVals5_getElem l g entryId _ _ hvs) rfl
    (show ([aId, xId, pId, qId] : List raw_id).Nodup by decide +kernel)
    (fun j y fm dt args md' e v w hj he hne _ _ => by
      match j, hj with
      | 0, hj =>
        simp only [phiQ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hj
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hj
        rw [assoc_entry] at he
        cases he
        exact absurd rfl (hne pId)
      | j + 1, hj => simp [phiQ] at hj)
  exact h

/-- A target environment whose `%q` slot (level 3) is `w`, against a Vellvm `%q` value `v`: if the
pair fails `WildPairV`, the target clause fails. -/
theorem not_tgt_pairs (l : Vellvm.Semantics.Handlers.local_env) (v : dvalue) (ρ : Env) (w : Val)
    (hw : (Env.jump ρ 3 [w])[3]? = some w) (h : ¬ WildPairV v w) :
    ¬ WildPairs6 scN (addAll l [(qId, v)]) (Env.jump ρ 3 [w]) :=
  fun hW => h (hW 3 qId v w rfl (lookup_q_addAll l v) hw)

/-- **Rule 6 for `wildPairs6_jump` at a reached jump** (`g8_phi.ll`). At
the jump `entry → next` of `gp_jump_reach` (`x`, the source, and `y`, after `%q`'s φ, both `Reach6`,
with `%p = %q = (A, none)`), for every LLVM2Lean source environment
`ρ = #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)]` (LLVM2Lean's jump writes
`Env.jump ρ 3 [ρ[2]]`, `gp_llvm2lean_jump`):
- **instance**: the source clause and `JumpSrc` hold, and `WildPairs6` holds on the target scope
  `[%a, %x, %p, %q]` at `y`'s locals, the instance of `wildPairs6_jump` (wild leaf
  `none ↔ .noprov`);
- **mutation (a)**: a Vellvm φ value with an aid `(A, some [aid'])` fails the target clause, and
  so does `y`'s locals against the null block's `.val` at `%q`'s slot;
- **mutation (b)**: the φ reading `%a` instead (`phiQ (%a)`) gives `%a`'s pointer; against the
  `.noprov` LLVM2Lean writes for `%p` the target clause fails, and against `%a`'s slot `.val qa`
  it holds. -/
theorem wildPairs6_g8_phi_jump_reached :
    ∃ (F : FTab) (x y : VPos) (addr A : Z) (aid : N) (mdq : List (metadata dtyp)),
    Reach6 g8_phiP F x ∧ x.top.code = [] ∧ x.top.cur = entryId ∧
    RM.find nextId x.top.bmap = some gpBn ∧ gpBn.blk_phis = phiQ (EXP_Ident (ID_Local pId)) mdq ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    VStep6 (lower g8_phiP) F x y ∧ Reach6 g8_phiP F y ∧ y.top.cur = nextId ∧
    Maps.lookup qId (locals y.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    (∀ qa vx a res sole st,
      WildPairs6 scE (locals x.st) #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] ∧
      JumpSrc scE #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] entryId 3 gpBn.blk_phis
        (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3 [.ptr (.noprov a res sole st)]) ∧
      WildPairs6 scN (locals y.st)
        (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3 [.ptr (.noprov a res sole st)])) ∧
    (∀ qa vx a res sole st (aid' : N),
      ¬ WildPairs6 scN (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (A, some [aid'])))])
        (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3 [.ptr (.noprov a res sole st)])) ∧
    (∀ qa vx a res sole st,
      ¬ WildPairs6 scN (locals y.st)
        (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3
          [.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)])) ∧
    phiVals5 (locals x.st) (globals x.st) entryId (phiQ (EXP_Ident (ID_Local aId)) mdq) =
      some [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] ∧
    (∀ qa vx a res sole st,
      ¬ WildPairs6 scN (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
        (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3 [.ptr (.noprov a res sole st)]) ∧
      WildPairs6 scN (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
        (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3 [.ptr (.val qa)])) := by
  obtain ⟨F, x, y, addr, A, aid, i, mdq, hR, hc, hcur, hbm, hphis, hla, hlx, hlp, -, hS, hRy, hcy, -, hly⟩ :=
    gp_jump_reach
  have hW := fun qa vx a res sole st =>
    tgt_pairs (locals x.st) (globals x.st) addr A aid i mdq hla hlx hlp qa vx a res sole st
  refine ⟨F, x, y, addr, A, aid, mdq, hR, hc, hcur, hbm, hphis, hlp, hS, hRy, hcy,
    by rw [hly]; exact lookup_q_addAll _ _, fun qa vx a res sole st => ⟨src_pairs _ addr A aid i hla hlx hlp
      qa vx a res sole st, by rw [hphis]; exact jumpSrc_p _ _ rfl mdq, by rw [hly]; exact hW qa vx a res sole st⟩,
    fun qa vx a res sole st aid' => not_tgt_pairs _ _ _ _ rfl
      (fun h => absurd ((h.2 ⟨_, _, _, _, rfl⟩) : some [aid'] = none) (by simp)),
    fun qa vx a res sole st => by
      rw [hly]
      exact not_tgt_pairs _ _ _ _ rfl (fun h => by
        obtain ⟨_, _, _, _, h'⟩ := h.1 rfl
        cases h'),
    phiVals5_phiQ _ _ aId _ mdq hla, fun qa vx a res sole st => ⟨not_tgt_pairs _ _ _ _ rfl
      (fun h => absurd ((h.2 ⟨_, _, _, _, rfl⟩) : some [aid] = none) (by simp)), ?_⟩⟩
  have inh : ∀ lvl, lvl < 3 → ∀ y dv w, scN[lvl]? = some (some y) →
      Maps.lookup y (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) = some dv →
      (Env.jump #[.ptr (.val qa), .int 64 vx, .ptr (.noprov a res sole st)] 3 [.ptr (.val qa)])[lvl]? = some w →
      WildPairV dv w := by
    intro lvl hlt y dv w hy hl hw
    have hs := src_pairs (locals x.st) addr A aid i hla hlx hlp qa vx a res sole st
    have hy' : scE[lvl]? = some (some y) := by
      rw [← hy]; simp only [scN, scE]
      match lvl, hlt with
      | 0, _ | 1, _ | 2, _ => rfl
    have hne : y ≠ qId := by
      intro e; subst e
      match lvl, hlt, hy' with
      | 0, _, h | 1, _, h | 2, _, h => simp [scE] at h
    rw [show addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] =
      Maps.add qId _ (locals x.st) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hne)] at hl
    rw [LLVM2Lean.IR.Env.getElem?_jump, ite_eq_left (by simp; omega)] at hw
    exact hs lvl y dv w hy' hl hw
  intro lvl y dv w hy hl hw
  match lvl, hy, hw with
  | 3, hy, hw =>
    simp only [scN, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [lookup_q_addAll] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.ptr (.val qa)) = some w from hw)
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, h⟩ => (by cases h)⟩
  | 0, hy, hw => exact inh 0 (by decide) y dv w hy hl hw
  | 1, hy, hw => exact inh 1 (by decide) y dv w hy hl hw
  | 2, hy, hw => exact inh 2 (by decide) y dv w hy hl hw
  | n + 4, hy, _ => simp [scN] at hy

end Equiv.Whole.WildPairsF6JumpReached
