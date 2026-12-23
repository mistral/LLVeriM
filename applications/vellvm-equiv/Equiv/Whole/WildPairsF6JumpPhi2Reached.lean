import Equiv.Whole.WildPairsF6JumpReached

/-!
# Rule 6 for `wildPairs6_jump` at a reached two-predecessor jump

The two-predecessor extension of `WildPairsF6JumpReached`. The program
is the G8 probe `g8_phi2.ll`, with its `.v.ast`:

```
entry: %a = alloca i32, align 4   %x = ptrtoint ptr %a to i64   %c0 = icmp ne i64 %x, 0
       br i1 %c0, label %wild, label %prov
wild:  %p = inttoptr i64 %x to ptr   br label %join
prov:  br label %join
join:  %q = phi ptr [ %p, %wild ], [ %a, %prov ]   %r = call ptr @id(ptr %q) ...
```

* `g2_entry`: `@main`'s entry is reached, with the memory's keys below `lowBound + 13`
  (`F6Mutations.reach6_main0_entry`'s bound).
* `g2_jump_reach`: `entry`'s `alloca`, `ptrtoint` and `icmp` are `VStep6` steps. `%a`'s address is
  in `(0, lowBound + 17]` (`nextKey_le`), so `%x ≠ 0` and `%c0` is `true` (`icmp_ne0`), and the
  `br` jumps to `wild`. `wild`'s `inttoptr` is a `VStep6` step, and the jump `wild → join` with
  `%q`'s φ is a `VStep6` step. At its source `%p = (A, none)`, and after the φ `%q = (A, none)`.
* `g2_llvm2lean_jump` (`jumpShape2`, `decide`): in LLVM2Lean's module `entry` ends in
  `condBr (loc 2)` to `wild` (block 2) or `prov` (block 1); `wild` ends in `br 3 [loc 3]`
  (`%p`), `prov` in `br 3 [loc 0]` (`%a`); `wild`, `prov` and `join` inherit 3 slots, and `join`
  has one parameter.
* `wildPairs6_g8_phi2_jump_reached`, at the jump `wild → join`:
  - **instance**: for every LLVM2Lean source environment
    `ρW = #[.ptr (.val qa), .int 64 vx, .int 1 vc, .ptr (.noprov a res sole st)]`, the source
    clause and `JumpSrc` hold, and `wildPairs6_jump` gives `WildPairs6` on `join`'s scope
    `[%a, %x, %c0, %q]`, with the wild leaf `%q = (A, none)` against `.noprov`;
  - **mutation (a)**: an aid on Vellvm's φ value fails the target clause; so does `y`'s value
    against the null block's `.val` at the φ slot;
  - **mutation (b)**: the φ taking the other predecessor (`prov`) gives `%a`'s pointer
    `(addr, some [aid])`. Against `wild`'s `.noprov` the target clause fails; on `prov`'s own edge
    (`ρP = #[.ptr (.val qa), .int 64 vx, .int 1 vc]`, `Env.jump ρP 3 [ρP[0]]`) it holds, through
    `wildPairs6_jump`.

Only Vellvm's side is reached, and only its `wild` edge is taken. LLVM2Lean's environments are
quantified, and their `qa`/`vx`/`vc` are not tied to Vellvm's `%a`/`%x`/`%c0`,
so this is a `WildPairs6` instance, not an `EnvRel6` one. Both φ operands are locals, so
`wildPairs6_jump`'s constant premise `hK` is vacuous; its constant arm's rule 6 is
`wildPairV_constEval`. All proofs use only the three standard axioms.
-/

namespace Equiv.Whole.WildPairsF6JumpPhi2Reached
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

def g8_phi2P : Equiv.Fragment.Prog := vellvm_ast% "fixtures/f6/g8_phi2.v.ast"
def g8_phi2V : VProg := vellvm_prog% "fixtures/f6/g8_phi2.v.ast"
def g8_phi2M : LLVM2Lean.IR.Module := ll_file% "fixtures/f6/g8_phi2.ll"
theorem inF6_g8_phi2 : Equiv.Fragment.InF6 g8_phi2P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_g8_phi2 : lower g8_phi2P = g8_phi2V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "id")) (callee_attrs g8_phi2P) =
      some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs g8_phi2P = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, g8_phi2P, g8_phi2V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 100000 in
theorem modF4_g8p2 : Equiv.Ops.MemInvInitF4.ModF4 (lower g8_phi2P) g8_phi2M where
  globals := by rw [lower_g8_phi2]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_g8_phi2]; decide +kernel
  nodup := by rw [lower_g8_phi2]; decide +kernel
  noKernel := by decide +kernel

open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 alloca_step alloca_al)
open Equiv.Whole.RetValOk6VReached (aId i64T)

abbrev entryId : block_id := Name (string% "entry")
abbrev wildId : block_id := Name (string% "wild")
abbrev provId : block_id := Name (string% "prov")
abbrev joinId : block_id := Name (string% "join")
abbrev c0Id : raw_id := Name (string% "c0")

def g2Df : definition dtyp (cfg dtyp) := g8_phi2V.m_definitions[1]!
def g2B0 : block dtyp := (blks (df_instrs g2Df))[0]!
def g2Bw : block dtyp := (blks (df_instrs g2Df))[1]!
def g2Bj : block dtyp := (blks (df_instrs g2Df))[3]!

open Equiv.Bridge.Int (toBV ofBV) in
/-- `icmp ne i64 %x, 0` on a nonzero `%x` is `true`. -/
theorem icmp_ne0 (l : Vellvm.Semantics.Handlers.local_env) (i : Integers.bit_int 64)
    (hx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hnz : (Integers.unsigned 64 i).toInt ≠ 0) :
    ∃ c, opVal l (OP_ICmp false icmp.Ne i64T (EXP_Ident (ID_Local xId))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))) =
      some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 1 c))) ∧
      Vellvm.Semantics.VellvmIntegers.equ c Vellvm.Semantics.VellvmIntegers.one = true := by
  obtain ⟨z, hz, hz0⟩ : ∃ z, denote_int_syntax_as_int i64T (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))) =
      Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 64 z)) ∧ (Integers.unsigned 64 z).toInt = 0 :=
    ⟨_, rfl, by decide +kernel⟩
  simp only [opVal, atomVal, hx, hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  simp only [Vellvm.Semantics.Operations.Compare.eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
    Vellvm.Semantics.Operations.Compare.eval_icmp_int_base]
  have hE := Equiv.Ops.eval_int_icmp_bits false icmp.Ne 64 i z
  have hz' : toBV 64 z = 0#64 := by
    simp only [Equiv.Bridge.Int.toBV, hz0]; rfl
  have hr := Equiv.Bridge.Int.unsigned_range 64 i
  have hb : toBV 64 i ≠ 0#64 := by
    intro h
    have h' : (toBV 64 i).toNat = 0 := by rw [h]; rfl
    simp only [Equiv.Bridge.Int.toBV, BitVec.toNat_ofNat] at h'
    have h'' : (Integers.unsigned 64 i).toInt.toNat % 2 ^ 64 = 0 := h'
    have hr' : (Integers.unsigned 64 i).toInt < 2 ^ 64 := hr.2
    omega
  have hv : (Equiv.Ops.icmpPred icmp.Ne).evalBits false (toBV 64 i) (toBV 64 z) = .val (BitVec.ofBool true) := by
    rw [hz']
    simp [Equiv.Ops.icmpPred, LLVM2Lean.IR.ICmpPred.evalBits, LLVM2Lean.IR.ICmpPred.bits, hb]
    rw [show (toBV 64 i != 0#64) = true from bne_iff_ne.2 hb]; rfl
  rw [hv] at hE
  refine ⟨ofBV 1 (BitVec.ofBool true), ?_, by decide +kernel⟩
  split
  · rename_i e _
    have : e = rfl := rfl
    subst this
    rw [hE]; rfl
  · rename_i hne _; exact absurd rfl hne

abbrev qId : raw_id := Name (string% "q")
abbrev pId : raw_id := Name (string% "p")

/-- `%q`'s φ: `[%p, %wild], [%a, %prov]`. -/
def phiQ2 (md : List (metadata dtyp)) : Equiv.Corr.VPhis :=
  [((qId, Phi [] ptrT [(wildId, EXP_Ident (ID_Local pId)), (provId, EXP_Ident (ID_Local aId))]), md)]

set_option maxRecDepth 10000 in
theorem g2_facts : g8_phi2V.m_globals = [] ∧ g8_phi2V.m_declarations = [] ∧
    g2Df ∈ g8_phi2V.m_definitions ∧
    RM.find (init (df_instrs g2Df)) (ocfg_map (blks (df_instrs g2Df))) = some g2B0 ∧
    init (df_instrs g2Df) = entryId ∧
    df_args g2Df = [] ∧ dc_name (df_prototype g2Df) = Name (string.ofString "main") ∧
    (∃ mdA mdX mdC, g2B0.blk_code =
      [((IId aId, INSTR_Alloca i32 [al4]), mdA),
       ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX),
       ((IId c0Id, INSTR_Op (OP_ICmp false icmp.Ne i64T (EXP_Ident (ID_Local xId))
          (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))))), mdC)]) ∧
    (∃ iid md, g2B0.blk_term = ((iid, TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local c0Id)) wildId provId), md)) ∧
    RM.find wildId (ocfg_map (blks (df_instrs g2Df))) = some g2Bw ∧
    g2Bw.blk_phis = [] ∧
    (∃ mdP, g2Bw.blk_code =
      [((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdP)]) ∧
    (∃ iid md, g2Bw.blk_term = ((iid, TERM_Br_1 joinId), md)) ∧
    RM.find joinId (ocfg_map (blks (df_instrs g2Df))) = some g2Bj ∧
    ∃ mdq, g2Bj.blk_phis = phiQ2 mdq :=
  ⟨rfl, rfl, by unfold g2Df g8_phi2V; simp, rfl, rfl, by unfold g2Df g8_phi2V; rfl,
    by rw [Equiv.Sim.VMainF1.main_str]; unfold g2Df g8_phi2V; rfl,
    ⟨_, _, _, rfl⟩, ⟨_, _, rfl⟩, rfl, rfl, ⟨_, rfl⟩, ⟨_, _, rfl⟩, rfl, ⟨_, rfl⟩⟩

/-- The shape `g2_llvm2lean_jump` checks, in `@main` (function 1): `entry` (block 0) ends in
`condBr (loc 2) wild prov` (LLVM2Lean numbers `prov` as block 1 and `wild` as block 2), `wild`
(block 2) ends in `br 3 [loc 3]` (the φ's slot is
`%p`, slot 3), `prov` (block 1) ends in `br 3 [loc 0]` (`%a`, slot 0), `wild` and `prov` inherit
`entry`'s 3 slots (`%a`, `%x`, `%c0`), and `join` (block 3) inherits 3 slots and has one parameter. -/
def jumpShape2 (m : LLVM2Lean.IR.Module) : Bool :=
  (match (m.funcs[1]!.blocks[0]!).term with
    | .condBr (.loc 2) ⟨2, []⟩ ⟨1, []⟩ => true
    | _ => false) &&
  (match (m.funcs[1]!.blocks[2]!).term with
    | .br ⟨3, [.loc 3]⟩ => true
    | _ => false) &&
  (match (m.funcs[1]!.blocks[1]!).term with
    | .br ⟨3, [.loc 0]⟩ => true
    | _ => false) &&
  (m.funcs[1]!.blocks[2]!).inherit == 3 && (m.funcs[1]!.blocks[1]!).inherit == 3 &&
  (m.funcs[1]!.blocks[3]!).inherit == 3 &&
  (m.funcs[1]!.blocks[3]!).params.length == 1

theorem g2_llvm2lean_jump : jumpShape2 g8_phi2M = true := by decide +kernel

theorem lowBound_g2 : Equiv.Ops.MemInvInitF4.lowBound (lower g8_phi2P) < 1000 := by
  rw [lower_g8_phi2]; decide +kernel

set_option maxRecDepth 100000 in
/-- `@main`'s entry of `g8_phi2.ll` is reached, with the entry frame and the memory's keys below
`lowBound + 13` (`WildPairsF6JumpReached.gp_entry` and `F6Mutations.reach6_main0_entry`). -/
theorem g2_entry : ∃ F x, Reach6 g8_phi2P F x ∧ x.top = entryFrm g2Df g2B0 x.top.va ∧
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower g8_phi2P) + 13) := by
  obtain ⟨hgl, -, hmem, hfM, -, hargs, hnM, -⟩ := g2_facts
  have hM := modF4_g8p2
  have hba : mcfg_block_addresses (lower g8_phi2P) = [] := by rw [lower_g8_phi2]; decide +kernel
  have hmain : g2Df ∈ (lower g8_phi2P).m_definitions := by rw [lower_g8_phi2]; exact hmem
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [g8_phi2P] []) (lower g8_phi2P) g2Df rfl hba
      hM.nodup (by rw [lower_g8_phi2]; decide +kernel) (by rw [lower_g8_phi2, hgl]; decide)
      (by rw [lower_g8_phi2, hgl]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hnM
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV g8_phi2P = interpreter [string.ofString "todo"] (link_all [g8_phi2P] []) :=
    congrArg (fun a => interpreter [a] (link_all [g8_phi2P] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args g2Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm g2Df g2B0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower g8_phi2P) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨g2Df, g2B0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  have hG : GlueF4.GenvPin (lower g8_phi2P) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 g8_phi2P F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV
  exact ⟨F, x0, hR, rfl,
    keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hal' hst⟩

/-- `F6Mutations.ptrtoint_local_step`, keeping the value: the `i64` is the address mod `2^64`. -/
theorem ptrtoint_local_step' (F : FTab) (dst x : raw_id) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (a : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hx : Maps.lookup x (locals s) = some (DVALUE_Base (DVALUE_Pointer a))) :
    ∃ i, RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint)
        (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Local x)) (DTYPE_Base (DTYPE_I 64)))), md) va) s ()
      (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_I 64 i)) (locals s))) ∧
      (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt = a.1.toInt % 2^64 := by
  obtain ⟨i, hi, hv⟩ := ptrtoint_mem s.1 a
  refine ⟨i, ?_, hv⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_convImpure, bind_bind]
  refine (VRun_atom r _ (EXP_Ident (ID_Local x)) _ s _ hx).trans ?_
  refine (Equiv.Sim.VInstr.Run_vis_mem r _ _ s _ _ hi).trans ?_
  rw [lwrite_eq, bind_vis, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem assoc_wild (e1 e2 : exp dtyp) :
    Vellvm.Utils.Assoc.assoc wildId [(wildId, e1), (provId, e2)] = some e1 := by
  unfold Vellvm.Utils.Assoc.assoc
  rw [ite_eq_left (by decide +kernel)]

theorem assoc_prov (e1 e2 : exp dtyp) :
    Vellvm.Utils.Assoc.assoc provId [(wildId, e1), (provId, e2)] = some e2 := by
  unfold Vellvm.Utils.Assoc.assoc
  rw [ite_eq_right (by decide +kernel)]
  unfold Vellvm.Utils.Assoc.assoc
  rw [ite_eq_left (by decide +kernel)]

/-- `phiVals5` of `%q`'s φ on the edge from `wild`: `%p`'s value. -/
theorem phiVals5_wild (l : Vellvm.Semantics.Handlers.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) (v : dvalue) (md : List (metadata dtyp))
    (h : Maps.lookup pId l = some v) :
    phiVals5 l g wildId (phiQ2 md) = some [(qId, v)] := by
  have ha : Equiv.Sim.TermF5.atomValT5 l g (some ptrT) (EXP_Ident (ID_Local pId)) = some v := by
    rw [Equiv.Whole.WildPairsF6.atomValT5_local]; exact h
  simp only [phiQ2, phiVals5, assoc_wild, ha]

/-- `phiVals5` of `%q`'s φ on the edge from `prov`: `%a`'s value. -/
theorem phiVals5_prov (l : Vellvm.Semantics.Handlers.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) (v : dvalue) (md : List (metadata dtyp))
    (h : Maps.lookup aId l = some v) :
    phiVals5 l g provId (phiQ2 md) = some [(qId, v)] := by
  have ha : Equiv.Sim.TermF5.atomValT5 l g (some ptrT) (EXP_Ident (ID_Local aId)) = some v := by
    rw [Equiv.Whole.WildPairsF6.atomValT5_local]; exact h
  simp only [phiQ2, phiVals5, assoc_prov, ha]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The jump `wild → join` is reached.** `entry`'s `alloca`, `ptrtoint` and `icmp ne %x, 0` are
`VStep6` steps; `%a`'s address is in `(0, lowBound + 17]`, so `%x ≠ 0`, `%c0` is `true` and the
`br` jumps to `wild` (no φs); `wild`'s `inttoptr` is a `VStep6` step to `x`; and the jump
`wild → join` with `%q`'s φ is a `VStep6` step from `x` to `y`. At `x`, `%a = (addr, some [aid])`,
`%x = i`, `%c0 = c` and `%p = (A, none)`, `A` the unsigned value of `i`; at `y` the locals are
`x`'s with `%q := (A, none)`. -/
theorem g2_jump_reach : ∃ (F : FTab) (x y : VPos) (addr A : Z) (aid : N) (i : Integers.bit_int 64)
    (c : Integers.bit_int 1) (mdq : List (metadata dtyp)),
    Reach6 g8_phi2P F x ∧ x.top.code = [] ∧ x.top.cur = wildId ∧
    RM.find joinId x.top.bmap = some g2Bj ∧ g2Bj.blk_phis = phiQ2 mdq ∧
    Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) ∧
    Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) ∧
    Maps.lookup c0Id (locals x.st) = some (DVALUE_Base (DVALUE_I 1 c)) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    phiVals5 (locals x.st) (globals x.st) wildId g2Bj.blk_phis =
      some [(qId, DVALUE_Base (DVALUE_Pointer (A, none)))] ∧
    VStep6 (lower g8_phi2P) F x y ∧ Reach6 g8_phi2P F y ∧ y.top.cur = joinId ∧
    y.top.code = g2Bj.blk_code ∧
    locals y.st = addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (A, none)))] := by
  obtain ⟨-, -, -, -, hinit, -, -, ⟨mdA, mdX, mdC, hcode⟩, ⟨iid, md, hterm⟩, hfw, hphw,
    ⟨mdP, hcodeW⟩, ⟨iidW, mdW, htermW⟩, hfj, mdq, hphis⟩ := g2_facts
  obtain ⟨F, x, hR, htop, hK⟩ := g2_entry
  have hlb := lowBound_g2
  have hx : x.top.code = g2B0.blk_code := by rw [htop]; rfl
  let iX : VInstrT :=
    ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), mdX)
  let iC : VInstrT :=
    ((IId c0Id, INSTR_Op (OP_ICmp false icmp.Ne i64T (EXP_Ident (ID_Local xId))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))))), mdC)
  let iP : VInstrT :=
    ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local xId)) ptrT)), mdP)
  -- the alloca of `%a`
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have h4 : (4 : N).toNat = 4 := rfl
  have hab : 0 < addr.toInt ∧ addr.toInt ≤ Equiv.Ops.MemInvInitF4.lowBound (lower g8_phi2P) + 13 + 4 := by
    rw [← haddr]; rw [h4] at hnk; exact hnk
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
  have st1 := vstep6_instr (q := lower g8_phi2P) x.top _ [iX, iC] x.callers s s1 x.log log1
    (by rw [hx, hcode]) rfl hrunA ⟨1, pa, addr, aid, rfl, hla, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the ptrtoint of `%a` into `%x`
  obtain ⟨i, hrunX, hiv⟩ := ptrtoint_local_step' F xId aId mdX x.top.va s1 (addr, some [aid]) hla
  let iv : dvalue := DVALUE_Base (DVALUE_I 64 i)
  let s2 := withLocals s1 (Maps.add xId iv (locals s1))
  have st2 := vstep6_instr (q := lower g8_phi2P) { x.top with code := [iX, iC] } _ [iC]
    x.callers s1 s2 log1 log1 rfl rfl hrunX rfl ⟨rfl, rfl⟩ rfl
  have hx2 : Maps.lookup xId (locals s2) = some iv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have ha2 : Maps.lookup aId (locals s2) = some pa := by
    rw [show locals s2 = Maps.add xId iv (locals s1) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hla
  -- `%x ≠ 0`, and the icmp
  have hnz : (Integers.unsigned 64 i).toInt ≠ 0 := by
    have h1 : (Integers.unsigned 64 i).toInt = addr.toInt % 2 ^ 64 := hiv
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  obtain ⟨c, hop, hc⟩ := icmp_ne0 (locals s2) i hx2 hnz
  let cv : dvalue := DVALUE_Base (DVALUE_I 1 c)
  let s3 := withLocals s2 (Maps.add c0Id cv (locals s2))
  have hrunC : RunsTo F (denote_instr iC x.top.va) s2 () s3 :=
    fun r _ k => VRun_instr_op r c0Id _ mdC _ k s2 cv hop
  have st3 := vstep6_instr (q := lower g8_phi2P) { x.top with code := [iC] } _ []
    x.callers s2 s3 log1 log1 rfl rfl hrunC rfl ⟨rfl, rfl⟩ rfl
  have hc3 : Maps.lookup c0Id (locals s3) = some cv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hx3 : Maps.lookup xId (locals s3) = some iv := by
    rw [show locals s3 = Maps.add c0Id cv (locals s2) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hx2
  have ha3 : Maps.lookup aId (locals s3) = some pa := by
    rw [show locals s3 = Maps.add c0Id cv (locals s2) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact ha2
  -- the jump `entry → wild` (no φs)
  let fr : VFrm := { x.top with code := [] }
  let x3 : VPos := ⟨fr, x.callers, s3, log1⟩
  have hR3 : Reach6 g8_phi2P F x3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  have hcur : fr.cur = entryId := by
    show x.top.cur = entryId
    rw [htop]; exact hinit
  have hbm : fr.bmap = ocfg_map (blks (df_instrs g2Df)) := by
    show x.top.bmap = _
    rw [htop]; rfl
  have hrun : RunsTo F (denote_terminator fr.term) s3 (.inl wildId) s3 := by
    intro T O r _ k
    have ht : fr.term = ((iid, TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local c0Id)) wildId provId), md) := by
      show x.top.term = _
      rw [htop]; exact hterm
    rw [ht]
    have h := Equiv.Sim.VInstr.VRun_term_br r iid (DTYPE_Base (DTYPE_I 1)) (EXP_Ident (ID_Local c0Id)) wildId provId md k s3 c hc3
    rw [hc] at h
    exact h
  let s4 := withLocals s3 (addAll (locals s3) [])
  have hphi0 : RunsTo F (denote_phis fr.cur g2Bw.blk_phis) s3 () s4 := by
    rw [hphw]
    exact fun r _ k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k s3 [] rfl
  let frW : VFrm := ⟨fr.bmap, fr.va, wildId, g2Bw.blk_code, g2Bw.blk_term⟩
  let x4 : VPos := ⟨frW, x.callers, s4, log1⟩
  have hstep1 : VStep (lower g8_phi2P) F x3 x4 :=
    VStep.jump (q := lower g8_phi2P) (F := F) fr x.callers s3 s3 _ log1 wildId g2Bw rfl hrun
      (by rw [hbm]; exact hfw) hphi0
  have hS1 : VStep6 (lower g8_phi2P) F x3 x4 := by
    refine ⟨.inl ⟨hstep1, ?_, ?_⟩, rfl⟩
    · intro i c hc; cases hc
    · intro i c hc _; cases hc
  -- `wild`'s inttoptr of `%x` into `%p`
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 i)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let s5 := withLocals s4 (Maps.add pId pv (locals s4))
  have st5 := vstep6_instr (q := lower g8_phi2P) frW _ [] x.callers s4 s5 log1 log1
    (by show g2Bw.blk_code = _; rw [hcodeW]) rfl
    (inttoptr_step F pId (EXP_Ident (ID_Local xId)) mdP frW.va s4 i hx3) rfl ⟨rfl, rfl⟩ rfl
  have hp5 : Maps.lookup pId (locals s5) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  have hx5 : Maps.lookup xId (locals s5) = some iv := by
    rw [show locals s5 = Maps.add pId pv (locals s3) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hx3
  have ha5 : Maps.lookup aId (locals s5) = some pa := by
    rw [show locals s5 = Maps.add pId pv (locals s3) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact ha3
  have hc5 : Maps.lookup c0Id (locals s5) = some cv := by
    rw [show locals s5 = Maps.add pId pv (locals s3) from rfl, Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide)]
    exact hc3
  -- the jump `wild → join` and `%q`'s φ
  let fr2 : VFrm := { frW with code := [] }
  let x5 : VPos := ⟨fr2, x.callers, s5, log1⟩
  have hR5 : Reach6 g8_phi2P F x5 := Reach6.steps hR3 (.step hS1 (.step st5 (.refl _)))
  have hbm2 : RM.find joinId fr2.bmap = some g2Bj := by
    show RM.find joinId fr.bmap = _
    rw [hbm]; exact hfj
  have hrun2 : RunsTo F (denote_terminator fr2.term) s5 (.inl joinId) s5 := by
    intro T O r _ k
    have ht : fr2.term = ((iidW, TERM_Br_1 joinId), mdW) := htermW
    rw [ht, Equiv.Sim.VInstr.VRun_term_br1]
    exact .refl _
  have hvs : phiVals5 (locals s5) (globals s5) wildId g2Bj.blk_phis = some [(qId, pv)] := by
    rw [hphis]; exact phiVals5_wild _ _ pv mdq hp5
  have hphi : RunsTo F (denote_phis fr2.cur g2Bj.blk_phis) s5 ()
      (withLocals s5 (addAll (locals s5) [(qId, pv)])) :=
    fun r _ k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k s5 _ hvs
  let y : VPos := ⟨⟨fr2.bmap, fr2.va, joinId, g2Bj.blk_code, g2Bj.blk_term⟩, x.callers,
    withLocals s5 (addAll (locals s5) [(qId, pv)]), log1⟩
  have hstep : VStep (lower g8_phi2P) F x5 y :=
    VStep.jump (q := lower g8_phi2P) (F := F) fr2 x.callers s5 s5 _ log1 joinId g2Bj rfl hrun2 hbm2 hphi
  have hS6 : VStep6 (lower g8_phi2P) F x5 y := by
    refine ⟨.inl ⟨hstep, ?_, ?_⟩, rfl⟩
    · intro i c hc; cases hc
    · intro i c hc _; cases hc
  exact ⟨F, x5, y, addr, A, aid, i, c, mdq, hR5, rfl, rfl, hbm2, hphis, ha5, hx5, hc5, hp5, hvs, hS6,
    Reach6.steps hR5 (.step hS6 (.refl _)), rfl, rfl, rfl⟩

/-! ## The pairing clause at the two edges into `join` -/

/-- The scope of `wild`'s terminator: `%a`, `%x`, `%c0` inherited, then `%p`. -/
def scW : Equiv.Corr.Scope := [some aId, some xId, some c0Id, some pId]
/-- The scope of `prov`'s terminator: `%a`, `%x`, `%c0` inherited. -/
def scP : Equiv.Corr.Scope := [some aId, some xId, some c0Id]
/-- The scope of `join` after its φ: the inherited `%a`, `%x`, `%c0`, then `%q`. -/
def scJ : Equiv.Corr.Scope := [some aId, some xId, some c0Id, some qId]

/-- LLVM2Lean's environment at `wild`'s terminator (quantified): `%a`'s `.val`, `%x`, `%c0`, and
`%p`'s `.noprov`. -/
abbrev ρW (qa : LLVM2Lean.IR.Ptr) (vx : LLVM2Lean.IR.PVal 64) (vc : LLVM2Lean.IR.PVal 1) (a : BitVec 64)
    (res : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) : Env :=
  #[.ptr (.val qa), .int 64 vx, .int 1 vc, .ptr (.noprov a res sole st)]

/-- LLVM2Lean's environment at `prov`'s terminator (quantified). -/
abbrev ρP (qa : LLVM2Lean.IR.Ptr) (vx : LLVM2Lean.IR.PVal 64) (vc : LLVM2Lean.IR.PVal 1) : Env :=
  #[.ptr (.val qa), .int 64 vx, .int 1 vc]

theorem lookup_q_addAll2 (l : Vellvm.Semantics.Handlers.local_env) (v : dvalue) :
    Maps.lookup qId (addAll l [(qId, v)]) = some v := Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-- **The source clause** at `wild`'s terminator. -/
theorem src_pairsW (l : Vellvm.Semantics.Handlers.local_env) (addr A : Z) (aid : N)
    (i : Integers.bit_int 64) (c : Integers.bit_int 1)
    (hla : Maps.lookup aId l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hlc : Maps.lookup c0Id l = some (DVALUE_Base (DVALUE_I 1 c)))
    (hlp : Maps.lookup pId l = some (DVALUE_Base (DVALUE_Pointer (A, none))))
    (qa vx vc a res sole st) : WildPairs6 scW l (ρW qa vx vc a res sole st) := by
  intro lvl y dv w hy hl hw
  match lvl, hy, hw with
  | 0, hy, hw =>
    simp only [scW, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hla] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.ptr (.val qa)) = some w from hw)
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, h⟩ => (by cases h)⟩
  | 1, hy, hw =>
    simp only [scW, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlx] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.int 64 vx) = some w from hw)
    trivial
  | 2, hy, hw =>
    simp only [scW, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlc] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.int 1 vc) = some w from hw)
    trivial
  | 3, hy, hw =>
    simp only [scW, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlp] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.ptr (.noprov a res sole st)) = some w from hw)
    exact ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
  | n + 4, hy, _ => simp [scW] at hy

/-- **The source clause** at `prov`'s terminator. -/
theorem src_pairsP (l : Vellvm.Semantics.Handlers.local_env) (addr : Z) (aid : N)
    (i : Integers.bit_int 64) (c : Integers.bit_int 1)
    (hla : Maps.lookup aId l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hlc : Maps.lookup c0Id l = some (DVALUE_Base (DVALUE_I 1 c)))
    (qa vx vc) : WildPairs6 scP l (ρP qa vx vc) := by
  intro lvl y dv w hy hl hw
  match lvl, hy, hw with
  | 0, hy, hw =>
    simp only [scP, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hla] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.ptr (.val qa)) = some w from hw)
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, h⟩ => (by cases h)⟩
  | 1, hy, hw =>
    simp only [scP, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlx] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.int 64 vx) = some w from hw)
    trivial
  | 2, hy, hw =>
    simp only [scP, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    rw [hlc] at hl; cases hl
    obtain rfl := Option.some.inj (show some (Val.int 1 vc) = some w from hw)
    trivial
  | n + 3, hy, _ => simp [scP] at hy

/-- `JumpSrc` on the edge from `wild`: LLVM2Lean writes `ρ[3]` (`%p`). -/
theorem jumpSrcW (ρ : Env) (w : Val) (hw : ρ[3]? = some w) (md : List (metadata dtyp)) :
    JumpSrc scW ρ wildId 3 (phiQ2 md) (Env.jump ρ 3 [w]) := by
  refine ⟨[w], rfl, rfl, fun j y fm dt args md' z hj ha => ?_⟩
  match j, hj with
  | 0, hj =>
    simp only [phiQ2, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hj
    obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hj
    rw [assoc_wild] at ha
    cases ha
    exact ⟨3, rfl, by rw [hw]; rfl⟩
  | j + 1, hj => simp [phiQ2] at hj

/-- `JumpSrc` on the edge from `prov`: LLVM2Lean writes `ρ[0]` (`%a`). -/
theorem jumpSrcP (ρ : Env) (w : Val) (hw : ρ[0]? = some w) (md : List (metadata dtyp)) :
    JumpSrc scP ρ provId 3 (phiQ2 md) (Env.jump ρ 3 [w]) := by
  refine ⟨[w], rfl, rfl, fun j y fm dt args md' z hj ha => ?_⟩
  match j, hj with
  | 0, hj =>
    simp only [phiQ2, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hj
    obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hj
    rw [assoc_prov] at ha
    cases ha
    exact ⟨0, rfl, by rw [hw]; rfl⟩
  | j + 1, hj => simp [phiQ2] at hj

/-- The target clause on the `wild` edge, from `wildPairs6_jump`. -/
theorem tgt_pairsW (l : Vellvm.Semantics.Handlers.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) (addr A : Z) (aid : N)
    (i : Integers.bit_int 64) (c : Integers.bit_int 1) (md : List (metadata dtyp))
    (hla : Maps.lookup aId l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hlc : Maps.lookup c0Id l = some (DVALUE_Base (DVALUE_I 1 c)))
    (hlp : Maps.lookup pId l = some (DVALUE_Base (DVALUE_Pointer (A, none))))
    (qa vx vc a res sole st) :
    WildPairs6 scJ (addAll l [(qId, DVALUE_Base (DVALUE_Pointer (A, none)))])
      (Env.jump (ρW qa vx vc a res sole st) 3 [.ptr (.noprov a res sole st)]) := by
  have hvs := phiVals5_wild l g _ md hlp
  have h := wildPairs6_jump (genv := g) (k := 3)
    (src_pairsW l addr A aid i c hla hlx hlc hlp qa vx vc a res sole st)
    (jumpSrcW _ _ rfl md) (Equiv.Whole.TermStepF6.phiVals5_fst l g wildId _ _ hvs)
    (Equiv.Whole.TermStepF6.phiVals5_getElem l g wildId _ _ hvs) rfl
    (show ([aId, xId, c0Id, qId] : List raw_id).Nodup by decide +kernel)
    (fun j y fm dt args md' e v w hj he hne _ _ => by
      match j, hj with
      | 0, hj =>
        simp only [phiQ2, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hj
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hj
        rw [assoc_wild] at he
        cases he
        exact absurd rfl (hne pId)
      | j + 1, hj => simp [phiQ2] at hj)
  exact h

/-- The target clause on the `prov` edge, from `wildPairs6_jump`: `%q := %a`'s pointer against
LLVM2Lean's `ρ[0] = .val qa`. -/
theorem tgt_pairsP (l : Vellvm.Semantics.Handlers.local_env)
    (g : Vellvm.Semantics.Handlers.Global.global_env) (addr : Z) (aid : N)
    (i : Integers.bit_int 64) (c : Integers.bit_int 1) (md : List (metadata dtyp))
    (hla : Maps.lookup aId l = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlx : Maps.lookup xId l = some (DVALUE_Base (DVALUE_I 64 i)))
    (hlc : Maps.lookup c0Id l = some (DVALUE_Base (DVALUE_I 1 c)))
    (qa vx vc) :
    WildPairs6 scJ (addAll l [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
      (Env.jump (ρP qa vx vc) 3 [.ptr (.val qa)]) := by
  have hvs := phiVals5_prov l g _ md hla
  have h := wildPairs6_jump (genv := g) (k := 3)
    (src_pairsP l addr aid i c hla hlx hlc qa vx vc)
    (jumpSrcP _ _ rfl md) (Equiv.Whole.TermStepF6.phiVals5_fst l g provId _ _ hvs)
    (Equiv.Whole.TermStepF6.phiVals5_getElem l g provId _ _ hvs) rfl
    (show ([aId, xId, c0Id, qId] : List raw_id).Nodup by decide +kernel)
    (fun j y fm dt args md' e v w hj he hne _ _ => by
      match j, hj with
      | 0, hj =>
        simp only [phiQ2, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hj
        obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hj
        rw [assoc_prov] at he
        cases he
        exact absurd rfl (hne aId)
      | j + 1, hj => simp [phiQ2] at hj)
  exact h

/-- A target environment whose `%q` slot (level 3) is `w`, against a Vellvm `%q` value `v`: if the
pair fails `WildPairV`, the target clause fails. -/
theorem not_tgt_pairsJ (l : Vellvm.Semantics.Handlers.local_env) (v : dvalue) (ρ : Env) (w : Val)
    (hw : (Env.jump ρ 3 [w])[3]? = some w) (h : ¬ WildPairV v w) :
    ¬ WildPairs6 scJ (addAll l [(qId, v)]) (Env.jump ρ 3 [w]) :=
  fun hW => h (hW 3 qId v w rfl (lookup_q_addAll2 l v) hw)

/-- **Rule 6 for `wildPairs6_jump` at a reached jump with two predecessors**
(`g8_phi2.ll`). At the jump `wild → join` of `g2_jump_reach` (`x`,
the source, and `y`, after `%q`'s φ `[%p, %wild], [%a, %prov]`, both `Reach6`; `entry`'s
`br %c0` took `wild`, `%c0 = c`), with `%p = %q = (A, none)`, for every LLVM2Lean source environment
`ρW = #[.ptr (.val qa), .int 64 vx, .int 1 vc, .ptr (.noprov a res sole st)]` (LLVM2Lean's
`wild` jumps with `Env.jump ρW 3 [ρW[3]]`, `g2_llvm2lean_jump`):
- **instance**: the source clause and `JumpSrc` hold, and `WildPairs6` holds on `join`'s scope
  `[%a, %x, %c0, %q]` at `y`'s locals, through `wildPairs6_jump` (wild leaf `none ↔ .noprov`);
- **mutation (a)**: a Vellvm φ value with an aid `(A, some [aid'])` fails the target clause, and
  so does `y`'s locals against the null block's `.val` at `%q`'s slot;
- **mutation (b)**: the φ taking the other predecessor (`prov`) gives `%a`'s pointer
  `(addr, some [aid])` (`phiVals5` from `prov` at `x`'s locals); against the `.noprov` that
  LLVM2Lean's `wild` edge writes the target clause fails, and on `prov`'s own edge
  (`ρP = #[.ptr (.val qa), .int 64 vx, .int 1 vc]`, `Env.jump ρP 3 [ρP[0]]`) it holds, through
  `wildPairs6_jump` again.

Disclosure: only Vellvm's side is reached. LLVM2Lean's environments are quantified, and their
`qa`/`vx`/`vc` are not tied to Vellvm's `%a`/`%x`/`%c0`, so this is a
`WildPairs6` instance, not an `EnvRel6` one. The `prov` edge is not taken on Vellvm's run (`%c0`
is true); mutation (b) evaluates its φ at `x`'s locals, whose `%a`, `%x`, `%c0` are those `prov`
would see. Both φ operands are locals, so `wildPairs6_jump`'s constant premise `hK` is vacuous
(its constant arm's rule 6 is `wildPairV_constEval`). -/
theorem wildPairs6_g8_phi2_jump_reached :
    ∃ (F : FTab) (x y : VPos) (addr A : Z) (aid : N) (mdq : List (metadata dtyp)),
    Reach6 g8_phi2P F x ∧ x.top.code = [] ∧ x.top.cur = wildId ∧
    RM.find joinId x.top.bmap = some g2Bj ∧ g2Bj.blk_phis = phiQ2 mdq ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    VStep6 (lower g8_phi2P) F x y ∧ Reach6 g8_phi2P F y ∧ y.top.cur = joinId ∧
    Maps.lookup qId (locals y.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    (∀ qa vx vc a res sole st,
      WildPairs6 scW (locals x.st) (ρW qa vx vc a res sole st) ∧
      JumpSrc scW (ρW qa vx vc a res sole st) wildId 3 g2Bj.blk_phis
        (Env.jump (ρW qa vx vc a res sole st) 3 [.ptr (.noprov a res sole st)]) ∧
      WildPairs6 scJ (locals y.st)
        (Env.jump (ρW qa vx vc a res sole st) 3 [.ptr (.noprov a res sole st)])) ∧
    (∀ qa vx vc a res sole st (aid' : N),
      ¬ WildPairs6 scJ (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (A, some [aid'])))])
        (Env.jump (ρW qa vx vc a res sole st) 3 [.ptr (.noprov a res sole st)])) ∧
    (∀ qa vx vc a res sole st,
      ¬ WildPairs6 scJ (locals y.st)
        (Env.jump (ρW qa vx vc a res sole st) 3 [.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)])) ∧
    phiVals5 (locals x.st) (globals x.st) provId g2Bj.blk_phis =
      some [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] ∧
    (∀ qa vx vc a res sole st,
      ¬ WildPairs6 scJ (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
        (Env.jump (ρW qa vx vc a res sole st) 3 [.ptr (.noprov a res sole st)])) ∧
    (∀ qa vx vc,
      WildPairs6 scP (locals x.st) (ρP qa vx vc) ∧
      JumpSrc scP (ρP qa vx vc) provId 3 g2Bj.blk_phis (Env.jump (ρP qa vx vc) 3 [.ptr (.val qa)]) ∧
      WildPairs6 scJ (addAll (locals x.st) [(qId, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))])
        (Env.jump (ρP qa vx vc) 3 [.ptr (.val qa)])) := by
  obtain ⟨F, x, y, addr, A, aid, i, c, mdq, hR, hc, hcur, hbm, hphis, hla, hlx, hlc, hlp, -, hS, hRy,
    hcy, -, hly⟩ := g2_jump_reach
  refine ⟨F, x, y, addr, A, aid, mdq, hR, hc, hcur, hbm, hphis, hlp, hS, hRy, hcy,
    by rw [hly]; exact lookup_q_addAll2 _ _,
    fun qa vx vc a res sole st => ⟨src_pairsW _ addr A aid i c hla hlx hlc hlp qa vx vc a res sole st,
      by rw [hphis]; exact jumpSrcW _ _ rfl mdq,
      by rw [hly]; exact tgt_pairsW _ (globals x.st) addr A aid i c mdq hla hlx hlc hlp qa vx vc a res sole st⟩,
    fun qa vx vc a res sole st aid' => not_tgt_pairsJ _ _ _ _ rfl
      (fun h => absurd ((h.2 ⟨_, _, _, _, rfl⟩) : some [aid'] = none) (by simp)),
    fun qa vx vc a res sole st => by
      rw [hly]
      exact not_tgt_pairsJ _ _ _ _ rfl (fun h => by
        obtain ⟨_, _, _, _, h'⟩ := h.1 rfl
        cases h'),
    by rw [hphis]; exact phiVals5_prov _ _ _ mdq hla,
    fun qa vx vc a res sole st => not_tgt_pairsJ _ _ _ _ rfl
      (fun h => absurd ((h.2 ⟨_, _, _, _, rfl⟩) : some [aid] = none) (by simp)),
    fun qa vx vc => ⟨src_pairsP _ addr aid i c hla hlx hlc qa vx vc,
      by rw [hphis]; exact jumpSrcP _ _ rfl mdq,
      tgt_pairsP _ (globals x.st) addr aid i c mdq hla hlx hlc qa vx vc⟩⟩

end Equiv.Whole.WildPairsF6JumpPhi2Reached

