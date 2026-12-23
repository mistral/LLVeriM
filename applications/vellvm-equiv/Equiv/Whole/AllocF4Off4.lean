import Equiv.Whole.AllocF4Reach
import Equiv.Whole.FreeF4Run
import Equiv.Whole.RunHypF3Pairs
import Equiv.Differences.MemKit

/-!
# the D-0009 heap mutation in Lean (`mallocoff4.ll`)

D-0009 (`DIFFERENCES.md`): Vellvm gives UB on a load or store whose `align` annotation exceeds
what its allocation guarantees, and LLVM2Lean gives UB on a misaligned address. F4 carries this as
`RunF3On4`'s `BadAlign` disjunct, read over `GlueF4.withLogG`; a `malloc`'s log entry has
`GlueF4.mallocAlign = 8`, Vellvm's `malloc` alignment (`Memory.lean:369`).

| program | access | Vellvm (`*.vellvm-i.json`) | LLVM2Lean at `Orc.zero` |
|---|---|---|---|
| `mallocoff4.ll` (this file) | `load i64, align 8` at `malloc(16) + 4` | UB "Load with overestimated alignment" | UB "misaligned access" (`off4_why`) |
| `mallocoff8.ll` (the control, `AllocF4Off8`) | `load i64, align 8` at `malloc(16) + 8` | `ret` | `ret` |

The mutation is proved on Vellvm's real run of `mallocoff4.ll`: `interpreter_main_entry_F4_pre`
and `reach4_entry` give `@main`'s entry, one `LibCallStep.intr` step runs `malloc(16)` (log entry
`⟨nk, 16, 8⟩`), and four instruction steps (`gep`, `store`, `gep`, `store`) reach the `load`. Its
address is `nk + 4`, and `8 ∤ 4` (`off4_body_bad`, `off4_entry_bad`). So `mallocoff4.ll` breaks
`RunF3On4` (`not_alignedOn4_off4`, `not_runF3On4_off4`). No F4 definition is changed.
-/

namespace Equiv.Whole.AllocF4Off4
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
attribute [local simp] ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array
set_option linter.unusedSimpArgs false

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def off4P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/mallocoff4.v.ast"
def off4M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/mallocoff4.ll"
def off4V : VProg := vellvm_prog% "docs/hypotheses/f4-examples/mallocoff4.v.ast"

set_option maxRecDepth 100000 in
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit in
/-- LLVM2Lean at `Orc.zero`: the `load i64, align 8` at `malloc(16) + 4` is UB, "misaligned access". -/
theorem off4_why : ubOf (Exec.run {} off4M (Exec.callSetup off4M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "misaligned access" := by decide +kernel

theorem inF4_off4 : Equiv.Fragment.InF4 off4P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_off4 : lower off4P = off4V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs off4P) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs off4P) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs off4P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, off4P, off4V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem hba_off4 : mcfg_block_addresses (lower off4P) = [] := by rw [lower_off4]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_off4 : Equiv.Ops.MemInvInitF4.ModF4 (lower off4P) off4M where
  globals := lower_off4 ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_off4]; decide +kernel
  nodup := by rw [lower_off4]; decide +kernel
  noKernel := by decide +kernel

def off4Df : definition dtyp (cfg dtyp) := off4V.m_definitions[0]!
def off4B0 : block dtyp := (blks (df_instrs off4Df))[0]!
set_option maxRecDepth 10000 in
theorem off4_defs : off4V.m_definitions = [off4Df] := by unfold off4Df off4V; rfl
set_option maxRecDepth 10000 in
theorem off4_globs : off4V.m_globals = [] := by unfold off4V; rfl
set_option maxRecDepth 10000 in
theorem off4_facts : RM.find (init (df_instrs off4Df)) (ocfg_map (blks (df_instrs off4Df))) = some off4B0 ∧
    (df_args off4Df).length = 0 := ⟨rfl, rfl⟩

open Equiv.Whole.FreeF4Examples (mallocI c16)
abbrev pI : raw_id := Equiv.Whole.FreeF4Examples.pId
abbrev qI : raw_id := Name (string% "q")
abbrev rI : raw_id := Name (string% "r")
abbrev vI : raw_id := Name (string% "v")
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev fl0 : gep_flags := { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
abbrev c4 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
abbrev c8 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))
abbrev c7 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D7))
abbrev c0 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))
abbrev al4 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
abbrev al8 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))
abbrev gepI (c : exp dtyp) : instr dtyp :=
  INSTR_Op (OP_GetElementPtr fl0 i8 (ptrT, EXP_Ident (ID_Local pI)) [(i64, c)])

set_option maxRecDepth 10000 in
theorem off4_code : ∃ m1 m2 m3 m4 m5 m6 c, off4B0.blk_code =
    mallocI pI m1 :: ((IId qI, gepI c4), m2) ::
    ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local qI)) [al4]), m3) ::
    ((IId rI, gepI c8), m4) ::
    ((IVoid 1, INSTR_Store (i32, c0) (ptrT, EXP_Ident (ID_Local rI)) [al4]), m5) ::
    ((IId vI, INSTR_Load i64 (ptrT, EXP_Ident (ID_Local qI)) [al8]), m6) :: c ∧
    metadata_range m1 = none := by
  refine ⟨_, _, _, _, _, _, _, rfl, ?_⟩; with_unfolding_all rfl


open Vellvm.Semantics.Operations.Gep in
/-- **A flag-free one-index `gep`** moves the address by the step's offset (no bound on the base:
with every flag `false`, Vellvm's `gep_flags_violated` is `false`). -/
theorem gep0 (t : dtyp) (dv : dvalue) (k sz : Z) (addr : Z) (pr : _)
    (hst : gep_steps t [dv] = raise_ret (some [(k, sz)])) (ht : gep_trunc_violated fl0 [dv] = false)
    (hsz : sz.toInt = 1) :
    ∃ a', a'.toInt = addr.toInt + k.toInt ∧
      eval_gep fl0 t (DVALUE_Base (DVALUE_Pointer (addr, pr))) [dv] =
        raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) := by
  have e := Equiv.Ops.eval_gep_steps fl0 t (addr, pr) [dv] _ hst
  have hviol : gep_flags_violated fl0 addr [(k, sz)] = false := by simp [gep_flags_violated]
  rw [hviol, ht] at e
  refine ⟨_, ?_, e⟩
  show (addr + gep_offset [(k, sz)]).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]; simp [Equiv.Ops.vsum, hsz]

open Vellvm.Semantics.Operations.Gep in
/-- The step of `%dst = getelementptr i8, ptr %p, i64 c` (flags all `false`). -/
theorem gep0_step (F : FTab) (dst : raw_id) (c : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (dv : dvalue)
    (hc : ∀ l, atomVal l (some i64) c = some dv) (k sz : Z)
    (hst : gep_steps i8 [dv] = raise_ret (some [(k, sz)])) (ht : gep_trunc_violated fl0 [dv] = false)
    (hsz : sz.toInt = 1)
    (a : Z) (pr : _) (hx : Maps.lookup pI (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt + k.toInt ∧
      RunsTo F (denote_instr ((IId dst, gepI c), md) va) s ()
        (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', ha', hg⟩ := gep0 i8 dv k sz a pr hst ht hsz
  refine ⟨a', ha', ?_⟩
  intro T O r _ kk
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pI)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (hc _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

/-- One non-call, non-library instruction step keeps the position in `p`'s run (`Reach4`). -/
theorem reach_instr {p : Equiv.Fragment.Prog} {F : FTab} {fr : VFrm} {cs : List VCaller} {s s' : FusedS}
    {lg : N → Option LogE} {i : VInstrT} {c : code dtyp}
    (hR : GlueF4.Reach4 p F ⟨fr, cs, s, lg⟩) (hc : fr.code = i :: c) (hnc : isCall i = false)
    (hli : GlueF4.libIntr? i = none) (hio : GlueF4.libIO? (lower p) i = false)
    (hrun : RunsTo F (denote_instr i fr.va) s () s') (hl : logAfter F i s s' lg lg)
    (hg : s'.2.2 = s.2.2) : GlueF4.Reach4 p F ⟨{ fr with code := c }, cs, s', lg⟩ :=
  hR.steps (.step ⟨.inl ⟨VStep.instr fr i c cs s s' lg lg hc hnc hrun hl,
    fun i' c' h => by rw [hc] at h; cases h; exact ⟨hli, hio⟩⟩, hg⟩ (.refl _))

def dv8 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))))
theorem atom_c8 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c8 = some dv8 := rfl

theorem bytes16_len : Equiv.Whole.FreeF4Examples.bytes16.length = 16 := by
  show (generate_num_poison_bytes _).length = 16
  rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate]; with_unfolding_all decide

open Equiv.Whole.FreeF4Examples (nk np mallocSt bytes16 ptrv malloc_step logAfter_malloc) in
set_option maxHeartbeats 1000000 in
/-- **`mallocoff4.ll`'s body ends at a `BadAlign`.** Start from a reached position at the head of
`p = malloc(16); q = gep p, 4; store i32 7, q; r = gep p, 8; store i32 0, r; v = load i64, q, align 8`.
One library step and four instruction steps reach the `load`. Its address `q` is `nk + 4`, inside
the allocation logged at `⟨nk, 16, mallocAlign = 8⟩`, and `8 ∤ 4`. -/
theorem off4_body_bad {p : Equiv.Fragment.Prog} {F : FTab} (fr0 : VFrm) (st0 : FusedS)
    (log0 : N → Option LogE) (hR : GlueF4.Reach4 p F ⟨fr0, [], st0, log0⟩)
    {m1 m2 m3 m4 m5 m6 : List (metadata dtyp)} {c : code dtyp}
    (hc0 : fr0.code = mallocI pI m1 :: ((IId qI, gepI c4), m2) ::
      ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local qI)) [al4]), m3) ::
      ((IId rI, gepI c8), m4) ::
      ((IVoid 1, INSTR_Store (i32, c0) (ptrT, EXP_Ident (ID_Local rI)) [al4]), m5) ::
      ((IId vI, INSTR_Load i64 (ptrT, EXP_Ident (ID_Local qI)) [al8]), m6) :: c)
    (hm1 : metadata_range m1 = none) :
    ∃ x, GlueF4.Reach4 p F x ∧ RunHypF3.BadAlign F x := by
  -- step 1: `%p = malloc(16)`
  have r1 : RunsTo F _ st0 () (mallocSt st0 pI) := malloc_step F pI m1 hm1 fr0.va st0
  have hR1 := hR.lib (.intr fr0 _ _ [] st0 _ log0 _ (string% "malloc") hc0 rfl r1
    (logAfter_malloc F pI m1 st0 _ log0 (nk st0) (np st0) (RMLaw.lookup_add_eq _ _ _)))
    (GlueF4.LibHeadOK.of_intr (n := string% "malloc") hc0 rfl) rfl
  have hp1 : Maps.lookup pI (locals (mallocSt st0 pI)) = some (ptrv (nk st0) (np st0)) :=
    RMLaw.lookup_add_eq _ _ _
  have hdvd : (8:Int) ∣ (nk st0).toInt := RunHypF3frExamples.nk_dvd8 _
  have hownM : ∀ j < 16, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV (mallocSt st0 pI).1)
      (Z.ofInt ((nk st0).toInt + (j : Nat))) = some (mb, some (np st0)) := fun j hj =>
    ⟨_, Equiv.Bridge.read_allocHeap_in _ _ _ _ j (by rw [bytes16_len]; exact hj)⟩
  have ss32 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat = 4 := by
    decide +kernel
  -- step 2: `%q = gep i8, ptr %p, i64 4`
  obtain ⟨k4, sz4, hst4, hk4, hsz4⟩ := RunHypF3Pairs.steps1_of 4 _ (by decide +kernel : RunHypF3Pairs.isSteps1 4
    (Vellvm.Semantics.Operations.Gep.gep_steps i8 [RunHypF3Pairs.dv4]) = true)
  obtain ⟨aq, haq, rq⟩ := gep0_step F qI c4 m2 fr0.va (mallocSt st0 pI) RunHypF3Pairs.dv4
    RunHypF3Pairs.atom_c4 k4 sz4 hst4 (by decide +kernel) hsz4 (nk st0) _ hp1
  have hR2 := reach_instr hR1 rfl rfl rfl rfl rq rfl rfl
  generalize hs2 : withLocals (mallocSt st0 pI) _ = s2 at hR2
  have hq2 : Maps.lookup qI (locals s2) = some (ptrv aq (np st0)) := by
    rw [← hs2]; exact RMLaw.lookup_add_eq _ _ _
  have hp2 : Maps.lookup pI (locals s2) = some (ptrv (nk st0) (np st0)) := by
    rw [← hs2, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp1
  have hm2 : s2.1 = (mallocSt st0 pI).1 := by rw [← hs2]; rfl
  -- step 3: `store i32 7, ptr %q, align 4`
  obtain ⟨dv7, hv7⟩ : ∃ dv, atomVal (locals s2) (some i32) c7 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  obtain ⟨σ3, hst3⟩ := store_base (DTYPE_I 32) dv7 s2.1 aq (np st0) (fun i hi => by
    have hi' : i < 4 := by rw [ss32] at hi; exact hi
    rw [hm2]
    have := hownM (4 + i) (by omega)
    rwa [show (nk st0).toInt + ((4 + i : Nat) : Int) = aq.toInt + (i : Int) by push_cast; omega] at this)
  have r3 : RunsTo F _ s2 () (σ3, s2.2) := store_step F 0 i32 ptrT c7 (EXP_Ident (ID_Local qI)) [al4] m3 fr0.va s2 _ (aq, some [np st0]) σ3 hv7 hq2
    (fun msg => RunHypF3Pairs.halK aq _ _ 4 rfl (by show (4:Int) ∣ _; omega) msg) hst3
  have hR3 := reach_instr hR2 rfl rfl rfl rfl r3 rfl rfl
  -- step 4: `%r = gep i8, ptr %p, i64 8`
  obtain ⟨k8, sz8, hst8, hk8, hsz8⟩ := RunHypF3Pairs.steps1_of 8 _ (by decide +kernel : RunHypF3Pairs.isSteps1 8
    (Vellvm.Semantics.Operations.Gep.gep_steps i8 [dv8]) = true)
  obtain ⟨ar, har, r4⟩ := gep0_step F rI c8 m4 fr0.va (σ3, s2.2) dv8
    atom_c8 k8 sz8 hst8 (by decide +kernel) hsz8 (nk st0) _ hp2
  have hR4 := reach_instr hR3 rfl rfl rfl rfl r4 rfl rfl
  generalize hs4 : withLocals (σ3, s2.2) _ = s4 at hR4
  have hr4 : Maps.lookup rI (locals s4) = some (ptrv ar (np st0)) := by
    rw [← hs4]; exact RMLaw.lookup_add_eq _ _ _
  have hq4 : Maps.lookup qI (locals s4) = some (ptrv aq (np st0)) := by
    rw [← hs4, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hq2
  have hm4 : s4.1 = σ3 := by rw [← hs4]; rfl
  -- step 5: `store i32 0, ptr %r, align 4`
  obtain ⟨dv0', hv0⟩ : ∃ dv, atomVal (locals s4) (some i32) c0 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  obtain ⟨σ5, hst5⟩ := store_base (DTYPE_I 32) dv0' s4.1 ar (np st0) (fun i hi => by
    have hi' : i < 4 := by rw [ss32] at hi; exact hi
    rw [hm4]
    have := hownM (8 + i) (by omega)
    rw [show (nk st0).toInt + ((8 + i : Nat) : Int) = ar.toInt + (i : Int) by push_cast; omega] at this
    rw [← hm2] at this
    exact RunHypF3Pairs.owned_store hst3 _ _ this)
  have r5 : RunsTo F _ s4 () (σ5, s4.2) := store_step F 1 i32 ptrT c0 (EXP_Ident (ID_Local rI)) [al4] m5 fr0.va s4 _ (ar, some [np st0]) σ5 hv0 hr4
    (fun msg => RunHypF3Pairs.halK ar _ _ 4 rfl (by show (4:Int) ∣ _; omega) msg) hst5
  have hR5 := reach_instr hR4 rfl rfl rfl rfl r5 rfl rfl
  -- the `load i64, ptr %q, align 8`: `q = nk + 4`, and `8 ∤ 4`
  refine ⟨_, hR5, i64, accAlign i64 [al8], ptrT, EXP_Ident (ID_Local qI), ptrv aq (np st0), aq, np st0,
    ⟨nk st0, Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Integers.repr 64 16))), GlueF4.mallocAlign⟩,
    rfl, fun r _ k => VRun_atom r _ _ k _ _ hq4, rfl, by simp, ?_⟩
  rw [show (accAlign i64 [al8]).toNat = 8 by decide +kernel, show GlueF4.mallocAlign.toNat = 8 from rfl]
  rintro ⟨-, h⟩
  have : aq.toInt - (nk st0).toInt = 4 := by omega
  simp only [this] at h
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`mallocoff4.ll`'s real run reaches a `BadAlign`** (D-0009, heap): Vellvm's own run of `off4P`
reaches `@main`'s entry `x0` (`reach4_entry`), whose code is `off4_code`, and `off4_body_bad` steps
to the `load i64, ptr %q, align 8` at `malloc`'s base `+ 4`. -/
theorem off4_entry_bad : ∃ F x, GlueF4.Reach4 off4P F x ∧ RunHypF3.BadAlign F x := by
  have hrv : Equiv.Whole.runV off4P = interpreter [string.ofString "todo"] (link_all [off4P] []) :=
    congrArg (fun a => interpreter [a] (link_all [off4P] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, -, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [off4P] []) off4V off4Df lower_off4
      (by rw [← lower_off4]; exact hba_off4) (by decide +kernel)
      (by rw [off4_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [off4_globs]; intro g hg; cases hg)
      (by rw [off4_globs]; intro g hg; cases hg)
      (fun _ => (DVALUE_Base DVALUE_None, [])) (by rw [off4_globs]; intro g hg; cases hg)
      (by rw [off4_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := off4_facts
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args off4Df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args off4Df = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm off4Df off4B0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower off4P) F fv (mainArgs pa) s0 x0 := by
    rw [lower_off4]
    exact ⟨off4Df, off4B0, [], mainArgs pa, σ1, σ2, va, by rw [off4_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 off4P F x0 :=
    GlueF4.reach4_entry modF4_off4 hba_off4 (hrv ▸ h1) he (lower_off4 ▸ hV) (lower_off4 ▸ ⟨hnull_, htab_⟩) (lower_off4 ▸ hlib_) rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, c, hc, hm1⟩ := off4_code
  exact ⟨F, off4_body_bad x0.top x0.st x0.log hR hc hm1⟩

/-- **Mutation** (rule 6, D-0009 heap): `mallocoff4.ll` is reached at a misaligned `load` under
`GlueF4.withLogG`. The log entry of `malloc`'s allocation is the base's own, and `withLogG` keeps it
(`Option.or`). -/
theorem not_alignedOn4_off4 : ∃ F x, GlueF4.Reach4 off4P F x ∧
    RunHypF3.BadAlign F (GlueF4.withLogG (lower off4P) x) := by
  obtain ⟨F, x, hR, t, k, du, e, v, addr, aid, le, hA, hE, hP, hL, hN⟩ := off4_entry_bad
  exact ⟨F, x, hR, t, k, du, e, v, addr, aid, le, hA, hE, hP,
    by simp only [GlueF4.withLogG, GlueF4.logG, hL, Option.some_or], hN⟩

/-- **`mallocoff4.ll` fails F4's run hypothesis on F3's bad accesses** (`RunF3On4`), through
its `BadAlign` disjunct. -/
theorem not_runF3On4_off4 : ¬ GlueF4.RunF3On4 off4P := fun h =>
  let ⟨F, x, hR, hB⟩ := not_alignedOn4_off4
  h F x hR (.inr (.inr (.inl hB)))

end Equiv.Whole.AllocF4Off4
