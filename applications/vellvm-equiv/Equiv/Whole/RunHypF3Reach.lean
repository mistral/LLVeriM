import Equiv.Whole.RunHypF3
import Equiv.Ops.MainEntryF4Alloc
import Equiv.Ops.MemWrite
import Equiv.Whole.ExamplesRunF1Recurse
import Equiv.Sim.InstrF2
import Equiv.Whole.RunHypF3Examples
import Equiv.Whole.GlueExamples
import Equiv.Whole.GlueF3
/-!
# Rule-6 instances of the F3 run hypotheses (`RunHypF3`)

`AlignedRun` (D-0009) is not vacuous: on `differences/D-0009.ll`

```
define i32 @main(i32 %argc, ptr %argv) {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %v = load i32, ptr %p, align 8
  ret i32 %v
}
```

Vellvm's run reaches the `load` (`interpreter_main_entry_F1` for the entry, then two real
`VStep.instr` steps, the `alloca` through `AllocaAux.alloca_run` and the `store` through
`runMemE_write_bytes`), and there the access alignment 8 does not divide the alloca's declared
alignment 4: `BadAlign` holds, so `¬ AlignedRun d9P` (`not_alignedRun_d9`). The head-level fact
(8 ∤ 4) is `RunHypF3Examples.d0009_load_bad`, reused, not restated. `reach_d9_badAlign` is the
non-vacuity instance of `Reach` on a real file: a reachable position of D-0009.ll's own run.

`AccessInRange` (D-0045) is not vacuous: on `differences/D-0045.ll` (`alloca i32`, `store i32 42`,
two `getelementptr i8 … i64 -2^63` without flags, `load i32`), Vellvm's run reaches an access
outside `[0, 2^64)` (`not_accessInRange_d45`). Vellvm's addresses are unbounded integers, so each
`getelementptr` subtracts `2^63` (`gep_m63`, through `eval_gep_noflags`), and the `load` reads at
`&x - 2^64`. The proof needs no bound on `&x`: if `&x` is itself outside the range, the `store`
already is the bad access; otherwise `&x - 2^64 < 0`, and the `load` is.

Nothing is assumed about either run: `Reach` is built from `runV` itself. Standard axioms only.

**Positive control**: `RunHypF3` holds in full, all four clauses including
`MemBound`, on a real F3 file, `data/p3d-programs/F2/struct_insert.ll` (`runHypF3_si`, with
`inF3_si` by kernel), so `equiv_F3`'s run hypothesis is satisfiable. The generic part is reusable:
`RunsTo.det`/`EvalTo.det` (a step's result and state are functions of the code and the state,
through the real runner `VRunner`), `ret_term_not_jump`, `straightInv_steps` (from an entry
frame whose code calls nothing and whose terminator never jumps, every reachable position has no
caller and runs a suffix of the entry code), `reach_straight` (the same from `Reach`, inverting
`VMainEntry` through the pinned definition list) and `runHypF3_quiet`.

The control with an `alloca` (`AccessInRange` and `MemBound` read the address and the live
bytes, so they need the entry state pinned: `EntryPin` and `ArgsPin` in `Reach`) is
`RunHypF3Ctl.runHypF3_d9a4`.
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
namespace Equiv.Whole.RunHypF3Reach

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
def d9P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0009.v.ast"
def d9V : VProg := vellvm_prog% "differences/D-0009.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d9 : lower d9P = d9V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d9P, d9V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def d9Df : definition dtyp (cfg dtyp) := d9V.m_definitions[0]!
def d9b0 : block dtyp := (blks (df_instrs d9Df))[0]!
set_option maxRecDepth 10000 in
theorem d9defs : d9V.m_definitions = [d9Df] := by unfold d9Df d9V; rfl
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev al4 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
abbrev al8 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))
abbrev pId : raw_id := Name (string% "p")
set_option maxRecDepth 10000 in
theorem d9facts : RM.find (init (df_instrs d9Df)) (ocfg_map (blks (df_instrs d9Df))) = some d9b0 ∧
    (df_args d9Df).length = 2 ∧ ∃ mdA mdS mdL c,
    blk_code d9b0 = [((IId pId, INSTR_Alloca i32 [al4]), mdA),
      ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS),
      ((IId (Name (string% "v")), INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al8]), mdL)] ++ c :=
  ⟨rfl, rfl, _, _, _, [], rfl⟩
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)
theorem nk_dvd4 {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A) : (4:Int) ∣ (next_key_with_alignment mem 4).toInt := by
  have key : ∀ x : N, (4:Int) ∣ (Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to 4 x)).toInt := by
    intro x
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    have : (Vellvm.Semantics.Handlers.Memory.pad_to 4 x).toNat = LLVM2Lean.IR.alignTo x.toNat (4:N).toNat :=
      Equiv.Ops.pad_to_toNat _ _
    rw [this]
    have h4 : (4:N).toNat = 4 := rfl
    rw [h4]; exact Int.natCast_dvd_natCast.2 (LLVM2Lean.IR.alignTo_dvd _ _ (by decide))
  unfold next_key_with_alignment
  split <;> exact key _
theorem hal4 (addr : Z) (aid : N) (h : (4:Int) ∣ addr.toInt) (msg : string) :
    Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) [al4] msg = raise_ret () := by
  have ha : Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to ((addr, some [aid]) : Vellvm.Semantics.Interfaces.Pointer.ptr) 4 = true := by
    unfold Vellvm.Semantics.Interfaces.Pointer.ptr_aligned_to
    simp only [Bool.or_eq_true]; right
    rw [Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by decide)]
    show addr.toInt % (Z.of_N 4).toInt = (0 : Z).toInt
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    exact Int.emod_eq_zero_of_dvd h
  unfold Vellvm.Semantics.Attributes.assert_alignment Vellvm.Semantics.Attributes.assert_aligned_to
  simp only [Vellvm.Utils.ListUtil.find_option, ann_align]
  show (if _ then _ else _) = _
  have e4 : (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))).to_N = 4 := rfl
  rw [e4]; simp only [ha, ite_true]; rfl
theorem alloca_step (F : FTab) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _)
    (h0 : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none) (s : FusedS) (σ' : state) (v : dvalue)
    (h : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) s.1 = Ret (σ', v)) :
    RunsTo F (denote_instr ((IId id, INSTR_Alloca dt anns), md) va) s () (withLocals (σ', s.2) (Maps.add id v (locals s))) := by
  intro T O r _ k
  simp only [denote_instr, h0, ITree.bind_eq, ITree.pure_eq, bind_bind]
  rw [alloca_eq]
  refine (Run_vis_mem r _ _ s σ' v h).trans ?_
  rw [lwrite_eq, bind_vis]
  refine (r.write id v _ (σ', s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]; rfl

theorem store_step (F : FTab) (n : int_ast) (dt du : dtyp) (ve pe : exp dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (v : dvalue) (a : Vellvm.Semantics.Interfaces.Pointer.ptr) (σ' : state)
    (hv : atomVal (locals s) (some dt) ve = some v) (ha : atomVal (locals s) (some du) pe = some (DVALUE_Base (DVALUE_Pointer a)))
    (hal : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer a)) anns msg = raise_ret ())
    (h : memM_interp (E := MCFGEbot) (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer a)) v)) s.1 = Ret (σ', ())) :
    RunsTo F (denote_instr ((IVoid n, INSTR_Store (dt, ve) (du, pe) anns), md) va) s () (σ', s.2) := by
  intro T O r _ k
  simp only [denote_instr, ITree.bind_eq, ITree.pure_eq, bind_bind]
  refine (VRun_atom r _ _ _ s v hv).trans ?_
  refine (VRun_atom r _ _ _ s _ ha).trans ?_
  rw [hal, VRun_EOU_ret]
  simp only [bind_bind]
  rw [store_eq]
  refine (Run_vis_mem r _ _ s σ' () h).trans (.of_eq ?_)
  simp only [bind_ret_l]
theorem ser_base (dtb : dtyp_base) (dv : dvalue_base) : ∃ bs,
    Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes (DTYPE_Base dtb) (DVALUE_Base dv) none = raise_ret bs ∧
    bs.length = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat := by
  refine ⟨List.reverseAux (((List.range (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb)).toNat).map
          fun j => Equiv.Ops.baseGen dv (N.ofNat j)).reverse ++ []) [], ?_, ?_⟩
  · unfold Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes
    rw [Equiv.Ops.base_acc]; rfl
  · simp

open Vellvm.Semantics.Interfaces.Provenance (next_provenance) in
/-- Vellvm's `alloca dt` (non-void) with explicit alignment `al`: `AllocaAux.alloca_run`. -/
theorem alloca_al (dt : dtyp) (al : N) (σ : state)
    (hv : dtyp_eqb dt (DTYPE_Base DTYPE_Void) = false) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Alloca dt 1 (some al))) σ =
      Ret (Equiv.Bridge.VState.allocStack { state_memory_stack := σ.state_memory_stack, state_provenance := next_provenance σ.state_provenance }
          (next_provenance σ.state_provenance) (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory al)
          (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes dt))),
        DVALUE_Base (DVALUE_Pointer (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory al,
          some [next_provenance σ.state_provenance]))) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE, Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv]
  rfl

/-- Vellvm's `store` of a base value through a pointer of allocation `aid` that owns the whole range. -/
theorem store_base (dtb : dtyp_base) (dv : dvalue_base) (σ : state) (a : Z) (aid : N)
    (hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) :
    ∃ σ', memM_interp (E := MCFGEbot) (handle_memoryM (Store (DTYPE_Base dtb) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ = Ret (σ', ()) := by
  obtain ⟨bs, hser, hlen⟩ := ser_base dtb dv
  refine ⟨Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs), ?_⟩
  rw [Equiv.Ops.memM_interp_eq_runMemE]
  have e : Equiv.Ops.runMemE (handle_memoryM (Store (DTYPE_Base dtb) (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) (DVALUE_Base dv))) σ =
      Equiv.Ops.runMemE (write_bytes (a, some [aid]) bs) σ := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift, hser]
    rfl
  rw [e, Equiv.Ops.runMemE_write_bytes σ a aid bs (by rw [hlen]; exact hown)]
  rfl

open Vellvm.Syntax.CFG in
theorem not_alignedRun_d9 : ¬ AlignedRun d9P := by
  intro hA
  have hrv : runV d9P = interpreter [string.ofString "todo"] (link_all [d9P] []) :=
    congrArg (fun a => interpreter [a] (link_all [d9P] [])) (by decide +kernel)
  obtain ⟨F, fv, pa, s0, h1, hfv, -, -, -, -, -, -, hVE, hprov⟩ :=
    Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [d9P] []) d9V [d9Df] d9Df lower_d9 rfl rfl d9defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  have hpin : EntryPin (lower d9P) s0 := lower_d9 ▸ entryPin_of_entry rfl rfl hVE (by rw [d9defs]; exact hprov)
  obtain ⟨hfind, hlen, mdA, mdS, mdL, c, hcode⟩ := d9facts
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  let va := allocaPtr σp
  let bs := List.zip (df_args d9Df) (mainArgs pa)
  let s := callStV s0 (allocaSt σp) bs
  have hx0 : VMainEntry d9V F fv (mainArgs pa) s0 ⟨entryFrm d9Df d9b0 (some va), [], s, fun _ => none⟩ :=
    ⟨d9Df, d9b0, bs, [], allocaSt σp, allocaSt σp, va, by rw [d9defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind,
      combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
  -- the alloca
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else none
  have hrunA : RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al4]), mdA) (some va)) s () s1 :=
    alloca_step F pId i32 [al4] mdA (some va) rfl s σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := d9V) (F := F) (entryFrm d9Df d9b0 (some va)) _ _ [] s s1 (fun _ => none) log1
    (by show d9b0.blk_code = _; rw [hcode]; rfl) rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  -- the store
  obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals s1) (some i32)
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5))) = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv5 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS) (some va)) s1 () (σ2, s1.2) :=
    store_step F 0 i32 (DTYPE_Base DTYPE_Pointer) _ (EXP_Ident (ID_Local pId)) [al4] mdS (some va) s1 _
      (addr, some [aid]) σ2 hv5 hlp (hal4 addr aid hdvd) hst
  let fr1 : VFrm := { entryFrm d9Df d9b0 (some va) with code := ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS) :: ((IId (Name (string% "v")), INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al8]), mdL) :: c }
  have st2 := VStep.instr (q := d9V) (F := F) fr1 _ _ [] s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
  let x2 : VPos := ⟨{ fr1 with code := ((IId (Name (string% "v")), INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al8]), mdL) :: c }, [], (σ2, s1.2), log1⟩
  have hR : Reach d9P F x2 :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_d9 ▸ hx0, lower_d9 ▸ .step (st1.pin rfl rfl) (.step (st2.pin rfl rfl) (.refl _)), hpin, ⟨_, rfl⟩⟩
  refine hA F x2 hR ⟨i32, 8, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId), pv, addr, aid, le, rfl, ?_, rfl, ?_, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv hlp
  · exact ite_eq_left_of_eq_true _ _ (eq_self aid)
  · -- the head-level fact of `RunHypF3Examples` (8 ∤ 4, offset 0)
    intro ⟨h, _⟩
    exact RunHypF3Examples.d0009_load_bad ⟨h, Int.dvd_zero 8⟩

/-- **`Reach` is not vacuous on a real file**: `p`'s run on `differences/D-0009.ll` has a reachable
position (the `load`), and it is `BadAlign` there. -/
theorem reach_d9_badAlign : ∃ F x, Reach d9P F x ∧ BadAlign F x := by
  refine Classical.byContradiction fun hn => not_alignedRun_d9 fun F x hx hb => hn ⟨F, x, hx, hb⟩

abbrev m63 : int_syntax := Number.IntDecimal (Decimal.Neg (Decimal.D9 (Decimal.D2 (Decimal.D2 (Decimal.D3 (Decimal.D3 (Decimal.D7 (Decimal.D2 (Decimal.D0 (Decimal.D3 (Decimal.D6 (Decimal.D8 (Decimal.D5 (Decimal.D4 (Decimal.D7 (Decimal.D7 (Decimal.D5 (Decimal.D8 (Decimal.D0 (Decimal.D8 Decimal.Nil))))))))))))))))))))

theorem denote_exp'_gep (fl : gep_flags) (dt dt2 : dtyp) (e : exp dtyp) (idxs : List (dtyp × exp dtyp)) :
    denote_exp' none (OP_GetElementPtr fl dt (dt2, e) idxs) =
      ITree.bind (denote_exp' (some dt2) e) (fun vp => ITree.bind (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) idxs)
        (fun vs => EOU_to_itree (Vellvm.Semantics.Operations.Gep.eval_gep fl dt vp vs))) := by
  rw [← Equiv.Sim.InstrF2.withCall_map_monad]
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

open Vellvm.Semantics.Operations.Gep (gep_steps) in
def stepsM63 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == -2 ^ 63
  | _ => false
def dvM63 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) m63 with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
def isRetM63 : EOU dvalue → Bool
  | raise_ret _ => true
  | _ => false
theorem m63_ret : isRetM63 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) m63) = true := by
  decide +kernel
theorem m63_steps : stepsM63 (Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvM63]) = true := by
  decide +kernel
theorem atom_m63 (l : _) : atomVal l (some (DTYPE_Base (DTYPE_I 64))) (EXP_Integer m63) = some dvM63 := by
  have h := m63_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) m63 with
      | raise_ret v => some v
      | _ => none) = some dvM63
  unfold dvM63
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) m63 = r
  cases r <;> simp [isRetM63]
theorem gep_m63 (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dvM63] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt - 2 ^ 63 := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := m63_steps
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps (DTYPE_Base (DTYPE_I 8)) [dvM63] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [stepsM63, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]; omega

/-! ## D-0045: `¬ AccessInRange` -/

def d45P : Equiv.Fragment.Prog := vellvm_ast% "differences/D-0045.v.ast"
def d45V : VProg := vellvm_prog% "differences/D-0045.v.ast"
set_option maxRecDepth 10000 in
theorem lower_d45 : lower d45P = d45V := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [d45P, d45V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def d45Df : definition dtyp (cfg dtyp) := d45V.m_definitions[0]!
def d45b0 : block dtyp := (blks (df_instrs d45Df))[0]!
set_option maxRecDepth 10000 in
theorem d45defs : d45V.m_definitions = [d45Df] := by unfold d45Df d45V; rfl
abbrev xId : raw_id := Name (string% "x")
abbrev w1Id : raw_id := Name (string% "w1")
abbrev wId : raw_id := Name (string% "w")
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
/-- `getelementptr i8, ptr %src, i64 -2^63` (no flags). -/
abbrev gepI (src : raw_id) : instr dtyp :=
  INSTR_Op (OP_GetElementPtr gep_no_flags (DTYPE_Base (DTYPE_I 8)) (ptrT, EXP_Ident (ID_Local src))
    [(DTYPE_Base (DTYPE_I 64), EXP_Integer m63)])
abbrev c42 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D4 (Decimal.D2 Decimal.Nil))))
set_option maxRecDepth 10000 in
theorem d45facts : RM.find (init (df_instrs d45Df)) (ocfg_map (blks (df_instrs d45Df))) = some d45b0 ∧
    (df_args d45Df).length = 0 ∧ ∃ mdA mdS mdG1 mdG2 mdL c,
    blk_code d45b0 = [((IId xId, INSTR_Alloca i32 [al4]), mdA),
      ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
      ((IId w1Id, gepI xId), mdG1),
      ((IId wId, gepI w1Id), mdG2),
      ((IId (Name (string% "v")), INSTR_Load i32 (ptrT, EXP_Ident (ID_Local wId)) [al4]), mdL)] ++ c :=
  ⟨rfl, rfl, _, _, _, _, _, [], rfl⟩

theorem ss_i32 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat : Int) = 4 := by decide +kernel

/-- One `gepI` step: the result is the source address minus `2^63`, with the same provenance. -/
theorem gep_step (F : FTab) (dst src : raw_id) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup src (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt - 2 ^ 63 ∧
      RunsTo F (denote_instr ((IId dst, gepI src), md) va) s ()
        (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_m63 a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local src)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_m63 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

open Vellvm.Syntax.CFG in
/-- **`AccessInRange` is not vacuous** (D-0045): Vellvm's run of `differences/D-0045.ll` reaches an
access outside `[0, 2^64)`. Either `%x` itself already is out of range (then the `store` is the
bad access), or it is in range, and then the `load` through `%x - 2^64` is. -/
theorem not_accessInRange_d45 : ¬ AccessInRange d45P := by
  intro hA
  have hrv : runV d45P = interpreter [string.ofString "todo"] (link_all [d45P] []) :=
    congrArg (fun a => interpreter [a] (link_all [d45P] [])) (by decide +kernel)
  obtain ⟨F, fv, pa, s0, h1, hfv, -, -, -, -, -, -, hVE, hprov⟩ :=
    Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [d45P] []) d45V [d45Df] d45Df lower_d45 rfl rfl d45defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  have hpin : EntryPin (lower d45P) s0 := lower_d45 ▸ entryPin_of_entry rfl rfl hVE (by rw [d45defs]; exact hprov)
  obtain ⟨hfind, hlen, mdA, mdS, mdG1, mdG2, mdL, c, hcode⟩ := d45facts
  have hcomb : combine_lists_varargs (df_args d45Df) (mainArgs pa) = raise_ret ([], mainArgs pa) := by
    generalize df_args d45Df = l at hlen
    match l, hlen with
    | [], _ => rfl
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  obtain ⟨σv1, va, hva1, σv2, hva2, -⟩ := Equiv.Sim.VInstr.va_ok σp pa _ _ rfl
  let s := callStV s0 σv2 []
  have hx0 : VMainEntry d45V F fv (mainArgs pa) s0 ⟨entryFrm d45Df d45b0 (some va), [], s, fun _ => none⟩ :=
    ⟨d45Df, d45b0, [], mainArgs pa, σv1, σv2, va, by rw [d45defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hva1, hva2, rfl⟩
  -- the alloca
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else none
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) (some va)) s () s1 :=
    alloca_step F xId i32 [al4] mdA (some va) rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := d45V) (F := F) (entryFrm d45Df d45b0 (some va)) _ _ [] s s1 (fun _ => none) log1
    (by show d45b0.blk_code = _; rw [hcode]; rfl) rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  let cL := ((IId (Name (string% "v")), INSTR_Load i32 (ptrT, EXP_Ident (ID_Local wId)) [al4]), mdL) :: c
  let cG2 := ((IId wId, gepI w1Id), mdG2) :: cL
  let cG1 := ((IId w1Id, gepI xId), mdG1) :: cG2
  let fr1 : VFrm := { entryFrm d45Df d45b0 (some va) with code :=
    ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) :: cG1 }
  have hR1 : Reach d45P F ⟨fr1, [], s1, log1⟩ :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_d45 ▸ hx0, lower_d45 ▸ .step (st1.pin rfl rfl) (.refl _), hpin, ⟨_, rfl⟩⟩
  by_cases hin : ¬ (0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64)
  · -- `%x` itself is out of range: the `store` is the bad access
    refine hA F _ hR1 (Or.inl ⟨i32, _, ptrT, EXP_Ident (ID_Local xId), pv, addr, aid, rfl, ?_, rfl, ?_⟩)
    · intro T O r _ k
      exact VRun_atom r _ _ k _ pv hlp
    · exact fun h => hin (by rw [ss_i32] at h; exact h)
  have hin : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64 := Classical.not_not.1 hin
  -- the store
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) (some va))
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS (some va) s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := VStep.instr (q := d45V) (F := F) fr1 _ _ [] s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
  -- the two `getelementptr`s
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup xId (locals s2) = some pv := hlp
  obtain ⟨a1, ha1, hg1⟩ := gep_step F w1Id xId mdG1 (some va) s2 addr (some [aid]) hl2
  let s3 := withLocals s2 (Maps.add w1Id (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) (locals s2))
  have st3 := VStep.instr (q := d45V) (F := F) { fr1 with code := cG1 } _ _ [] s2 s3 log1 log1 rfl rfl hg1 rfl
  have hl3 : Maps.lookup w1Id (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) := by
    simp only [s3, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  obtain ⟨a2, ha2, hg2⟩ := gep_step F wId w1Id mdG2 (some va) s3 a1 (some [aid]) hl3
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid]))
  let s4 := withLocals s3 (Maps.add wId pw (locals s3))
  have st4 := VStep.instr (q := d45V) (F := F) { fr1 with code := cG2 } _ _ [] s3 s4 log1 log1 rfl rfl hg2 rfl
  have hl4 : Maps.lookup wId (locals s4) = some pw := by
    simp only [s4, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  have hR4 : Reach d45P F ⟨{ fr1 with code := cL }, [], s4, log1⟩ :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_d45 ▸ hx0, lower_d45 ▸ .step (st1.pin rfl rfl) (.step (st2.pin rfl rfl) (.step (st3.pin rfl rfl) (.step (st4.pin rfl rfl) (.refl _)))), hpin, ⟨_, rfl⟩⟩
  refine hA F _ hR4 (Or.inl ⟨i32, _, ptrT, EXP_Ident (ID_Local wId), pw, a2, aid, rfl, ?_, rfl, ?_⟩)
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pw hl4
  · intro ⟨h, _⟩
    omega

/-! ## Determinism -/
section Det
variable {E : Type → Type} {A B : Type}
theorem TauTo_bind_ret_inv {t : itree E A} {k : A → itree E B} {r : B}
    (h : TauTo (ITree.bind t k) (Ret r)) : ∃ a, TauTo t (Ret a) ∧ TauTo (k a) (Ret r) := by
  generalize hb : ITree.bind t k = u at h
  generalize hr : (Ret r : itree E B) = w at h
  induction h generalizing t with
  | refl =>
    subst hr
    rw [← go_observe t] at hb ⊢
    cases ho : observe t with
    | RetF a =>
      rw [ho] at hb
      have : ITree.bind (Ret a) k = _ := hb; rw [bind_ret_l] at this
      exact ⟨a, .refl _, this ▸ .refl _⟩
    | TauF t' =>
      rw [ho] at hb
      have : ITree.bind (Tau t') k = _ := hb; rw [bind_tau] at this
      exact absurd this (Equiv.Whole.GlueExamples.tau_ne_ret _ _)
    | VisF e k' =>
      rw [ho] at hb
      have : ITree.bind (Vis e k') k = _ := hb; rw [bind_vis] at this
      exact absurd this.symm (Equiv.Whole.GlueExamples.ret_ne_vis _ _ _)
  | @tau u v h' ih =>
    subst hr
    rw [← go_observe t] at hb ⊢
    cases ho : observe t with
    | RetF a =>
      rw [ho] at hb
      have : ITree.bind (Ret a) k = _ := hb; rw [bind_ret_l] at this
      exact ⟨a, .refl _, this ▸ .tau h'⟩
    | TauF t' =>
      rw [ho] at hb
      have : ITree.bind (Tau t') k = _ := hb; rw [bind_tau] at this
      obtain ⟨a, h1, h2⟩ := ih (Equiv.Whole.GlueExamples.tau_inj' this) rfl
      exact ⟨a, .tau (by simpa using h1), h2⟩
    | VisF e k' =>
      rw [ho] at hb
      have : ITree.bind (Vis e k') k = _ := hb; rw [bind_vis] at this
      exact absurd this.symm (Equiv.Whole.GlueExamples.tau_ne_vis _ _ _)
end Det

/-- `RunsTo` through the real runner: `t` from `s` reaches `Ret (s', x)`. -/
theorem RunsTo.vrun {X : Type} {F : FTab} {t : CFGtop X} {s s' : FusedS} {x : X}
    (h : RunsTo F t s x s') : TauTo (VRun (mcfg_ctx F) t s) (Ret (s', x)) := by
  have := h (VRunner (mcfg_ctx F) X) rfl Ret
  simpa only [bind_ret_r, VRunner, VRun_ret] using this

/-- **`RunsTo` is deterministic**: the result and the final state are functions of `t` and `s`. -/
theorem RunsTo.det {X : Type} {F : FTab} {t : CFGtop X} {s s1 s2 : FusedS} {x1 x2 : X}
    (h1 : RunsTo F t s x1 s1) (h2 : RunsTo F t s x2 s2) : x1 = x2 ∧ s1 = s2 := by
  have e := Equiv.Whole.GlueExamples.TauTo_ret_det (RunsTo.vrun h1) (RunsTo.vrun h2)
  cases e; exact ⟨rfl, rfl⟩

theorem EvalTo.det {F : FTab} {t : Option dtyp} {e : exp dtyp} {s : FusedS} {v1 v2 : dvalue}
    (h1 : EvalTo F t e s v1) (h2 : EvalTo F t e s v2) : v1 = v2 := (RunsTo.det h1 h2).1

/-- A `ret` terminator never jumps. -/
theorem ret_term_not_jump {F : FTab} (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (s s' : FusedS) (tgt : block_id) :
    ¬ RunsTo F (denote_terminator ((iid, TERM_Ret (dt, op)), md)) s (.inl tgt) s' := by
  intro h
  have h := RunsTo.vrun h
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, VRun_bind, VRun_ret] at h
  obtain ⟨_, _, h2⟩ := TauTo_bind_ret_inv h
  have e := Equiv.Whole.GlueExamples.TauTo_ret_det h2 (.refl _)
  simp at e

/-! ## Straight-line runs -/

/-- `i` is a non-call instruction that no run hypothesis reads: no `load`, `store`, `alloca`,
`getelementptr` or `call`. -/
def quietI (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Load _ _ _ | INSTR_Store _ _ _ | INSTR_Alloca _ _ | INSTR_Call _ _ _ _ => false
  | INSTR_Op (OP_GetElementPtr _ _ _ _) => false
  | _ => true

/-- The positions reachable from `⟨fr, [], s, log⟩` when `fr`'s code has no `call` and its
terminator never jumps: no caller, and the frame `fr` with a suffix of its code. -/
def StraightInv (fr : VFrm) (x : VPos) : Prop :=
  x.callers = [] ∧ ∃ c, c <:+ fr.code ∧ x.top = { fr with code := c }

theorem straightInv_step {q : mcfg dtyp} {F : FTab} {fr : VFrm}
    (hnc : ∀ i ∈ fr.code, isCall i = false)
    (hterm : ∀ s s' tgt, ¬ RunsTo F (denote_terminator fr.term) s (.inl tgt) s')
    {x y : VPos} (hx : StraightInv fr x) (h : VStep q F x y) : StraightInv fr y := by
  obtain ⟨hcs, c, hsuf, htop⟩ := hx
  cases h with
  | instr fr1 i c1 cs s s' log log' hc _ _ _ =>
    simp only at hcs htop ⊢
    subst htop
    refine ⟨hcs, c1, ?_, rfl⟩
    simp only at hc; subst hc
    exact (List.suffix_cons i c1).trans hsuf
  | call fr1 i c1 cs s s1 log dt cc fv args kV dfg b0 hc hi =>
    simp only at htop
    subst htop
    simp only at hc; subst hc
    exact absurd (hnc i (hsuf.subset (List.mem_cons_self))) (by simp [hi])
  | jump fr1 cs s s' s'' log tgt b hc ht _ _ =>
    simp only at htop; subst htop
    exact (hterm _ _ _ ht).elim
  | ret fr1 c1 cs s s2 s3 log v fm _ _ _ _ =>
    simp at hcs

theorem straightInv_steps {q : mcfg dtyp} {F : FTab} {fr : VFrm}
    (hnc : ∀ i ∈ fr.code, isCall i = false)
    (hterm : ∀ s s' tgt, ¬ RunsTo F (denote_terminator fr.term) s (.inl tgt) s')
    {x y : VPos} (hx : StraightInv fr x) (h : VSteps q F x y) : StraightInv fr y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (straightInv_step hnc hterm hx h1)

/-- A position whose head instruction is quiet (or that has none) is not `Bad`. -/
theorem not_bad_of_quiet {F : FTab} {x : VPos}
    (hq : ∀ i c, x.top.code = i :: c → quietI i = true) : ¬ Bad F x := by
  have hacc : headAccess x = none := by
    unfold headAccess
    split
    · rename_i h; have := hq _ _ h; simp [quietI] at this
    · rename_i h; have := hq _ _ h; simp [quietI] at this
    · rfl
  rintro ((⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩) |
    hI | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩)
  · simp [hacc] at h
  · simp [hacc] at h
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := badInbounds_head hI
    have := hq _ _ h; simp [quietI] at this
  · simp [hacc] at h
  · have := hq _ _ h; simp [quietI] at this

/-! ## From the entry -/

/-- **A reachable position of a one-function, one-block-run program is on the straight line of
`@main`'s entry block**: if `@main` is `p`'s only definition, its entry block `b0` calls nothing
and its terminator never jumps, every reachable position has no caller and runs a suffix of
`b0`'s code. -/
theorem reach_straight {p : Equiv.Fragment.Prog} {df0 : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df0])
    (hb0 : RM.find (init (df_instrs df0)) (ocfg_map (blks (df_instrs df0))) = some b0)
    (hnc : ∀ i ∈ b0.blk_code, isCall i = false)
    (hterm : ∀ F s s' tgt, ¬ RunsTo F (denote_terminator b0.blk_term) s (.inl tgt) s')
    {F : FTab} {x : VPos} (h : Reach p F x) :
    ∃ va, StraightInv (entryFrm df0 b0 va) x := by
  obtain ⟨fv, a, s0, x0, -, ⟨df, b0', bs, vs, σ1, σ2, va, hdf, -, -, hb, -, -, -, rfl⟩, hs, -, -⟩ := h
  rw [hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  rw [hb0] at hb; cases hb
  exact ⟨some va, straightInv_steps (fr := entryFrm df0 b0 (some va)) hnc (hterm F)
    ⟨rfl, b0.blk_code, List.suffix_refl _, rfl⟩ hs.vsteps⟩

/-- **`RunHypF3` on a program with no memory access**: one definition, an entry block of quiet
instructions ending in `ret`. -/
theorem runHypF3_quiet {p : Equiv.Fragment.Prog} {df0 : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df0])
    (hb0 : RM.find (init (df_instrs df0)) (ocfg_map (blks (df_instrs df0))) = some b0)
    (hq : ∀ i ∈ b0.blk_code, quietI i = true)
    (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : b0.blk_term = ((iid, TERM_Ret (dt, op)), md)) :
    GlueF3.RunHypF3 p := by
  have hnc : ∀ i ∈ b0.blk_code, isCall i = false := by
    intro i hi; have := hq i hi; unfold quietI at this; unfold isCall; split <;> simp_all
  have hterm : ∀ F s s' tgt, ¬ RunsTo F (denote_terminator b0.blk_term) s (.inl tgt) s' := by
    intro F s s' tgt; rw [ht]; exact ret_term_not_jump _ _ _ _ _ _ _
  have key : ∀ F x, Reach p F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨va, -, c, hsuf, htop⟩ := reach_straight hdefs hb0 hnc hterm hx
    refine not_bad_of_quiet fun i c' hc => hq i (hsuf.subset ?_)
    rw [htop] at hc; simp only at hc; rw [hc]; exact List.mem_cons_self
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

/-! ## The control: `data/p3d-programs/F2/struct_insert.ll` -/

theorem map_In_const {A B : Type} (l : List A) (f : A → B) :
    Vellvm.Utils.ListUtil.map_In l (fun t _ => f t) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Vellvm.Utils.ListUtil.map_In, ih]
@[local simp] theorem t2d_Struct (env) (fs) :
    typ_to_dtyp env (TYPE_Struct fs) = DTYPE_Struct false (fs.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, map_In_const]

def siP : Equiv.Fragment.Prog := vellvm_ast% "data/p3d-programs/F2/struct_insert.ll.v.ast"
def siV : VProg := vellvm_prog% "data/p3d-programs/F2/struct_insert.ll.v.ast"

theorem inF3_si : Equiv.Fragment.InF3 siP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_si : Equiv.Corr.lower siP = siV := by
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [siP, siV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

def siDf : definition dtyp (cfg dtyp) := siV.m_definitions[0]!
def siB0 : block dtyp := (blks (df_instrs siDf))[0]!
set_option maxRecDepth 10000 in
theorem si_defs : siV.m_definitions = [siDf] := by unfold siDf siV; rfl
set_option maxRecDepth 10000 in
theorem si_b0 : RM.find (init (df_instrs siDf)) (ocfg_map (blks (df_instrs siDf))) = some siB0 := rfl
theorem si_quiet : (siB0.blk_code).all quietI = true := by unfold siB0 siDf siV; decide +kernel

/-- **`RunHypF3` holds in full on a real F3 file**: all four clauses on
`struct_insert.ll`, for every reachable position of its run, so `equiv_F3`'s run hypothesis is
satisfiable. -/
theorem runHypF3_si : GlueF3.RunHypF3 siP :=
  runHypF3_quiet (lower_si ▸ si_defs) si_b0 (fun i hi => List.all_eq_true.1 si_quiet i hi) _ _ _ _ rfl

end Equiv.Whole.RunHypF3Reach
