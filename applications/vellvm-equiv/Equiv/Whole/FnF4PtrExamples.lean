import Equiv.Whole.FnF4Ptr
import Equiv.Whole.FnF4Examples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6 for the per-call F4 statements with pointer parameters

**Status: proved**; no `sorry` remains.

The program is `data/fn-call/fn_call_ptr.ll`:
globals `@g = i32 5` (LLVM2Lean block 1) and `@h = i32 7` (block 2); `@rd(ptr %p)` returns
`load i32 %p`; `@st(ptr %p, i32 %x)` stores `%x` through `%p` and returns `0`. Each function is
called on its own through `interpreter_gen` / `runAt`, with a pointer to a global as its argument.

**The pointer arguments.** At the call's entry state (`VPreCall`), Vellvm's
`build_global_environment` has allocated one pointer block for each of `@rd`, `@st` and `@main`
(allocation ids 1 to 3, from `initial_state`), then `@g` (allocation id 4, address 32) and
`@h` (allocation id 5, address 36). So `@g` is `(32, some [4])` (`vG`) and `@h` is `(36, some [5])`
(`vH`), which `vpreCall_globals_ptr` states. LLVM2Lean's `initModule` puts global `i` in block
`i + 1` at offset 0 (`GlobalsBlk`), so `@g` is `.ptr (.val ⟨1, 0, []⟩)` (`lG`) and `@h` is
`.ptr (.val ⟨2, 0, []⟩)` (`lH`), at every oracle.

* **Instance (`equiv_F4_call_ptr`)**: `@rd(@g)`. The premises hold (`inF4_ptr`, `scalarParams_ptr`,
  `corrP_ptr`, `fnIdx_ptr_rd`, `ptrCall_ptr_rd`; the pointer argument is related at every entry map,
  `argsRelEntry_rd_g`, and pinned, `pinned_rd_g`; the run hypotheses, `runHyp_rd_g`). Vellvm's call returns `i32 5`
  (`obs_rd_g`). LLVM2Lean's returns `i32 5` at `Orc.zero`, evaluated in the kernel (`run_rd_g_zero`).
  They agree at every `LibOk` oracle (`agree_rd_g`, through `equiv_F4_call_ptr`). Entry maps
  exist at every oracle (`entryMap_ptr`), so `ArgsRelEntry` is not vacuous.
* **Mutation (N4 (a): both sides defined, disagreeing)**: Vellvm's `@rd(@g)` against LLVM2Lean's
  `@rd(@h)`. LLVM2Lean's call is defined and returns `i32 7` (`run_rd_h_zero`, kernel). The
  arguments are not related at any entry map (`not_argsRelEntry_rd_gh`), and the conclusion fails:
  at `Orc.zero`, no entry map makes LLVM2Lean's `7` agree with Vellvm's `5` (`not_agree_rd_gh`).
* **Mutation (the `PtrArgsPinned` premise is needed)**: Vellvm's wildcard
  `(32, none)` against LLVM2Lean's null-block `⟨0, 32, []⟩`. `ArgsRelEntry` holds
  (`argsRelEntry_rd_wild`), and so does `RunHypF4Call` (`runHyp_rd_wild`), but the arguments are
  not pinned (`not_pinned_rd_wild`). Vellvm reads `@g` (`obs_rd_wild`, `5`), LLVM2Lean is UB
  (`run_rd_wild_zero`, kernel), and `E1okCall` fails (`not_e1ok_rd_wild`).
* **Instance (null block)**: `@rd(null)`, Vellvm's `(0, some [])` against `⟨0, 0, []⟩`, pinned
  (`pinned_rd_null`) and related (`argsRelEntry_rd_null`). LLVM2Lean is UB (`run_rd_null_zero`,
  kernel), and the conclusion holds (`e1ok_rd_null`).
* **Instance (`equiv_F4_call_ptr_mem`)**: `@st(@g, i32 9)`. Both calls return `i32 0`
  (`run_st_g9_zero`). The conclusion holds: an extension of an entry map relates the final memories,
  where `@g` holds 9 on both sides (`mem_st_g9`, with `argsRelEntry_st_g9` and `runHyp_st_g9`).
* **Mutation (N4 (a), memory)**: Vellvm's `@st(@g, i32 9)` against LLVM2Lean's `@st(@h, i32 9)`. Both
  are defined and return `i32 0`, so the observations agree, but the final memories do not: no
  extension of an entry map relates them (`not_mem_st_gh`). The entry map fixes `@g` to block 1,
  whose byte 0 is 9 in Vellvm's final memory and 5 in LLVM2Lean's.
-/

namespace Equiv.Whole.FnF4PtrExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4
open Equiv.Whole.FnF4Examples (i32)
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `fn_call_ptr.ll` (Vellvm). -/
def ptrP : Equiv.Fragment.Prog := vellvm_ast% "data/fn-call/fn_call_ptr.ll.v.ast"
/-- `fn_call_ptr.ll` (LLVM2Lean). -/
def ptrM : LLVM2Lean.IR.Module := ll_file% "data/fn-call/fn_call_ptr.ll"

/-- `ptr`. -/
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
/-- Vellvm's `@g` at the call's entry: address 32, allocation id 4. -/
abbrev vG : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 32, some [N.ofNat 4]))
/-- Vellvm's `@h` at the call's entry: address 36, allocation id 5. -/
abbrev vH : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 36, some [N.ofNat 5]))
/-- LLVM2Lean's `@g`: block 1, offset 0. -/
abbrev lG : LLVM2Lean.IR.Val := .ptr (.val ⟨1, 0, []⟩)
/-- LLVM2Lean's `@h`: block 2, offset 0. -/
abbrev lH : LLVM2Lean.IR.Val := .ptr (.val ⟨2, 0, []⟩)
/-- Vellvm's `i32 k`. -/
abbrev vI (k : Z) : dvalue := DVALUE_I 32 (Integers.repr 32 k)

/-! ## `fn_call_ptr.ll`, lowered, and its call entry state -/

section lowerPtr
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Whole.FnF4Examples (fnCall_tI fnCall_tP fnCall_tF)

/-- `fn_call_ptr.ll`, lowered (Vellvm). -/
def ptrV : VProg := vellvm_prog% "data/fn-call/fn_call_ptr.ll.v.ast"
set_option maxRecDepth 10000 in
theorem lower_ptr : lower ptrP = ptrV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "rd")) (callee_attrs ptrP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs ptrP = C at h0 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, ptrP, ptrV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, List.any_nil, List.filter_cons,
    fnCall_tI, fnCall_tP, fnCall_tF]
end lowerPtr

namespace VEnv
open ITree Vellvm.Syntax.CFG
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

/-- `interpreter_gen`'s initial state. -/
def s00 : FusedS := (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
def gGp : global dtyp := ptrV.m_globals[0]!
def gHp : global dtyp := ptrV.m_globals[1]!
def d0 : declaration dtyp := (ptrV.m_definitions[0]!).df_prototype
def d1 : declaration dtyp := (ptrV.m_definitions[1]!).df_prototype
def d2 : declaration dtyp := (ptrV.m_definitions[2]!).df_prototype
/-- After the pointer blocks of `@rd`, `@st` and `@main` (allocation ids 1 to 3). -/
def env3 : FusedS :=
  allocBind (allocBind (allocBind s00 (Name (string.ofString "rd")) ptrT) (Name (string.ofString "st")) ptrT)
    (Name (string.ofString "main")) ptrT
/-- After `@g` and `@h` too. -/
def envP : FusedS := allocBind (allocBind env3 gGp.g_ident gGp.g_typ) gHp.g_ident gHp.g_typ

theorem hba_ptr : mcfg_block_addresses ptrV = [] := by decide +kernel
theorem eD_ptr : ptrV.m_declarations ++ ptrV.m_definitions.map df_prototype = [d0, d1, d2] := by
  unfold d0 d1 d2 ptrV; with_unfolding_all rfl
theorem globs_ptr : ptrV.m_globals = [gGp, gHp] := by unfold gGp gHp ptrV; with_unfolding_all rfl
theorem d0_name : dc_name d0 = Name (string.ofString "rd") := by unfold d0 ptrV; with_unfolding_all rfl
theorem d1_name : dc_name d1 = Name (string.ofString "st") := by unfold d1 ptrV; with_unfolding_all rfl
theorem d2_name : dc_name d2 = Name (string.ofString "main") := by unfold d2 ptrV; with_unfolding_all rfl
theorem gGp_id : gGp.g_ident = Name (string% "g") := by unfold gGp ptrV; with_unfolding_all rfl
theorem gHp_id : gHp.g_ident = Name (string% "h") := by unfold gHp ptrV; with_unfolding_all rfl

theorem decl_step (d : declaration dtyp) (s : FusedS)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false) :
    TopRet (allocate_declaration d) s (allocBind s (dc_name d) ptrT) () := by
  unfold allocate_declaration
  simp only [hi, Bool.false_eq_true, ite_false]
  exact TopRet.seq (TopRet.alloca _ 1 none s rfl) (TopRet.gwrite _ _ _)

set_option maxRecDepth 100000 in
/-- **`build_global_environment` on `fn_call_ptr.ll`** ends with `envP`'s global environment. -/
theorem genv_ptr (hM : Equiv.Ops.MemInvInitF4.ModF4 ptrV ptrM) :
    ∃ s3, TopRet (build_global_environment ptrV) s00 s3 () ∧ s3.2 = envP.2 := by
  have h0 := Equiv.Ops.MemInvInitF4.ainv_initC
  have h1 := h0.allocBind (Name (string.ofString "rd")) ptrT (by simp)
  have h2 := h1.allocBind (Name (string.ofString "st")) ptrT (by decide +kernel)
  have h3 := h2.allocBind (Name (string.ofString "main")) ptrT (by decide +kernel)
  have h4 := h3.allocBind gGp.g_ident gGp.g_typ (by decide +kernel)
  have h5 := h4.allocBind gHp.g_ident gHp.g_typ (by decide +kernel)
  have hgi := Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok
  rw [globs_ptr] at hgi
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run [gGp, gHp] _ _ h5 (by simp [globTab]) (by decide +kernel)
    (by decide +kernel) Equiv.Ops.GInitF4.iniOf hgi
  refine ⟨s3, ?_, e3⟩
  unfold build_global_environment
  rw [hba_ptr, eD_ptr, globs_ptr]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) env3 env3 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gGp, gHp]) env3 envP () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gGp _ h3.1 (by decide +kernel) (by decide +kernel)).1
      (TopRet.seq (allocate_global_step gHp _ h4.1 (by decide +kernel) (by decide +kernel)).1 (TopRet.ret () _))
  have rD : TopRet (allocate_declarations [d0, d1, d2]) s00 env3 () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have e0 := decl_step d0 s00 (by rw [d0_name]; decide +kernel)
    rw [d0_name] at e0
    have e1 := decl_step d1 (allocBind s00 (Name (string.ofString "rd")) ptrT) (by rw [d1_name]; decide +kernel)
    rw [d1_name] at e1
    have e2 := decl_step d2 (allocBind (allocBind s00 (Name (string.ofString "rd")) ptrT)
      (Name (string.ofString "st")) ptrT) (by rw [d2_name]; decide +kernel)
    rw [d2_name] at e2
    exact TopRet.seq e0 (TopRet.seq e1 (TopRet.seq e2 (TopRet.ret () _)))
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

def addrGp : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  env3.1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gGp.g_typ).preferred_alignment
def addrHp : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  (allocBind env3 gGp.g_ident gGp.g_typ).1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gHp.g_typ).preferred_alignment
theorem addrGp_val : addrGp = Z.ofInt 32 := by
  unfold addrGp env3 allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrHp_val : addrHp = Z.ofInt 36 := by
  unfold addrHp env3 allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem aidGp_val :
    Vellvm.Semantics.Interfaces.Provenance.next_provenance env3.1.state_provenance = N.ofNat 4 := by
  unfold env3 allocBind; rfl
theorem aidHp_val : Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind env3 gGp.g_ident gGp.g_typ).1.state_provenance = N.ofNat 5 := by
  unfold env3 allocBind; rfl

theorem envP_g : Maps.lookup (Name (string% "g")) envP.2.2 = some vG := by
  show Maps.lookup _ (Maps.add gHp.g_ident _ (Maps.add gGp.g_ident (vptr (addrGp,
    some [Vellvm.Semantics.Interfaces.Provenance.next_provenance env3.1.state_provenance])) _)) = _
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by rw [gHp_id]; decide +kernel), gGp_id, lookup_add_self,
    addrGp_val, aidGp_val]
theorem envP_h : Maps.lookup (Name (string% "h")) envP.2.2 = some vH := by
  show Maps.lookup _ (Maps.add gHp.g_ident (vptr (addrHp, some [Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind env3 gGp.g_ident gGp.g_typ).1.state_provenance])) _) = _
  rw [gHp_id, lookup_add_self, addrHp_val, aidHp_val]

end VEnv

/-! ## Premises -/

theorem inF4_ptr : Equiv.Fragment.InF4 ptrP := by decide +kernel
theorem scalarParams_ptr : Equiv.Corr.scalarParamsD ptrP = true := by decide +kernel
theorem fnIdx_ptr_rd : fnIdx ptrM "rd" = some 0 := by decide +kernel
theorem fnIdx_ptr_st : fnIdx ptrM "st" = some 1 := by decide +kernel
theorem corrP_ptr : Equiv.Corr.CorrP ptrP ptrM := by
  exact ⟨lower_ptr ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
      Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

theorem ptrCall_ptr_rd : ∃ fn, ptrM.funcs[0]? = some fn ∧ PtrCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ fn.ty.params = [.ptr 0] := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, ptrM.funcs[0]? = some fn ∧
      fn.ty = ⟨[.ptr 0], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold PtrCall; rw [hty]
  exact ⟨⟨by simp, .inl ⟨32, rfl⟩, rfl⟩, .int 32, rfl⟩
theorem ptrCall_ptr_st : ∃ fn, ptrM.funcs[1]? = some fn ∧ PtrCall fn ∧
    Equiv.Bridge.TyRel i32 fn.ty.ret ∧ fn.ty.params = [.ptr 0, .int 32] := by
  obtain ⟨fn, h, hty⟩ : ∃ fn, ptrM.funcs[1]? = some fn ∧
      fn.ty = ⟨[.ptr 0, .int 32], .int 32, false⟩ := by refine ⟨_, rfl, ?_⟩; decide +kernel
  refine ⟨fn, h, ?_⟩
  unfold PtrCall; rw [hty]
  exact ⟨⟨by simp, .inl ⟨32, rfl⟩, rfl⟩, .int 32, rfl⟩

/-- **The pointer arguments are the globals' addresses** at the call's entry state. -/
theorem vpreCall_globals_ptr {s0 : FusedS} (h : VPreCall (Equiv.Corr.lower ptrP) s0) :
    Vellvm.Syntax.RawIdMaps.RM.find (Name (string% "g")) s0.2.2 = some vG ∧
      Vellvm.Syntax.RawIdMaps.RM.find (Name (string% "h")) s0.2.2 = some vH := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_ptr corrP_ptr
  rw [lower_ptr] at hM h
  obtain ⟨s3, r3, e3⟩ := VEnv.genv_ptr hM
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h r3
  rw [e3]; exact ⟨VEnv.envP_g, VEnv.envP_h⟩

/-- Entry maps exist at every oracle, so `ArgsRelEntry`'s `∀ o μ0` has instances. -/
theorem entryMap_ptr (o : FVM.Orc) : ∃ μ0, EntryMap ptrP ptrM o μ0 := by
  exact FnF4Examples.entryMap_F4 ptrP ptrM inF4_ptr corrP_ptr o

/-- **The globals' blocks at every entry map**: `μ0.ι` sends `@g`'s allocation (id 4) to block 1 at
base 32 and `@h`'s (id 5) to block 2 at base 36 (`GlobalsBlk` at globals 0 and 1, with
`vpreCall_globals_ptr`). -/
theorem entryMap_blocks {o : FVM.Orc} {μ0 : MemMap} (h : EntryMap ptrP ptrM o μ0) :
    μ0.ι.blockOf (N.ofNat 4) = some (1, Z.ofInt 32) ∧
      μ0.ι.blockOf (N.ofNat 5) = some (2, Z.ofInt 36) := by
  obtain ⟨s0, sL, hV, -, -, -, hB, -⟩ := h
  obtain ⟨eg, eh⟩ := vpreCall_globals_ptr hV
  rw [lower_ptr] at hB
  obtain ⟨aid, base, k, gl, hf, hb, -⟩ := hB 0 VEnv.gGp (by rw [VEnv.globs_ptr]; rfl)
  obtain ⟨aid', base', k', gl', hf', hb', -⟩ := hB 1 VEnv.gHp (by rw [VEnv.globs_ptr]; rfl)
  rw [VEnv.gGp_id, eg] at hf
  rw [VEnv.gHp_id, eh] at hf'
  cases hf; cases hf'
  exact ⟨hb, hb'⟩

/-! ## Vellvm's runs of `@rd` (by `vstep`) -/

section obsRd
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
set_option linter.unusedSimpArgs false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's `@rd((32, some [4]))` loads `@g`'s `5` (the call run by `vstep`). -/
theorem obs_rd_vG : ObsV (runVCall ptrP i32 "rd" [(ptrT, vG)]) (.fin {} (.ret (vI 5))) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [ptrP] []))) = ptrV from lower_ptr,
    ptrV, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's `@rd((32, none))`: the wildcard load is allowed and reads `@g`'s `5`. -/
theorem obs_rd_vW : ObsV (runVCall ptrP i32 "rd"
    [(ptrT, DVALUE_Base (DVALUE_Pointer (Z.ofInt 32, none)))]) (.fin {} (.ret (vI 5))) := by
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [ptrP] []))) = ptrV from lower_ptr,
    ptrV, vagg, Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.list_memory_bytes_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue,
    Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.array_elts_to_dvalue_go,
    EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind]
  all_goals simp (config := {decide := true}) only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self, and_true]

end obsRd

/-! ## The run hypotheses of `@rd` and `@st` (the `FnF4Examples.SetpH` method) -/

section runHypPtr
open Equiv Equiv.Corr Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim Equiv.Sim.VInstr

namespace PtrRH
set_option maxRecDepth 10000

def rdDf : definition dtyp (cfg dtyp) := ptrV.m_definitions[0]!
def rdB0 : block dtyp := (blks (df_instrs rdDf))[0]!
def stDf : definition dtyp (cfg dtyp) := ptrV.m_definitions[1]!
def stB0 : block dtyp := (blks (df_instrs stDf))[0]!
def mainDf : definition dtyp (cfg dtyp) := ptrV.m_definitions[2]!
theorem fdefs3 : ptrV.m_definitions = [rdDf, stDf, mainDf] := rfl
abbrev pId : raw_id := Name (string% "p")
abbrev xId : raw_id := Name (string% "x")
abbrev al4 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
/-- The pointer operand `ptr %p`. -/
abbrev pOp : exp dtyp := EXP_Ident (ID_Local pId)

theorem rdFacts : RM.find (init (df_instrs rdDf)) (ocfg_map (blks (df_instrs rdDf))) = some rdB0 ∧
    df_args rdDf = [pId] ∧ ∃ md iid dt op mdT,
      rdB0.blk_code = [((IId xId, INSTR_Load i32 (ptrT, pOp) [al4]), md)] ∧
      rdB0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, rfl, _, _, _, _, _, rfl, rfl⟩

theorem stFacts : RM.find (init (df_instrs stDf)) (ocfg_map (blks (df_instrs stDf))) = some stB0 ∧
    df_args stDf = [pId, xId] ∧ ∃ n md iid dt op mdT,
      stB0.blk_code = [((IVoid n, INSTR_Store (i32, EXP_Ident (ID_Local xId)) (ptrT, pOp) [al4]), md)] ∧
      stB0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, rfl, _, _, _, _, _, _, rfl, rfl⟩

theorem rd_entry {F : FTab} {fv v : dvalue} {s0 : FusedS} {x0 : VPos}
    (hE : VFnEntry (lower ptrP) F "rd" fv [(ptrT, v)] s0 x0) :
    ∃ va σ2, x0 = ⟨entryFrm rdDf rdB0 (some va), [], callStV s0 σ2 [(pId, (ptrT, v))], fun _ => none⟩ := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, hcomb, -, -, rfl⟩ := hE
  rw [lower_ptr, fdefs3] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl
  · obtain ⟨hfind, hargs, -⟩ := rdFacts
    rw [hfind] at hb; cases hb
    rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by rw [hargs]; rfl)] at hcomb
    cases hcomb
    rw [hargs]
    exact ⟨va, σ2, rfl⟩
  all_goals exact absurd hn (by decide +kernel)

theorem st_entry {F : FTab} {fv v w : dvalue} {s0 : FusedS} {x0 : VPos}
    (hE : VFnEntry (lower ptrP) F "st" fv [(ptrT, v), (i32, w)] s0 x0) :
    ∃ va σ2, x0 = ⟨entryFrm stDf stB0 (some va), [],
      callStV s0 σ2 [(pId, (ptrT, v)), (xId, (i32, w))], fun _ => none⟩ := by
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, hb, hcomb, -, -, rfl⟩ := hE
  rw [lower_ptr, fdefs3] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl
  · exact absurd hn (by decide +kernel)
  · obtain ⟨hfind, hargs, -⟩ := stFacts
    rw [hfind] at hb; cases hb
    rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by rw [hargs]; rfl)] at hcomb
    cases hcomb
    rw [hargs]
    exact ⟨va, σ2, rfl⟩
  · exact absurd hn (by decide +kernel)

/-- No global of `fn_call_ptr.ll` is `constant`. -/
theorem noConst : ∀ g ∈ (lower ptrP).m_globals, g.g_constant = false := by
  rw [lower_ptr]; decide +kernel

/-- **An access through a pointer without a single allocation id** (a wildcard `(a, none)` or a
null `(0, some [])`) is not `Bad`: every access conjunct needs `ptrOf v = some _`. -/
theorem access_noPtr_not_bad {F : FTab} {x : VPos} {t du : dtyp} {k : N} {e : exp dtyp} {v : dvalue}
    (hA : headAccess x = some (t, k, du, e)) (hev : EvalTo F (some du) e x.st v) (hp0 : ptrOf v = none) :
    ¬ Bad F x := by
  rintro ((⟨t', k', du', e', v', a', aid', hh, he, hp, -⟩ | ⟨t', k', du', e', v', a', aid', le', hh, he, hp, -⟩) |
    hb | ⟨t', k', du', e', v', a', aid', le', hh, he, hp, -⟩ | hb)
  · rw [hA] at hh; cases hh; cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he; rw [hp0] at hp; cases hp
  · rw [hA] at hh; cases hh; cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he; rw [hp0] at hp; cases hp
  · obtain ⟨id, fl, t', du', e', idxs, md, c', h'⟩ := badInbounds_head hb
    unfold headAccess at hA; rw [h'] at hA; cases hA
  · rw [hA] at hh; cases hh; cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev he; rw [hp0] at hp; cases hp
  · obtain ⟨id, t', anns, md, c', n, h', -⟩ := hb
    unfold headAccess at hA; rw [h'] at hA; cases hA

/-- The access condition at the head of `@rd`/`@st`: from the call's entry state (globals as at
`VPreCall`, empty log), the `i32` access through `%p = v` is not `Bad` over `logG`. -/
def AccOk (v : dvalue) : Prop :=
  ∀ (F : FTab) (s0 : FusedS) (x : VPos), VPreCall (lower ptrP) s0 → x.st.2.2 = s0.2.2 →
    x.log = (fun _ => none) → headAccess x = some (i32, accAlign i32 [al4], ptrT, pOp) →
    Maps.lookup pId (locals x.st) = some v → ¬ Bad F (withLogG (lower ptrP) x)

theorem accOk_noPtr {v : dvalue} (hp0 : ptrOf v = none) : AccOk v := by
  intro F s0 x _ _ _ hA hl
  exact access_noPtr_not_bad (x := withLogG (lower ptrP) x) hA
    (fun r _ k => VRun_atom r _ _ k _ _ hl) hp0

theorem accOk_vG : AccOk vG := by
  intro F s0 x hV hg hlog hA hl
  obtain ⟨eg, eh⟩ := vpreCall_globals_ptr hV
  have hg' : Maps.lookup VEnv.gGp.g_ident (globals x.st) = some vG := by
    rw [VEnv.gGp_id]; show RM.find _ x.st.2.2 = _; rw [hg]; exact eg
  have hh' : Maps.lookup VEnv.gHp.g_ident (globals x.st) = some vH := by
    rw [VEnv.gHp_id]; show RM.find _ x.st.2.2 = _; rw [hg]; exact eh
  have hlogG : (withLogG (lower ptrP) x).log (N.ofNat 4) =
      some ⟨Z.ofInt 32, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp VEnv.gGp.g_typ,
        declAlign VEnv.gGp.g_typ []⟩ := by
    simp only [withLogG, logG, hlog, Option.none_or, globalLogE, lower_ptr, VEnv.globs_ptr,
      List.findSome?_cons, hg', hh']
    simp [ptrOf, Equiv.Bridge.VPtr.aid?]
  have h1 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
  have h2 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp VEnv.gGp.g_typ).toNat = 4 := by
    decide +kernel
  have h3 : (accAlign i32 [al4]).toNat = 4 := by decide +kernel
  have h4 : (declAlign VEnv.gGp.g_typ []).toNat = 4 := by decide +kernel
  have h32 : (Z.ofInt 32).toInt = 32 := by decide +kernel
  refine FnF4Examples.FnCallRH.access_bad_okE (x := withLogG (lower ptrP) x) (Z.ofInt 32) (N.ofNat 4) _ hA
    (fun r _ k => VRun_atom r _ _ k _ _ hl) hlogG ?_ ?_ ?_ ?_
  · rw [h32]; omega
  · rw [h1, h32]; omega
  · rw [h1, h2]; simp [inAlloc]
  · rw [h3, h4]; simp

/-- **Every `Reach4Call` position of `@rd(v)`**, for an `AccOk` pointer `v`: not `Bad` over `logG`
and no `call` at its head. The positions are the entry (the `load` through `%p`) and the `ret`. -/
theorem rd_facts {v : dvalue} (hok : AccOk v) (F : FTab) (x : VPos)
    (hx : Reach4Call ptrP i32 "rd" [(ptrT, v)] F x) :
    ¬ Bad F (withLogG (lower ptrP) x) ∧ ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, hV, rfl⟩ := hx
  obtain ⟨va, σ2, rfl⟩ := rd_entry hE
  obtain ⟨-, -, md, iid, dt, op, mdT, hcode, hterm⟩ := rdFacts
  have hc0 : (entryFrm rdDf rdB0 (some va)).code =
      ((IId xId, INSTR_Load i32 (ptrT, pOp) [al4]), md) :: [] := hcode
  cases hS with
  | refl =>
    refine ⟨hok F s0 _ hV rfl rfl ?_ (RMLaw.lookup_add_eq _ _ _), fun i c h => by rw [hc0] at h; cases h; rfl⟩
    show headAccess ⟨_, _, _, _⟩ = _; unfold headAccess; rw [hc0]
  | step h1 hs =>
  obtain ⟨s1, log1, rfl⟩ := FnF4Examples.FnCallRH.vstep4_code hc0 rfl h1
  cases hs with
  | refl =>
    exact ⟨Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (fun i c h => by cases h), fun i c h => by cases h⟩
  | step h2 _ => exact absurd h2 (FnF4Examples.FnCallRH.vstep4_ret_nil rfl iid dt op mdT hterm)

/-- **Every `Reach4Call` position of `@st(v, w)`**, for an `AccOk` pointer `v`: the entry (the
`store` through `%p`) and the `ret`. -/
theorem st_facts {v w : dvalue} (hok : AccOk v) (F : FTab) (x : VPos)
    (hx : Reach4Call ptrP i32 "st" [(ptrT, v), (i32, w)] F x) :
    ¬ Bad F (withLogG (lower ptrP) x) ∧ ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a', s0, x0, -, hE, hS, hV, rfl⟩ := hx
  obtain ⟨va, σ2, rfl⟩ := st_entry hE
  obtain ⟨-, -, n, md, iid, dt, op, mdT, hcode, hterm⟩ := stFacts
  have hc0 : (entryFrm stDf stB0 (some va)).code =
      ((IVoid n, INSTR_Store (i32, EXP_Ident (ID_Local xId)) (ptrT, pOp) [al4]), md) :: [] := hcode
  cases hS with
  | refl =>
    refine ⟨hok F s0 _ hV rfl rfl ?_ (RMLaw.lookup_add_eq _ _ _), fun i c h => by rw [hc0] at h; cases h; rfl⟩
    show headAccess ⟨_, _, _, _⟩ = _; unfold headAccess; rw [hc0]
  | step h1 hs =>
  obtain ⟨s1, log1, rfl⟩ := FnF4Examples.FnCallRH.vstep4_code hc0 rfl h1
  cases hs with
  | refl =>
    exact ⟨Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (fun i c h => by cases h), fun i c h => by cases h⟩
  | step h2 _ => exact absurd h2 (FnF4Examples.FnCallRH.vstep4_ret_nil rfl iid dt op mdT hterm)

/-- The six clauses of `RunHypF4Call` from the per-position facts. -/
theorem runHyp_of_facts {f : String} {args : List (dtyp × dvalue)}
    (h : ∀ F x, Reach4Call ptrP i32 f args F x →
      ¬ Bad F (withLogG (lower ptrP) x) ∧ ∀ i c, x.top.code = i :: c → isCall i = false) :
    RunHypF4Call ptrP i32 f args :=
  ⟨fun F x hx => (h F x hx).1,
    fun F x hx => (FnF4Examples.SetpH.rest_of_noCall noConst (h F x hx).2).1,
    fun F x hx => (FnF4Examples.SetpH.rest_of_noCall noConst (h F x hx).2).2.1,
    fun F x hx => (FnF4Examples.SetpH.rest_of_noCall noConst (h F x hx).2).2.2.1,
    fun F x hx => (FnF4Examples.SetpH.rest_of_noCall noConst (h F x hx).2).2.2.2.1,
    fun F x hx => (FnF4Examples.SetpH.rest_of_noCall noConst (h F x hx).2).2.2.2.2⟩

end PtrRH
end runHypPtr

/-! ## Instance: `@rd(@g)` -/

/-- Vellvm's `(ptr @g)`. -/
abbrev argsVg : List (dtyp × dvalue) := [(ptrT, vG)]
/-- LLVM2Lean's `(ptr @g)`. -/
abbrev argsLg : List LLVM2Lean.IR.Val := [lG]
/-- LLVM2Lean's `(ptr @h)`. -/
abbrev argsLh : List LLVM2Lean.IR.Val := [lH]

/-- The pointer argument is related at every entry map: `μ0.ι` sends `@g`'s allocation (id 4) to
block 1 at base 32 (`GlobalsBlk`). -/
theorem argsRelEntry_rd_g : ArgsRelEntry ptrP ptrM argsVg [.ptr 0] argsLg := by
  intro o μ0 _ hE
  have hg := (entryMap_blocks hE).1
  refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
  match j, ha, ht, hv with
  | 0, ha, ht, hv =>
    cases ha; cases ht; cases hv
    exact ⟨.ptr, .ptr _ _ (.alloc (Z.ofInt 32) (N.ofNat 4) 1 (Z.ofInt 32) hg)⟩

/-- The pointer argument pins a block (`PtrArgsPinned`): `@g` has provenance `[4]`, and LLVM2Lean's
argument is a block pointer. -/
theorem pinned_rd_g : PtrArgsPinned argsVg argsLg := by
  refine ⟨?_, ?_⟩ <;> simp <;> intro x h <;> cases h

/-- The run hypotheses hold for `@rd(@g)`. -/
theorem runHyp_rd_g : RunHypF4Call ptrP i32 "rd" argsVg := by
  exact PtrRH.runHyp_of_facts (PtrRH.rd_facts PtrRH.accOk_vG)

/-- Vellvm's call `@rd(@g)` returns `i32 5`, with no output. -/
theorem obs_rd_g : ObsV (runVCall ptrP i32 "rd" argsVg) (.fin {} (.ret (vI 5))) := by
  exact obs_rd_vG

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@rd(@g)` at `Orc.zero` returns `i32 5` (evaluated in the kernel). -/
theorem run_rd_g_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} ptrM 0 argsLg FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 5#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- **Instance**: LLVM2Lean's call `@rd(@g)` agrees with Vellvm's `i32 5` at every `LibOk` oracle
(`equiv_F4_call_ptr` with the premises above). -/
theorem agree_rd_g (o : FVM.Orc) (ho : LibOk ptrM "" o) :
    ∃ μ0, EntryMap ptrP ptrM o μ0 ∧ Agree (CallRet μ0 i32) (.fin {} (.ret (vI 5)))
      (ObsL (LLVM2Lean.IR.runAt {} ptrM 0 argsLg o)) := by
  obtain ⟨fn, hfn, hpc, hdt, hps⟩ := ptrCall_ptr_rd
  obtain ⟨g, hg, oV, hV, hAg⟩ := equiv_F4_call_ptr ptrP ptrM inF4_ptr scalarParams_ptr corrP_ptr
    "rd" 0 fn fnIdx_ptr_rd hfn hpc i32 hdt argsVg argsLg (hps ▸ argsRelEntry_rd_g) pinned_rd_g
    runHyp_rd_g
  rw [fnIdx_ptr_rd] at hg; cases hg
  rw [ObsV.unique hV obs_rd_g] at hAg
  exact hAg o ho

/-! ## Mutation (N4 (a)): `@g` against `@h`, both sides defined -/

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@rd(@h)` at `Orc.zero` is defined and returns `i32 7` (kernel). -/
theorem run_rd_h_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} ptrM 0 argsLh FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 7#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- **Mutation, premise**: Vellvm's `@g` and LLVM2Lean's `@h` are not related at any entry map
(the entry map sends `@g`'s allocation to block 1, not 2). -/
theorem not_argsRelEntry_rd_gh : ¬ ArgsRelEntry ptrP ptrM argsVg [.ptr 0] argsLh := by
  intro hA
  obtain ⟨μ0, hE⟩ := entryMap_ptr FVM.Orc.zero
  have hg := (entryMap_blocks hE).1
  obtain ⟨-, -, h3⟩ := hA FVM.Orc.zero μ0 (libOk_zero ptrM "") hE
  obtain ⟨-, hV⟩ := h3 0 (ptrT, vG) (.ptr 0) lH rfl rfl rfl
  cases hV with
  | ptr _ _ hP =>
    generalize hq : (LLVM2Lean.IR.PPtr.val ⟨2, 0, []⟩) = q at hP
    cases hP with
    | alloc _ _ b _ hb =>
      rw [hg] at hb; cases hb
      simp only [LLVM2Lean.IR.PPtr.val.injEq, LLVM2Lean.IR.Ptr.mk.injEq] at hq
      exact absurd hq.1 (by decide)

/-- **Mutation, conclusion**: with LLVM2Lean's argument `@h`, its defined result `i32 7` does not
agree with Vellvm's `i32 5` at any entry map. -/
theorem not_agree_rd_gh : ¬ ∃ μ0, EntryMap ptrP ptrM FVM.Orc.zero μ0 ∧
    Agree (CallRet μ0 i32) (.fin {} (.ret (vI 5))) (ObsL (LLVM2Lean.IR.runAt {} ptrM 0 argsLh FVM.Orc.zero)) := by
  rintro ⟨μ0, -, hA⟩
  obtain ⟨evs, st, hr⟩ := run_rd_h_zero
  rw [hr] at hA
  simp only [ObsL] at hA
  split at hA
  · simp [Agree, End.Agree] at hA
  · simp only [Agree, End.Agree, L.finish] at hA
    obtain ⟨-, μ, -, hV⟩ := hA
    generalize hw : (7#32 : BitVec 32) = w at hV
    cases hV
    have := congrArg BitVec.toNat hw
    revert this; decide +kernel

/-! ## Mutation (F1): an unpinned pointer argument

Vellvm's argument is the wildcard pointer `(32, none)` (`@g`'s address, no provenance, as after
`inttoptr`); LLVM2Lean's is the null-block pointer `⟨0, 32, []⟩`. `PtrRel.nullBlockWild` relates them
at every map, so `ArgsRelEntry` holds, but `PtrArgsPinned` fails. The two sides are both defined as
runs and disagree: Vellvm's load through a wildcard is allowed at any allocation and reads `@g`
(`5`), while LLVM2Lean's load from the null block is UB. So the conclusion `E1okCall` fails, and
`equiv_F4_call_ptr` would be false without `hpin`. -/

/-- Vellvm's wildcard `(32, none)`. -/
abbrev vW : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 32, none))
/-- Vellvm's `(ptr (32, none))`. -/
abbrev argsVw : List (dtyp × dvalue) := [(ptrT, vW)]
/-- LLVM2Lean's `(ptr ⟨0, 32, []⟩)`. -/
abbrev argsLw : List LLVM2Lean.IR.Val := [.ptr (.val ⟨0, 32, []⟩)]

/-- The unpinned arguments are related at every entry map (`PtrRel.nullBlockWild`). -/
theorem argsRelEntry_rd_wild : ArgsRelEntry ptrP ptrM argsVw [.ptr 0] argsLw := by
  intro o μ0 _ _
  refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
  match j, ha, ht, hv with
  | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.ptr, .ptr _ _ (.nullBlockWild (Z.ofInt 32))⟩

/-- They are not pinned. -/
theorem not_pinned_rd_wild : ¬ PtrArgsPinned argsVw argsLw := by
  intro h; exact h.1 (ptrT, vW) (by simp) 32 rfl

/-- The run hypotheses hold for Vellvm's `@rd((32, none))`: a wildcard pointer triggers none of
`RunHypF4Call`'s access conjuncts, which all need an allocation id. -/
theorem runHyp_rd_wild : RunHypF4Call ptrP i32 "rd" argsVw := by
  exact PtrRH.runHyp_of_facts (PtrRH.rd_facts (PtrRH.accOk_noPtr rfl))

/-- Vellvm's call `@rd((32, none))` reads `@g` and returns `i32 5`. -/
theorem obs_rd_wild : ObsV (runVCall ptrP i32 "rd" argsVw) (.fin {} (.ret (vI 5))) := by
  exact obs_rd_vW

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@rd(⟨0, 32, []⟩)` at `Orc.zero` is UB (null-block access; kernel). -/
theorem run_rd_wild_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} ptrM 0 argsLw FVM.Orc.zero =
      .ret evs (.error (.ub "null pointer dereference"), st) :=
  Equiv.Differences.MemKit.runAt_ub (fuel := 1000) (by decide +kernel)

/-- **Mutation, conclusion**: without `PtrArgsPinned`, every other premise of
`equiv_F4_call_ptr` holds for `@rd` on these arguments, and its conclusion fails. The disagreement
(Vellvm `5`, LLVM2Lean UB) exists only at a call's entry: no F4 program makes the wildcard
(no `inttoptr`), and LLVM2Lean makes `⟨0, 32⟩` from no integer. No whole program reaches it, so
no DIFFERENCES entry applies (`FnF4Ptr`'s module doc). -/
theorem not_e1ok_rd_wild : ¬ E1okCall ptrP ptrM i32 "rd" argsVw argsLw := by
  rintro ⟨g, hg, oV, hV, hL⟩
  rw [fnIdx_ptr_rd] at hg; cases hg
  cases ObsV.unique hV obs_rd_wild
  obtain ⟨μ0, -, hA⟩ := hL FVM.Orc.zero (libOk_zero ptrM "")
  obtain ⟨evs, st, hr⟩ := run_rd_wild_zero
  rw [hr] at hA
  simp only [ObsL] at hA
  split at hA <;> simp [Agree, End.Agree, L.finish] at hA

/-! ## Instance: a null pointer argument, `PtrRel.nullBlock`

`PtrArgsPinned` keeps the case `nullBlock`: Vellvm's `(0, some [])` against LLVM2Lean's
`⟨0, 0, []⟩`. Both loads are UB (Vellvm: no allocation has the empty provenance; LLVM2Lean: null
pointer dereference), so the theorem's conclusion holds with UB on both sides. -/

/-- Vellvm's null `(0, some [])`. -/
abbrev vN : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some []))
/-- Vellvm's `(ptr null)`. -/
abbrev argsVn : List (dtyp × dvalue) := [(ptrT, vN)]
/-- LLVM2Lean's `(ptr null)`. -/
abbrev argsLn : List LLVM2Lean.IR.Val := [.ptr (.val ⟨0, 0, []⟩)]

theorem pinned_rd_null : PtrArgsPinned argsVn argsLn := by
  refine ⟨?_, ?_⟩ <;> simp <;> intro x h <;> cases h

/-- The null arguments are related at every entry map (`PtrRel.nullBlock`). -/
theorem argsRelEntry_rd_null : ArgsRelEntry ptrP ptrM argsVn [.ptr 0] argsLn := by
  intro o μ0 _ _
  refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
  match j, ha, ht, hv with
  | 0, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.ptr, .ptr _ _ (.nullBlock (Z.ofInt 0))⟩

/-- The run hypotheses hold for `@rd(null)`. -/
theorem runHyp_rd_null : RunHypF4Call ptrP i32 "rd" argsVn := by
  exact PtrRH.runHyp_of_facts (PtrRH.rd_facts (PtrRH.accOk_noPtr rfl))

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@rd(null)` at `Orc.zero` is UB (kernel). -/
theorem run_rd_null_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} ptrM 0 argsLn FVM.Orc.zero =
      .ret evs (.error (.ub "null pointer dereference"), st) :=
  Equiv.Differences.MemKit.runAt_ub (fuel := 1000) (by decide +kernel)

/-- **Instance (null block)**: `equiv_F4_call_ptr`'s conclusion for `@rd(null)` (UB on both
sides). -/
theorem e1ok_rd_null : E1okCall ptrP ptrM i32 "rd" argsVn argsLn := by
  obtain ⟨fn, hfn, hpc, hdt, hps⟩ := ptrCall_ptr_rd
  exact equiv_F4_call_ptr ptrP ptrM inF4_ptr scalarParams_ptr corrP_ptr
    "rd" 0 fn fnIdx_ptr_rd hfn hpc i32 hdt argsVn argsLn (hps ▸ argsRelEntry_rd_null) pinned_rd_null
    runHyp_rd_null

/-! ## Final memory: `@st(@g, i32 9)` -/

/-- Vellvm's `(ptr @g, i32 9)`. -/
abbrev argsVg9 : List (dtyp × dvalue) := [(ptrT, vG), (i32, vI 9)]
/-- LLVM2Lean's `(ptr @g, i32 9)`. -/
abbrev argsLg9 : List LLVM2Lean.IR.Val := [lG, .int 32 (.val 9#32)]
/-- LLVM2Lean's `(ptr @h, i32 9)`. -/
abbrev argsLh9 : List LLVM2Lean.IR.Val := [lH, .int 32 (.val 9#32)]

theorem argsRelEntry_st_g9 : ArgsRelEntry ptrP ptrM argsVg9 [.ptr 0, .int 32] argsLg9 := by
  intro o μ0 _ hE
  have hg := (entryMap_blocks hE).1
  refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
  match j, ha, ht, hv with
  | 0, ha, ht, hv =>
    cases ha; cases ht; cases hv
    exact ⟨.ptr, .ptr _ _ (.alloc (Z.ofInt 32) (N.ofNat 4) 1 (Z.ofInt 32) hg)⟩
  | 1, ha, ht, hv => cases ha; cases ht; cases hv; exact ⟨.int 32, .int 32 _⟩

theorem pinned_st_g9 : PtrArgsPinned argsVg9 argsLg9 := by
  refine ⟨?_, ?_⟩ <;> simp <;> intro x h <;> cases h

/-- The run hypotheses hold for `@st(@g, i32 9)`. -/
theorem runHyp_st_g9 : RunHypF4Call ptrP i32 "st" argsVg9 := by
  exact PtrRH.runHyp_of_facts (PtrRH.st_facts PtrRH.accOk_vG)

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@st(@g, i32 9)` at `Orc.zero` returns `i32 0` (kernel). -/
theorem run_st_g9_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} ptrM 1 argsLg9 FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 0#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-- **Instance**: both calls of `@st(@g, i32 9)` return, and `equiv_F4_call_ptr_mem`'s conclusion
holds there: an entry map and an extension relating the final memories (`@g` holds 9 on both sides)
and the returned values. -/
theorem mem_st_g9 :
    ∃ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
      (st : LLVM2Lean.IR.St),
      VEndsAt (runVCall ptrP i32 "st" argsVg9) sV v ∧
      LLVM2Lean.IR.runAt {} ptrM 1 argsLg9 FVM.Orc.zero = .ret l (.ok (.ret w), st) ∧
      ∃ μ0, EntryMap ptrP ptrM FVM.Orc.zero μ0 ∧
        ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι i32 v w := by
  obtain ⟨fn, hfn, hpc, hdt, hps⟩ := ptrCall_ptr_st
  obtain ⟨l, st, hL⟩ := run_st_g9_zero
  obtain ⟨g, hg, oV, hV, hAg⟩ := equiv_F4_call_ptr ptrP ptrM inF4_ptr scalarParams_ptr corrP_ptr
    "st" 1 fn fnIdx_ptr_st hfn hpc i32 hdt argsVg9 argsLg9 (hps ▸ argsRelEntry_st_g9) pinned_st_g9
    runHyp_st_g9
  rw [fnIdx_ptr_st] at hg; cases hg
  obtain ⟨μ0, -, hag⟩ := hAg FVM.Orc.zero (libOk_zero _ _)
  rw [hL] at hag
  obtain ⟨o, v, rfl⟩ : ∃ o v, oV = .fin o (.ret v) := by
    simp only [ObsL] at hag
    split at hag
    · rcases oV with ⟨o, e⟩ | c
      · cases e <;> simp [Agree, End.Agree] at hag
      · simp [Agree] at hag
    · rcases oV with ⟨o, e⟩ | c
      · cases e <;> simp [Agree, End.Agree, L.finish] at hag
        exact ⟨o, _, rfl⟩
      · simp [Agree] at hag
  obtain ⟨sV, hE⟩ := FnF4Examples.vEndsAt_of_obsV hV
  exact ⟨sV, v, l, _, st, hE, hL, equiv_F4_call_ptr_mem ptrP ptrM inF4_ptr scalarParams_ptr corrP_ptr
    "st" 1 fn fnIdx_ptr_st hfn hpc i32 hdt argsVg9 argsLg9 (hps ▸ argsRelEntry_st_g9) pinned_st_g9
    runHyp_st_g9 FVM.Orc.zero (libOk_zero _ _) hE hL⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean's call `@st(@h, i32 9)` at `Orc.zero` is defined and returns `i32 0` (kernel). -/
theorem run_st_h9_zero :
    ∃ evs st, LLVM2Lean.IR.runAt {} ptrM 1 argsLh9 FVM.Orc.zero =
      .ret evs (.ok (.ret (.int 32 (.val 0#32))), st) :=
  Equiv.Differences.MemKit.runAt_ret (fuel := 1000) (by decide +kernel)

/-! ### Vellvm's final `@g` after `@st(@g, i32 9)` (by `vstep`), and LLVM2Lean's after `@st(@h, i32 9)` -/

section stEnd
open Equiv Equiv.Corr Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
open Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs Equiv.Sim ITree
open Equiv.Whole.ExamplesRunCommon (vagg EOU_map_ret pos_eq_dec_self)
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
set_option linter.unusedSimpArgs false

theorem vEndsAt_tau {t : V.Tree} {s : FusedS} {v : dvalue} :
    VEndsAt (Tau t) s v ↔ VEndsAt t s v := by
  constructor
  · intro h; cases h with
    | ret h => rw [observe_Tau] at h; cases h
    | step h h' => rw [V.node_Tau] at h; cases h; exact h'
  · intro h; exact .step (V.node_Tau t) h

theorem vEndsAt_ret {r : FusedS × dvalue} {s : FusedS} {v : dvalue} :
    VEndsAt (Ret r : V.Tree) s v ↔ s = r.1 ∧ v = r.2 := by
  constructor
  · intro h; cases h with
    | ret h => rw [observe_Ret] at h; cases h; exact ⟨rfl, rfl⟩
    | step h _ => rw [V.node_Ret] at h; cases h
  · rintro ⟨rfl, rfl⟩; exact .ret (observe_Ret _)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Vellvm's `@st(@g, i32 9)` ends with `@g`'s byte 0 (address 32, allocation 4) an integer byte
whose only `ByteRel` image is `9` (the call run by `vstep`; `VEndsAt` is determined). -/
theorem st_g9_end {sV : FusedS} {v : dvalue} (h : VEndsAt (runVCall ptrP i32 "st" argsVg9) sV v) :
    ∃ mb, Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem
        (Vellvm.Semantics.Implementations.Memory.Memory_stack_memory
          (Vellvm.Semantics.Implementations.Memory.state_memory_stack sV.1)) (Z.ofInt 32) =
        some (mb, some (N.ofNat 4)) ∧
      ∀ (ι : PtrMap) (w : BitVec 8), Equiv.Bridge.ByteRel ι mb (.bits w 0) → w = 9#8 := by
  revert h
  unfold runVCall
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [ptrP] []))) = ptrV from lower_ptr,
    ptrV, vagg, EOU_map_ret, Vellvm.Semantics.DynamicValues.poison_of_dtyp,
    Vellvm.Semantics.Libraries._LIBRARIES, List.filter_cons, List.filter_nil,
    pos_eq_dec_self, ITree.fmap_eq, ITree.map_eq_bind, vEndsAt_tau, vEndsAt_ret]
  rintro ⟨rfl, -⟩
  refine ⟨_, rfl, ?_⟩
  intro ι w hb
  cases hb
  decide +kernel

open FnF4Examples.MutT in
set_option maxRecDepth 100000 in
/-- LLVM2Lean's `@st(@h, i32 9)` at `Orc.zero` ends with block 1 (`@g`) alive and its byte 0 still
`5` (kernel). -/
theorem st_h9_final : (stOf (LLVM2Lean.IR.Exec.run {} ptrM (LLVM2Lean.IR.Exec.callSetup ptrM 1 argsLh9)
    FVM.Orc.zero (fun _ _ _ => ()) 1000 ())).any (gByte 5#8 0#8) = true := by decide +kernel

end stEnd

/-- **Mutation (N4 (a), memory)**: Vellvm's `@st(@g, i32 9)` against LLVM2Lean's `@st(@h, i32 9)`.
Both return `i32 0`, but no extension of an entry map relates the final memories: the entry map
fixes `@g` at block 1, where Vellvm's final byte 0 is 9 and LLVM2Lean's is 5. -/
theorem not_mem_st_gh :
    ∀ (sV : FusedS) (v : dvalue) (l : List LLVM2Lean.IR.Event) (w : LLVM2Lean.IR.Val)
      (st : LLVM2Lean.IR.St),
      VEndsAt (runVCall ptrP i32 "st" argsVg9) sV v →
      LLVM2Lean.IR.runAt {} ptrM 1 argsLh9 FVM.Orc.zero = .ret l (.ok (.ret w), st) →
      ¬ ∃ μ0, EntryMap ptrP ptrM FVM.Orc.zero μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧
        MemRel μ sV.1 st.mem := by
  intro sV v l w st hV hL ⟨μ0, hE, μ, hle, hR⟩
  obtain ⟨mb, hrd, hmb⟩ := st_g9_end hV
  obtain ⟨k, hk, hal, hsz, hb⟩ := FnF4Examples.MutT.gByte_sound (FnF4Examples.MutT.st_of_run st_h9_final hL)
  have hg := hle.ι _ _ (entryMap_blocks hE).1
  obtain ⟨a0, b, base, k', e, hb', hk', -, -, hc, -⟩ :=
    hR.bytesV' _ _ _ hrd (Equiv.Bridge.VOnly.not_mapped hg)
  cases e; rw [hg] at hb'; cases hb'; rw [hk] at hk'; cases hk'
  have hoff : ((Z.ofInt 32).toInt - (Z.ofInt 32).toInt).toNat = 0 := by simp
  have := hc hal; rw [hoff, hb] at this; simp only [hsz, ↓reduceIte] at this
  rcases this with h1 | ⟨-, -, -, h1⟩
  · exact absurd (hmb _ _ h1) (by decide)
  · cases h1

end Equiv.Whole.FnF4PtrExamples
