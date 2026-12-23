import Equiv.Whole.ArgvStrOracle6Examples
import Equiv.Whole.ExamplesRunCommon
import Equiv.Whole.F6Mutations
import Equiv.Whole.RunHypF3Reach

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# `oracleOf6` at `ptr_callee_out.ll`

The `ptr_callee_out.ll` example (`ArgvStrOracle6Examples` has `argc_tail.ll`).
`oPR` is a concrete `Orc` with `oracleOf6 pcoP pcoM "todo"`'s real answers on the ticks LLVM2Lean's
run reads:
- `initAns6` at counters `0`–`7`: `@put` at 24, `@get` at 32, `@main` at 40 (Vellvm's
  `build_global_environment` slots, `pco_genv`), three label blocks answered `0`, and `argv`;
- `runAns6` from the entry at counters `8`–`9`: `@main`'s `%x = alloca i32, align 4` at 48 and
  `%slot = alloca ptr, align 8` at 56 (`runAns6_pco`). Vellvm's entry memory is `a4`, the three
  slots `[24, 48)`, and no varargs bytes (two arguments, so the varargs block is empty);
- `0` at every environment counter.

`oracleOf6_pco` proves that agreement through `F6.oracleOf6_entry` (at every `Entry6`), and
`pco_agree` restates it below `bnd 10 0`, in the form `reachL_of_agree` takes. The run at `oPR` is
closed in 40 steps and reads at most 10 internal answers and no environment answer (`pco_closed`,
`pco_start`, `pco_steps`, all by `decide +kernel`), so `pco_reach_mem` (every configuration reached
at `oracleOf6` is in that run, via `reachL_mem_of_agree`) and `pco_reach_of_oPR` (the converse)
transfer statements between `oPR` and the real witness oracle.

Rule 6: the instances are the run itself (19 reached configurations, through both calls). The
mutation `oP_ne_oracleOf6`: the stand-in `ArgvStrChainCallerExamples.oP` answers `0` at tick 0,
where `oracleOf6` answers 24, so `oP` is not the witness oracle on the run's ticks.

`pcoP` is a local copy of `ArgvStrSimTopPcoExamples.pcoP`. The two are bridged by `rfl` in
`ArgvStrOracle6ExamplesPcoBridge.lean`.
`pcoM` is `ArgvStrChainCallerExamples.pcoM` (`ArgvStrChainExamples.pcoM` is the same by `rfl`,
`pcoM_eq_caller`).
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.CFG
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.Traversal
open Vellvm.Syntax.ModuleRefs Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Pointer
open LLVM2Lean.IR (Module)
open FVM (Orc ChoiceKind)
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Ops.MainEntryF4 (TopRet allocBind)

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer
  ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void

namespace Equiv.Whole.ArgvStrEq.Oracle6Examples
open Equiv.Ops.MemInvInitF4 (VPre)
open Equiv.Whole.PtrOpI2PPairF6 (addrOfW)

def pcoP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast"
def pcoV : VProg := vellvm_prog% "docs/hypotheses/argc-drop-ltap/ptr_callee_out.ll.v.ast"

theorem inF6_pco : Equiv.Fragment.InF6 pcoP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_pco : lower pcoP = pcoV := by
  have h0 : rid_lookup (Name (string% "put")) (callee_attrs pcoP) = some ([], [[], []]) := rfl
  have h1 : rid_lookup (Name (string% "get")) (callee_attrs pcoP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "main")) (callee_attrs pcoP) = some ([], [[], []]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs pcoP = C at h0 h1 h2 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2
  simp [h0, h1, h2, pcoP, pcoV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata, ft_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs, Function.comp, rid_lookup, RM.find,
    List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil,
    List.filter_cons]

open Equiv.Whole.ArgvStrChainCallerExamples (pcoM)

theorem corrP_pco : CorrP pcoP pcoM :=
  ⟨lower_pco ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def ptrTP : dtyp := DTYPE_Base DTYPE_Pointer
def xPutP : raw_id := Name (string.ofString "put")
def xGetP : raw_id := Name (string.ofString "get")
def xMainP : raw_id := Name (string.ofString "main")
def dPutP : declaration dtyp := (pcoV.m_definitions[0]!).df_prototype
def dGetP : declaration dtyp := (pcoV.m_definitions[1]!).df_prototype
def dMainP : declaration dtyp := (pcoV.m_definitions[2]!).df_prototype

theorem eD_pco : pcoV.m_declarations ++ pcoV.m_definitions.map df_prototype = [dPutP, dGetP, dMainP] := by
  have h : pcoV.m_definitions.length = 3 := by decide +kernel
  unfold dPutP dGetP dMainP
  match e : pcoV.m_definitions, h with
  | [a, b, c], _ => rw [show pcoV.m_declarations = [] by decide +kernel]; rfl

theorem dPutP_name : dc_name dPutP = xPutP := by
  unfold dPutP xPutP pcoV; with_unfolding_all rfl
theorem dGetP_name : dc_name dGetP = xGetP := by
  unfold dGetP xGetP pcoV; with_unfolding_all rfl
theorem dMainP_name : dc_name dMainP = xMainP := by
  unfold xMainP; rw [Equiv.Sim.VMainF1.main_str]; unfold dMainP pcoV; rfl

def envP (s1 : FusedS) : FusedS :=
  allocBind (allocBind (allocBind s1 xPutP ptrTP) xGetP ptrTP) xMainP ptrTP

set_option maxRecDepth 100000 in
theorem genv_pco (s1 : FusedS) : TopRet (build_global_environment pcoV) s1 (envP s1) () := by
  unfold build_global_environment
  rw [eD_pco, show mcfg_block_addresses pcoV = [] by decide +kernel,
    show pcoV.m_globals = [] by decide +kernel]
  have hd : TopRet (allocate_declarations [dPutP, dGetP, dMainP]) s1 (envP s1) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have r1 := Equiv.Ops.MemInvInitF4Examples.decl_step dPutP s1 (by rw [dPutP_name]; decide +kernel)
    have r2 := Equiv.Ops.MemInvInitF4Examples.decl_step dGetP
      (allocBind s1 (dc_name dPutP) Equiv.Ops.MemInvInitF4Examples.ptrT)
      (by rw [dGetP_name]; decide +kernel)
    have r3 := Equiv.Ops.MemInvInitF4Examples.decl_step dMainP
      (allocBind (allocBind s1 (dc_name dPutP) Equiv.Ops.MemInvInitF4Examples.ptrT)
        (dc_name dGetP) Equiv.Ops.MemInvInitF4Examples.ptrT)
      (by rw [dMainP_name]; decide +kernel)
    rw [dPutP_name] at r1 r2 r3; rw [dGetP_name] at r2 r3; rw [dMainP_name] at r3
    exact TopRet.seq r1 (TopRet.seq r2 (TopRet.seq r3 (TopRet.ret () _)))
  generalize envP s1 = s2 at hd ⊢
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s2 s2 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have r1 : TopRet (allocate_globals []) s2 s2 () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  have r2 : TopRet (initialize_globals []) s2 s2 () := by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  exact TopRet.seq hd (TopRet.seq r0 (TopRet.seq r1 r2))

/-- The state `build_main_args` ends in (`main_args_a4`), with an empty environment. -/
def s1P : FusedS := (Equiv.Ops.MemInvVOnlyExamples.a4,
  ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame Maps.empty none none, []), Maps.empty))

def addrPP : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  s1P.1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrTP).preferred_alignment
def addrGP : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  (allocBind s1P xPutP ptrTP).1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrTP).preferred_alignment
def addrMP : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  (allocBind (allocBind s1P xPutP ptrTP) xGetP ptrTP).1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrTP).preferred_alignment
theorem addrPP_val : addrPP.toInt = 24 := by
  unfold addrPP s1P; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrGP_val : addrGP.toInt = 32 := by
  unfold addrGP allocBind s1P; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrMP_val : addrMP.toInt = 40 := by
  unfold addrMP allocBind s1P; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

/-- Every `VPre` state of `ptr_callee_out.ll` is `envP s1` for an `s1` with `a4`'s memory. -/
theorem vpre_pco (s0 : FusedS) (hV : VPre pcoV s0) :
    ∃ s1 : FusedS, s1.1 = s1P.1 ∧ s0 = envP s1 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', -, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det hr (genv_pco s1)
  exact ⟨s1, h4, rfl⟩

theorem pco_genv (s0 : FusedS) (hV : VPre pcoV s0) :
    (∃ i, Maps.lookup xPutP s0.2.2 = some (Equiv.Ops.vptr (addrPP, some [i]))) ∧
    (∃ i, Maps.lookup xGetP s0.2.2 = some (Equiv.Ops.vptr (addrGP, some [i]))) ∧
    (∃ i, Maps.lookup xMainP s0.2.2 = some (Equiv.Ops.vptr (addrMP, some [i]))) := by
  obtain ⟨s1, hs, rfl⟩ := vpre_pco s0 hV
  have e1 : (allocBind s1 xPutP ptrTP).1 = (allocBind s1P xPutP ptrTP).1 := by
    rw [Equiv.Ops.MemInvInitF4Examples.allocBind_fst s1, hs]; rfl
  have e2 : (allocBind (allocBind s1 xPutP ptrTP) xGetP ptrTP).1 =
      (allocBind (allocBind s1P xPutP ptrTP) xGetP ptrTP).1 := by
    rw [Equiv.Ops.MemInvInitF4Examples.allocBind_fst, e1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold envP
    rw [Equiv.Whole.PtrOpI2PPairF6.lk_ne _ _ _ _ (by decide +kernel),
      Equiv.Whole.PtrOpI2PPairF6.lk_ne _ _ _ _ (by decide +kernel),
      Equiv.Whole.PtrOpI2PPairF6.lk_self, hs]
    exact ⟨_, rfl⟩
  · unfold envP
    rw [Equiv.Whole.PtrOpI2PPairF6.lk_ne _ _ _ _ (by decide +kernel),
      Equiv.Whole.PtrOpI2PPairF6.lk_self, e1]
    exact ⟨_, rfl⟩
  · unfold envP
    rw [Equiv.Whole.PtrOpI2PPairF6.lk_self, e2]; exact ⟨_, rfl⟩

/-- `initAns6`'s `argv` answers on `pcoM` (`F6.initAns6`'s local `argv`). -/
def argvP : List Nat :=
  match (Equiv.Whole.mainIdx pcoM).bind (pcoM.funcs[·]?) with
  | some fn => if fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩ then [F6.argvLow, F6.argvLow + 2 ^ 33] else []
  | none => []

/-- `initAns6` on `pcoM`: `@put`, `@get`, `@main`, their label blocks, and `argv`'s two blocks. -/
theorem initAns6_pco (env : FusedS) :
    F6.initAns6 pcoM env = [addrOfW env "put", addrOfW env "get", addrOfW env "main", 0, 0, 0,
      F6.argvLow, F6.argvLow + 2 ^ 33] := by
  have hmap : ∀ {α : Type} (l : List α) (nm : α → String) (ns : List String), l.map nm = ns →
      l.map (fun g => addrOfW env (nm g)) = ns.map (addrOfW env) := by
    intro α l nm ns h; rw [← h, List.map_map]; rfl
  have hg := hmap _ _ _ (show pcoM.globals.toList.map (·.name) = [] by decide +kernel)
  have hf := hmap _ _ _ (show pcoM.funcs.toList.map (·.name) = ["put", "get", "main"] by decide +kernel)
  have hd := hmap _ _ _ (show pcoM.decls.toList.map (·.name) = [] by decide +kernel)
  have hc : pcoM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) = [0, 0, 0] := by
    decide +kernel
  have ha : argvP = [F6.argvLow, F6.argvLow + 2 ^ 33] := by decide +kernel
  show pcoM.globals.toList.map (fun g => addrOfW env g.name) ++
    pcoM.funcs.toList.map (fun f => addrOfW env f.name) ++
    pcoM.decls.toList.map (fun d => addrOfW env d.name) ++
    pcoM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) ++ argvP = _
  rw [hg, hf, hd, hc, ha]; rfl

theorem entry_pco : ∃ e, F6.Entry6 pcoP e := by
  obtain ⟨df, _, _, _, hmain, _, hn, _, _, _, _, _, _, _, hb, hcase⟩ :=
    Equiv.Whole.EntryF6.entry_shape_F6 pcoP pcoM inF6_pco corrP_pco
  obtain ⟨b0, hb0⟩ := hb
  refine Equiv.Whole.EntryF6.entry6_of_F6 inF6_pco (by decide +kernel) corrP_pco df b0 hmain hn hb0 ?_
  rcases hcase with h | h
  · exact .inl h.1
  · exact .inr h.1


/-! ## `@main`'s two `alloca` placements (`runAns6` from the entry) -/

open Vellvm.Semantics.Interfaces.Provenance
open Equiv.Whole.RunHypF3 (FTab VPos nextAddr declAlign)
open Equiv.Whole.RunHypF3Reach (xId i32 al4 al8)
open Equiv.Whole.F6 (VStep6 Rq6)

abbrev slotId : raw_id := Name (string% "slot")

def mainDfP : definition dtyp (cfg dtyp) := pcoV.m_definitions[2]!
def mainB0P : block dtyp := (blks (df_instrs mainDfP))[0]!

set_option maxRecDepth 10000 in
theorem main_facts : pcoV.m_definitions = [pcoV.m_definitions[0]!, pcoV.m_definitions[1]!, mainDfP] ∧
    RM.find (init (df_instrs mainDfP)) (ocfg_map (blks (df_instrs mainDfP))) = some mainB0P ∧
    (df_args mainDfP).length = 2 ∧
    ∃ md md2 c, mainB0P.blk_code =
      ((IId xId, INSTR_Alloca i32 [al4]), md) :: ((IId slotId, INSTR_Alloca ptrTP [al8]), md2) :: c :=
  ⟨by unfold mainDfP pcoV; rfl, rfl, by unfold mainDfP pcoV; rfl, _, _, _, rfl⟩

/-- Vellvm's memory state at `@main`'s entry of `ptr_callee_out.ll`, before the frame is pushed. -/
def S0P : state := (envP s1P).1
/-- After `@main`'s (empty) varargs `alloca`. -/
def σE : state := Equiv.Sim.VInstr.allocaSt
  (mkState (Equiv.Sim.VInstr.pushMS S0P.state_memory_stack) S0P.state_provenance)

theorem nextAddr_x : nextAddr σE (declAlign i32 [al4]).toNat = 48 := by
  unfold nextAddr σE S0P envP allocBind s1P
  simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem envP_fst {s1 : FusedS} (h : s1.1 = s1P.1) : (envP s1).1 = S0P := by
  have k : ∀ (s s' : FusedS) (x : raw_id) (dt : dtyp), s.1 = s'.1 → (allocBind s x dt).1 = (allocBind s' x dt).1 := by
    intro s s' x dt h; rw [Equiv.Ops.MemInvInitF4Examples.allocBind_fst s,
      Equiv.Ops.MemInvInitF4Examples.allocBind_fst s', h]
  exact k _ _ _ _ (k _ _ _ _ (k _ _ _ _ h))

/-- `@main`'s first `alloca` (`%x`) from Vellvm's entry memory `σE`. -/
def σX : state := Equiv.Bridge.VState.allocStack
  { state_memory_stack := σE.state_memory_stack, state_provenance := next_provenance σE.state_provenance }
  (next_provenance σE.state_provenance)
  (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment σE.state_memory_stack.Memory_stack_memory 4)
  (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32)))

theorem nextAddr_slot : nextAddr σX (declAlign ptrTP [al8]).toNat = 56 := by
  unfold nextAddr σX σE S0P envP allocBind s1P
  simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

set_option maxRecDepth 10000 in
/-- **`@main`'s two `alloca` placements at every entry of `ptr_callee_out.ll`**: the first two
answers of `runAns6` from the entry are `48` (`%x`) and `56` (`%slot`). -/
theorem runAns6_pco {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : F6.Entry6 pcoP e) :
    F6.runAns6 (VStep6 (lower pcoP) e.1) Rq6 e.2.2.2.2 0 = 48 ∧
      F6.runAns6 (VStep6 (lower pcoP) e.1) Rq6 e.2.2.2.2 1 = 56 := by
  obtain ⟨F, fv, a, s0, x0⟩ := e
  obtain ⟨-, hVE, -, -, -, hP4⟩ := he
  simp only at hVE hP4 ⊢
  obtain ⟨hV, -, -, ha⟩ := hP4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, hx⟩ := hVE
  obtain ⟨hdfs, hfind, hlen, md, md2, c, hcode⟩ := main_facts
  rw [lower_pco, hdfs] at hdm
  rw [lower_pco] at hV
  have hdf : df = mainDfP := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl | rfl
    · exfalso; have h := hn; change dc_name dPutP = _ at h; rw [dPutP_name] at h
      unfold xPutP at h; injection h with h; exact absurd h (by decide +kernel)
    · exfalso; have h := hn; change dc_name dGetP = _ at h; rw [dGetP_name] at h
      unfold xGetP at h; injection h with h; exact absurd h (by decide +kernel)
    · rfl
  subst hdf
  rw [hfind] at hb; cases hb
  subst ha
  rw [Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by simp [Equiv.Sim.VInstr.mainArgs, hlen])] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hA.symm.trans (Equiv.Sim.VInstr.alloca_ok _))
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hS.symm.trans (Equiv.Sim.VInstr.store_ok _ _))
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨s1, hs1, rfl⟩ := vpre_pco s0 hV
  have hσ : Equiv.Sim.VInstr.allocaSt (mkState (Equiv.Sim.VInstr.pushMS (envP s1).1.state_memory_stack)
      (envP s1).1.state_provenance) = σE := by unfold σE; rw [envP_fst hs1]
  have hst : x0.st.1 = σE := by rw [hx]; exact hσ
  have hc0 : x0.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) ::
      ((IId slotId, INSTR_Alloca ptrTP [al8]), md2) :: c := by rw [hx]; exact hcode
  have hAl := Equiv.Whole.RunHypF3Reach.alloca_al i32 4 x0.st.1 rfl
  have h1 := Equiv.Whole.F6Mutations.vstep6_instr (q := lower pcoP) (F := F) x0.top _ _ x0.callers x0.st _
    x0.log _ hc0 rfl (Equiv.Whole.RunHypF3Reach.alloca_step F xId i32 [al4] md x0.top.va
      rfl x0.st _ _ hAl) ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  obtain ⟨y1, h1, hc1, hst1⟩ : ∃ y1, VStep6 (lower pcoP) F x0 y1 ∧
      y1.top.code = ((IId slotId, INSTR_Alloca ptrTP [al8]), md2) :: c ∧ y1.st.1 = σX :=
    ⟨_, h1, rfl, by show Equiv.Bridge.VState.allocStack _ _ _ _ = σX; rw [hst]; rfl⟩
  have hAl2 := Equiv.Whole.RunHypF3Reach.alloca_al ptrTP 8 y1.st.1 rfl
  have h2 := Equiv.Whole.F6Mutations.vstep6_instr (q := lower pcoP) (F := F) y1.top _ _ y1.callers y1.st _
    y1.log _ hc1 rfl (Equiv.Whole.RunHypF3Reach.alloca_step F slotId ptrTP [al8] md2 y1.top.va
      rfl y1.st _ _ hAl2) ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  have hq0 : Rq6 x0 = [.place 48] := by
    unfold Rq6; rw [hc0]; dsimp only; rw [hst, nextAddr_x]; rfl
  have hq1 : Rq6 y1 = [.place 56] := by
    unfold Rq6; rw [hc1]; dsimp only; rw [hst1, nextAddr_slot]; rfl
  have hr : F6.ReadsTo6 (VStep6 (lower pcoP) F) Rq6 x0 (Rq6 x0 ++ (Rq6 y1 ++ [])) _ :=
    .step h1 (.step h2 (.refl _))
  rw [hq0, hq1] at hr
  have hD := F6.readsDet6_VStep6 inF6_pco (F := F) Rq6 x0
  exact ⟨F6.runAns6_eq hD hr 0 (by simp), F6.runAns6_eq hD hr 1 (by simp)⟩

/-- **`oracleOf6`'s answers on `ptr_callee_out.ll`**, as far as its run reads them: `initAns6`
(`@put` at 24, `@get` at 32, `@main` at 40, three label blocks, `argv`) at counters `0`–`7`,
`@main`'s two `alloca`s (`%x` at 48, `%slot` at 56) at `8`–`9`, and every environment answer. -/
def oPR : Orc :=
  ⟨fun n => [24, 32, 40, 0, 0, 0, F6.argvLow, F6.argvLow + 2 ^ 33, 48, 56].getD n 0, fun _ => 0⟩

theorem oracleOf6_pco (kd : ChoiceKind) (n : Nat) (hn : kd = .int → n < 10) :
    (F6.oracleOf6 pcoP pcoM "todo").get kd n = oPR.get kd n := by
  obtain ⟨e, he, hint, henv⟩ := Equiv.Whole.F6.oracleOf6_entry (p := pcoP) pcoM "todo" entry_pco
  cases kd
  · have hV : VPre pcoV e.2.2.2.1 := lower_pco ▸ he.2.2.2.2.2.1
    obtain ⟨⟨iP, hP⟩, ⟨iG, hG⟩, ⟨iM, hM⟩⟩ := pco_genv _ hV
    have aP : addrOfW e.2.2.2.1 "put" = 24 := by
      unfold addrOfW; erw [hP]; show addrPP.toInt.toNat = 24; rw [addrPP_val]; rfl
    have aG : addrOfW e.2.2.2.1 "get" = 32 := by
      unfold addrOfW; erw [hG]; show addrGP.toInt.toNat = 32; rw [addrGP_val]; rfl
    have aM : addrOfW e.2.2.2.1 "main" = 40 := by
      unfold addrOfW; erw [hM]; show addrMP.toInt.toNat = 40; rw [addrMP_val]; rfl
    have hn' := hn rfl
    obtain ⟨r0, r1⟩ := runAns6_pco he
    simp only [Orc.get_int]
    rw [hint, initAns6_pco, aP, aG, aM]
    simp only [List.length_cons, List.length_nil]
    by_cases h8 : n < 8
    · simp only [h8, ↓reduceIte]
      match n, h8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    · simp only [h8, ↓reduceIte]
      match n, h8, hn' with
      | 8, _, _ => exact r0
      | 9, _, _ => exact r1
  · simp only [Orc.get_env]; rw [henv]; rfl

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (closedB)
open Equiv.Whole.ArgvStrChainCallerExamples (runG)

theorem pco_closed : closedB pcoM oPR (runG pcoM 2 "todo" oPR 40) = true := by decide +kernel
theorem pco_start : startLeB pcoM 2 "todo" oPR 10 0 = true := by decide +kernel
theorem pco_steps : (runG pcoM 2 "todo" oPR 40).all (stepLeB pcoM oPR 10 0) = true := by decide +kernel

/-- **`oPR` is `oracleOf6 pcoP pcoM "todo"` below the run's bounds** (`10` internal reads, no
environment read). -/
theorem pco_agree : ∀ kd n, n < bnd 10 0 kd →
    oPR.get kd n = (F6.oracleOf6 pcoP pcoM "todo").get kd n := by
  intro kd n hn
  refine (oracleOf6_pco kd n fun h => ?_).symm
  subst h; exact hn

/-- **`ptr_callee_out.ll` at `oracleOf6`**: every configuration LLVM2Lean's run reaches at the real
witness oracle is in the closed run at `oPR` (40 steps of fuel). -/
theorem pco_reach_mem :
    ∀ y, ReachL pcoM 2 (argcArgsL "todo") (F6.oracleOf6 pcoP pcoM "todo") y →
      y ∈ runG pcoM 2 "todo" oPR 40 :=
  reachL_mem_of_agree pco_closed pco_start pco_steps pco_agree

/-- The converse direction: a configuration reached at `oPR` is reached at `oracleOf6`. -/
theorem pco_reach_of_oPR {y : MCfg} (h : ReachL pcoM 2 (argcArgsL "todo") oPR y) :
    ReachL pcoM 2 (argcArgsL "todo") (F6.oracleOf6 pcoP pcoM "todo") y := by
  have hm := Equiv.Whole.ArgvStrChainCallerExamples.reachG_mem pco_closed y h
  have hle : (runG pcoM 2 "todo" oPR 40).all (fun x => ticksLeB 10 0 x.2) = true := by decide +kernel
  have hy := ticksLe_of (List.all_eq_true.mp hle y hm)
  exact reachL_of_agree h fun kd n hn => pco_agree kd n (Nat.lt_of_lt_of_le hn (hy kd))

/-- **Mutation**: `ArgvStrChainCallerExamples.oP` (`oracleOf6`'s shape, `0` for the function
addresses, `2^20` for the `alloca`s) is not `oracleOf6 pcoP pcoM "todo"` on the run's ticks: it
answers `0` at tick 0, where `oracleOf6` answers `@put`'s address `24`. -/
theorem oP_ne_oracleOf6 :
    Equiv.Whole.ArgvStrChainCallerExamples.oP.get .int 0 ≠ (F6.oracleOf6 pcoP pcoM "todo").get .int 0 := by
  rw [oracleOf6_pco .int 0 (fun _ => by decide)]; decide

end Equiv.Whole.ArgvStrEq.Oracle6Examples
