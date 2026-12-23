import Equiv.Whole.ArgvStrChainPinDeclMallocRunExamples
import Equiv.Whole.ArgvStrOracle6Examples
import Equiv.Whole.FreeF4Run
import Equiv.Whole.F6Mutations
import Equiv.Whole.ExamplesRunCommon

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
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

/-!
# `mf_malloc_pin` at `oracleOf6`

`mf_malloc_pin` (ArgvStrChainPinDeclMallocRunExamples, rule 6 of `MallocRunPin`) is stated at the
stand-in oracle `ChainPinDeclExamples.oP`. `MallocRunPin` is stated at `oracleOf6 p m "todo"`. This
file moves the instance to the real oracle `oracleOf6 mfP mfM "todo"` of the fixture
`argc_malloc_free.ll` (`inF6_mfP`), by the route of `Oracle6Examples` (ptr_callee_out.ll, pco):

* **Vellvm's entry** (`entry_mf`, `vpre_mf`, `mf_genv`, `initAns6_mf`): `@main` is at `24`, the
  declarations `malloc`/`free` have no address, then the three labels and `argv` (`argvLow`,
  `argvLow + 2^33`), so `initAns6` is `[24, 0, 0, 0, argvLow, argvLow + 2^33]`.
* **`runAns6_mf`**: `@main`'s first two `Rq6` requests, at counters `6`, `7`: the `malloc`
  call's `.base .free` (answer `0`) and its `.place 32` (Vellvm's `malloc` places the 16 bytes at
  `32`, `mallocA_val`).
* **`oracleOf6_mf`**: so `oracleOf6 mfP mfM "todo"` is `oPR = [24,0,0,0,argvLow,argvLow+2^33,0,32]`
  on the `int` counters below `8`, and on every environment counter.
* **`mallocPin_inst_agree`**: the kernel check `mallocPinB m o n k` at `o` gives `MallocPinInst m o'`
  at every `o'` agreeing with `o` below the reached return's counters. Each run in `MallocPinInst`
  (`beginCall`, `retAttrs`, `envStep`, `resumeI`) reads its oracles at its counters (`TickRead`), and
  `reachL_of_agree` moves the two `ReachL` facts.
* **`mf_malloc_pin_o6`**: `MallocPinInst mfM (oracleOf6 mfP mfM "todo")`, from `mallocPinB mfM oPR 1 4`
  (kernel) and the counter bound `8, 0` at step 4. `mf_malloc_pin_concl_o6` is `MallocRunPin`'s
  conclusion in its own form at the reached call, at the real oracle.
* `mf_closed`/`mf_start`/`mf_steps` are the closed-run checks that `reachL_mem_of_agree` takes; they
  pin the run's counters below `8, 0` over 40 steps.

**Mutation** (`oP_ne_oracleOf6_mf`): the stand-in `oP` answers `0` at tick `0`, where `oracleOf6`
answers `@main`'s address `24`. So `mf_malloc_pin` at `oP` is not itself an instance at the real
oracle, and the transfer is needed. **Mutation** (`mf_pinB_null`): at `oPRN`, `oPR` with the answer `1`
at the malloc's tick `6`, the kernel check `mallocPinB mfM oPRN 1 4` fails, so the instance depends on
that answer.

The Vellvm side of `MallocRunPin`'s setting (`ChainCtx`, `MidF6R`) is still outside the instance, as in
ArgvStrChainPinDeclMallocRunExamples.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.MallocRunO6
open Equiv.Whole.ArgvStrEq.ChainPinDeclExamples (mfM mfP inF6_mfP)

def mfV : VProg := vellvm_prog% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll.v.ast"

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_mf : lower mfP = mfV := by
  have h0 : rid_lookup (Name (string% "main")) (callee_attrs mfP) = some ([], [[], []]) := rfl
  have h1 : rid_lookup (Name (string% "malloc")) (callee_attrs mfP) = some ([], [[]]) := rfl
  have h2 : rid_lookup (Name (string% "free")) (callee_attrs mfP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs mfP = C at h0 h1 h2 ⊢
  simp only [rid_lookup, RM.find] at h0 h1 h2
  simp [h0, h1, h2, mfP, mfV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs, resolve_definition, expand_declaration, resolve_block, expand_fn_attrs,
    resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata, ft_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs, Function.comp, rid_lookup, RM.find,
    List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil,
    List.filter_cons]

theorem corrP_mf : CorrP mfP mfM :=
  ⟨lower_mf ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

def ptrTM : dtyp := DTYPE_Base DTYPE_Pointer
def xMainM : raw_id := Name (string.ofString "main")
def dMalM : declaration dtyp := mfV.m_declarations[0]!
def dFreeM : declaration dtyp := mfV.m_declarations[1]!
def mainDfM : definition dtyp (cfg dtyp) := mfV.m_definitions[0]!
def dMainM : declaration dtyp := mainDfM.df_prototype

theorem eD_mf : mfV.m_declarations ++ mfV.m_definitions.map df_prototype = [dMalM, dFreeM, dMainM] := by
  have h1 : mfV.m_declarations.length = 2 := by decide +kernel
  have h2 : mfV.m_definitions.length = 1 := by decide +kernel
  unfold dMalM dFreeM dMainM mainDfM
  match e1 : mfV.m_declarations, h1, e2 : mfV.m_definitions, h2 with
  | [a, b], _, [c], _ => rfl

theorem dMalM_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name dMalM) = true := by
  unfold dMalM; decide +kernel
theorem dFreeM_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name dFreeM) = true := by
  unfold dFreeM; decide +kernel
theorem dMainM_name : dc_name dMainM = xMainM := by
  unfold xMainM; rw [Equiv.Sim.VMainF1.main_str]; unfold dMainM mainDfM mfV; rfl

def envM (s1 : FusedS) : FusedS := allocBind s1 xMainM ptrTM

set_option maxRecDepth 100000 in
theorem genv_mf (s1 : FusedS) : TopRet (build_global_environment mfV) s1 (envM s1) () := by
  unfold build_global_environment
  rw [eD_mf, show mcfg_block_addresses mfV = [] by decide +kernel,
    show mfV.m_globals = [] by decide +kernel]
  have hd : TopRet (allocate_declarations [dMalM, dFreeM, dMainM]) s1 (envM s1) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have r1 : TopRet (allocate_declaration dMalM) s1 s1 () := by
      unfold allocate_declaration; simp only [dMalM_intr, ite_true]; exact TopRet.ret () s1
    have r2 : TopRet (allocate_declaration dFreeM) s1 s1 () := by
      unfold allocate_declaration; simp only [dFreeM_intr, ite_true]; exact TopRet.ret () s1
    have r3 := Equiv.Ops.MemInvInitF4Examples.decl_step dMainM s1 (by rw [dMainM_name]; decide +kernel)
    rw [dMainM_name] at r3
    exact TopRet.seq r1 (TopRet.seq r2 (TopRet.seq r3 (TopRet.ret () _)))
  generalize envM s1 = s2 at hd ⊢
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s2 s2 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have r1 : TopRet (allocate_globals []) s2 s2 () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  have r2 : TopRet (initialize_globals []) s2 s2 () := by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  exact TopRet.seq hd (TopRet.seq r0 (TopRet.seq r1 r2))


open Equiv.Ops.MemInvInitF4 (VPre)
open Equiv.Whole.PtrOpI2PPairF6 (addrOfW)

/-- The state `build_main_args` ends in (`main_args_a4`), with an empty environment. -/
def s1M : FusedS := (Equiv.Ops.MemInvVOnlyExamples.a4,
  ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame Maps.empty none none, []), Maps.empty))

def addrMM : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  s1M.1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrTM).preferred_alignment
theorem addrMM_val : addrMM.toInt = 24 := by
  unfold addrMM s1M; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

/-- Every `VPre` state of `argc_malloc_free.ll` is `envM s1` for an `s1` with `a4`'s memory and no
global binding. -/
theorem vpre_mf (s0 : FusedS) (hV : VPre mfV s0) :
    ∃ s1 : FusedS, s1.1 = s1M.1 ∧ (∀ x, Maps.lookup x s1.2.2 = none) ∧ s0 = envM s1 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det hr (genv_mf s1)
  exact ⟨s1, h4, fun x => hA.2.2.2.1 x (by simp), rfl⟩

theorem mf_genv (s0 : FusedS) (hV : VPre mfV s0) :
    (∃ i, Maps.lookup xMainM s0.2.2 = some (Equiv.Ops.vptr (addrMM, some [i]))) ∧
    Maps.lookup (Name (string.ofString "malloc")) s0.2.2 = none ∧
    Maps.lookup (Name (string.ofString "free")) s0.2.2 = none := by
  obtain ⟨s1, hs, hn, rfl⟩ := vpre_mf s0 hV
  refine ⟨?_, ?_, ?_⟩
  · unfold envM; rw [Equiv.Whole.PtrOpI2PPairF6.lk_self, hs]; exact ⟨_, rfl⟩
  · unfold envM; rw [Equiv.Whole.PtrOpI2PPairF6.lk_ne _ _ _ _ (by decide +kernel)]; exact hn _
  · unfold envM; rw [Equiv.Whole.PtrOpI2PPairF6.lk_ne _ _ _ _ (by decide +kernel)]; exact hn _

/-- `initAns6`'s `argv` answers on `mfM`. -/
def argvM : List Nat :=
  match (Equiv.Whole.mainIdx mfM).bind (mfM.funcs[·]?) with
  | some fn => if fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩ then [F6.argvLow, F6.argvLow + 2 ^ 33] else []
  | none => []

/-- `initAns6` on `mfM`: `@main`, `@malloc`, `@free`, `@main`'s label block, and `argv`. -/
theorem initAns6_mf (env : FusedS) :
    F6.initAns6 mfM env = [addrOfW env "main", addrOfW env "malloc", addrOfW env "free", 0,
      F6.argvLow, F6.argvLow + 2 ^ 33] := by
  have hmap : ∀ {α : Type} (l : List α) (nm : α → String) (ns : List String), l.map nm = ns →
      l.map (fun g => addrOfW env (nm g)) = ns.map (addrOfW env) := by
    intro α l nm ns h; rw [← h, List.map_map]; rfl
  have hg := hmap _ _ _ (show mfM.globals.toList.map (·.name) = [] by decide +kernel)
  have hf := hmap _ _ _ (show mfM.funcs.toList.map (·.name) = ["main"] by decide +kernel)
  have hd := hmap _ _ _ (show mfM.decls.toList.map (·.name) = ["malloc", "free"] by decide +kernel)
  have hc : mfM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) = [0] := by
    decide +kernel
  have ha : argvM = [F6.argvLow, F6.argvLow + 2 ^ 33] := by decide +kernel
  show mfM.globals.toList.map (fun g => addrOfW env g.name) ++
    mfM.funcs.toList.map (fun f => addrOfW env f.name) ++
    mfM.decls.toList.map (fun d => addrOfW env d.name) ++
    mfM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) ++ argvM = _
  rw [hg, hf, hd, hc, ha]; rfl

theorem entry_mf : ∃ e, F6.Entry6 mfP e := by
  obtain ⟨df, _, _, _, hmain, _, hn, _, _, _, _, _, _, _, hb, hcase⟩ :=
    Equiv.Whole.EntryF6.entry_shape_F6 mfP mfM inF6_mfP corrP_mf
  obtain ⟨b0, hb0⟩ := hb
  refine Equiv.Whole.EntryF6.entry6_of_F6 inF6_mfP (by decide +kernel) corrP_mf df b0 hmain hn hb0 ?_
  rcases hcase with h | h
  · exact .inl h.1
  · exact .inr h.1

/-! ## `@main`'s `malloc` placement (`runAns6` from the entry) -/

open Vellvm.Semantics.Interfaces.Provenance
open Equiv.Whole.RunHypF3 (FTab VPos nextAddr declAlign)
open Equiv.Whole.F6 (VStep6 Rq6)
open Equiv.Whole.FreeF4Examples (mallocI pId)

def mainB0M : block dtyp := (blks (df_instrs mainDfM))[0]!

set_option maxRecDepth 10000 in
theorem main_facts_mf : mfV.m_definitions = [mainDfM] ∧
    RM.find (init (df_instrs mainDfM)) (ocfg_map (blks (df_instrs mainDfM))) = some mainB0M ∧
    (df_args mainDfM).length = 2 ∧
    ∃ md c, mainB0M.blk_code = mallocI pId md :: c ∧ metadata_range md = none :=
  ⟨by unfold mainDfM mfV; rfl, rfl, by unfold mainDfM mfV; rfl, _, _, rfl, by with_unfolding_all rfl⟩

/-- Vellvm's memory state at `@main`'s entry, before the frame is pushed. -/
def S0M : state := (envM s1M).1
/-- After `@main`'s (empty) varargs `alloca`. -/
def σEM : state := Equiv.Sim.VInstr.allocaSt
  (mkState (Equiv.Sim.VInstr.pushMS S0M.state_memory_stack) S0M.state_provenance)

/-- The address Vellvm's `malloc(16)` places the block at, from `@main`'s entry. -/
def mallocA : Int := nextAddr σEM GlueF4.mallocAlign.toNat

theorem mallocA_val : mallocA = 32 := by
  unfold mallocA nextAddr σEM S0M envM allocBind s1M
  simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem envM_fst {s1 : FusedS} (h : s1.1 = s1M.1) : (envM s1).1 = S0M := by
  unfold S0M envM
  rw [Equiv.Ops.MemInvInitF4Examples.allocBind_fst s1, Equiv.Ops.MemInvInitF4Examples.allocBind_fst s1M, h]

set_option maxRecDepth 10000 in
/-- **`@main`'s `malloc` reads at every entry of `argc_malloc_free.ll`**: the first two answers of
`runAns6` from the entry are `allocSucceeds`' `0` and the placement `32`. -/
theorem runAns6_mf {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : F6.Entry6 mfP e) :
    F6.runAns6 (VStep6 (lower mfP) e.1) Rq6 e.2.2.2.2 0 = 0 ∧
      F6.runAns6 (VStep6 (lower mfP) e.1) Rq6 e.2.2.2.2 1 = 32 := by
  obtain ⟨F, fv, a, s0, x0⟩ := e
  obtain ⟨-, hVE, -, -, -, hP4⟩ := he
  simp only at hVE hP4 ⊢
  obtain ⟨hV, -, -, ha⟩ := hP4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, hx⟩ := hVE
  obtain ⟨hdfs, hfind, hlen, md, c, hcode, hmd⟩ := main_facts_mf
  rw [lower_mf, hdfs] at hdm
  rw [lower_mf] at hV
  simp only [List.mem_singleton] at hdm
  subst hdm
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
  obtain ⟨s1, hs1, -, rfl⟩ := vpre_mf s0 hV
  have hσ : Equiv.Sim.VInstr.allocaSt (mkState (Equiv.Sim.VInstr.pushMS (envM s1).1.state_memory_stack)
      (envM s1).1.state_provenance) = σEM := by unfold σEM; rw [envM_fst hs1]
  have hst : x0.st.1 = σEM := by rw [hx]; exact hσ
  have hc0 : x0.top.code = mallocI pId md :: c := by rw [hx]; exact hcode
  have h1 : VStep6 (lower mfP) F x0 _ :=
    ⟨.inr ⟨GlueF4.LibCallStep.intr x0.top _ _ x0.callers x0.st _ x0.log _ (string% "malloc") hc0 rfl
      (Equiv.Whole.FreeF4Examples.malloc_step F pId md hmd x0.top.va x0.st)
      (Equiv.Whole.FreeF4Examples.logAfter_malloc F pId md x0.st _ x0.log _ _
        (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
      GlueF4.LibHeadOK.of_intr hc0 rfl⟩, rfl⟩
  have hq0 : Rq6 x0 = [.base .free, .place 32] := by
    have hM : GlueF4.isMallocExp Equiv.Whole.FreeF4Examples.mallocE = true := by decide +kernel
    have hhm : (GlueF4.headMalloc x0).isSome = true := by
      unfold GlueF4.headMalloc; rw [hc0]; dsimp only; rw [hM]; rfl
    unfold Rq6; rw [hc0]; dsimp only
    simp only [hhm, ↓reduceIte]
    rw [hst, show nextAddr σEM GlueF4.mallocAlign.toNat = 32 from mallocA_val]
    rfl
  have hr : F6.ReadsTo6 (VStep6 (lower mfP) F) Rq6 x0 (Rq6 x0 ++ []) _ := .step h1 (.refl _)
  rw [hq0] at hr
  have hD := F6.readsDet6_VStep6 inF6_mfP (F := F) Rq6 x0
  exact ⟨F6.runAns6_eq hD hr 0 (by simp), F6.runAns6_eq hD hr 1 (by simp)⟩

/-- **`oracleOf6`'s answers on `argc_malloc_free.ll`**, as far as its run reads them: `initAns6`
(`@main` at 24, the intrinsics `@malloc` and `@free` answered `0` (no slot), `@main`'s label block,
`argv`) at counters `0`–`5`, `@main`'s `malloc(16)` (`allocSucceeds` `0`, placement `32`) at `6`–`7`,
and every environment answer. -/
def oPR : Orc :=
  ⟨fun n => [24, 0, 0, 0, F6.argvLow, F6.argvLow + 2 ^ 33, 0, 32].getD n 0, fun _ => 0⟩

theorem oracleOf6_mf (kd : ChoiceKind) (n : Nat) (hn : kd = .int → n < 8) :
    (F6.oracleOf6 mfP mfM "todo").get kd n = oPR.get kd n := by
  obtain ⟨e, he, hint, henv⟩ := Equiv.Whole.F6.oracleOf6_entry (p := mfP) mfM "todo" entry_mf
  cases kd
  · have hV : VPre mfV e.2.2.2.1 := lower_mf ▸ he.2.2.2.2.2.1
    obtain ⟨⟨iM, hM⟩, hMal, hFree⟩ := mf_genv _ hV
    have aM : addrOfW e.2.2.2.1 "main" = 24 := by
      unfold addrOfW; erw [hM]; show addrMM.toInt.toNat = 24; rw [addrMM_val]; rfl
    have aMal : addrOfW e.2.2.2.1 "malloc" = 0 := by unfold addrOfW; erw [hMal]
    have aFree : addrOfW e.2.2.2.1 "free" = 0 := by unfold addrOfW; erw [hFree]
    have hn' := hn rfl
    obtain ⟨r0, r1⟩ := runAns6_mf he
    simp only [Orc.get_int]
    rw [hint, initAns6_mf, aM, aMal, aFree]
    simp only [List.length_cons, List.length_nil]
    by_cases h6 : n < 6
    · simp only [h6, ↓reduceIte]
      match n, h6 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
    · simp only [h6, ↓reduceIte]
      match n, h6, hn' with
      | 6, _, _ => exact r0
      | 7, _, _ => exact r1
  · simp only [Orc.get_env]; rw [henv]; rfl

end Equiv.Whole.ArgvStrEq.MallocRunO6

namespace Equiv.Whole.ArgvStrEq.MallocRunO6
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrEq.ChainPinDeclExamples
open Equiv.Whole.ArgvStrEq.MallocRunExamples (MallocPinInst mallocPinB)
open Equiv.Whole.ArgvStrEq.Oracle6Examples (reachL_of_agree)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- A run that reads its oracles at its counters gives the same result at an oracle that agrees
below its final counters. -/
theorem run_agree {α : Type} {x : M α} {s s₁ : St} {o o' : Orc} {l : List Event} {r : Except Outcome α}
    (hT : TickReadAt x s) (h : x.run o s = .ret l (r, s₁))
    (hag : ∀ kd n, n < (HasTicks.ticks s₁).get kd → o.get kd n = o'.get kd n) :
    x.run o' s = .ret l (r, s₁) :=
  (hT o l r s₁ h).2 o' fun kd n _ hn => hag kd n hn

open Equiv.Whole.ArgvStrEq.Oracle6Examples (bnd ticksLeB ticksLe_of)

/-- **`mallocPinB` at `o` gives `MallocPinInst` at every `o'` that agrees with `o` below bounds
`ni`, `ne` covering the reached return's counters**: each run in `MallocPinInst` reads its oracles at
its counters (`beginCall_tickRead`, `CallTarget.retAttrs_tickRead`, `envStep_tickRead`, `resumeI`),
and ends at the call's state `s` or the return's state `s'`, whose counters are below `s'`'s. -/
theorem mallocPin_inst_agree {m : Module} {o o' : Orc} {n k ni ne : Nat} (h : mallocPinB m o n k = true)
    (hle : (at? m "todo" o k).all (fun y => ticksLeB ni ne y.2) = true)
    (hag : ∀ kd j, j < bnd ni ne kd → o.get kd j = o'.get kd j) :
    MallocPinInst m o' := by
  unfold mallocPinB at h
  split at h
  · rename_i fr st s r st2 s2 hat hat2
    rw [hat2] at hle
    have hb2 := ticksLe_of (by simpa using hle)
    have hag2 : ∀ kd j, j < (HasTicks.ticks s2).get kd → o.get kd j = o'.get kd j :=
      fun kd j hj => hag kd j (Nat.lt_of_lt_of_le hj (hb2 kd))
    split at h
    · rename_i c' fn hhd hfn
      split at h
      · rename_i d hcal
        split at h
        · rename_i c s'' hbc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨hst, hs'⟩, hcd⟩, htl⟩, h⟩ := h
          subst hs' hst
          split at h
          · rename_i cra s5 hra
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hs5, h⟩ := h
            subst hs5
            split at h
            · rename_i l c2 fc st3 s3 hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h⟩ := h
              subst h1 h2 h3 h8
              split at h
              · rename_i dc hdc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                obtain ⟨hb, h⟩ := h
                split at h
                · rename_i es w s4 hs
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
                  obtain ⟨⟨⟨⟨⟨hes, hr⟩, hs4⟩, hpb⟩, hw⟩, h⟩ := h
                  subst hes hr hs4
                  split at h
                  · rename_i w2 s6 hres
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                    obtain ⟨hw2, hs6⟩ := h
                    subst hw2 hs6
                    letI : Who := Who.main
                    -- the call's state `s3` has counters below the return's `s2`
                    have hTe := envStep_tickRead (H := Mem) (w := Who.main) {} m (envFr d dc c2) s3
                    have hmono := (hTe o _ _ _ hs).1
                    have hag3 : ∀ kd j, j < (HasTicks.ticks s3).get kd → o.get kd j = o'.get kd j :=
                      fun kd j hj => hag2 kd j (Nat.lt_of_lt_of_le hj (hmono kd))
                    have hbc' := run_agree (beginCall_tickRead (H := Mem) (w := Who.main) {} m fn fr.env c' s3) hbc hag3
                    have hra' := run_agree (CallTarget.retAttrs_tickRead (H := Mem) m c2 s3) hra hag3
                    have hs' := run_agree hTe hs hag2
                    have hres' := run_agree (by unfold resumeI; tick_read) hres hag2
                    have hhd' : headInst m fc = some (.call c') := (headInst_congr h4 h5 h6).trans hhd
                    have hcall := call_of_envFr hcd hdc hs'
                    have hR1 : ReachL m 0 (argcArgsL "todo") o (.call c2 (.fn fc :: rootStack), s3) :=
                      .step (reach_at hat) hm
                    refine ⟨fc, c2, c', d, dc, fn, s3, _, w2, reachL_of_agree hR1 hag3,
                      reachL_of_agree (reach_at hat2) hag2, hcd, hdc, hb, h4 ▸ hfn, hhd', hcal,
                      h7 ▸ hbc', hcall, plainVS_of_plainB hpb, ?_, hw⟩
                    intro kk
                    have e := Equiv.Sim.L.run_blockStep_call (cfg := {}) (m := m)
                      (call := Module.call {} m) (f := fc.fn) (lb := fc.blk) (k := kk) hbc' htl hra'
                      hcall hres'
                    rw [h7]
                    simpa using e
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

open Equiv.Whole.ArgvStrEq.LockEx (closedB)
open Equiv.Whole.ArgvStrChainCallerExamples (runG)
open Equiv.Whole.ArgvStrEq.Oracle6Examples (startLeB stepLeB reachL_mem_of_agree)
open Equiv.Whole.ArgvStrEq.ChainPinDeclExamples (mfM mfP)

theorem mf_closed : closedB mfM oPR (runG mfM 0 "todo" oPR 40) = true := by decide +kernel
theorem mf_start : startLeB mfM 0 "todo" oPR 8 0 = true := by decide +kernel
theorem mf_steps : (runG mfM 0 "todo" oPR 40).all (stepLeB mfM oPR 8 0) = true := by decide +kernel

theorem mf_agree : ∀ kd n, n < bnd 8 0 kd →
    oPR.get kd n = (F6.oracleOf6 mfP mfM "todo").get kd n := by
  intro kd n hn
  refine (oracleOf6_mf kd n fun h => ?_).symm
  subst h; exact hn

theorem mf_pinB : mallocPinB mfM oPR 1 4 = true := by decide +kernel

theorem mf_malloc_pin_o6 : MallocPinInst mfM (F6.oracleOf6 mfP mfM "todo") :=
  mallocPin_inst_agree (ni := 8) (ne := 0) mf_pinB (by decide +kernel) mf_agree

/-- **The pin's conclusion, in `MallocRunPin`'s form, at `oracleOf6 mfP mfM "todo"`**: at the reached
`malloc` call, every result of the premise run is event-free and `.ret w`, with `PlainVS` at the
returned state and the block-step equation there. -/
theorem mf_malloc_pin_concl_o6 : ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (fn : Func) (s : St),
    ReachL mfM 0 (argcArgsL "todo") (F6.oracleOf6 mfP mfM "todo") (.call c (.fn fc :: rootStack), s) ∧
    headInst mfM fc = some (.call c') ∧ mfM.funcs[fc.fn]? = some fn ∧
    ∀ (l : List Event) (r : Ret) (s' : St),
      (haveI : Who := Who.main; Module.call {} mfM c).run (F6.oracleOf6 mfP mfM "todo") s =
        .ret l (.ok r, s') →
      l = [] ∧ ∃ w, r = .ret w ∧
        (haveI : Who := Who.main;
          Equiv.Sim.CallF3.PlainVS (o := F6.oracleOf6 mfP mfM "todo") s' w) ∧
        ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} mfM (Module.call {} mfM) fc.fn fn fc.blk fc.env k (.call c'))).run
            (F6.oracleOf6 mfP mfM "todo") s =
        (haveI : Who := Who.main; blockStep (k w)).run (F6.oracleOf6 mfP mfM "todo") s' := by
  obtain ⟨fc, c, c', d, dc, fn, s, s', w, hR, -, -, -, -, hfn, hhd, -, -, hrun, hpv, hbs, -⟩ :=
    mf_malloc_pin_o6
  refine ⟨fc, c, c', fn, s, hR, hhd, hfn, ?_⟩
  intro l r s'' h
  rw [hrun] at h
  cases h
  exact ⟨rfl, w, rfl, hpv, hbs⟩

/-- **Mutation**: the stand-in `ChainPinDeclExamples.oP` of `mf_malloc_pin` is not
`oracleOf6 mfP mfM "todo"` on the run's ticks: it answers `0` at tick 0, where `oracleOf6` answers
`@main`'s address `24`. So the transfer is needed: `mf_malloc_pin` at `oP` is not by itself an
instance at the real oracle. -/
theorem oP_ne_oracleOf6_mf :
    oP.get .int 0 ≠ (F6.oracleOf6 mfP mfM "todo").get .int 0 := by
  rw [oracleOf6_mf .int 0 (fun _ => by decide)]; decide

/-- `oPR` with the `int` answer `1` at tick `6`, the reached malloc's tick (`mallocCallL6`'s `hok`
excludes this answer). -/
def oPRN : Orc := ⟨fun n => if n = 6 then 1 else oPR.int n, fun _ => 0⟩

/-- **Mutation on an answer the run reads**: at `oPRN` the kernel check behind
`mf_malloc_pin_o6` fails, so the instance depends on `oracleOf6`'s answer at the malloc's tick, not
only on the oracles differing at tick 0. -/
theorem mf_pinB_null : mallocPinB mfM oPRN 1 4 = false := by decide +kernel

end Equiv.Whole.ArgvStrEq.MallocRunO6
