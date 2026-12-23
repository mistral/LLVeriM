import Equiv.Whole.MemUbLawExamples
import Equiv.Whole.PutsF4Examples
import Equiv.Whole.PutsF4Global
import Equiv.Whole.PutsUbF4
import Equiv.Ops.MemInvInitF4Low
import Equiv.Ops.MemInvInitF4Examples

/-!
# The call-UB law is not implied by the call handler (mutation), and its F4 case (instance)

`VInstr.CallUbLaw r` says that a call event whose handler raises undefined
behaviour (`CallUbSpec`) is that UB in `r.run`. It is a `Prop` over `Runner`, as `MemUbLaw` and
`IntrUbLaw`. `GlueF4.StepF4`'s alternative 8 (`CallUb4`) quantifies over runners with it. This file
shows that the quantification is not vacuous, and that alternative 8 is needed in F4:

* `swapRunner F R` satisfies every law of `Runner` and has call handler `mcfg_ctx F`, so
  `ctx = mcfg_ctx F` holds by `rfl` (`swapRunner_ctx`). It runs `VRun (mcfg_ctx F)` after rewriting
  a call through a `poison` function pointer (UB in `check_callee`) to a failure (`raise`).
  `Runner.call` constrains only calls that return (`CallSpec`), and such a call never returns
  (`not_callSpec_poison`).
* `not_callUbLaw_swap`: `swapRunner` violates `CallUbLaw`. The call reaches a `FailureE` event,
  never the UB that `CallUbLaw` asks for.
* The runners the glue instantiates have the law (`callUbLaw_VRunner`, `CallUbLaw.exc`,
  `CallUbLaw.bind`; `GlueF4.callUbLaw_rK`, `GlueF4.callUbLaw_main`); the `example`s restate them.
* **The F4 case**: `putsunterm.ll`,
  `puts` of the unterminated `@s = global [3 x i8] c"abc"`. It is in F4 (`inF4_unterm`) and has
  `CorrP` (`corrP_unterm`). Vellvm's `puts` loads byte 3, past `@s`'s object: UB "Read from memory
  with invalid provenance" (`putsunterm.vellvm-i.json`, exit 2 with `Undefined Behavior`). That UB
  is raised inside `puts_denotation`, behind the call event, so only a runner with `CallUbLaw`
  reaches it. LLVM2Lean's `readCStr` reads out of bounds: UB "out-of-bounds access" at `Orc.zero`
  (`unterm_ub`). UB on both sides: `StepF4`'s alternative 8, not an excuse. Vellvm's half is also a
  Lean theorem (`unterm_callUbSpec`):
  the run reaches a `Reach4` position with head `puts(@s)`, where the call is a `CallUbSpec` under
  `mcfg_ctx F`. The general proof that a run reaches `CallUb4` at a `puts` head is
  `call_step4_puts`'s `hstr` (iii).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Whole.MemUbLawExamples (TauTo_vis_inv)

set_option autoImplicit false

namespace Equiv.Whole.CallUbLawExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- A `poison` function pointer. -/
def poisonFn : dvalue → Bool
  | DVALUE_Base DVALUE_Poison => true
  | _ => false

theorem poisonFn_eq {f : dvalue} (h : poisonFn f = true) : f = DVALUE_Base DVALUE_Poison := by
  match f, h with
  | DVALUE_Base DVALUE_Poison, _ => rfl

/-- The mutated call events: a call through `poison` fails. -/
def swapCall {X : Type} : CallE X → CFGtop X
  | Call t cc f args =>
    if poisonFn f then raise (string% "swapped: call through poison")
    else trigger (sum1.inl1 (Call t cc f args) : CFGEtop _)

/-- The pre-handler of `swapRunner`: `swapCall` on call events, every other event unchanged. -/
def swapH : CFGEtop ~> CFGtop := fun e =>
  match e with
  | .inl1 c => swapCall c
  | e => trigger e

/-- The tree with calls through `poison` replaced by failures. -/
def pre {R : Type} (t : CFGtop R) : CFGtop R := interp swapH t

theorem pre_vis_other {R X : Type} (e : CFGEtop X) (k : X → CFGtop R) (he : swapH e = trigger e) :
    pre (Vis e k) = Vis e (fun x => Tau (pre (k x))) := by
  simp only [pre, interp_vis, he, bind_trigger]; rfl

theorem pre_raiseUB {R : Type} (m : string) : pre (raiseUB m : CFGtop R) = raiseUB m := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', bind_trigger]
  rw [pre_vis_other _ _ rfl]
  congr 1; funext x; exact nomatch x

/-- `check_callee` of `poison` is UB, so `mcfg_ctx F` runs to that UB. -/
theorem callUbSpec_poison (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (t : dtyp) (cc : cconv)
    (args : List (dtyp × dvalue)) (s : FusedS) :
    CallUbSpec (mcfg_ctx F) (Call t cc (DVALUE_Base DVALUE_Poison) args) s
      (string% "call via poison function pointer") := by
  intro T k
  show TauTo (VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call t cc (DVALUE_Base DVALUE_Poison) args)) k) s) _
  rw [mcfg_ctx_external F t cc _ args rfl, bind_bind]
  have : (ITree.bind (EOU_to_itree
      (Vellvm.Semantics.Attributes.check_callee (DVALUE_Base DVALUE_Poison)))
      (fun x => ITree.bind ((fun _ => Sum.inr <$> external_call t (DVALUE_Base DVALUE_Poison) args) x) k) :
      CFGtop T) = raiseUB (string% "call via poison function pointer") := bind_void _ _
  rw [this, VRun_raiseUB]; exact .refl _

/-- A call through `poison` never returns under `mcfg_ctx F`. -/
theorem not_callSpec_poison (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (t : dtyp) (cc : cconv)
    (args : List (dtyp × dvalue)) (s : FusedS) (y : exc ⊕ dvalue) (s' : FusedS) :
    ¬ CallSpec (mcfg_ctx F) (Call t cc (DVALUE_Base DVALUE_Poison) args) s y s' := by
  intro h
  have h1 := h (T := Unit) (fun _ => Ret ())
  have h2 := callUbSpec_poison F t cc args s (T := Unit) (fun _ => Ret ())
  rw [VRun_ret] at h1
  obtain ⟨_, _, _, hv⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × Unit)
    (string% "call via poison function pointer")
  have := Equiv.Whole.GlueExamples.TauTo_det h1 h2 (fun w => Equiv.Whole.GlueExamples.ret_ne_tau _ w)
    (by intro w; rw [hv]; exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ w)
  rw [hv] at this
  exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ this

/-- The mutant runner: `VRun (mcfg_ctx F)` after `pre`. -/
def swapRunner (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (R : Type) :
    Runner R (FusedS × R) where
  run t s := VRun (mcfg_ctx F) (pre t) s
  tau t s := by simp only [pre, interp_tau]; exact VRun_tau _ _ s
  read x k s v h := by
    rw [pre_vis_other _ _ rfl, VRun_read _ x _ s v h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  write x v k s := by
    rw [pre_vis_other _ _ rfl, VRun_write, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  gread x k s v h := by
    rw [pre_vis_other _ _ rfl, VRun_gread _ x _ s v h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  ub m s := by rw [pre_raiseUB]; exact VRun_raiseUB _ m s
  ctx := mcfg_ctx F
  call c k s y s' h := by
    have he : swapH (sum1.inl1 c : CFGEtop _) = trigger (sum1.inl1 c : CFGEtop _) := by
      show swapCall c = _
      match c with
      | Call t cc f args =>
        unfold swapCall
        by_cases hp : poisonFn f = true
        · exfalso
          rw [poisonFn_eq hp] at h
          exact not_callSpec_poison F t cc args s y s' h
        · simp only [hp]; rfl
    rw [pre_vis_other _ _ he, VRun_call_event]
    refine .tau ((h _).trans ?_)
    rw [VRun_tau]; exact .tau (.refl _)
  mem e k s σ' x h := by
    rw [pre_vis_other _ _ rfl, VRun_mem _ e _ s σ' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))
  intr t f args va fam hf hfam k s σ' x h := by
    rw [pre_vis_other _ _ rfl]
    refine (VRun_intr _ t f args va fam hf hfam _ s σ' x h).trans ?_
    rw [VRun_tau]; exact .tau (.refl _)
  stack e k s ls' x h := by
    rw [pre_vis_other _ _ rfl, VRun_stack _ e _ s ls' x h, VRun_tau]
    exact .tau (.tau (.tau (.tau (.refl _))))

/-- `swapRunner`'s call handler is `mcfg_ctx F`: it meets `CallUb4`'s other premise. -/
theorem swapRunner_ctx (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (R : Type) :
    @Eq (CallE ~> CFGtop) (swapRunner F R).ctx (mcfg_ctx F) := rfl

/-- **Mutation**: `swapRunner F` has `ctx = mcfg_ctx F` and all of `Runner`'s laws, but not the
call-UB law: `CallUbLaw` is not implied by the call handler. -/
theorem not_callUbLaw_swap (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (R : Type)
    (s : FusedS) : ¬ CallUbLaw (swapRunner F R) := by
  intro hU
  have h := hU (Call (DTYPE_I 32) .CC_Ccc (DVALUE_Base DVALUE_Poison) []) (fun _ => ITree.spin) s _
    (fun k => callUbSpec_poison F (DTYPE_I 32) .CC_Ccc [] s k)
  change TauTo (VRun (mcfg_ctx F) (pre (Vis (sum1.inl1 (Call _ _ _ _) : CFGEtop _) _)) s) _ at h
  simp only [pre, interp_vis] at h
  change TauTo (VRun (mcfg_ctx F) (ITree.bind (raise _) _) s) _ at h
  simp only [VRun, raise, Vellvm.Utils.ITreeUtil.trigger_cast', bind_vis, interp_mcfg,
    Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_vis,
    interp_state_vis, subevent, ReSum.resum, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h,
    case_, Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq,
    ITree.pure_eq, bind_ret_l, fused_trigger, ITree.trigger] at h
  have h2 := TauTo_vis_inv h (by
    obtain ⟨_, _, _, hv⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × R)
      (string% "call via poison function pointer")
    intro w; rw [hv]; exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ w)
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', unfold_trigger, subevent, ReSum.resum] at h2
  have := congrArg observe h2
  simp at this

/-- The glue's callee runner (`GlueF1.rK`) has the law. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : CallUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  Equiv.Whole.GlueF4.callUbLaw_rK F K

/-- `@main`'s runner (`bindRunner` with `mainK`, under `run_exc`) has the law. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {A : Type}
    (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    CallUbLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  Equiv.Whole.GlueF4.callUbLaw_main F K

/-! ## The F4 case: `putsunterm.ll` (instance) -/

section Unterm
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit
attribute [local simp] ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array
set_option linter.unusedSimpArgs false

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def untermP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/putsunterm.v.ast"
def untermM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/putsunterm.ll"

/-- `puts` of an unterminated global is in F4: `libArgsOk` asks only for a module global. -/
theorem inF4_unterm : Equiv.Fragment.InF4 untermP := by decide +kernel
def untermV : VProg := vellvm_prog% "docs/hypotheses/f4-examples/putsunterm.v.ast"
set_option maxRecDepth 10000 in
theorem lower_unterm : lower untermP = untermV := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs untermP) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs untermP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs untermP = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, untermP, untermV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]
theorem corrP_unterm : CorrP untermP untermM :=
  ⟨lower_unterm ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- LLVM2Lean at `Orc.zero`: `puts`'s `readCStr` reads past `@s`, which is UB. (Vellvm: UB "Read
from memory with invalid provenance", `putsunterm.vellvm-i.json`.) -/
theorem unterm_ub : ubOf (Exec.run {} untermM (Exec.callSetup untermM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "out-of-bounds access" := by decide +kernel

/-! ### Vellvm's side in Lean

`unterm_callUbSpec`: Vellvm's own run of `putsunterm.ll` reaches `@main`'s entry (a `Reach4`
position, `GlueF4.reach4_entry`, as `PutsF4Global.reach4_global_entry`) whose head is `puts(@s)`,
and there the call of `puts` on `@s`'s pointer is a call-UB (`CallUbSpec (mcfg_ctx F)`): the bytes
`a`, `b`, `c` load as non-zero `i8`s (`Holds` at the entry, carried over the varargs `alloca` and
store by `byte_keep_va`), and byte `3` is past `@s`'s object (`μ.size aid = 3`, `GlobalsBlk` of
`memInv_init_F4_main0_blk` at the zero oracle, through `main_varargs_F3`), so `puts_callUbSpec_past`
applies. -/

def untermDf : definition dtyp (cfg dtyp) := untermV.m_definitions[0]!
def untermB0 : block dtyp := (blks (df_instrs untermDf))[0]!
def untermG : global dtyp := untermV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem unterm_defs : untermV.m_definitions = [untermDf] := by unfold untermDf untermV; rfl
set_option maxRecDepth 10000 in
theorem unterm_globs : untermV.m_globals = [untermG] := by unfold untermG untermV; rfl
set_option maxRecDepth 10000 in
theorem unterm_find : RM.find (init (df_instrs untermDf)) (ocfg_map (blks (df_instrs untermDf))) = some untermB0 := rfl
set_option maxRecDepth 10000 in
theorem unterm_code : ∃ md, untermB0.blk_code =
    [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global PutsF4Examples.putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global PutsF4Examples.sId)), [])] [] []), md)] := ⟨_, rfl⟩
theorem untermG_id : untermG.g_ident = PutsF4Examples.sId := rfl
def vU : dvalue := DVALUE_Array false [DVALUE_Base (DVALUE_I 8 (Integers.repr 8 97)),
  DVALUE_Base (DVALUE_I 8 (Integers.repr 8 98)), DVALUE_Base (DVALUE_I 8 (Integers.repr 8 99))]
set_option maxRecDepth 10000 in
theorem untermG_val : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some untermG.g_typ) (untermG.g_exp.get!) = some vU := by
  with_unfolding_all rfl
def bsU : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  match Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes untermG.g_typ vU none with
  | .raise_ret l => l | _ => []
set_option maxRecDepth 10000 in
theorem untermG_bytes : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes untermG.g_typ vU none = .raise_ret bsU := by
  with_unfolding_all rfl
set_option maxRecDepth 10000 in
theorem bsU_len : bsU.length = 3 := by with_unfolding_all rfl
set_option maxRecDepth 100000 in
theorem bsU_eq : bsU = [PutsF4Examples.cb 97, PutsF4Examples.cb 98, PutsF4Examples.cb 99] := by
  with_unfolding_all rfl
theorem nz97 : Integers.eq 8 (PutsF4Examples.cbv 97) (Integers.zero 8) = false := by decide +kernel
theorem nz98 : Integers.eq 8 (PutsF4Examples.cbv 98) (Integers.zero 8) = false := by decide +kernel
theorem nz99 : Integers.eq 8 (PutsF4Examples.cbv 99) (Integers.zero 8) = false := by decide +kernel
set_option maxRecDepth 10000 in
theorem untermG_SS : Equiv.Ops.MainEntryF4.SS untermG.g_typ = 3 := by with_unfolding_all rfl

theorem hba_unterm : mcfg_block_addresses (lower untermP) = [] := by rw [lower_unterm]; decide +kernel
theorem modF4_unterm : Equiv.Ops.MemInvInitF4.ModF4 (lower untermP) untermM :=
  Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_unterm corrP_unterm

theorem unterm_ini (s0 : FusedS) : Equiv.Ops.GInitF4.iniOf untermG = (vU, bsU) := by
  have h := modF4_unterm
  rw [lower_unterm] at h
  have hgs := h.globals
  rw [unterm_globs] at hgs
  cases hgs with
  | cons hr _ =>
    obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
    have ha : ∀ e, untermG.g_exp = some e → Equiv.Corr.atomD2 e = true := by
      intro e' he'
      have h2 : (match untermG.g_exp with
        | some e => Equiv.Corr.atomD2 e
        | none => true) = true := by decide +kernel
      rw [he'] at h2; exact h2
    have hv : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some untermG.g_typ) e = some vU := by
      have := untermG_val; rw [he] at this; exact this
    have hG : Equiv.Ops.MainEntryF4.GInit untermG vU bsU :=
      ⟨e, he, fun s => Equiv.Ops.GInitF4.topRet_const hc (ha e he) vU hv s, untermG_bytes, by
        rw [bsU_len]; with_unfolding_all rfl⟩
    have hI := Equiv.Ops.GInitF4.ginit_iniOf h.globals h.ok untermG
      (by rw [unterm_globs]; exact List.mem_singleton_self _)
    obtain ⟨e1, e2⟩ := Equiv.Ops.GInitF4.GInit.unique s0 hI hG
    exact Prod.ext e1 e2

/-- `initModule untermM` succeeds at the zero oracle (by kernel evaluation). -/
theorem initModule_unterm_o0 : ∃ sL,
    (letI : Who := Who.main; (IR.initModule untermM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init = .ret [] (.ok (), sL) := by
  have h : (match (letI : Who := Who.main; (IR.initModule untermM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init with
      | .ret [] (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i heq; exact ⟨_, heq⟩
  · cases h

theorem globalsSmall_unterm : Equiv.Ops.MemInvInitF4.globalsSmall untermV = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`putsunterm.ll`'s entry, both sides** (shared by `unterm_callUbSpec` and
`PutsStrNoZeroExamples`): Vellvm's own run reaches a `Reach4` position `x0` whose head is
`puts(@s)`, with `@puts ↦ fv` (`puts_denotation` in `F`) and `@s ↦ (addr, some [aid])`, whose bytes
`a`, `b`, `c` load as `i8`s at `x0`'s memory (`Loads`); `μ'` relates that memory to LLVM2Lean's
`initModule` end memory at the zero oracle (after `main`'s frame push), and maps `aid` to block `1`
at `addr` with `μ'.size aid = 3`. -/
theorem unterm_setup : ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (x0 : RunHypF3.VPos)
    (md : List (metadata dtyp)) (fv : dvalue) (addr : Z) (aid : N) (μ' : Equiv.Bridge.MemMap) (sL : St),
    GlueF4.Reach4 untermP F x0 ∧
    x0.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global PutsF4Examples.putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global PutsF4Examples.sId)), [])] [] []), md)] ∧
    Maps.lookup PutsF4Examples.putsId (globals x0.st) = some fv ∧
    lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation ∧
    Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F = none ∧
    Maps.lookup PutsF4Examples.sId (globals x0.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    Equiv.Whole.LibIOF4.Puts.Loads x0.st.1 addr (some [aid]) 0
      [PutsF4Examples.cbv 97, PutsF4Examples.cbv 98, PutsF4Examples.cbv 99] ∧
    μ'.size aid = 3 ∧ μ'.ι.blockOf aid = some (1, addr) ∧
    Equiv.Ops.MemInv μ' x0.st.1 sL.mem.pushFrame ∧
    (letI : Who := Who.main; (IR.initModule untermM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init = .ret [] (.ok (), sL) := by
  have hrv : Equiv.Whole.runV untermP = interpreter [string.ofString "todo"] (link_all [untermP] []) :=
    congrArg (fun a => interpreter [a] (link_all [untermP] [])) (by decide +kernel)
  have hM : Equiv.Ops.MemInvInitF4.ModF4 untermV untermM := lower_unterm ▸ modF4_unterm
  have hgi : ∀ g ∈ untermV.m_globals,
      Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 :=
    Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok
  have hbaV : mcfg_block_addresses untermV = [] := by rw [← lower_unterm]; exact hba_unterm
  obtain ⟨F, fvm, s0, h1, hfv, -, -, -, hV, hnull, htab_, hLib, -, -, -, hAI, hH⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [untermP] []) untermV untermDf lower_unterm
      hbaV (by decide +kernel)
      (by rw [unterm_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [unterm_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [unterm_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) hgi
      (by rw [unterm_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hlen : (df_args untermDf).length = 0 := rfl
  have hcomb : combine_lists_varargs (df_args untermDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args untermDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : RunHypF3.VPos := ⟨RunHypF3.entryFrm untermDf untermB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : RunHypF3.VMainEntry (lower untermP) F fvm (mainArgs pa) s0 x0 := by
    rw [lower_unterm]
    exact ⟨untermDf, untermB0, [], mainArgs pa, σ1, σ2, va, by rw [unterm_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, unterm_find, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 untermP F x0 :=
    GlueF4.reach4_entry modF4_unterm hba_unterm (hrv ▸ h1) he (lower_unterm ▸ hV) (lower_unterm ▸ ⟨hnull, htab_⟩) (lower_unterm ▸ hLib) rfl
  obtain ⟨md, hcode⟩ := unterm_code
  -- `@puts` in `F`
  have hmemL : (Name (string.ofString "puts"), Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions untermV.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
    decide +kernel
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  -- `@s`'s bytes at the entry, and in `σ2`
  have hG := hH untermG (by rw [unterm_globs]; exact List.mem_singleton_self _)
  rw [unterm_ini s0] at hG
  obtain ⟨addr, aid, hsl, hbytes⟩ := hG
  have hAB : Equiv.Ops.MainEntryF4.AidBound s0.1 := hAI.2.1
  have hld : ∀ (j : Nat) (n : Z) (hj : j < 3), bsU[j]'(by rw [bsU_len]; exact hj) = PutsF4Examples.cb n →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
          (Equiv.Ops.vptr (Z.ofInt (addr.toInt + (j : Int)), some [aid])))) σ2 =
        Ret (σ2, DVALUE_Base (DVALUE_I 8 (PutsF4Examples.cbv n))) := by
    intro j n hj hn
    have hb := hbytes j (by rw [bsU_len]; exact hj)
    have hb' := PutsF4Examples.byte_keep_va s0 _ _ (PutsF4Examples.dt_nv _) hal hst _ _ _ hb (hAB _ _ _ hb)
    simp only at hb'
    rw [hn] at hb'
    refine PutsF4Examples.load_i8_byte σ2 _ aid _ _ ?_ (PutsF4Examples.byteI_load _)
    simpa [Z.toInt_ofInt] using hb'
  have hloads : Equiv.Whole.LibIOF4.Puts.Loads σ2 addr (some [aid]) 0
      [PutsF4Examples.cbv 97, PutsF4Examples.cbv 98, PutsF4Examples.cbv 99] := by
    refine Equiv.Whole.LibIOF4.Puts.loads_of σ2 addr _ _ 0 fun i hi => ?_
    rw [show (0 : Z).toInt = 0 from rfl, Int.zero_add]
    have e3 := bsU_eq
    match i, hi with
    | 0, _ => exact hld 0 97 (by omega) (by simp only [e3]; rfl)
    | 1, _ => exact hld 1 98 (by omega) (by simp only [e3]; rfl)
    | 2, _ => exact hld 2 99 (by omega) (by simp only [e3]; rfl)
  -- `MemInv` at `σ2`, and `@s`'s block and size
  obtain ⟨sL, hrun⟩ := initModule_unterm_o0
  have hlow := Equiv.Ops.MemInvInitF4.globalsLow_of_small hM hbaV hV globalsSmall_unterm
  obtain ⟨μ, i1, i2, -, i4, i5, -, -, -, hB⟩ :=
    Equiv.Ops.MemInvInitF4.memInv_init_F4_main0_blk hM hbaV hV hlow _ sL hrun
  obtain ⟨μ', hle, hι, j1, -⟩ := Equiv.Ops.MemInvInitMain.main_varargs_F3 i1 i2 i4 i5 _ _ _
    (PutsF4Examples.dt_nv _) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
  obtain ⟨aid', base, -, -, hf, hb, hsz, -⟩ := hB 0 untermG (by rw [unterm_globs]; rfl)
  have e : (Equiv.Ops.vptr (addr, some [aid]) : dvalue) = DVALUE_Base (DVALUE_Pointer (base, some [aid'])) :=
    Option.some.inj (hsl.symm.trans hf)
  cases e
  have hι' : μ'.ι.blockOf aid = some (0 + 1, addr) := by rw [hι]; exact hb
  have hsz' : μ'.size aid = 3 := by rw [hle.size aid _ hb, hsz, untermG_SS]
  refine ⟨F, x0, md, fv, addr, aid, μ', sL, hR, by simp only [x0, RunHypF3.entryFrm]; exact hcode,
    (by show Maps.lookup _ s0.2.2 = _; rw [show PutsF4Examples.putsId = Name (string.ofString "puts") by
      decide +kernel]; exact hfvg), hlk, hnull, hsl, hloads, hsz', hι', j1, hrun⟩

/-- **The F4 case in Lean, Vellvm's side**: Vellvm's own run of `putsunterm.ll` reaches a
`Reach4` position `x0` whose head is
`puts(@s)`, where `@puts` is bound to `fv` (`puts_denotation` in `F`) and `@s` to
`(addr, some [aid])`, and the call of `puts` on that pointer is a call-UB under `mcfg_ctx F`
(`CallUbSpec`): the UB of the `i8` load of byte `3`, past `@s`'s 3-byte object
(`unterm_setup`, then `puts_callUbSpec_past`). -/
theorem unterm_callUbSpec : ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (x0 : RunHypF3.VPos)
    (md : List (metadata dtyp)) (fv : dvalue) (addr : Z) (aid : N),
    GlueF4.Reach4 untermP F x0 ∧
    x0.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global PutsF4Examples.putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global PutsF4Examples.sId)), [])] [] []), md)] ∧
    Maps.lookup PutsF4Examples.putsId (globals x0.st) = some fv ∧
    lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation ∧
    Maps.lookup PutsF4Examples.sId (globals x0.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    ∀ (dt dt0 : dtyp) (cc : cconv), ∃ msg,
      CallUbSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) x0.st msg := by
  obtain ⟨F, x0, md, fv, addr, aid, μ', sL, hR, hcode, hfvg, hlk, hnull, hsl, hloads, hsz', hι', j1, -⟩ :=
    unterm_setup
  refine ⟨F, x0, md, fv, addr, aid, hR, hcode, hfvg, hlk, hsl, fun dt dt0 cc => ?_⟩
  exact Equiv.Whole.LibIOF4.Puts.puts_callUbSpec_past F fv hlk hnull dt dt0 cc μ' _ x0.st j1.rel
    addr aid _ addr hι' _ (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact nz97
      · exact nz98
      · exact nz99) hloads (by rw [hsz']; simp)

end Unterm

end Equiv.Whole.CallUbLawExamples
