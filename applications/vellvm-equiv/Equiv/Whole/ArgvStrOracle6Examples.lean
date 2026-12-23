import Equiv.Whole.ArgvStrChainCallerExamples
import Equiv.Whole.UBFreeOracleIndepAReach
import LLVM2Lean.IR.Concurrency.Bind.TicksSem
import Equiv.Whole.EntryF6
import Equiv.Whole.PtrOpI2PPairF6

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# `oracleOf6` at two `argc-drop` fixtures

Several rule-6 instances of the `ArgvStrChain` modules run LLVM2Lean's machine at a stand-in oracle of
`oracleOf6`'s shape instead of `oracleOf6 p m "todo"` itself: `oP` for `ptr_callee_out.ll`
(`ArgvStrChainCallerExamples.pcoM`) and `oT` for `argc_tail.ll`. This file is the one
place that relates those stand-ins to the real oracle, so the consumers rewrite once.

**Content.**
- for each program, a concrete `Orc` with `oracleOf6`'s real answers on the ticks the run reads
  (`initAns6` at the entry from `F6.oracleFrom6_oracleOf6`, then `runAns6` for `@main`'s `alloca`s);
- a transfer between `ReachL` at that `Orc` and at `oracleOf6 p m "todo"` over the ticks the run reads
  (`mstep_tickRead`), not `∀ n < N`, since `initAns6` answers Vellvm's function addresses where the
  stand-ins answer 0 (the mutations `oP_ne_oracleOf6` and `ne_oracleOf6_tail_of_zero`).

- `reachL_of_agree`: a configuration `ReachL` reaches at `o` is reached at `o'` when the two oracles
  agree below the configuration's own counters (both kinds). The set-up and every machine step read
  their oracle only at their counters (`mainSetupG_argc_tickRead`, `mstep_tickRead`) and move no
  counter back, so the agreement at the last state covers every earlier read.
- `reachL_mem_of_agree`: the forward direction for every reached configuration. If the run at `o`
  is closed (`LockEx.closedB`) and every configuration in it, and whatever its step ends in, has
  counters within `bnd ni ne`, then every configuration reached at an `o'` that agrees with `o`
  below those bounds is in the run at `o`.
- `argc_tail.ll`: `oTR` answers `oracleOf6 tailP tailM "todo"` at every counter the run reads
  (`oracleOf6_tail`: `initAns6` is `@main` at 24, `@get` at 32, two label-block zeros and `argv`'s two
  blocks, from `F6.oracleOf6_entry` and Vellvm's global environment `tail_genv`; the run reads
  internal counters `0`–`5` and no environment answer). `tail_reach_mem` puts every configuration
  reached at `oracleOf6` in the closed 40-step run at `oTR`; `tail_reach_of_oTR` is the converse.
- **Mutation** `ne_oracleOf6_tail_of_zero`: an oracle answering `0` at internal tick 0, as
  `ArgvStrChainCallerTailExamples.oT` does (`rfl`), is not `oracleOf6 tailP tailM "todo"`
  there, which answers `@main`'s 24 (`oracleOf6_tail_tick0`); so instances at `oT` need the transfer.
  It is stated for any such oracle because ArgvStrChainCallerTailExamples imports this file;
  the `oT` instance is one line where both are in scope.
- `ptr_callee_out.ll` is in
  `ArgvStrOracle6ExamplesPco.lean`.
-/

namespace Equiv.Whole.ArgvStrEq.Oracle6Examples

open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- **The argc set-up reads its oracle only at its counters** (`mainSetupG` with `argcArgsL`:
`initModule`, then `argv`'s two blocks). -/
theorem mainSetupG_argc_tickRead (m : Module) (f : FnId) (file : String) :
    TickRead (mainSetupG m f (argcArgsL file) : M CallTarget) := by
  intro s; unfold mainSetupG argcArgsL Equiv.Sim.L.argvSetupL; tick_read
  all_goals first | exact liftMem_tickRead _ _ | exact memWrite_tickRead _ _

/-- **Oracle transfer along `ReachL`**: if `o` and `o'` agree at every tick below `y`'s counters,
a configuration `y` reached at `o` is reached at `o'`. -/
theorem reachL_of_agree {m : Module} {f : FnId} {file : String} {o o' : Orc} {y : MCfg}
    (h : ReachL m f (argcArgsL file) o y)
    (hag : ∀ kd n, n < (HasTicks.ticks y.2).get kd → o.get kd n = o'.get kd n) :
    ReachL m f (argcArgsL file) o' y := by
  induction h with
  | @start l c s hs =>
    refine .start (((mainSetupG_argc_tickRead m f file) St.init o l _ s hs).2 o' ?_)
    intro kd n _ hn; exact hag kd n hn
  | @step x x' l hx hst ih =>
    have hm := UBFreeOracleIndepAReach.machineT_inl hst
    haveI : Who := Who.main
    obtain ⟨hle, htr⟩ :=
      (mstep_tickRead (H := Mem) (cfg := {}) (m := m) threadTicks x.1) x.2 o l _ x'.2 hm
    have h' := htr o' (fun kd n _ hn => hag kd n hn)
    refine .step (l := l) (ih fun kd n hn => hag kd n (Nat.lt_of_lt_of_le hn (hle kd))) ?_
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    exact UBFreeOracleIndepAReach.machineT_of_mstep h'

end Equiv.Whole.ArgvStrEq.Oracle6Examples

/-! ## A closed run at a stand-in holds every configuration reached at an agreeing oracle -/

namespace Equiv.Whole.ArgvStrEq.Oracle6Examples
open Equiv.Whole (ReachL mainSetupG postSt)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (step? step?_eq step?_of_eq trace closedB mem_trace)
open Equiv.Whole.ArgvStrChainCallerExamples (startG? runG reachG_mem)

/-- `s`'s counters are at most `ni` (internal) and `ne` (environment). -/
def ticksLeB (ni ne : Nat) (s : St) : Bool :=
  decide ((HasTicks.ticks s).get .int ≤ ni) && decide ((HasTicks.ticks s).get .env ≤ ne)

/-- The bound for each kind. -/
def bnd (ni ne : Nat) : ChoiceKind → Nat
  | .int => ni
  | .env => ne

theorem ticksLe_of {ni ne : Nat} {s : St} (h : ticksLeB ni ne s = true) :
    ∀ kd, (HasTicks.ticks s).get kd ≤ bnd ni ne kd := by
  simp only [ticksLeB, Bool.and_eq_true, decide_eq_true_eq] at h
  intro kd; cases kd
  · exact h.1
  · exact h.2

/-- A configuration whose counters, and those of whatever its step ends in, are within bounds. -/
def stepLeB (m : Module) (o : Orc) (ni ne : Nat) (x : MCfg) : Bool :=
  ticksLeB ni ne x.2 && match machineT {} m o x with
    | .ret _ z => ticksLeB ni ne (postSt z)
    | .div _ => false

/-- The set-up at `o` returns, with counters within bounds. -/
def startLeB (m : Module) (f : FnId) (file : String) (o : Orc) (ni ne : Nat) : Bool :=
  match (mainSetupG m f (argcArgsL file)).run o St.init with
  | .ret _ (_, s) => ticksLeB ni ne s
  | .div _ => false

/-- **One machine step moves to an oracle agreeing below the step's final counters.** -/
theorem machineT_agree {m : Module} {o o' : Orc} {x : MCfg} {l : List Event} {z : MCfg ⊕ MEnd}
    (h : machineT {} m o x = .ret l z)
    (hag : ∀ kd n, n < (HasTicks.ticks (postSt z)).get kd → o.get kd n = o'.get kd n) :
    machineT {} m o' x = .ret l z := by
  unfold machineT SemM.cstep at h ⊢
  have hT := (mstep_tickRead (H := Mem) (cfg := {}) (m := m) (w := Who.main) threadTicks x.1) x.2
  generalize hr : (haveI : Who := Who.main;
    (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = t at h
  cases t with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨r, s1⟩ := p
    rw [T.map_ret] at h
    injection h with hl hz
    subst hl
    have hs1 : postSt z = s1 := by
      rw [← hz]; rcases r with e | (a | b) <;> rfl
    obtain ⟨-, htr⟩ := hT o l0 r s1 hr
    rw [htr o' (fun kd n _ hn => hag kd n (hs1 ▸ hn)), T.map_ret, hz]

/-- **A closed run at `o` holds every configuration reached at `o'`**, when every configuration of
the run, and whatever its step ends in, has counters within `bnd ni ne`, and `o`, `o'` agree below
those bounds. -/
theorem reachL_mem_of_agree {m : Module} {f : FnId} {file : String} {o o' : Orc} {fuel ni ne : Nat}
    (hc : closedB m o (runG m f file o fuel) = true)
    (hs : startLeB m f file o ni ne = true)
    (hb : (runG m f file o fuel).all (stepLeB m o ni ne) = true)
    (hag : ∀ kd n, n < bnd ni ne kd → o.get kd n = o'.get kd n) :
    ∀ y, ReachL m f (argcArgsL file) o' y → y ∈ runG m f file o fuel := by
  have hall := List.all_eq_true.mp hb
  intro y hy
  induction hy with
  | @start l c s hst0 =>
    unfold startLeB at hs
    generalize hr : (mainSetupG m f (argcArgsL file)).run o St.init = t at hs
    cases t with
    | div d => cases hs
    | ret l0 p =>
      obtain ⟨r, s0⟩ := p
      have hz := ticksLe_of hs
      have h' := ((mainSetupG_argc_tickRead m f file) St.init o l0 r s0 hr).2 o'
        (fun kd n _ hn => hag kd n (Nat.lt_of_lt_of_le hn (hz kd)))
      rw [hst0] at h'
      injection h' with hl hp
      injection hp with hr' hs'
      subst hl hr' hs'
      unfold runG startG?
      rw [hr]
      exact mem_trace fuel _
  | @step x x' l hx hst ih =>
    have hx1 := hall x ih
    simp only [stepLeB, Bool.and_eq_true] at hx1
    obtain ⟨-, hx2⟩ := hx1
    generalize hmo : machineT {} m o x = t at hx2
    cases t with
    | div d => cases hx2
    | ret l0 z =>
      have hz := ticksLe_of hx2
      have h' := machineT_agree hmo (fun kd n hn => hag kd n (Nat.lt_of_lt_of_le hn (hz kd)))
      rw [hst] at h'
      injection h' with hl hzz
      subst hzz; subst hl
      have := List.all_eq_true.mp hc _ ih
      rw [step?_of_eq hmo] at this
      simpa using this

end Equiv.Whole.ArgvStrEq.Oracle6Examples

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

/-! ## `argc_tail.ll` -/

namespace Equiv.Whole.ArgvStrEq.Oracle6Examples
open Equiv.Ops.MemInvInitF4 (VPre)
def tailP : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-pin-tail/argc_tail.ll.v.ast"
def tailV : VProg :=
  vellvm_prog% "docs/hypotheses/argc-drop-pin-tail/argc_tail.ll.v.ast"


open Equiv.Whole.PtrOpI2PPairF6 (addrOfW)

def ptrTT : dtyp := DTYPE_Base DTYPE_Pointer
def xMainT : raw_id := Name (string.ofString "main")
def xGetT : raw_id := Name (string.ofString "get")
def dMainT : declaration dtyp := (tailV.m_definitions[0]!).df_prototype
def dGetT : declaration dtyp := (tailV.m_definitions[1]!).df_prototype

theorem eD_tail : tailV.m_declarations ++ tailV.m_definitions.map df_prototype = [dMainT, dGetT] := by
  have h : tailV.m_definitions.length = 2 := by decide +kernel
  unfold dMainT dGetT
  match e : tailV.m_definitions, h with
  | [a, b], _ => rw [show tailV.m_declarations = [] by decide +kernel]; rfl

theorem dMainT_name : dc_name dMainT = xMainT := by
  unfold xMainT; rw [Equiv.Sim.VMainF1.main_str]; unfold dMainT tailV; rfl
theorem dGetT_name : dc_name dGetT = xGetT := by
  unfold dGetT xGetT tailV; with_unfolding_all rfl

def envT (s1 : FusedS) : FusedS := allocBind (allocBind s1 xMainT ptrTT) xGetT ptrTT

set_option maxRecDepth 100000 in
theorem genv_tail (s1 : FusedS) : TopRet (build_global_environment tailV) s1 (envT s1) () := by
  unfold build_global_environment
  rw [eD_tail, show mcfg_block_addresses tailV = [] by decide +kernel,
    show tailV.m_globals = [] by decide +kernel]
  have hd : TopRet (allocate_declarations [dMainT, dGetT]) s1 (envT s1) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have r1 := Equiv.Ops.MemInvInitF4Examples.decl_step dMainT s1 (by rw [dMainT_name]; decide +kernel)
    have r2 := Equiv.Ops.MemInvInitF4Examples.decl_step dGetT (allocBind s1 (dc_name dMainT) Equiv.Ops.MemInvInitF4Examples.ptrT)
      (by rw [dGetT_name]; decide +kernel)
    rw [dMainT_name] at r1 r2; rw [dGetT_name] at r2
    exact TopRet.seq r1 (TopRet.seq r2 (TopRet.ret () _))
  generalize envT s1 = s2 at hd ⊢
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) s2 s2 () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have r1 : TopRet (allocate_globals []) s2 s2 () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  have r2 : TopRet (initialize_globals []) s2 s2 () := by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact TopRet.ret () _
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  exact TopRet.seq hd (TopRet.seq r0 (TopRet.seq r1 r2))

def s1T : FusedS := (Equiv.Ops.MemInvVOnlyExamples.a4,
  ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame Maps.empty none none, []), Maps.empty))
def addrMT : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  s1T.1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrTT).preferred_alignment
def addrGT : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  (allocBind s1T xMainT ptrTT).1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrTT).preferred_alignment
theorem addrMT_val : addrMT.toInt = 24 := by
  unfold addrMT s1T; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrGT_val : addrGT.toInt = 32 := by
  unfold addrGT allocBind s1T; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem tail_genv (s0 : FusedS) (hV : VPre tailV s0) :
    (∃ i, Maps.lookup xMainT s0.2.2 = some (Equiv.Ops.vptr (addrMT, some [i]))) ∧
    (∃ i, Maps.lookup xGetT s0.2.2 = some (Equiv.Ops.vptr (addrGT, some [i]))) := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', -, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det hr (genv_tail s1)
  have e1 : (allocBind s1 xMainT ptrTT).1 = (allocBind s1T xMainT ptrTT).1 := by
    rw [Equiv.Ops.MemInvInitF4Examples.allocBind_fst s1, h4]; rfl
  have hs : s1.1 = s1T.1 := h4
  refine ⟨?_, ?_⟩
  · unfold envT
    rw [Equiv.Whole.PtrOpI2PPairF6.lk_ne _ _ _ _ (by decide +kernel), Equiv.Whole.PtrOpI2PPairF6.lk_self, hs]
    exact ⟨_, rfl⟩
  · unfold envT
    rw [Equiv.Whole.PtrOpI2PPairF6.lk_self, e1]; exact ⟨_, rfl⟩
def tailM : LLVM2Lean.IR.Module :=
  ll_file% "docs/hypotheses/argc-drop-pin-tail/argc_tail.ll"

theorem inF6_tail : Equiv.Fragment.InF6 tailP := by decide +kernel

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 10000 in
theorem lower_tail : lower tailP = tailV := by
  have h0 : rid_lookup (Name (string% "get")) (callee_attrs tailP) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs tailP = C at h0 ⊢
  simp only [rid_lookup, RM.find] at h0
  simp [h0, tailP, tailV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups,
    callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, rid_lookup,
    RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]
  repeat' apply And.intro
  all_goals (rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option])

theorem corrP_tail : CorrP tailP tailM :=
  ⟨lower_tail ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩


/-- `initAns6`'s `argv` answers on `tailM` (`F6.initAns6`'s local `argv`). -/
def argvT : List Nat :=
  match (Equiv.Whole.mainIdx tailM).bind (tailM.funcs[·]?) with
  | some fn => if fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩ then [F6.argvLow, F6.argvLow + 2 ^ 33] else []
  | none => []

/-- `initAns6` on `tailM`: `@main`, `@get`, their label blocks, and `argv`'s two blocks. -/
theorem initAns6_tail (env : FusedS) :
    F6.initAns6 tailM env = [addrOfW env "main", addrOfW env "get", 0, 0,
      F6.argvLow, F6.argvLow + 2 ^ 33] := by
  have hmap : ∀ {α : Type} (l : List α) (nm : α → String) (ns : List String), l.map nm = ns →
      l.map (fun g => addrOfW env (nm g)) = ns.map (addrOfW env) := by
    intro α l nm ns h; rw [← h, List.map_map]; rfl
  have hg := hmap _ _ _ (show tailM.globals.toList.map (·.name) = [] by decide +kernel)
  have hf := hmap _ _ _ (show tailM.funcs.toList.map (·.name) = ["main", "get"] by decide +kernel)
  have hd := hmap _ _ _ (show tailM.decls.toList.map (·.name) = [] by decide +kernel)
  have hc : tailM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) = [0, 0] := by
    decide +kernel
  have ha : argvT = [F6.argvLow, F6.argvLow + 2 ^ 33] := by decide +kernel
  show tailM.globals.toList.map (fun g => addrOfW env g.name) ++
    tailM.funcs.toList.map (fun f => addrOfW env f.name) ++
    tailM.decls.toList.map (fun d => addrOfW env d.name) ++
    tailM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) ++ argvT = _
  rw [hg, hf, hd, hc, ha]; rfl

theorem entry_tail : ∃ e, F6.Entry6 tailP e := by
  obtain ⟨df, _, _, _, hmain, _, hn, _, _, _, _, _, _, _, hb, hcase⟩ :=
    Equiv.Whole.EntryF6.entry_shape_F6 tailP tailM inF6_tail corrP_tail
  obtain ⟨b0, hb0⟩ := hb
  refine Equiv.Whole.EntryF6.entry6_of_F6 inF6_tail (by decide +kernel) corrP_tail df b0 hmain hn hb0 ?_
  rcases hcase with h | h
  · exact .inl h.1
  · exact .inr h.1

/-- **`oracleOf6`'s answers on `argc_tail.ll`**, as far as its run reads them: the internal ones at
counters `0`–`5` (`initAns6`: `@main` at 24, `@get` at 32, two label blocks, `argv`), and every
environment answer. -/
def oTR : Orc :=
  ⟨fun n => [24, 32, 0, 0, F6.argvLow, F6.argvLow + 2 ^ 33].getD n 0, fun _ => 0⟩

theorem oracleOf6_tail (kd : ChoiceKind) (n : Nat) (hn : kd = .int → n < 6) :
    (F6.oracleOf6 tailP tailM "todo").get kd n = oTR.get kd n := by
  obtain ⟨e, he, hint, henv⟩ := Equiv.Whole.F6.oracleOf6_entry (p := tailP) tailM "todo" entry_tail
  cases kd
  · have hV : VPre tailV e.2.2.2.1 := lower_tail ▸ he.2.2.2.2.2.1
    obtain ⟨⟨iM, hM⟩, ⟨iG, hG⟩⟩ := tail_genv _ hV
    have aM : addrOfW e.2.2.2.1 "main" = 24 := by
      unfold addrOfW; erw [hM]; show addrMT.toInt.toNat = 24; rw [addrMT_val]; rfl
    have aG : addrOfW e.2.2.2.1 "get" = 32 := by
      unfold addrOfW; erw [hG]; show addrGT.toInt.toNat = 32; rw [addrGT_val]; rfl
    have hn' := hn rfl
    simp only [Orc.get_int]
    rw [hint, initAns6_tail, aM, aG]
    simp only [List.length_cons, List.length_nil]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]; rfl
  · simp only [Orc.get_env]; rw [henv]; rfl
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (closedB)
open Equiv.Whole.ArgvStrChainCallerExamples (runG)

theorem tail_closed : closedB tailM oTR (runG tailM 0 "todo" oTR 40) = true := by decide +kernel
theorem tail_start : startLeB tailM 0 "todo" oTR 6 0 = true := by decide +kernel
theorem tail_steps : (runG tailM 0 "todo" oTR 40).all (stepLeB tailM oTR 6 0) = true := by decide +kernel

theorem tail_agree : ∀ kd n, n < bnd 6 0 kd → oTR.get kd n = (F6.oracleOf6 tailP tailM "todo").get kd n := by
  intro kd n hn
  refine (oracleOf6_tail kd n fun h => ?_).symm
  subst h; exact hn

/-- **`argc_tail.ll` at `oracleOf6`**: every configuration LLVM2Lean's run reaches at the real
witness oracle is in the closed run at `oTR` (40 steps of fuel), whose answers agree with
`oracleOf6 tailP tailM "todo"` at every counter the run reads. -/
theorem tail_reach_mem :
    ∀ y, ReachL tailM 0 (argcArgsL "todo") (F6.oracleOf6 tailP tailM "todo") y →
      y ∈ runG tailM 0 "todo" oTR 40 :=
  reachL_mem_of_agree tail_closed tail_start tail_steps tail_agree

/-- `oracleOf6 tailP tailM "todo"` answers `@main`'s address 24 at internal tick 0. -/
theorem oracleOf6_tail_tick0 : (F6.oracleOf6 tailP tailM "todo").get .int 0 = 24 := by
  rw [oracleOf6_tail .int 0 (fun _ => by decide)]; rfl

/-- **Mutation** (the transfer is needed): an oracle answering `0` at internal tick 0, such as
`ArgvStrChainCallerTailExamples.oT`, differs from `oracleOf6 tailP tailM "todo"`
on a tick the run reads. -/
theorem ne_oracleOf6_tail_of_zero {o : Orc} (h : o.get .int 0 = 0) :
    o.get .int 0 ≠ (F6.oracleOf6 tailP tailM "todo").get .int 0 := by
  rw [h, oracleOf6_tail_tick0]; decide

/-- The converse direction: a configuration reached at `oTR` is reached at `oracleOf6`. -/
theorem tail_reach_of_oTR {y : MCfg} (h : ReachL tailM 0 (argcArgsL "todo") oTR y) :
    ReachL tailM 0 (argcArgsL "todo") (F6.oracleOf6 tailP tailM "todo") y := by
  have hm := Equiv.Whole.ArgvStrChainCallerExamples.reachG_mem tail_closed y h
  have hle : (runG tailM 0 "todo" oTR 40).all (fun x => ticksLeB 6 0 x.2) = true := by decide +kernel
  have hy := ticksLe_of (List.all_eq_true.mp hle y hm)
  exact reachL_of_agree h fun kd n hn => tail_agree kd n (Nat.lt_of_lt_of_le hn (hy kd))
end Equiv.Whole.ArgvStrEq.Oracle6Examples
