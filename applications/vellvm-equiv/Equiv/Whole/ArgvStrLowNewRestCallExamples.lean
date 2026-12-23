import Equiv.Whole.ArgvStrLowNewRestCall
import Equiv.Whole.ArgvStrAccEnvArgsExamples

/-!
# Rule 6 for the `call` class of F5 (c)'s rest arm

`sizeCallArm_of (hI : SizeIntrArmStmt) : SizeCallArmStmt` (`ArgvStrLowNewRestCall`): `fnStep` at a
`call` head of a module of the setting (`InF6`, `CorrP`), from a well-formed memory, ends with no
more blocks than it started with. Every run below is LLVM2Lean's own `"todo"` run, evaluated in the
kernel (`decide +kernel`), at a stand-in oracle of `oracleOf6`'s shape (`0` at the `initModule`
ticks, then `argv`'s two answers), as in `ArgvStrAccEnvArgsExamples`.

* **Instance, `tail` call of a defined function** (`tail_get_size`): `tail_get.ll` (`argc_tail.ll`:
  `@main(i32 %argc, ptr %argv)` with no `alloca`
  does `%v = tail call i32 @get(i32 %argc)`) is in F6 and `CorrP`. Its run's configuration 1 is
  `@main`'s frame at the call, with `c.tail = .tail`, so `fnStep` runs `beginCall`, then
  `hideFrame fn ρ true`, then `retAttrs`. The step is computed (7 blocks before and after), and
  `sizeCallArm_of hI` gives the bound at that reached frame, with `Mem.Wf` from `wf_start6` and
  `init`'s `wfK`. The conjunct `7 ≤ 7` is produced by `size_of_callStepAt`, i.e. through
  `sizeCallArm_of` with every premise discharged at the reached frame, not by `decide`. The seam has
  no premise on `c.tail`.
* **Instance, plain call of a declaration** (`puts_global_size`): `puts_global.ll`
  (`ArgvStrAccEnvArgsExamples`, in F6 and `CorrP`), configuration 1, `puts(@s)`: `c.tail = .none`,
  the external arm of `beginCall` (`beginCall_callee_keeps`), 7 blocks before and after.
* **Mutation** (`byval_global_grows`): `byval_global.ll` passes the global `@g` `byval` to `@f`. It is
  outside F6 (`not_inF6_PB`: the `byval` attribute on `@f`'s parameter and at the call site, which
  F3's `paramAttrs` and CorrP's `callOkD5` exclude). At its reached call head (configuration 1),
  `fnStep` succeeds and takes the block count from 8 to 9: `beginCall`'s `makeCopies` allocates the
  `byval` copy. So the setting premises are load-bearing: without them the bound fails at a reached
  frame.

The instances take `hI : SizeIntrArmStmt` (the intrinsic arm) because they go through
`sizeCallArm_of`; neither call is an intrinsic, so `hI` is not used at them. They are closed by
`sizeIntrArm`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (no `native_decide`, no `sorry`).
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrLowNewRestCallExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## The check -/

/-- **A reached `call` step**: configuration `x` is a function frame at a `call` head `c` with tail
kind `tk`, and `fnStep` there returns, from `n` blocks to `n'`. -/
def CallStepAt (m : Module) (o : Orc) (x : MCfg) (tk : TailKind) (n n' : Nat) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (fn : Func) (b : Block) (c : Call) (l : List Event)
    (y : StepRes) (s' : St),
    x = (.exec (.fn fr) st, s) ∧ m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
    b.insts[fr.pc]? = some (.call c) ∧ c.tail = tk ∧
    (letI : Who := Who.main; (fnStep {} m fr : M StepRes).run o s) = .ret l (.ok y, s') ∧
    s.mem.blocks.size = n ∧ s'.mem.blocks.size = n'

/-- The decidable form of `CallStepAt` at a configuration. -/
def callAtB (m : Module) (o : Orc) (x : MCfg) (tk : TailKind) (n n' : Nat) : Bool :=
  match x with
  | (.exec (.fn fr) _, s) =>
    match m.funcs[fr.fn]? with
    | some fn =>
      match fn.blocks[fr.blk]? with
      | some b =>
        match b.insts[fr.pc]? with
        | some (.call c) =>
          decide (c.tail = tk) && decide (s.mem.blocks.size = n) &&
          match (letI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s with
          | .ret _ (.ok _, s') => decide (s'.mem.blocks.size = n')
          | _ => false
        | _ => false
      | none => false
    | none => false
  | _ => false

theorem of_callAtB {m : Module} {o : Orc} {x : MCfg} {tk : TailKind} {n n' : Nat}
    (h : callAtB m o x tk n n' = true) : CallStepAt m o x tk n n' := by
  unfold callAtB at h
  split at h
  · rename_i fr st s
    split at h
    · rename_i fn hfn
      split at h
      · rename_i b hb
        split at h
        · rename_i c hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨ht, hn⟩, hr⟩ := h
          split at hr
          · rename_i l y s' hrun
            simp only [decide_eq_true_eq] at hr
            exact ⟨fr, st, s, fn, b, c, l, y, s', rfl, hfn, hb, hi, ht, hrun, hn, hr⟩
          · cases hr
        · cases h
      · cases h
    · cases h
  · cases h

/-- The check at the `"todo"` run's configuration 1: the set-up returns a `.call`, its step (`init`)
continues, and `callAtB` holds at the configuration it reaches. -/
def callStep1B (m : Module) (o : Orc) (tk : TailKind) (n n' : Nat) : Bool :=
  match (mainSetupG m 0 (argcArgsL "todo")).run o St.init with
  | .ret _ (.ok c, s0) =>
    match machineT {} m o (.call c rootStack, s0) with
    | .ret _ (.inl x) => callAtB m o x tk n n'
    | _ => false
  | _ => false

/-- `callStep1B` read back: a reached configuration, with a well-formed memory (`wf_start6`, then
`init`'s `wfK`), at which `CallStepAt` holds. -/
theorem of_callStep1B {m : Module} {o : Orc} {tk : TailKind} {n n' : Nat}
    (h : callStep1B m o tk n n' = true) :
    ∃ x, ReachL m 0 (argcArgsL "todo") o x ∧ x.2.mem.Wf ∧ CallStepAt m o x tk n n' := by
  unfold callStep1B at h
  split at h
  · rename_i l c s0 hs
    split at h
    · rename_i l' x hm
      refine ⟨x, .step (.start hs) hm, ?_, of_callAtB h⟩
      letI : Who := Who.main
      have h1 := machineT_inl hm
      obtain ⟨fr, h2, -⟩ := run_map_ok h1
      change (init {} m c : M CallFrame).run _ s0 = _ at h2
      have := ((viewK_init (w := Who.main) {} m c).wfK).run (o := o) (s := s0) (wf_start6 hs)
      rw [h2] at this
      exact this
    · cases h
  · cases h

/-- **`sizeCallArm_of` at a `call` step** from a well-formed memory. -/
theorem size_of_callStepAt (hI : SizeIntrArmStmt) {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {o : Orc} {x : MCfg} {tk : TailKind}
    {n n' : Nat} (h : CallStepAt m o x tk n n') (hW : x.2.mem.Wf) : n' ≤ n := by
  obtain ⟨fr, st, s, fn, b, c, l, y, s', rfl, hfn, hb, hi, -, hrun, rfl, rfl⟩ := h
  exact sizeCallArm_of hI p m hp hc fr fn b c hfn hb hi o s s' l y hW hrun

attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void

set_option linter.unusedSimpArgs false

/-! ## Instance: a `tail` call (`tail_get.ll`) -/

def PT : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-lownew-call/tail_get.ll.v.ast"
def mT : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-lownew-call/tail_get.ll"
def VT : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/argc-drop-lownew-call/tail_get.ll.v.ast"

theorem inF6_PT : Equiv.Fragment.InF6 PT := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_PT : Equiv.Corr.lower PT = VT := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PT) =
      some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "get")) (callee_attrs PT) =
      some ([], [[]]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PT = C at h0 h1
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, PT, VT, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PT : Equiv.Corr.CorrP PT mT :=
  ⟨lower_PT ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule mT` takes four oracle answers. -/
theorem initTicks_mT : Equiv.Whole.F6OracleTick.initTicks mT = 4 := by decide +kernel

/-- `oracleOf6`'s shape at `mT`: `0` at the four `initModule` ticks, then `argv`'s two answers. -/
def oT : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

set_option maxRecDepth 100000 in
theorem checkT : callStep1B mT oT .tail 7 7 = true := by decide +kernel

/-- **Instance (`tail`)**: `tail_get.ll` is in F6 and `CorrP`; its `"todo"` run reaches `@main`'s
frame at `tail call @get`, whose `fnStep` (`beginCall`, `hideFrame fn ρ true`, `retAttrs`) returns
with 7 blocks before and after; `sizeCallArm_of` gives the bound there. -/
theorem tail_get_size (hI : SizeIntrArmStmt) : Equiv.Fragment.InF6 PT ∧ Equiv.Corr.CorrP PT mT ∧
    ∃ x, ReachL mT 0 (argcArgsL "todo") oT x ∧ x.2.mem.Wf ∧ CallStepAt mT oT x .tail 7 7 ∧ 7 ≤ 7 := by
  obtain ⟨x, hx, hW, hc⟩ := of_callStep1B checkT
  exact ⟨inF6_PT, corrP_PT, x, hx, hW, hc, size_of_callStepAt hI inF6_PT corrP_PT hc hW⟩

/-! ## Instance: a plain call of a declaration (`puts_global.ll`) -/

open Equiv.Whole.ArgvStrAccEnvArgsExamples (PG mG oG inF6_PG corrP_PG) in
set_option maxRecDepth 100000 in
theorem checkG : callStep1B mG oG .none 7 7 = true := by decide +kernel

open Equiv.Whole.ArgvStrAccEnvArgsExamples (PG mG oG inF6_PG corrP_PG) in
/-- **Instance (plain call)**: `puts_global.ll`'s reached `puts(@s)` (`c.tail = .none`, the
external arm of `beginCall`) keeps the block count at 7. -/
theorem puts_global_size (hI : SizeIntrArmStmt) : Equiv.Fragment.InF6 PG ∧ Equiv.Corr.CorrP PG mG ∧
    ∃ x, ReachL mG 0 (argcArgsL "todo") oG x ∧ x.2.mem.Wf ∧ CallStepAt mG oG x .none 7 7 ∧
      7 ≤ 7 := by
  obtain ⟨x, hx, hW, hc⟩ := of_callStep1B checkG
  exact ⟨inF6_PG, corrP_PG, x, hx, hW, hc, size_of_callStepAt hI inF6_PG corrP_PG hc hW⟩

/-! ## Mutation: a `byval` call (`byval_global.ll`) -/

def PB : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-lownew-call/byval_global.ll.v.ast"
def mB : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-lownew-call/byval_global.ll"

/-- A `byval` parameter and call-site attribute: outside F6. -/
theorem not_inF6_PB : ¬ Equiv.Fragment.InF6 PB := by decide +kernel

/-- `initModule mB` takes five oracle answers (`@g` takes one more). -/
theorem initTicks_mB : Equiv.Whole.F6OracleTick.initTicks mB = 5 := by decide +kernel

/-- `oracleOf6`'s shape at `mB`, then an answer for the `byval` copy's placement. -/
def oB : Orc :=
  ⟨fun n => if n = 5 then argvLow else if n = 6 then argvLow + 2^33
    else if n ≥ 7 then 2^20 + (n - 7) * 2^12 else 0, fun _ => 0⟩

set_option maxRecDepth 100000 in
theorem checkB : callStep1B mB oB .none 8 9 = true := by decide +kernel

/-- **Mutation**: outside F6, `byval_global.ll`'s reached call of `@f` (a `byval` argument) is a
`fnStep` from a well-formed memory that returns with the block count grown from 8 to 9. So
`SizeCallArmStmt`'s `InF6`/`CorrP` premises are load-bearing. -/
theorem byval_global_grows : ¬ Equiv.Fragment.InF6 PB ∧
    ∃ x, ReachL mB 0 (argcArgsL "todo") oB x ∧ x.2.mem.Wf ∧ CallStepAt mB oB x .none 8 9 ∧
      ¬ (9 ≤ 8) := by
  obtain ⟨x, hx, hW, hc⟩ := of_callStep1B checkB
  exact ⟨not_inF6_PB, x, hx, hW, hc, by decide⟩

end Equiv.Whole.ArgvStrLowNewRestCallExamples
