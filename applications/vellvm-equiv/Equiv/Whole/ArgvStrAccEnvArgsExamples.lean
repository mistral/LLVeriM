import Equiv.Whole.ArgvStrAccEnvArgs
import Equiv.Whole.ArgvStrEnvPoisonExamples

/-!
# Rule 6 for `callArgKeep`

`callArgKeepQ_of` (`ArgvStrAccEnvArgs`): in a related F6 module, at a call of a declaration whose
`beginCall {}` returned `tgt`, `tgt`'s first argument `v` is tied to the first operand's raw value
`w` at the same state: `Q w → Q v`, for any `Q` that poison satisfies and that implies a pointer.
`callArgKeep : CallArgKeepStmt` is its instance at `EnvQ` and a reached call.

**Instances** (reached call heads at `oracleOf6`-shaped stand-in oracles, as
`ArgvStrEnvPoisonExamples.oF` and `ArgvStrSimExamples.oM`):
* `puts_global_reached`: `puts_global.ll`, `puts(@s)`, configuration 1. Both `w` and `v` are `@s`'s
  pointer (block 1), which is `AccOff` at `sb` = `initModule`'s block count (5). The premise of the
  tie holds, so this is not vacuous, and `callArgKeepQ_of` gives `EnvQ sb v`.
* `free_poison_call_reached`: `free_poison.ll`, `free(ptr poison)`, configuration 1. `w` and `v`
  are `.ptr .poison`, the case F3.env's poison disjunct covers.

**Mutation** (`puts_argv0_reached`): `puts_argv0.ll`, `puts(argv[0])`, which is outside F6
(`FragmentX.libArgsOk` makes `puts`' argument a module global; `not_inF6_PA`). At its reached call
head (configuration 2), `beginCall` hands the env frame `argv[0]`'s string pointer, block `sb`, and
the raw operand is the same pointer. Neither is `EnvQ sb`: the premise `EnvQ sb w` fails, and so
does F3.env's conclusion at the env frame. That is the argument F3.env excludes.
The mutation targets the tie's antecedent, not the tie itself: a failing tie (an `EnvQ` operand
handed on as a non-`EnvQ` argument) needs a call site or parameter attribute that is not `{}`, so
that `checkArg` rewrites the value (e.g. `noundef`/`nonnull` checks, `byval` copies), and CorrP's
`callOkD5` (with `declOkD`) excludes every such attribute in F6.

The stand-in oracles answer `0` where `oracleOf6` answers Vellvm's addresses.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAccEnvArgsExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (at? reach_at opdVal? opdVal_of)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## The reached call, and its check -/

/-- **A reached call of the declaration `name`** at `x`, whose `beginCall {}` returned `tgt` with
first argument `v`, and whose first operand's raw value at the same state is `w`. -/
def CallArgAt (m : Module) (o : Orc) (x : MCfg) (name : String) (v w : Val) : Prop :=
  ∃ (fr0 : FnFrame) (st : List CallFrame) (s0 : St) (c : Call) (d : DeclId) (dc : Decl)
    (fnc : Func) (tgt : CallTarget) (a : Arg),
    x = (.exec (.fn fr0) st, s0) ∧ headInst m fr0 = some (.call c) ∧ c.callee = .external d ∧
    m.decls[d]? = some dc ∧ dc.name = name ∧ m.funcs[fr0.fn]? = some fnc ∧
    BeginCallTo m fnc fr0.env c o s0 tgt ∧ tgt.args.head? = some v ∧ c.args.head? = some a ∧
    OpdVal o s0 fr0.env a.val w

/-- The decidable form of `CallArgAt`. -/
def callArgB (m : Module) (o : Orc) (x : MCfg) (name : String) (v w : Val) : Bool :=
  match x with
  | (.exec (.fn fr0) _, s0) =>
    match headInst m fr0 with
    | some (.call c) =>
      match m.funcs[fr0.fn]? with
      | some fnc =>
        match c.callee with
        | .external d =>
          match m.decls[d]? with
          | some dc =>
            decide (dc.name = name) &&
            (match (letI : Who := Who.main;
                (beginCall {} m fnc fr0.env c : M (CallTarget ⊕ Val))).run o s0 with
              | .ret _ (.ok (.inl tgt), _) => decide (tgt.args.head? = some v)
              | _ => false) &&
            (match c.args.head? with
              | some a => decide (opdVal? o s0 fr0.env a.val = some w)
              | none => false)
          | none => false
        | _ => false
      | none => false
    | _ => false
  | _ => false

theorem of_callArgB {m : Module} {o : Orc} {x : MCfg} {name : String} {v w : Val}
    (h : callArgB m o x name v w = true) : CallArgAt m o x name v w := by
  unfold callArgB at h
  split at h
  · rename_i fr0 st s0
    split at h
    · rename_i c hh
      split at h
      · rename_i fnc hfn
        split at h
        · rename_i d hcal
          split at h
          · rename_i dc hdc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨hn, hb⟩, ha⟩ := h
            split at hb
            · rename_i l tgt s' hr
              simp only [decide_eq_true_eq] at hb
              split at ha
              · rename_i a hA
                simp only [decide_eq_true_eq] at ha
                exact ⟨fr0, st, s0, c, d, dc, fnc, tgt, a, rfl, hh, hcal, hdc, hn, hfn,
                  ⟨l, s', hr⟩, hb, hA, opdVal_of ha⟩
              · cases ha
            · cases hb
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **`callArgKeepQ_of` at a reached call**: the tie, read off a `CallArgAt`. -/
theorem keep_of_callArgAt {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {o : Orc} {x : MCfg} {name : String} {v w : Val}
    (h : CallArgAt m o x name v w) (sb : BlockId) : EnvQ sb w → EnvQ sb v := by
  obtain ⟨fr0, st, s0, c, d, dc, fnc, tgt, a, -, hh, hcal, -, -, hfn, hbc, hv, ha, hw⟩ := h
  obtain ⟨a', w', ha', hw', hk⟩ := callArgKeepQ_of (envQ_poison sb) (fun _ => envQ_ptr) hp hc o s0
    fr0 c d fnc tgt hh hcal hfn hbc v hv
  rw [ha] at ha'
  cases ha'
  obtain ⟨l, s', hr⟩ := hw
  obtain ⟨l', s'', hr'⟩ := hw'
  rw [hr] at hr'
  cases hr'
  exact hk

/-- `initModule`'s run returns, with `n` blocks. -/
def initBlocksB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init with
  | .ret _ (.ok (), s1) => decide (s1.mem.blocks.size = n)
  | _ => false

theorem of_initBlocksB {m : Module} {o : Orc} {n : Nat} (h : initBlocksB m o n = true) :
    ∃ l s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1) ∧
      s1.mem.blocks.size = n := by
  unfold initBlocksB at h
  split at h
  · rename_i l s1 hr
    exact ⟨l, s1, hr, by simpa using h⟩
  · cases h

/-- The whole check at configuration `k` of the `"todo"` run. -/
def checkB (m : Module) (o : Orc) (nb k : Nat) (name : String) (v w : Val) : Bool :=
  initBlocksB m o nb &&
  match at? m "todo" o k with
  | some x => callArgB m o x name v w
  | none => false

theorem of_checkB {m : Module} {o : Orc} {nb k : Nat} {name : String} {v w : Val}
    (h : checkB m o nb k name v w = true) :
    (∃ l s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret l (.ok (), s1) ∧ s1.mem.blocks.size = nb) ∧
    ∃ x, ReachL m 0 (argcArgsL "todo") o x ∧ CallArgAt m o x name v w := by
  unfold checkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  refine ⟨of_initBlocksB hi, ?_⟩
  split at h
  · rename_i x hx
    exact ⟨x, reach_at hx, of_callArgB h⟩
  · cases h

attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void
  Equiv.Whole.ExamplesRunCommon.t2d_Array

set_option linter.unusedSimpArgs false

/-! ## Instance 1: `puts(@s)` -/

def PG : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-accenv/puts_global.ll.v.ast"
def mG : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-accenv/puts_global.ll"
def VG : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/argc-drop-accenv/puts_global.ll.v.ast"

theorem inF6_PG : Equiv.Fragment.InF6 PG := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_PG : Equiv.Corr.lower PG = VG := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PG) =
      some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs PG) =
      some ([], [[]]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PG = C at h0 h1
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, PG, VG, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PG : Equiv.Corr.CorrP PG mG :=
  ⟨lower_PG ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule mG` takes four oracle answers (`@s` takes one). -/
theorem initTicks_mG : Equiv.Whole.F6OracleTick.initTicks mG = 4 := by decide +kernel

/-- `oracleOf6`'s shape at `mG`: `0` at the four `initModule` ticks, then `argv`'s two answers. -/
def oG : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

/-- `@s`'s pointer. -/
def gS : Val := .ptr (.val ⟨1, 0, []⟩)

set_option maxRecDepth 100000 in
theorem checkG : checkB mG oG 5 1 "puts" gS gS = true := by decide +kernel

theorem envQ_gS : EnvQ 5 gS := .inl (.inl ⟨_, rfl, by decide⟩)

/-- **Instance**: `puts_global.ll` is in F6 and `CorrP`; its `"todo"` run at `oG` reaches the call
`puts(@s)`, whose `beginCall` hands `@s`'s pointer on; the raw operand is the same pointer, which is
`EnvQ` at `sb` = `initModule`'s block count, and `callArgKeepQ_of` gives `EnvQ sb` of the argument. -/
theorem puts_global_reached : Equiv.Fragment.InF6 PG ∧ Equiv.Corr.CorrP PG mG ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mG : M Unit)).run oG St.init = .ret l (.ok (), s1) ∧
      ReachL mG 0 (argcArgsL "todo") oG x ∧ CallArgAt mG oG x "puts" gS gS ∧
      EnvQ s1.mem.blocks.size gS := by
  obtain ⟨⟨l, s1, hi, hn⟩, x, hx, hc⟩ := of_checkB checkG
  have hw : EnvQ s1.mem.blocks.size gS := hn ▸ envQ_gS
  exact ⟨inF6_PG, corrP_PG, l, s1, x, hi, hx, hc, keep_of_callArgAt inF6_PG corrP_PG hc _ hw⟩

/-! ## Instance 2: `free(ptr poison)` -/

open Equiv.Whole.ArgvStrEnvPoisonExamples (PF mF oF inF6_PF corrP_PF) in
set_option maxRecDepth 100000 in
theorem checkF : checkB mF oF 4 1 "free" (.ptr .poison) (.ptr .poison) = true := by decide +kernel

open Equiv.Whole.ArgvStrEnvPoisonExamples (PF mF oF inF6_PF corrP_PF) in
/-- **Instance**: `free_poison.ll`'s reached call `free(ptr poison)`: the raw operand and the
argument `beginCall` hands on are both `.ptr .poison`, `EnvQ` at every `sb` by the poison
disjunct. -/
theorem free_poison_call_reached : Equiv.Fragment.InF6 PF ∧ Equiv.Corr.CorrP PF mF ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mF : M Unit)).run oF St.init = .ret l (.ok (), s1) ∧
      ReachL mF 0 (argcArgsL "todo") oF x ∧ CallArgAt mF oF x "free" (.ptr .poison) (.ptr .poison) ∧
      EnvQ s1.mem.blocks.size (.ptr .poison) := by
  obtain ⟨⟨l, s1, hi, -⟩, x, hx, hc⟩ := of_checkB checkF
  exact ⟨inF6_PF, corrP_PF, l, s1, x, hi, hx, hc,
    keep_of_callArgAt inF6_PF corrP_PF hc _ (envQ_poison _)⟩

/-! ## Mutation: `puts(argv[0])` -/

def PA : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-accenv/puts_argv0.ll.v.ast"
def mA : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-accenv/puts_argv0.ll"

/-- `puts(argv[0])` is outside F6: `puts`' argument must be a module global. -/
theorem not_inF6_PA : ¬ Equiv.Fragment.InF6 PA := by decide +kernel

theorem initTicks_mA : Equiv.Whole.F6OracleTick.initTicks mA = 3 := by decide +kernel

/-- `oracleOf6`'s shape at `mA`. -/
def oA : Orc := ⟨fun n => if n = 3 then argvLow else if n = 4 then argvLow + 2^33 else 0, fun _ => 0⟩

/-- `argv[0]`'s string pointer: block `sb` = 4. -/
def argv0 : Val := .ptr (.val ⟨4, 0, []⟩)

set_option maxRecDepth 100000 in
theorem checkA : checkB mA oA 4 2 "puts" argv0 argv0 = true := by decide +kernel

theorem not_envQ_argv0 : ¬ EnvQ 4 argv0 := by
  rintro ((⟨r, hr, hb⟩ | h) | h | ⟨r, s, st, h⟩)
  · cases hr; exact hb (by decide)
  · cases h
  · cases h
  · cases h

/-- **Mutation**: outside F6, `puts(argv[0])`'s reached call hands the env frame `argv[0]`'s string
pointer, in block `sb` (= `initModule`'s block count). Neither the raw operand nor the argument is
`EnvQ sb`: the premise F3.env's call side (`StrAccCall`) gives fails here, and so does F3.env. -/
theorem puts_argv0_reached : ¬ Equiv.Fragment.InF6 PA ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mA : M Unit)).run oA St.init = .ret l (.ok (), s1) ∧
      ReachL mA 0 (argcArgsL "todo") oA x ∧ CallArgAt mA oA x "puts" argv0 argv0 ∧
      ¬ EnvQ s1.mem.blocks.size argv0 := by
  obtain ⟨⟨l, s1, hi, hn⟩, x, hx, hc⟩ := of_checkB checkA
  exact ⟨not_inF6_PA, l, s1, x, hi, hx, hc, hn ▸ not_envQ_argv0⟩

end Equiv.Whole.ArgvStrAccEnvArgsExamples
