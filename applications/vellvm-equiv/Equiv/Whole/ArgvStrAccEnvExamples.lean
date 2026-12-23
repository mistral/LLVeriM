import Equiv.Whole.ArgvStrAccEnvCall
import Equiv.Whole.ArgvStrAccEnvArgsExamples

/-!
# Rule 6 for F3.env at an environment frame

`StrAccEnvStmt` (`ArgvStrAccEnv`, proved through `strAccEnv_of_call` from `StrAccCall`) concludes
`StrAccEnvAt m sb x` at every reached configuration: an acting `free`/`puts` environment frame's
first argument is `FreeArgOk sb`. `ArgvStrAccEnvArgsExamples` exercises the call-head half
(`CallArgAt`). Here the conclusion is exercised at a reached acting environment frame, and the
route `strAccEnv_of_call_of` takes to it is run there.

**Program.** `argc-drop-chain-pin-decl/argc_malloc_free.ll` (`PMF`/`mMF`): `@main(argc, argv)` calls
`@malloc(i64 16)`, stores `%argc` through the result, calls `@free` on it and returns `%argc`. It is
the fixture with the `align 4` on the store
(the same bytes on both branches): without it the store is outside F3 (`FragmentX.accessAnnOk`,
D-0003) and the program is not in F6. With it, it is in F6 (`inF6_PMF`) and in `CorrP` (`corrP_PMF`). `oP` has `oracleOf6`'s
shape at `mMF`: `initModule` takes `initTicks = 4` answers (`initTicks_mMF`), which are `0`, then
come `argv`'s two answers at `argvLow` and `argvLow + 2^33`, as `ArgvStrAccEnvArgsExamples.oG`. The
`initModule` run has 5 blocks, so `sb = 5` and `argv`'s blocks are 5 and 6; `malloc`'s block is 7.
(`malloc0_free.ll` is not used: `free(malloc(0))` is D-0004, UB in Vellvm.)

**Instance** (`free_env_reached`): configuration 8 of the `"todo"` run at `oP` is an acting `free`
environment frame (`FreeEnvAt`) whose first argument is `malloc`'s pointer `p7` (block 7).
* `StrAccEnvAt mMF sb` holds there, by `FreeArgOk`'s `AccOff` disjunct (block 7 is off `argv`'s
  blocks 5 and 6), and the frame's argument is that disjunct's value, so the conclusion is not
  vacuous.
* The route: `envCallSite_of_reach` (`siteInv_reach`, the invariant behind `envArgs_callSite`) gives
  the frame's call site `EnvCallSite`, and configuration 6 is the reached call head `free(%p)`
  (`CallArgAt`, the check) whose raw operand and `beginCall` argument are both `p7`, which is
  `FreeArgOk sb` (`StrAccCall`'s conclusion there); `keep_of_callArgAt` (`callArgKeepQ_of`) carries it
  to the argument.

**Mutation** (`puts_argv0_env`): `puts_argv0.ll` (`PA`/`mA`/`oA`), `puts(argv[0])`, is
outside F6 (`not_inF6_PA`: `FragmentX.libArgsOk` makes `puts`' argument a module global). Its
configuration 4 is an acting `puts` environment frame whose first argument is `argv[0]`'s string
pointer, in block `sb` = 4. That argument is not `FreeArgOk sb` (`not_envQ_argv0`), so
`StrAccEnvAt mA sb` fails at that reached frame: the conclusion of `StrAccEnvStmt` is false once the
`InF6` premise is dropped.

The stand-in oracles answer `0` where `oracleOf6` answers Vellvm's addresses, as in
`ArgvStrAccEnvArgsExamples`; `StrCtx` at `oracleOf6` needs `RunHypF6`, which these fixtures do not
carry (`StrAccEnvStmt`'s `OnReach` reading at a corpus program comes with rule 6).

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAccEnvExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (at? reach_at)
open Equiv.Whole.ArgvStrAccEnvArgsExamples (CallArgAt checkB of_checkB keep_of_callArgAt PA mA oA argv0
  not_inF6_PA not_envQ_argv0)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## An acting `free`/`puts` frame, and `StrAccEnvAt` there -/

/-- **An acting environment frame of the declaration `name`** at `x`, whose first argument is
`v`. -/
def FreeEnvAt (m : Module) (x : MCfg) (name : String) (v : Val) : Prop :=
  ∃ (e : EnvFrame) (st : List CallFrame) (dc : Decl), x.1 = .exec (.env e) st ∧ e.exit = none ∧
    m.decls[e.decl]? = some dc ∧ dc.name = name ∧ e.args.head? = some v

/-- The decidable form of `FreeEnvAt`. -/
def freeEnvB (m : Module) (x : MCfg) (name : String) (v : Val) : Bool :=
  match x with
  | (.exec (.env e) _, _) =>
    e.exit.isNone &&
      (match m.decls[e.decl]? with
        | some dc => decide (dc.name = name)
        | none => false) &&
      decide (e.args.head? = some v)
  | _ => false

theorem of_freeEnvB {m : Module} {x : MCfg} {name : String} {v : Val}
    (h : freeEnvB m x name v = true) : FreeEnvAt m x name v := by
  unfold freeEnvB at h
  split at h
  · rename_i e st s
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hex, hd⟩, ha⟩ := h
    split at hd
    · rename_i dc hdc
      simp only [decide_eq_true_eq] at hd
      exact ⟨e, st, dc, rfl, hex, hdc, hd, ha⟩
    · cases hd
  · cases h

/-- At an acting `free`/`puts` frame with argument `v`, `StrAccEnvAt sb` is `FreeArgOk sb v`:
the direction that gives it. -/
theorem strAccEnvAt_of {m : Module} {x : MCfg} {name : String} {v : Val} {sb : BlockId}
    (h : FreeEnvAt m x name v) (hv : FreeArgOk sb v) : StrAccEnvAt m sb x := by
  obtain ⟨e, st, dc, hx, -, -, -, ha⟩ := h
  intro e' st' dc' hx' _ _ _ v' hv'
  rw [hx] at hx'
  cases hx'
  rw [ha] at hv'
  cases hv'
  exact hv

/-- At an acting `free`/`puts` frame with argument `v`, `StrAccEnvAt sb` is `FreeArgOk sb v`:
the direction that refutes it. -/
theorem not_strAccEnvAt_of {m : Module} {x : MCfg} {name : String} {v : Val} {sb : BlockId}
    (h : FreeEnvAt m x name v) (hn : name = "free" ∨ name = "puts") (hv : ¬ FreeArgOk sb v) :
    ¬ StrAccEnvAt m sb x := by
  obtain ⟨e, st, dc, hx, hex, hdc, hname, ha⟩ := h
  intro hA
  exact hv (hA e st dc hx hex hdc (hname ▸ hn) v ha)

/-- **The call site of a reached acting environment frame**, in an F6 module at any oracle: the
second half of `siteInv_reach`, in `EnvCallSite`'s form (as `envArgs_callSite` reads it). -/
theorem envCallSite_of_reach {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {o : Orc}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {x : MCfg}
    (hx : ReachL m f (argcArgsL "todo") o x) {e : EnvFrame} {st : List CallFrame}
    (hxe : x.1 = .exec (.env e) st) (hex : e.exit = none) : EnvCallSite m f o e st := by
  obtain ⟨tgt, ⟨fr, st', fr0, s0, c, fnc, rfl, hr0, h1, h2, h3, h4, hh, hcal, hfn, hbc⟩, hargs⟩ :=
    (siteInv_reach hp hc hx).2 e st hxe hex
  exact ⟨fr, st', fr0, s0, c, fnc, tgt, rfl, hr0, h1, h2, h3, h4, hh, hcal, hfn, hbc, hargs⟩

attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void
  Equiv.Whole.ExamplesRunCommon.t2d_Array

set_option linter.unusedSimpArgs false

/-! ## Instance: `argc_malloc_free.ll`'s `free` frame -/

def PMF : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll.v.ast"
def mMF : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll"
def VMF : Equiv.Corr.VProg :=
  vellvm_prog% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll.v.ast"

theorem inF6_PMF : Equiv.Fragment.InF6 PMF := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_PMF : Equiv.Corr.lower PMF = VMF := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PMF) =
      some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs PMF) =
      some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs PMF) =
      some ([], [[]]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PMF = C at h0 h1 h2
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, PMF, VMF, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PMF : Equiv.Corr.CorrP PMF mMF :=
  ⟨lower_PMF ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule mMF` takes four oracle answers. -/
theorem initTicks_mMF : Equiv.Whole.F6OracleTick.initTicks mMF = 4 := by decide +kernel

/-- `oracleOf6`'s shape at `mMF`: `0` at the four `initModule` ticks, then `argv`'s two answers. -/
def oP : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

/-- `malloc`'s pointer: block 7. -/
def p7 : Val := .ptr (.val ⟨7, 0, []⟩)

/-- The whole check: `initModule` has 5 blocks, configuration 6 is the call head `free(%p)` with
raw operand and argument `p7`, and configuration 8 is the acting `free` frame with argument `p7`. -/
def checkMF : Bool :=
  checkB mMF oP 5 6 "free" p7 p7 &&
  match at? mMF "todo" oP 8 with
  | some x => freeEnvB mMF x "free" p7
  | none => false

set_option maxRecDepth 100000 in
theorem checkMF_eq : checkMF = true := by decide +kernel

/-- `p7` is off `argv`'s blocks 5 and 6: `FreeArgOk`'s `AccOff` disjunct. -/
theorem freeArgOk_p7 : FreeArgOk 5 p7 := .inl (.inl ⟨_, rfl, by decide⟩)

/-- **Instance**: `argc_malloc_free.ll` is in F6 and in `CorrP`. At `oracleOf6`'s shape `oP`, the
`"todo"` run reaches an acting `free` environment frame whose argument is `malloc`'s pointer `p7`.
There `StrAccEnvAt` holds at `sb` = `initModule`'s block count, with the frame's call site
(`EnvCallSite`, from `siteInv_reach`); and the reached call head `free(%p)` hands on `p7` with a
`FreeArgOk` raw operand, which `keep_of_callArgAt` carries to the argument (the two halves
`strAccEnv_of_call_of` composes). -/
theorem free_env_reached : Equiv.Fragment.InF6 PMF ∧ Equiv.Corr.CorrP PMF mMF ∧
    ∃ (l : List Event) (s1 : St) (x y : MCfg) (e : EnvFrame) (st : List CallFrame),
      (letI : Who := Who.main; (IR.initModule mMF : M Unit)).run oP St.init = .ret l (.ok (), s1) ∧
      ReachL mMF 0 (argcArgsL "todo") oP x ∧ FreeEnvAt mMF x "free" p7 ∧
      x.1 = .exec (.env e) st ∧ EnvCallSite mMF 0 oP e st ∧
      FreeArgOk s1.mem.blocks.size p7 ∧ StrAccEnvAt mMF s1.mem.blocks.size x ∧
      ReachL mMF 0 (argcArgsL "todo") oP y ∧ CallArgAt mMF oP y "free" p7 p7 := by
  have h := checkMF_eq
  unfold checkMF at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  obtain ⟨⟨l, s1, hi, hn⟩, y, hy, hca⟩ := of_checkB hc
  split at h
  · rename_i x hx
    have hf := of_freeEnvB h
    obtain ⟨e, st, dc, hxe, hex, -, -, -⟩ := id hf
    have hok : FreeArgOk s1.mem.blocks.size p7 :=
      keep_of_callArgAt inF6_PMF corrP_PMF hca _ (hn ▸ freeArgOk_p7)
    exact ⟨inF6_PMF, corrP_PMF, l, s1, x, y, e, st, hi, reach_at hx, hf, hxe,
      envCallSite_of_reach inF6_PMF corrP_PMF (reach_at hx) hxe hex, hok, strAccEnvAt_of hf hok,
      hy, hca⟩
  · cases h

/-! ## Mutation: `puts(argv[0])`'s environment frame -/

/-- The check: `initModule mA` has 4 blocks, and configuration 4 is the acting `puts` frame with
argument `argv[0]`'s string pointer. -/
def checkA : Bool :=
  Equiv.Whole.ArgvStrAccEnvArgsExamples.initBlocksB mA oA 4 &&
  match at? mA "todo" oA 4 with
  | some x => freeEnvB mA x "puts" argv0
  | none => false

set_option maxRecDepth 100000 in
theorem checkA_eq : checkA = true := by decide +kernel

/-- **Mutation**: outside F6, `puts(argv[0])`'s run reaches an acting `puts` environment frame whose
argument is `argv[0]`'s string pointer, in block `sb` = `initModule`'s block count. It is not
`FreeArgOk sb`, so `StrAccEnvAt` fails at that reached frame. -/
theorem puts_argv0_env : ¬ Equiv.Fragment.InF6 PA ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mA : M Unit)).run oA St.init = .ret l (.ok (), s1) ∧
      ReachL mA 0 (argcArgsL "todo") oA x ∧ FreeEnvAt mA x "puts" argv0 ∧
      ¬ FreeArgOk s1.mem.blocks.size argv0 ∧ ¬ StrAccEnvAt mA s1.mem.blocks.size x := by
  have h := checkA_eq
  unfold checkA at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  obtain ⟨l, s1, hr, hn⟩ := Equiv.Whole.ArgvStrAccEnvArgsExamples.of_initBlocksB hi
  split at h
  · rename_i x hx
    have hf := of_freeEnvB h
    have hno : ¬ FreeArgOk s1.mem.blocks.size argv0 := hn ▸ not_envQ_argv0
    exact ⟨not_inF6_PA, l, s1, x, hr, reach_at hx, hf, hno,
      not_strAccEnvAt_of hf (.inr rfl) hno⟩
  · cases h

end Equiv.Whole.ArgvStrAccEnvExamples
