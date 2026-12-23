import Equiv.Whole.ArgvStrLinkVMalloc
import Equiv.Whole.ArgvStrLockExamples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6 for `MallocCallSiteStmt`

`MallocCallSiteStmt` (`ArgvStrLinkV`) pairs a reached, unstarted `malloc` environment frame with a
reached call head: the head's first operand has the frame's size, and the frame's state has the
head's `int` tick and occupied ranges. A reached frame with its call site is required (the
equalities carry the transfer, `ArgvStrLinkVExamples.placeAt_*_matters`).

**Program.** `malloc_p2i.ll` (`PM`/`mM`, a vtap probe): `@main(i32 %argc, ptr %argv)` calls
`malloc(i64 16)` twice, then `ptrtoint`, `sub`, a store, two `free`s. It is in F6 (`inF6_PM`) and in
`CorrP` (`corrP_PM`). `oM2` has `oracleOf6`'s shape at `mM`: `initModule` takes `initTicks = 4`
answers (`initTicks_mM`), which are `0`, then `argv`'s two answers at `argvLow` and
`argvLow + 2^33`; it answers `0` where `oracleOf6` answers Vellvm's addresses (as
`ArgvStrSimExamples.oM`). The equality with `oracleOf6` is outside the statements, and so is
`StrCtx PM mM …`: its `RunHypF6 PM` is not proved for this probe. The examples exercise
`MallocCallSiteStmt`'s conclusion body and `mallocBeginKeep` on a real F6, `CorrP` module's run.

* **Instance** (`malloc_p2i_site`): the `"todo"` run's configuration 3 is the first `malloc`'s
  unstarted, non-exiting environment frame, with argument `.int 64 (.val 16)`, and configuration 1
  is its call head: `SiteAt` (the body of `MallocCallSiteStmt`'s conclusion) holds between them.
  The same holds for the second `malloc` (configurations 7 and 5).
* **Mutation** (`malloc_p2i_not_site`): the second `malloc`'s frame (configuration 7) is **not**
  `SiteAt`-paired with the first call head (configuration 1), although the head calls the same
  declaration with the same size operand: the first `malloc` moved the tick (6 to 8) and added an
  occupied range in between. So the tick and occupied equalities single out the frame's own call
  site.
* **`mallocBeginKeep` at a reached head** (`mallocBeginKeep_p2i`): at configuration 1, `beginCall`
  returns a target, and `mallocBeginKeep`'s conclusion holds there through `CorrP`'s decode of the
  module.

The concrete facts are kernel evaluations (`decide +kernel`). Nothing here is assumed by a proof.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrLinkVMallocExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (at? reach_at)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## The probe -/

def PM : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-vtap/malloc_p2i.ll.v.ast"
def mM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-vtap/malloc_p2i.ll"

theorem inF6_PM : Equiv.Fragment.InF6 PM := by decide +kernel

attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void

set_option linter.unusedSimpArgs false

def VM : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/argc-drop-vtap/malloc_p2i.ll.v.ast"

set_option maxRecDepth 10000 in
/-- `lower PM` is the Vellvm program `VM` (as `ArgvStrEnvPoisonExamples.lower_PF`). -/
theorem lower_PM : Equiv.Corr.lower PM = VM := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PM) =
      some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs PM) =
      some ([], [[]]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs PM) =
      some ([], [[]]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PM = C at h0 h1 h2
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, PM, VM, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PM : Equiv.Corr.CorrP PM mM :=
  ⟨lower_PM ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule mM` takes four oracle answers. -/
theorem initTicks_mM : Equiv.Whole.F6OracleTick.initTicks mM = 4 := by decide +kernel

theorem mainIdx_mM : Equiv.Whole.mainIdx mM = some 0 := by decide +kernel

/-- `oracleOf6`'s shape at `mM`: `0` at the four `initModule` ticks, then `argv`'s two answers at
`argvLow` and `argvLow + 2^33`. -/
def oM2 : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

/-! ## The pairing -/

/-- **An unstarted `malloc` frame of size `k` at `x`** (`MallocCallSiteStmt`'s premises on `x`). -/
def MallocEnvAt (m : Module) (x : MCfg) (k : BitVec 64) : Prop :=
  ∃ (e : EnvFrame) (st : List CallFrame) (dc : Decl), x.1 = .exec (.env e) st ∧ e.exit = none ∧
    e.started = false ∧ m.decls[e.decl]? = some dc ∧ dc.name = "malloc" ∧
    e.args.head? = some (.int 64 (.val k))

/-- **`MallocCallSiteStmt`'s conclusion body** between the frame at `x` and a call head at `y`. -/
def SiteAt (m : Module) (o : Orc) (x y : MCfg) (k : BitVec 64) : Prop :=
  ∃ (e : EnvFrame) (st : List CallFrame) (fr0 : FnFrame) (st0 : List CallFrame) (c : Call) (a : Arg),
    x.1 = .exec (.env e) st ∧
    y = (.exec (.fn fr0) st0, y.2) ∧ headInst m fr0 = some (.call c) ∧
    c.callee = .external e.decl ∧ c.args.head? = some a ∧
    OpdVal o y.2 fr0.env a.val (.int 64 (.val k)) ∧
    x.2.ticks.int = y.2.ticks.int ∧ x.2.mem.occupied = y.2.mem.occupied

/-! ## The kernel checks -/

/-- The decidable form of `MallocEnvAt`. -/
def mallocEnvB (m : Module) (k : BitVec 64) (x : MCfg) : Bool :=
  match x with
  | (.exec (.env e) _, _) =>
    e.exit.isNone && !e.started &&
      (match m.decls[e.decl]? with
        | some dc => decide (dc.name = "malloc")
        | none => false) &&
      decide (e.args.head? = some (.int 64 (.val k)))
  | _ => false

theorem of_mallocEnvB {m : Module} {k : BitVec 64} {x : MCfg} (h : mallocEnvB m k x = true) :
    MallocEnvAt m x k := by
  unfold mallocEnvB at h
  split at h
  · rename_i e st s
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hex, hst⟩, hd⟩, ha⟩ := h
    split at hd
    · rename_i dc hdc
      simp only [decide_eq_true_eq] at hd
      exact ⟨e, st, dc, rfl, hex, hst, hdc, hd, ha⟩
    · cases hd
  · cases h

/-- The decidable form of `SiteAt`. -/
def siteB (m : Module) (o : Orc) (k : BitVec 64) (x y : MCfg) : Bool :=
  match x, y with
  | (.exec (.env e) _, s), (.exec (.fn fr0) _, s0) =>
    match headInst m fr0 with
    | some (.call c) => decide (c.callee = .external e.decl) &&
      match c.args.head? with
      | some a =>
        (match (letI : Who := Who.main; (Opd.eval fr0.env a.val : M Val)).run o s0 with
          | .ret _ (.ok v, _) => decide (v = .int 64 (.val k))
          | _ => false) &&
        decide (s.ticks.int = s0.ticks.int) && decide (s.mem.occupied = s0.mem.occupied)
      | none => false
    | _ => false
  | _, _ => false

theorem of_siteB {m : Module} {o : Orc} {k : BitVec 64} {x y : MCfg} (h : siteB m o k x y = true) :
    SiteAt m o x y k := by
  obtain ⟨xm, s⟩ := x
  obtain ⟨ym, s0⟩ := y
  unfold siteB at h
  split at h
  · rename_i e st _ fr0 st0 _ hx hy
    cases hx; cases hy
    split at h
    · rename_i c hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hcal, h⟩ := h
      split at h
      · rename_i a ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hv, ht⟩, ho⟩ := h
        split at hv
        · rename_i l v s' hr
          simp only [decide_eq_true_eq] at hv
          subst hv
          exact ⟨e, st, fr0, st0, c, a, rfl, rfl, hc, hcal, ha, ⟨l, s', hr⟩, ht, ho⟩
        · cases hv
      · cases h
    · cases h
  · cases h

/-- The whole check: `initModule` returns; configurations 3 and 7 are unstarted `malloc(16)`
frames, paired with the call heads at 1 and 5; and 7 is not `siteB`-paired with 1. -/
def checkB : Bool :=
  (match (letI : Who := Who.main; (IR.initModule mM : M Unit)).run oM2 St.init with
    | .ret _ (.ok (), _) => true
    | _ => false) &&
  match at? mM "todo" oM2 1, at? mM "todo" oM2 3, at? mM "todo" oM2 5, at? mM "todo" oM2 7 with
  | some x1, some x3, some x5, some x7 =>
    mallocEnvB mM 16 x3 && mallocEnvB mM 16 x7 && siteB mM oM2 16 x3 x1 && siteB mM oM2 16 x7 x5 &&
      decide (x7.2.ticks.int ≠ x1.2.ticks.int) && decide (x7.2.mem.occupied ≠ x1.2.mem.occupied)
  | _, _, _, _ => false

set_option maxRecDepth 100000 in
theorem checkB_eq : checkB = true := by decide +kernel

/-! ## The instance and the mutation -/

/-- `SiteAt` needs the tick equality. -/
theorem not_siteAt_of_tick {m : Module} {o : Orc} {x y : MCfg} {k : BitVec 64}
    (h : x.2.ticks.int ≠ y.2.ticks.int) : ¬ SiteAt m o x y k := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩
  exact h ht

/-- **Instance**: `malloc_p2i.ll` is in F6 and in `CorrP`, with `@main` at index 0. At
`oracleOf6`'s shape `oM2`, the `"todo"` run reaches the first `malloc(16)`'s unstarted frame and its
call head, and `MallocCallSiteStmt`'s conclusion body holds between them; likewise for the second
`malloc`. -/
theorem malloc_p2i_site : Equiv.Fragment.InF6 PM ∧ Equiv.Corr.CorrP PM mM ∧
    Equiv.Whole.mainIdx mM = some 0 ∧
    ∃ (l : List Event) (s1 : St) (x1 x3 x5 x7 : MCfg),
      (letI : Who := Who.main; (IR.initModule mM : M Unit)).run oM2 St.init = .ret l (.ok (), s1) ∧
      ReachL mM 0 (argcArgsL "todo") oM2 x1 ∧ ReachL mM 0 (argcArgsL "todo") oM2 x3 ∧
      ReachL mM 0 (argcArgsL "todo") oM2 x5 ∧ ReachL mM 0 (argcArgsL "todo") oM2 x7 ∧
      MallocEnvAt mM x3 16 ∧ SiteAt mM oM2 x3 x1 16 ∧
      MallocEnvAt mM x7 16 ∧ SiteAt mM oM2 x7 x5 16 ∧
      ¬ SiteAt mM oM2 x7 x1 16 ∧ x7.2.mem.occupied ≠ x1.2.mem.occupied := by
  refine ⟨inF6_PM, corrP_PM, mainIdx_mM, ?_⟩
  have h := checkB_eq
  unfold checkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, h⟩ := h
  split at hi
  · rename_i l s1 hinit
    split at h
    · rename_i x1 x3 x5 x7 h1 h3 h5 h7
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨e3, e7⟩, s31⟩, s75⟩, ht⟩, ho⟩ := h
      exact ⟨l, s1, x1, x3, x5, x7, hinit, reach_at h1, reach_at h3, reach_at h5, reach_at h7,
        of_mallocEnvB e3, of_siteB s31, of_mallocEnvB e7, of_siteB s75, not_siteAt_of_tick ht, ho⟩
    · cases h
  · cases hi

/-- **Mutation**: the second `malloc`'s reached frame is not paired with the first call head, which
calls the same declaration with the same size: the tick moved between them. -/
theorem malloc_p2i_not_site : ∃ x1 x7, ReachL mM 0 (argcArgsL "todo") oM2 x1 ∧
    ReachL mM 0 (argcArgsL "todo") oM2 x7 ∧ MallocEnvAt mM x7 16 ∧ ¬ SiteAt mM oM2 x7 x1 16 := by
  obtain ⟨-, -, -, -, -, x1, -, -, x7, -, h1, -, -, h7, -, -, he7, -, hn, -⟩ := malloc_p2i_site
  exact ⟨x1, x7, h1, h7, he7, hn⟩

/-! ## A reached instance of `MallocBeginKeep` -/

/-- The decidable form of `mallocBeginKeep`'s premises at a call head `y`: the head is a call of the
`malloc` declaration, and `beginCall` (at the head's function and registers) returns a target. -/
def beginB (m : Module) (o : Orc) (y : MCfg) : Bool :=
  match y with
  | (.exec (.fn fr0) _, s0) =>
    match m.funcs[fr0.fn]? with
    | some fn =>
      match fn.blocks[fr0.blk]? with
      | some b =>
        match b.insts[fr0.pc]? with
        | some (.call c) =>
          match c.callee with
          | .external d =>
            match m.decls[d]? with
            | some dc => decide (dc.name = "malloc") &&
              match (letI : Who := Who.main; (beginCall {} m fn fr0.env c : M (CallTarget ⊕ Val))).run
                  o s0 with
              | .ret _ (.ok (.inl _), _) => true
              | _ => false
            | none => false
          | _ => false
        | _ => false
      | none => false
    | none => false
  | _ => false

/-- `MallocBeginKeep`'s premises at a call head, as a `Prop`. -/
def BeginAt (m : Module) (o : Orc) (y : MCfg) : Prop :=
  ∃ (fr0 : FnFrame) (st0 : List CallFrame) (fn : Func) (b : Block) (c : Call) (d : DeclId) (dc : Decl)
    (l : List Event) (tgt : CallTarget) (s' : St), y = (.exec (.fn fr0) st0, y.2) ∧
    m.funcs[fr0.fn]? = some fn ∧ fn.blocks[fr0.blk]? = some b ∧ b.insts[fr0.pc]? = some (.call c) ∧
    c.callee = .external d ∧ m.decls[d]? = some dc ∧ dc.name = "malloc" ∧
    (letI : Who := Who.main; (beginCall {} m fn fr0.env c : M (CallTarget ⊕ Val))).run o y.2 =
      .ret l (.ok (.inl tgt), s')

theorem of_beginB {m : Module} {o : Orc} {y : MCfg} (h : beginB m o y = true) : BeginAt m o y := by
  obtain ⟨ym, s0⟩ := y
  unfold beginB at h
  split at h
  · rename_i fr0 st0 _ hy
    cases hy
    split at h
    · rename_i fn hf
      split at h
      · rename_i b hb
        split at h
        · rename_i c hi
          split at h
          · rename_i d hcal
            split at h
            · rename_i dc hd
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨hn, h⟩ := h
              split at h
              · rename_i l tgt s' hr
                exact ⟨fr0, st0, fn, b, c, d, dc, l, tgt, s', rfl, hf, hb, hi, hcal, hd, hn, hr⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

set_option maxRecDepth 100000 in
theorem beginB_x1 : (match at? mM "todo" oM2 1 with
    | some x1 => beginB mM oM2 x1
    | none => false) = true := by decide +kernel

/-- **`mallocBeginKeep` at a reached call head**: at `malloc_p2i.ll`'s first call
head (configuration 1 of the `"todo"` run at `oM2`), `beginCall` returns a target, and
`mallocBeginKeep`'s conclusion holds there, through `CorrP`'s decode of the real module. -/
theorem mallocBeginKeep_p2i : ∃ x1, ReachL mM 0 (argcArgsL "todo") oM2 x1 ∧
    ∃ (fr0 : FnFrame) (st0 : List CallFrame) (fn : Func) (c : Call) (d : DeclId) (dc : Decl) (l : List Event) (tgt : CallTarget) (s' : St), x1 = (.exec (.fn fr0) st0, x1.2) ∧
      mM.funcs[fr0.fn]? = some fn ∧ c.callee = .external d ∧ mM.decls[d]? = some dc ∧ dc.name = "malloc" ∧
      (letI : Who := Who.main; (beginCall {} mM fn fr0.env c : M (CallTarget ⊕ Val))).run oM2 x1.2 =
        .ret l (.ok (.inl tgt), s') ∧
      s' = x1.2 ∧ (c.tail == .tail || c.tail == .musttail) = false ∧
      ∃ (a : Arg) (k : BitVec 64), c.args.head? = some a ∧
        tgt.args.head? = some (.int 64 (.val k)) ∧ OpdVal oM2 x1.2 fr0.env a.val (.int 64 (.val k)) := by
  have h := beginB_x1
  split at h
  · rename_i x1 hx
    obtain ⟨fr0, st0, fn, b, c, d, dc, l, tgt, s', hy, hf, hb, hi, hcal, hd, hn, hr⟩ := of_beginB h
    exact ⟨x1, reach_at hx, fr0, st0, fn, c, d, dc, l, tgt, s', hy, hf, hcal, hd, hn, hr,
      mallocBeginKeep PM mM inF6_PM corrP_PM fr0.fn fn fr0.blk fr0.pc b c d dc fr0.env oM2 x1.2 s' l
        tgt hf hb hi hcal hd hn hr⟩
  · cases h

end Equiv.Whole.ArgvStrLinkVMallocExamples
