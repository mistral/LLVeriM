import Equiv.Whole.ArgvStrLockExamples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6 for the poison disjunct of `StrAcc.env`

`StrAcc.env` (`ArgvStrLock`) at an acting `free` or `puts` environment frame has conclusion
`AccOffP sb v ∨ v = .ptr (.val Ptr.null)`, as `StrAcc.inst` shows, so `free`'s argument may also be
poison. `call void @free(ptr poison)`, `ptr undef` and a poison local are not excluded by any
`RunHypF6` clause (`GlueF4.BadFree` needs a `DVALUE_Pointer`; the run is UB on both sides). `puts`'
poison case is vacuous, because `FragmentX.libArgsOk` makes its argument a module global. (The body
is `FreeArgOk sb v`, which adds a third disjunct, `noprov` at address `0`; the poison disjunct used
here is unchanged.)

**Program.** `free_poison.ll` (`PF`/`mF`): `@main` calls `free(ptr poison)`. It has `inF6_PF` and is
in `CorrP` (`corrP_PF`, the checker at `lower_PF`). `oF` has `oracleOf6`'s shape at `mF`:
`initModule` takes `initTicks = 3` answers (`initTicks_mF`), which are `0`, then come `argv`'s two
answers, at `argvLow` and `argvLow + 2^33`. It answers `0` where `oracleOf6` answers Vellvm's
addresses, as `ArgvStrSimExamples.oM` does.

* **Instance** (`free_poison_reached`): configuration 3 (`at?`) is an acting `free` environment
  frame whose first argument is `.ptr .poison` (`EnvPoisonAt`). There, the new `StrAcc.env` body
  holds by the poison disjunct (`strAccEnv_of_envPoisonAt`).
* **Mutation** (`not_oldEnv_of_envPoisonAt`): the body `AccOff sb v ∨ null` fails at the same reached
  frame, at every `sb`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEnvPoisonExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (at? reach_at)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## The probe -/

def PF : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-accenv/free_poison.ll.v.ast"
def mF : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-accenv/free_poison.ll"

theorem inF6_PF : Equiv.Fragment.InF6 PF := by decide +kernel

attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void

set_option linter.unusedSimpArgs false

def VF : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/argc-drop-accenv/free_poison.ll.v.ast"

set_option maxRecDepth 10000 in
/-- `lower PF` is the Vellvm program `VF` (as `ArgvStrStepMemPoisonExamples.lower_PP`). -/
theorem lower_PF : Equiv.Corr.lower PF = VF := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PF) =
      some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs PF) =
      some ([], [[]]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PF = C at h0 h1
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, PF, VF, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PF : Equiv.Corr.CorrP PF mF :=
  ⟨lower_PF ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule mF` takes three oracle answers. -/
theorem initTicks_mF : Equiv.Whole.F6OracleTick.initTicks mF = 3 := by decide +kernel

/-- `oracleOf6`'s shape at `mF`: `0` at the three `initModule` ticks, then `argv`'s two answers at
`argvLow` and `argvLow + 2^33` (as `ArgvStrSimExamples.oM`, one tick later). -/
def oF : Orc := ⟨fun n => if n = 3 then argvLow else if n = 4 then argvLow + 2^33 else 0, fun _ => 0⟩
theorem mainIdx_mF : Equiv.Whole.mainIdx mF = some 0 := by decide +kernel

/-! ## The reached poison `free` frame -/

/-- **An acting `free` environment frame with a poison argument** at `x`. -/
def EnvPoisonAt (m : Module) (x : MCfg) : Prop :=
  ∃ (e : EnvFrame) (st : List CallFrame) (dc : Decl), x.1 = .exec (.env e) st ∧ e.exit = none ∧
    m.decls[e.decl]? = some dc ∧ dc.name = "free" ∧ e.args.head? = some (.ptr .poison)

/-- The `env` body of `StrAcc` at `x`, before the change: `AccOff sb v ∨ null`. -/
def OldEnvAt (m : Module) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ e st dc, x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc →
    (dc.name = "free" ∨ dc.name = "puts") → ∀ v, e.args.head? = some v →
      AccOff sb v ∨ v = .ptr (.val Ptr.null)

/-- The `env` body of `StrAcc` at `x`, as `ArgvStrLock` states it now (`FreeArgOk sb v`:
`AccOffP sb v ∨ null ∨ noprov 0`). -/
def NewEnvAt (m : Module) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ e st dc, x.1 = .exec (.env e) st → e.exit = none → m.decls[e.decl]? = some dc →
    (dc.name = "free" ∨ dc.name = "puts") → ∀ v, e.args.head? = some v → FreeArgOk sb v

/-- `NewEnvAt` is `StrAcc.env`'s field type: any `StrAcc` gives it. -/
theorem newEnvAt_of_strAcc {m : Module} {o : Orc} {sb : BlockId} {x : MCfg} (h : StrAcc m o sb x) :
    NewEnvAt m sb x := h.env

/-- An acting environment frame is one frame: its argument is the frame's. -/
private theorem args_eq {x : MCfg} {e e' : EnvFrame} {st st' : List CallFrame}
    (h : x.1 = .exec (.env e) st) (h' : x.1 = .exec (.env e') st') : e' = e := by
  rw [h] at h'
  cases h'
  rfl

/-- **The new body holds at a poison `free` frame**, by the poison disjunct, at every `sb`. -/
theorem strAccEnv_of_envPoisonAt {m : Module} {x : MCfg} (h : EnvPoisonAt m x) (sb : BlockId) :
    NewEnvAt m sb x := by
  obtain ⟨e, st, dc, hx, -, -, -, ha⟩ := h
  intro e' st' dc' hx' _ _ _ v hv
  rw [args_eq hx hx', ha] at hv
  cases hv
  exact Or.inl (Or.inr rfl)

/-- **Mutation: the pre-change body fails** at a poison `free` frame, at every `sb`. -/
theorem not_oldEnv_of_envPoisonAt {m : Module} {x : MCfg} (h : EnvPoisonAt m x) (sb : BlockId) :
    ¬ OldEnvAt m sb x := by
  obtain ⟨e, st, dc, hx, hex, hdc, hn, ha⟩ := h
  intro hold
  rcases hold e st dc hx hex hdc (.inl hn) _ ha with ⟨r, hr, -⟩ | hnull
  · cases hr
  · cases hnull

/-! ## The kernel check -/

/-- The decidable form of `EnvPoisonAt`. -/
def envPoisonB (m : Module) (x : MCfg) : Bool :=
  match x with
  | (.exec (.env e) _, _) =>
    e.exit.isNone &&
      (match m.decls[e.decl]? with
        | some dc => decide (dc.name = "free")
        | none => false) &&
      decide (e.args.head? = some (.ptr .poison))
  | _ => false

theorem of_envPoisonB {m : Module} {x : MCfg} (h : envPoisonB m x = true) : EnvPoisonAt m x := by
  unfold envPoisonB at h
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

/-- The whole check: `initModule` returns, and the `"todo"` run's configuration 3 is a poison `free`
frame. -/
def checkB : Bool :=
  (match (letI : Who := Who.main; (IR.initModule mF : M Unit)).run oF St.init with
    | .ret _ (.ok (), _) => true
    | _ => false) &&
  match at? mF "todo" oF 3 with
  | some x => envPoisonB mF x
  | none => false

set_option maxRecDepth 100000 in
theorem checkB_eq : checkB = true := by decide +kernel

/-! ## The instance -/

/-- **Instance**: `free_poison.ll` is in F6 and in `CorrP`. At `oracleOf6`'s shape `oF`, the `"todo"`
run reaches an acting `free` frame whose argument is poison. There the new `StrAcc.env` body holds
and the pre-change body fails, at `sb` = `initModule`'s block count. -/
theorem free_poison_reached : Equiv.Fragment.InF6 PF ∧ Equiv.Corr.CorrP PF mF ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mF : M Unit)).run oF St.init = .ret l (.ok (), s1) ∧
      ReachL mF 0 (argcArgsL "todo") oF x ∧ EnvPoisonAt mF x ∧
      NewEnvAt mF s1.mem.blocks.size x ∧ ¬ OldEnvAt mF s1.mem.blocks.size x := by
  refine ⟨inF6_PF, corrP_PF, ?_⟩
  have h := checkB_eq
  unfold checkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  split at hi
  · rename_i l s1 hinit
    split at h
    · rename_i x hx
      have hp := of_envPoisonB h
      exact ⟨l, s1, x, hinit, reach_at hx, hp, strAccEnv_of_envPoisonAt hp _,
        not_oldEnv_of_envPoisonAt hp _⟩
    · cases h
  · cases hi

end Equiv.Whole.ArgvStrEnvPoisonExamples
