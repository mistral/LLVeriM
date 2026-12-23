import Equiv.Whole.ArgvStrAccessFreeReachedExamples

/-!
# Rule 6 for the poison disjunct of `AccOffP`

F3's `StrAcc.inst` uses `AccOffP` rather than `AccOff`. A poison access address is allowed, since
its access is UB on both sides and reads no block. The `.mem` piece takes that disjunct too:
`MemStrHyp.acc` admits `v = .ptr .poison`. This file gives a reached instance for the disjunct.
That is a reached access where `AccOffP` holds and `AccOff` fails, and whose `.mem` step is UB on
both runs.

**Programs.** These are the argc-drop vtap's rule-6 probes for the poison disjunct.
* `poison_load.ll` (`PP`/`mP`): `@main` loads through `ptr poison` (`load i32, ptr poison, align 4`);
* `undef_store.ll` (`PU`/`mU`): `@main` stores `%argc` through `ptr undef`. LLVM2Lean evaluates the
  constant `undef` pointer to `.ptr .poison`.
Both are in F6 (`inF6_PP`, `inF6_PU`; the alignment is explicit) and in `CorrP` (`corrP_PP`,
`corrP_PU`, the checker at `lower_PP`/`lower_PU`).

`oP` has `oracleOf6`'s shape at both modules. `initModule` takes `initTicks = 2` answers, which are
`0` (`initTicks_mP`, `initTicks_mU`). Then come `argv`'s two answers, at `argvLow` and
`argvLow + 2^33`. This is `ArgvStrSimExamples.oM`'s shape. `oracleOf6` itself is noncomputable, so
the kernel runs `oP`.

* **Instances** (`poison_load_reached`, `undef_store_reached`): one machine step after the `"todo"`
  set-up reaches `@main`'s frame at its access. The step after the `"x"` set-up reaches the same
  machine component. At that configuration (`PoisonAt`):
  * the kind is `.mem`, and the state is on the fast path (`accessFree`);
  * the access operand evaluates to `.ptr .poison`, and only to that;
  * the `machineT {}` step is UB "memory access through a poison pointer" on both runs, with no
    events and the state unchanged.
  From `PoisonAt`:
  * F3's `StrAcc.inst` conclusion holds, by the poison disjunct (`accOffP_of_poisonAt`);
  * `MemStrHyp` holds, by its `.inr` disjunct (`memStrHyp_of_poisonAt`);
  * `StepStrSim`'s conclusion holds between `x` and its `PoisonAt` partner `x'` when they are
    `MCfgStrEq sb` (`stepStr_of_poisonAt`): both ends are the same UB, with no events and
    `ArgvStrEq` states. That is the case of `stepStrOn_mem` that consumes the disjunct, shown at
    the reached `"x"` partner. The generic case is `stepStrOn_mem`'s: every `MCfgStrEq` partner
    steps to the same UB. It needs `machineT`'s congruence under `ArgvStrEq`, which is the
    `.mem` proof itself.
* **Mutation** (`not_accOff_of_poisonAt`, collected in `poison_load_mem` / `undef_store_mem`): the
  F3 statement that every access operand's value is `AccOff` fails at the reached head, at every
  `sb`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepMemPoisonExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrAccessFreeReachedExamples (stepsL reachL_stepsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## The probes -/

def PP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-vtap/poison_load.ll.v.ast"
def mP : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-vtap/poison_load.ll"
def PU : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-vtap/undef_store.ll.v.ast"
def mU : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-vtap/undef_store.ll"

theorem inF6_PP : Equiv.Fragment.InF6 PP := by decide +kernel
theorem inF6_PU : Equiv.Fragment.InF6 PU := by decide +kernel

@[local simp] private theorem typ_to_dtyp_I' (env) (sz) :
    typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Pointer' (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem typ_to_dtyp_Function' (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

set_option linter.unusedSimpArgs false

def VP : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/argc-drop-vtap/poison_load.ll.v.ast"
def VU : Equiv.Corr.VProg := vellvm_prog% "docs/hypotheses/argc-drop-vtap/undef_store.ll.v.ast"

set_option maxRecDepth 10000 in
/-- `lower PP` is the Vellvm program `VP` (as `MemF6InitF6Ext6ArgcExamples.lower_PC`). -/
theorem lower_PP : Equiv.Corr.lower PP = VP := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PP) =
      some ([], [[], []]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PP = C at h0
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, PP, VP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 10000 in
/-- `lower PU` is the Vellvm program `VU`. -/
theorem lower_PU : Equiv.Corr.lower PU = VU := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PU) =
      some ([], [[], []]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PU = C at h0
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0
  simp [h0, PU, VU, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PP : Equiv.Corr.CorrP PP mP :=
  ⟨lower_PP ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

theorem corrP_PU : Equiv.Corr.CorrP PU mU :=
  ⟨lower_PU ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule` takes two answers at each probe. -/
theorem initTicks_mP : Equiv.Whole.F6OracleTick.initTicks mP = 2 := by decide +kernel
theorem initTicks_mU : Equiv.Whole.F6OracleTick.initTicks mU = 2 := by decide +kernel
theorem mainIdx_mP : Equiv.Whole.mainIdx mP = some 0 := by decide +kernel
theorem mainIdx_mU : Equiv.Whole.mainIdx mU = some 0 := by decide +kernel

/-- `oracleOf6`'s shape at both probes: `initModule`'s two answers `0`, then `argv`'s two
(`ArgvStrSimExamples.oM`'s shape). -/
def oP : Orc :=
  ⟨fun n => if n = 2 then Equiv.Whole.F6.argvLow else if n = 3 then Equiv.Whole.F6.argvLow + 2 ^ 33
    else 0, fun _ => 0⟩

/-! ## The reached poison access -/

/-- LLVM2Lean's reason for a poison access. -/
def ubMsg : String := "memory access through a poison pointer"

/-- **A reached poison access on two runs**: `x` is at a function frame whose head instruction has
access operands. The kind is `.mem` and the state is on the fast path. Every access operand
evaluates to `.ptr .poison`, and only to it. `x'` has the same machine component. Both
`machineT {}` steps are UB `ubMsg`, with no events and the state unchanged. -/
def PoisonAt (m : Module) (o : Orc) (x x' : MCfg) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (i : Inst),
    x.1 = .exec (.fn fr) st ∧ headInst m fr = some i ∧ accOpds i ≠ [] ∧
    strKind m x.1 = .mem ∧ x.2.accessFree = true ∧
    (∀ op ∈ accOpds i, OpdVal o x.2 fr.env op (.ptr .poison)) ∧
    (∀ op ∈ accOpds i, ∀ v, OpdVal o x.2 fr.env op v → v = .ptr .poison) ∧
    x'.1 = x.1 ∧
    machineT {} m o x = .ret [] (.inr (.error (.ub ubMsg), x.2)) ∧
    machineT {} m o x' = .ret [] (.inr (.error (.ub ubMsg), x'.2))

/-- **F3's `StrAcc.inst` conclusion holds by the poison disjunct**, at every `sb`. -/
theorem accOffP_of_poisonAt {m : Module} {o : Orc} {x x' : MCfg} (h : PoisonAt m o x x')
    (sb : BlockId) : ∀ fr st i, x.1 = .exec (.fn fr) st → headInst m fr = some i →
      ∀ op ∈ accOpds i, ∀ v, OpdVal o x.2 fr.env op v → AccOffP sb v := by
  obtain ⟨fr, st, i, hx, hi, -, -, -, -, hval, -⟩ := h
  intro fr' st' i' hx' hi' op hop v hv
  rw [hx] at hx'
  cases hx'
  rw [hi] at hi'
  cases hi'
  exact .inr (hval op hop v hv)

/-- **Mutation: the pre-re-freeze F3 statement fails** at the reached head, at every `sb`. There,
every access operand's value had to be `AccOff`. -/
theorem not_accOff_of_poisonAt {m : Module} {o : Orc} {x x' : MCfg} (h : PoisonAt m o x x')
    (sb : BlockId) : ¬ ∀ fr st i, x.1 = .exec (.fn fr) st → headInst m fr = some i →
      ∀ op ∈ accOpds i, ∀ v, OpdVal o x.2 fr.env op v → AccOff sb v := by
  obtain ⟨fr, st, i, hx, hi, hne, -, -, hpo, -⟩ := h
  intro hold
  obtain ⟨op, hop⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨r, hr, -⟩ := hold fr st i hx hi op hop _ (hpo op hop)
  cases hr

/-- **`MemStrHyp` holds by its poison disjunct**, at every `sb`. -/
theorem memStrHyp_of_poisonAt {m : Module} {o : Orc} {x x' : MCfg} (h : PoisonAt m o x x')
    (sb : BlockId) : MemStrHyp m sb o x := by
  refine ⟨?_, ?_⟩
  · intro fr' st' i' hx' hi' op hop v hv
    obtain ⟨fr, st, i, hx, hi, -, -, -, -, hval, -⟩ := h
    rw [hx] at hx'
    cases hx'
    rw [hi] at hi'
    cases hi'
    exact .inr (hval op hop v hv)
  · obtain ⟨-, -, -, -, -, -, -, hf, -⟩ := h
    exact hf

/-- **`StepStrSim`'s conclusion at a reached poison access**, between `x` and its `PoisonAt` partner
`x'`: if they are `MCfgStrEq sb`, both steps end in the same UB with no events and `ArgvStrEq sb`
states. The partner's UB step is part of `PoisonAt`. This is not the generic case of every
`MCfgStrEq` partner, which is `stepStrOn_mem`'s. -/
theorem stepStr_of_poisonAt {m : Module} {o : Orc} {sb : BlockId} {x x' : MCfg}
    (h : PoisonAt m o x x') (hrel : MCfgStrEq sb x x') :
    (∀ l y, machineT {} m o x = .ret l y →
      ∃ y', machineT {} m o x' = .ret l y' ∧ StepStrRel sb y y') ∧
    (∀ d, machineT {} m o x = .div d → machineT {} m o x' = .div d) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hu, hu'⟩ := h
  refine ⟨fun l y hy => ?_, fun d hd => ?_⟩
  · rw [hu] at hy
    cases hy
    exact ⟨_, hu', rfl, hrel.2.1⟩
  · rw [hu] at hd
    cases hd

/-! ## The kernel check -/

/-- The access operand evaluates to `.ptr .poison`. -/
def poisonB (o : Orc) (s : St) (ρ : Env) (op : Opd) : Bool :=
  match (letI : Who := Who.main; (Opd.eval ρ op : M Val)).run o s with
  | .ret _ (.ok (.ptr .poison), _) => true
  | _ => false

theorem of_poisonB {o : Orc} {s : St} {ρ : Env} {op : Opd} (h : poisonB o s ρ op = true) :
    OpdVal o s ρ op (.ptr .poison) ∧ ∀ v, OpdVal o s ρ op v → v = .ptr .poison := by
  unfold poisonB at h
  split at h
  · rename_i l s' hrun
    refine ⟨⟨l, s', hrun⟩, fun v ⟨l', s'', hv⟩ => ?_⟩
    rw [hrun] at hv
    cases hv
    rfl
  · cases h

/-- The step is UB `ubMsg`, with no events and the state unchanged. -/
def ubB (m : Module) (o : Orc) (x : MCfg) : Bool :=
  match machineT {} m o x with
  | .ret [] (.inr (.error (.ub w), s')) => decide (w = ubMsg) && decide (s' = x.2)
  | _ => false

theorem of_ubB {m : Module} {o : Orc} {x : MCfg} (h : ubB m o x = true) :
    machineT {} m o x = .ret [] (.inr (.error (.ub ubMsg), x.2)) := by
  unfold ubB at h
  split at h
  · rename_i w s' hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hm
  · cases h

/-- One machine step after the `file` set-up at `oP`. -/
def reachB (m : Module) (file : String) : Option MCfg :=
  match (mainSetupG m 0 (argcArgsL file)).run oP St.init with
  | .ret _ (.ok c, s0) => stepsL m oP 1 (.call c rootStack, s0)
  | _ => none

theorem reachL_of_reachB {m : Module} {file : String} {x : MCfg} (h : reachB m file = some x) :
    ReachL m 0 (argcArgsL file) oP x := by
  unfold reachB at h
  split at h
  · rename_i l c s0 hs
    exact reachL_stepsL 1 (ReachL.start hs) h
  · cases h

/-- The decidable form of `PoisonAt`. -/
def poisonAtB (m : Module) (x x' : MCfg) : Bool :=
  match x with
  | (.exec (.fn fr) st, s) =>
    decide (strKind m (.exec (.fn fr) st) = .mem) && s.accessFree &&
      (match headInst m fr with
        | some i => decide (accOpds i ≠ []) && (accOpds i).all (poisonB oP s fr.env)
        | none => false) &&
      decide (x'.1 = .exec (.fn fr) st) && ubB m oP (.exec (.fn fr) st, s) && ubB m oP x'
  | _ => false

theorem of_poisonAtB {m : Module} {x x' : MCfg} (h : poisonAtB m x x' = true) :
    PoisonAt m oP x x' := by
  unfold poisonAtB at h
  split at h
  · rename_i fr st s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hk, hf⟩, hh⟩, hx'⟩, hu⟩, hu'⟩ := h
    split at hh
    · rename_i i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
      obtain ⟨hne, hall⟩ := hh
      exact ⟨fr, st, i, rfl, hi, hne, hk, hf, fun op hop => (of_poisonB (hall op hop)).1,
        fun op hop => (of_poisonB (hall op hop)).2, hx', of_ubB hu, of_ubB hu'⟩
    · cases hh
  · cases h

/-- The whole check at a module: `initModule` returns, and the configurations one step after the
`"todo"` and `"x"` set-ups are a `PoisonAt` pair. -/
def checkB (m : Module) : Bool :=
  (match (letI : Who := Who.main; (IR.initModule m : M Unit)).run oP St.init with
    | .ret _ (.ok (), _) => true
    | _ => false) &&
  match reachB m "todo", reachB m "x" with
  | some x, some x' => poisonAtB m x x'
  | _, _ => false

theorem of_checkB {m : Module} (h : checkB m = true) :
    ∃ (l : List Event) (s1 : St) (x x' : MCfg),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run oP St.init = .ret l (.ok (), s1) ∧
      ReachL m 0 (argcArgsL "todo") oP x ∧ ReachL m 0 (argcArgsL "x") oP x' ∧
      PoisonAt m oP x x' := by
  unfold checkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  split at hi
  · rename_i l s1 hinit
    split at h
    · rename_i x x' hx hx'
      exact ⟨l, s1, x, x', hinit, reachL_of_reachB hx, reachL_of_reachB hx', of_poisonAtB h⟩
    · cases h
  · cases hi

set_option maxRecDepth 100000 in
theorem checkB_mP : checkB mP = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem checkB_mU : checkB mU = true := by decide +kernel

/-! ## The instances -/

/-- **Instance (load)**: `poison_load.ll` is in F6 and in `CorrP`. At `oracleOf6`'s shape `oP`, the
`"todo"` and `"x"` runs reach a `PoisonAt` pair. -/
theorem poison_load_reached : Equiv.Fragment.InF6 PP ∧ Equiv.Corr.CorrP PP mP ∧
    ∃ (l : List Event) (s1 : St) (x x' : MCfg),
      (letI : Who := Who.main; (IR.initModule mP : M Unit)).run oP St.init = .ret l (.ok (), s1) ∧
      ReachL mP 0 (argcArgsL "todo") oP x ∧ ReachL mP 0 (argcArgsL "x") oP x' ∧
      PoisonAt mP oP x x' :=
  ⟨inF6_PP, corrP_PP, of_checkB checkB_mP⟩

/-- **Instance (store)**: `undef_store.ll`, likewise. -/
theorem undef_store_reached : Equiv.Fragment.InF6 PU ∧ Equiv.Corr.CorrP PU mU ∧
    ∃ (l : List Event) (s1 : St) (x x' : MCfg),
      (letI : Who := Who.main; (IR.initModule mU : M Unit)).run oP St.init = .ret l (.ok (), s1) ∧
      ReachL mU 0 (argcArgsL "todo") oP x ∧ ReachL mU 0 (argcArgsL "x") oP x' ∧
      PoisonAt mU oP x x' :=
  ⟨inF6_PU, corrP_PU, of_checkB checkB_mU⟩

/-- **The `.mem` consequences at a probe**, at `sb` = `initModule`'s block count. At the reached
`"todo"` configuration: `MemStrHyp` holds; F3's `AccOffP` conclusion holds and its old `AccOff` form
fails; the `"todo"` and `"x"` steps are the same UB with no events. -/
def MemPoisonAt (m : Module) : Prop :=
  ∃ (l : List Event) (s1 : St) (x x' : MCfg),
    (letI : Who := Who.main; (IR.initModule m : M Unit)).run oP St.init = .ret l (.ok (), s1) ∧
    ReachL m 0 (argcArgsL "todo") oP x ∧ ReachL m 0 (argcArgsL "x") oP x' ∧
    strKind m x.1 = .mem ∧ MemStrHyp m s1.mem.blocks.size oP x ∧
    (∀ fr st i, x.1 = .exec (.fn fr) st → headInst m fr = some i →
      ∀ op ∈ accOpds i, ∀ v, OpdVal oP x.2 fr.env op v → AccOffP s1.mem.blocks.size v) ∧
    (¬ ∀ fr st i, x.1 = .exec (.fn fr) st → headInst m fr = some i →
      ∀ op ∈ accOpds i, ∀ v, OpdVal oP x.2 fr.env op v → AccOff s1.mem.blocks.size v) ∧
    x'.1 = x.1 ∧
    machineT {} m oP x = .ret [] (.inr (.error (.ub ubMsg), x.2)) ∧
    machineT {} m oP x' = .ret [] (.inr (.error (.ub ubMsg), x'.2))

theorem memPoisonAt_of {m : Module}
    (h : ∃ (l : List Event) (s1 : St) (x x' : MCfg),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run oP St.init = .ret l (.ok (), s1) ∧
      ReachL m 0 (argcArgsL "todo") oP x ∧ ReachL m 0 (argcArgsL "x") oP x' ∧
      PoisonAt m oP x x') : MemPoisonAt m := by
  obtain ⟨l, s1, x, x', hi, hx, hx', hp⟩ := h
  have hp' := hp
  obtain ⟨_, _, _, -, -, -, hk, -, -, -, he, hu, hu'⟩ := hp'
  exact ⟨l, s1, x, x', hi, hx, hx', hk, memStrHyp_of_poisonAt hp _, accOffP_of_poisonAt hp _,
    not_accOff_of_poisonAt hp _, he, hu, hu'⟩

theorem poison_load_mem : MemPoisonAt mP := memPoisonAt_of poison_load_reached.2.2
theorem undef_store_mem : MemPoisonAt mU := memPoisonAt_of undef_store_reached.2.2

end Equiv.Whole.ArgvStrStepMemPoisonExamples
