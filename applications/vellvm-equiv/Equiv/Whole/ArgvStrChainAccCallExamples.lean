import Equiv.Whole.ArgvStrAccEnv
import Equiv.Whole.ArgvStrChainAccCall
import Equiv.Whole.ArgvStrLockExamples
import Equiv.Whole.ExamplesRunCommon

/-!
# Rule 6 for `StrAccCall`

`StrAccCall` (`ArgvStrAccEnv`) asks that at a function frame whose head calls `free` or `puts`, the
raw first operand is `FreeArgOk`: `AccOffP`, null, or a pointer without provenance at address `0`.

**Program.** `argc_free_i2p0.ll` (`PZ`/`mZ`): `@main` computes `%z = inttoptr i64 0 to ptr` and calls
`free(ptr %z)`. It is in F6 (`inF6_PZ`) and in `CorrP` (`corrP_PZ`, the checker at `lower_PZ`). `oZ`
has `oracleOf6`'s shape at `mZ` (`initTicks = 3`, then `argv`'s two answers), as
`ArgvStrEnvPoisonExamples.oF`.

* **Instance** (`free_i2p0_reached`): the `"todo"` run's configuration 2 (`at?`) is `@main` at its
  `free` call head, and the first operand evaluates to `.ptr (.noprov 0 ..)` (`NoprovFreeAt`). There
  `StrAccCall` holds at every `sb`, by `FreeArgOk`'s third disjunct (`strAccCall_of_noprovFreeAt`).
* **Mutation** (`not_oldCall_of_noprovFreeAt`): the body without that disjunct,
  `AccOffP sb v ∨ v = .ptr (.val Ptr.null)` (`OldCallAt`), fails at the same reached head, at every
  `sb`. That is why `FreeArgOk` has the `noprov 0` disjunct.
* **A heap block** (`malloc_free_reached`): `argc_malloc_free.ll` (`amfM`, at
  `oracleOf6`'s shape `oAMF`) reaches `@main`'s `free` head at configuration 6. Its first operand is
  the non-null `malloc(16)` pointer, in block `sb + 2` (`HeapFreeAt`). `StrAccCall` holds there by
  `AccOff` (`strAccCall_of_heapFreeAt`). Mutation (`not_strAccCall_of_heapFreeAt`): at `sb + 2`, where
  the `argv` blocks would cover the heap block, it fails at the same head.
* **The ChainF6 route** (`heapFree_off_argv_of_chainStmt`, `amf_strAccCall_of_chainStmt`):
  under `ChainStmt` and a `ChainSetting`, `strAccCall_of_chainStmt` gives
  `StrAccCall` at every reached configuration of the `"todo"` run at `oracleOf6`. With
  `not_strAccCall_of_heapFreeAt`, a reached heap `free` head then frees a block off the `argv` blocks.
  At `amfM` this is the ChainF6 side of `malloc_free_reached`. `ChainStmt` is
  `chainF6_reached` under its remaining Props.
* **The `puts` side** (`not_inF6_PA`): `puts_argv0.ll` (`argv[0]` passed to `puts`) is not in F6, so
  `InF6` (through `FragmentX.libArgsOk`, which makes `puts`' argument a module global) is the
  premise that excludes an `argv` pointer at a `puts` head.

**Scope.** Both instances run at oracles of `oracleOf6`'s shape (`oZ`, `oAMF`), not at
`oracleOf6 p m "todo"` itself. At `oracleOf6`, the ChainF6 route below is conditional on `ChainStmt`. The heap
instance's module is `argc_malloc_free.ll` with `align 4` on its store. Without `align`, the store
fails `FragmentX.accessAnnOk` (D-0003) and the program is not InF6. Its Vellvm side is
`ArgvStrAccEnvExamples.PMF`, with `inF6_PMF` and `corrP_PMF`. So the `ChainSetting` at `amfM`
that the ChainF6 route takes comes from `chainSetting_of_strCtx` at `PMF` once `RunHypF6 PMF`
holds. The `noprov 0` instance carries `InF6 PZ ∧ CorrP PZ mZ`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainAccCallEx

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx (at? reach_at)
open Equiv.Whole.F6 (argvLow)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs

/-! ## The probe -/

def PZ : Equiv.Fragment.Prog :=
  vellvm_ast% "docs/hypotheses/argc-drop-accenv-noprov/argc_free_i2p0.ll.v.ast"
def mZ : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/argc-drop-accenv-noprov/argc_free_i2p0.ll"

theorem inF6_PZ : Equiv.Fragment.InF6 PZ := by decide +kernel

attribute [local simp] Equiv.Whole.ExamplesRunCommon.t2d_I Equiv.Whole.ExamplesRunCommon.t2d_Pointer
  Equiv.Whole.ExamplesRunCommon.t2d_Function Equiv.Whole.ExamplesRunCommon.t2d_Void

set_option linter.unusedSimpArgs false

def VZ : Equiv.Corr.VProg :=
  vellvm_prog% "docs/hypotheses/argc-drop-accenv-noprov/argc_free_i2p0.ll.v.ast"

set_option maxRecDepth 10000 in
/-- `lower PZ` is the Vellvm program `VZ` (as `ArgvStrEnvPoisonExamples.lower_PF`). -/
theorem lower_PZ : Equiv.Corr.lower PZ = VZ := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PZ) =
      some ([], [[], []]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free")) (callee_attrs PZ) =
      some ([], [[]]) := rfl
  simp only [Equiv.Corr.lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PZ = C at h0 h1
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, PZ, VZ, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp,
    userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PZ : Equiv.Corr.CorrP PZ mZ :=
  ⟨lower_PZ ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

/-- `initModule mZ` takes three oracle answers. -/
theorem initTicks_mZ : Equiv.Whole.F6OracleTick.initTicks mZ = 3 := by decide +kernel

theorem mainIdx_mZ : Equiv.Whole.mainIdx mZ = some 0 := by decide +kernel

/-- `oracleOf6`'s shape at `mZ`: `0` at the three `initModule` ticks, then `argv`'s two answers at
`argvLow` and `argvLow + 2^33` (as `ArgvStrEnvPoisonExamples.oF`). -/
def oZ : Orc := ⟨fun n => if n = 3 then argvLow else if n = 4 then argvLow + 2^33 else 0, fun _ => 0⟩

/-! ## The reached `free` head with a `noprov 0` operand -/

/-- **A `free` call head whose first operand evaluates to `.noprov 0`** at configuration `x`. -/
def NoprovFreeAt (m : Module) (o : Orc) (x : MCfg) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (c : Call) (d : Nat) (dc : Decl) (a : Arg)
    (r : Option Ptr) (so : Bool) (sp : Option I2PStamp),
    x.1 = .exec (.fn fr) st ∧ headInst m fr = some (.call c) ∧ c.callee = .external d ∧
    m.decls[d]? = some dc ∧ dc.name = "free" ∧ c.args.head? = some a ∧
    OpdVal o x.2 fr.env a.val (.ptr (.noprov 0 r so sp))

/-- `StrAccCall`'s body before the `noprov 0` disjunct: `AccOffP sb v ∨ null`. -/
def OldCallAt (m : Module) (o : Orc) (sb : BlockId) (x : MCfg) : Prop :=
  ∀ fr st c d dc, x.1 = .exec (.fn fr) st → headInst m fr = some (.call c) →
    c.callee = .external d → m.decls[d]? = some dc → (dc.name = "free" ∨ dc.name = "puts") →
    ∀ a v, c.args.head? = some a → OpdVal o x.2 fr.env a.val v →
      AccOffP sb v ∨ v = .ptr (.val Ptr.null)

/-- An operand has one value: `OpdVal` is a run of a function. -/
theorem opdVal_unique {o : Orc} {s : St} {ρ : Env} {op : Opd} {v v' : Val}
    (h : OpdVal o s ρ op v) (h' : OpdVal o s ρ op v') : v' = v := by
  obtain ⟨l, s', h⟩ := h
  obtain ⟨l', s'', h'⟩ := h'
  rw [h] at h'
  cases h'
  rfl

/-- At a `NoprovFreeAt` configuration, every frame/head/argument/value `StrAccCall` quantifies over
is the one `NoprovFreeAt` names. -/
private theorem pin {m : Module} {o : Orc} {x : MCfg} (h : NoprovFreeAt m o x)
    {fr : FnFrame} {st : List CallFrame} {c : Call} {a : Arg} {v : Val}
    (hx : x.1 = .exec (.fn fr) st) (hh : headInst m fr = some (.call c))
    (ha : c.args.head? = some a) (hv : OpdVal o x.2 fr.env a.val v) :
    ∃ r so sp, v = .ptr (.noprov 0 r so sp) := by
  obtain ⟨fr0, st0, c0, d0, dc0, a0, r, so, sp, hx0, hh0, -, -, -, ha0, hv0⟩ := h
  rw [hx0] at hx
  cases hx
  rw [hh0] at hh
  cases hh
  rw [ha0] at ha
  cases ha
  exact ⟨r, so, sp, opdVal_unique hv0 hv⟩

/-- **`StrAccCall` holds at a `noprov 0` `free` head**, by `FreeArgOk`'s third disjunct, at every
`sb`. -/
theorem strAccCall_of_noprovFreeAt {m : Module} {o : Orc} {x : MCfg} (h : NoprovFreeAt m o x)
    (sb : BlockId) : StrAccCall m o sb x := by
  intro fr st c d dc hx hh _ _ _ a v ha hv
  obtain ⟨r, so, sp, rfl⟩ := pin h hx hh ha hv
  exact Or.inr (Or.inr ⟨r, so, sp, rfl⟩)

/-- **Mutation: the body without the `noprov 0` disjunct fails** at a `noprov 0` `free` head, at
every `sb`. -/
theorem not_oldCall_of_noprovFreeAt {m : Module} {o : Orc} {x : MCfg} (h : NoprovFreeAt m o x)
    (sb : BlockId) : ¬ OldCallAt m o sb x := by
  obtain ⟨fr, st, c, d, dc, a, r, so, sp, hx, hh, hc, hdc, hn, ha, hv⟩ := h
  intro hold
  rcases hold fr st c d dc hx hh hc hdc (.inl hn) a _ ha hv with (⟨q, hq, -⟩ | hp) | hnull
  · cases hq
  · cases hp
  · cases hnull

/-! ## The kernel check -/

/-- The decidable form of `NoprovFreeAt`. -/
def noprovFreeB (m : Module) (o : Orc) (x : MCfg) : Bool :=
  match x with
  | (.exec (.fn fr) _, s) =>
    match headInst m fr with
    | some (.call c) =>
      match c.callee with
      | .external d =>
        (match m.decls[d]? with
          | some dc => decide (dc.name = "free")
          | none => false) &&
        (match c.args.head? with
          | some a =>
            match (letI : Who := Who.main; (Opd.eval fr.env a.val : M Val)).run o s with
            | .ret _ (.ok (.ptr (.noprov a' _ _ _)), _) => decide (a' = 0)
            | _ => false
          | none => false)
      | _ => false
    | _ => false
  | _ => false

theorem of_noprovFreeB {m : Module} {o : Orc} {x : MCfg} (h : noprovFreeB m o x = true) :
    NoprovFreeAt m o x := by
  unfold noprovFreeB at h
  split at h
  · rename_i fr st s
    split at h
    · rename_i c hh
      split at h
      · rename_i d hc
        simp only [Bool.and_eq_true] at h
        obtain ⟨hd, ha⟩ := h
        split at hd
        · rename_i dc hdc
          simp only [decide_eq_true_eq] at hd
          split at ha
          · rename_i a hah
            split at ha
            · rename_i l a' r so sp s' hrun
              simp only [decide_eq_true_eq] at ha
              subst ha
              exact ⟨fr, st, c, d, dc, a, r, so, sp, rfl, hh, hc, hdc, hd, hah, l, s', hrun⟩
            · cases ha
          · cases ha
        · cases hd
      · cases h
    · cases h
  · cases h

/-- The whole check: `initModule` returns, and the `"todo"` run's configuration 2 is a `free` head
whose first operand is `noprov 0`. -/
def checkB : Bool :=
  (match (letI : Who := Who.main; (IR.initModule mZ : M Unit)).run oZ St.init with
    | .ret _ (.ok (), _) => true
    | _ => false) &&
  match at? mZ "todo" oZ 2 with
  | some x => noprovFreeB mZ oZ x
  | none => false

set_option maxRecDepth 100000 in
theorem checkB_eq : checkB = true := by decide +kernel

/-! ## The instance -/

/-- **Instance**: `argc_free_i2p0.ll` is in F6 and in `CorrP`. At `oracleOf6`'s shape `oZ`, the
`"todo"` run reaches `@main`'s `free` call head with a `noprov 0` first operand. There `StrAccCall`
holds and the body without the `noprov 0` disjunct fails, at `sb` = `initModule`'s block count. -/
theorem free_i2p0_reached : Equiv.Fragment.InF6 PZ ∧ Equiv.Corr.CorrP PZ mZ ∧
    ∃ (l : List Event) (s1 : St) (x : MCfg),
      (letI : Who := Who.main; (IR.initModule mZ : M Unit)).run oZ St.init = .ret l (.ok (), s1) ∧
      ReachL mZ 0 (argcArgsL "todo") oZ x ∧ NoprovFreeAt mZ oZ x ∧
      StrAccCall mZ oZ s1.mem.blocks.size x ∧ ¬ OldCallAt mZ oZ s1.mem.blocks.size x := by
  refine ⟨inF6_PZ, corrP_PZ, ?_⟩
  have h := checkB_eq
  unfold checkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hi, h⟩ := h
  split at hi
  · rename_i l s1 hinit
    split at h
    · rename_i x hx
      have hp := of_noprovFreeB h
      exact ⟨l, s1, x, hinit, reach_at hx, hp, strAccCall_of_noprovFreeAt hp _,
        not_oldCall_of_noprovFreeAt hp _⟩
    · cases h
  · cases hi

/-! ## The `puts` side -/

def PA : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-accenv/puts_argv0.ll.v.ast"

/-- **`argv[0]` at a `puts` head is outside F6**: `puts_argv0.ll` loads `argv[0]` and passes it to
`puts`; `InF6` (`FragmentX.libArgsOk`: `puts`' argument is a module global) rejects it. -/
theorem not_inF6_PA : ¬ Equiv.Fragment.InF6 PA := by decide +kernel

/-! ## A real heap block at a `free` head: `argc_malloc_free.ll` -/

/-- `argc_malloc_free.ll` (as `ArgvStrAccEnvExamples.mMF` and
`ArgvStrChainPinDeclExamples.mfM`): `@main` calls the declared `@malloc(i64 16)`, stores
`%argc` through it with `align 4`, frees it and returns `%argc`. The alignment puts the store in F3,
so the program is InF6 (`inF6_PMF`). -/
def amfM : LLVM2Lean.IR.Module :=
  ll_file% "docs/hypotheses/argc-drop-chain-pin-decl/argc_malloc_free.ll"

/-- `oracleOf6`'s shape at `amfM`: `initTicks = 4`, then `argv`'s two answers (as
`ArgvStrChainPinDeclExamples.oP`). -/
def oAMF : Orc := ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else 0, fun _ => 0⟩

theorem initTicks_amfM : Equiv.Whole.F6OracleTick.initTicks amfM = 4 := by decide +kernel

/-- **A `free` call head whose first operand is a non-null pointer with provenance in block `b`** at
configuration `x`. -/
def HeapFreeAt (m : Module) (o : Orc) (b : BlockId) (x : MCfg) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (c : Call) (d : Nat) (dc : Decl) (a : Arg) (r : Ptr),
    x.1 = .exec (.fn fr) st ∧ headInst m fr = some (.call c) ∧ c.callee = .external d ∧
    m.decls[d]? = some dc ∧ dc.name = "free" ∧ c.args.head? = some a ∧
    OpdVal o x.2 fr.env a.val (.ptr (.val r)) ∧ r ≠ Ptr.null ∧ r.blk = b

/-- At a `HeapFreeAt` configuration, `StrAccCall`'s value is the named pointer. -/
private theorem pinHeap {m : Module} {o : Orc} {b : BlockId} {x : MCfg} (h : HeapFreeAt m o b x)
    {fr : FnFrame} {st : List CallFrame} {c : Call} {a : Arg} {v : Val}
    (hx : x.1 = .exec (.fn fr) st) (hh : headInst m fr = some (.call c))
    (ha : c.args.head? = some a) (hv : OpdVal o x.2 fr.env a.val v) :
    ∃ r : Ptr, v = .ptr (.val r) ∧ r ≠ Ptr.null ∧ r.blk = b := by
  obtain ⟨fr0, st0, c0, d0, dc0, a0, r, hx0, hh0, -, -, -, ha0, hv0, hn, hb⟩ := h
  rw [hx0] at hx
  cases hx
  rw [hh0] at hh
  cases hh
  rw [ha0] at ha
  cases ha
  exact ⟨r, opdVal_unique hv0 hv, hn, hb⟩

/-- **`StrAccCall` holds at a heap `free` head** whose block is off the `argv` blocks, by
`FreeArgOk`'s first disjunct (`AccOff`). -/
theorem strAccCall_of_heapFreeAt {m : Module} {o : Orc} {b sb : BlockId} {x : MCfg}
    (h : HeapFreeAt m o b x) (hb : b ∉ argvBlks sb) : StrAccCall m o sb x := by
  intro fr st c d dc hx hh _ _ _ a v ha hv
  obtain ⟨r, rfl, -, hr⟩ := pinHeap h hx hh ha hv
  exact Or.inl (Or.inl ⟨r, rfl, hr ▸ hb⟩)

/-- **Mutation: `StrAccCall` fails at a heap `free` head whose block is an `argv` block**: the
pointer has provenance and is not null, so neither null nor `noprov 0` applies, and `AccOff` is exactly the check
that the block is off `argv`. -/
theorem not_strAccCall_of_heapFreeAt {m : Module} {o : Orc} {b sb : BlockId} {x : MCfg}
    (h : HeapFreeAt m o b x) (hb : b ∈ argvBlks sb) : ¬ StrAccCall m o sb x := by
  obtain ⟨fr, st, c, d, dc, a, r, hx, hh, hc, hdc, hn, ha, hv, hnn, hrb⟩ := h
  intro hS
  rcases hS fr st c d dc hx hh hc hdc (.inl hn) a _ ha hv with
    (⟨q, hq, hq'⟩ | hp) | hnull | ⟨_, _, _, hz⟩
  · cases hq; exact hq' (hrb ▸ hb)
  · cases hp
  · cases hnull; exact hnn rfl
  · cases hz

/-- The decidable form of `HeapFreeAt`, returning the block. -/
def heapFreeB (m : Module) (o : Orc) (x : MCfg) : Option BlockId :=
  match x with
  | (.exec (.fn fr) _, s) =>
    match headInst m fr with
    | some (.call c) =>
      match c.callee with
      | .external d =>
        match m.decls[d]? with
        | some dc =>
          if dc.name = "free" then
            match c.args.head? with
            | some a =>
              match (letI : Who := Who.main; (Opd.eval fr.env a.val : M Val)).run o s with
              | .ret _ (.ok (.ptr (.val r)), _) => if r = Ptr.null then none else some r.blk
              | _ => none
            | none => none
          else none
        | none => none
      | _ => none
    | _ => none
  | _ => none

theorem of_heapFreeB {m : Module} {o : Orc} {x : MCfg} {b : BlockId}
    (h : heapFreeB m o x = some b) : HeapFreeAt m o b x := by
  unfold heapFreeB at h
  split at h
  · rename_i fr st s
    split at h
    · rename_i c hh
      split at h
      · rename_i d hc
        split at h
        · rename_i dc hdc
          split at h
          · rename_i hn
            split at h
            · rename_i a hah
              split at h
              · rename_i l r s' hrun
                split at h
                · cases h
                · rename_i hnn
                  cases h
                  exact ⟨fr, st, c, d, dc, a, r, rfl, hh, hc, hdc, hn, hah, ⟨l, s', hrun⟩, hnn, rfl⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The whole check at `amfM`/`oAMF`: `initModule` returns at block count `sb`, and the `"todo"`
run's configuration 6 (`@main` at `call void @free(ptr %p)`) is a `free` head whose first operand
is the `malloc(16)` block `sb + 2`, the block after the two `argv` blocks. -/
def amfCheckB : Bool :=
  match (letI : Who := Who.main; (IR.initModule amfM : M Unit)).run oAMF St.init with
  | .ret _ (.ok (), s1) =>
    match at? amfM "todo" oAMF 6 with
    | some x => heapFreeB amfM oAMF x == some (s1.mem.blocks.size + 2)
    | none => false
  | _ => false

set_option maxRecDepth 100000 in
theorem amfCheckB_eq : amfCheckB = true := by decide +kernel

/-- **Instance** (`argc_malloc_free.ll` at `oracleOf6`'s shape `oAMF`): the `"todo"` run reaches
`@main`'s `free` head, whose first operand is the pointer `malloc(16)` returned, with provenance in
block `sb + 2` (`sb` = `initModule`'s block count, the `argv` blocks being `sb` and `sb + 1`).
`StrAccCall` holds there by `AccOff` (not by null or `noprov 0`, the probe above), and the mutation:
with the `argv` blocks moved onto the heap block (`sb' = sb + 2`), `StrAccCall` fails at the same
reached head. -/
theorem malloc_free_reached : ∃ (l : List Event) (s1 : St) (x : MCfg),
    (letI : Who := Who.main; (IR.initModule amfM : M Unit)).run oAMF St.init = .ret l (.ok (), s1) ∧
    ReachL amfM 0 (argcArgsL "todo") oAMF x ∧ HeapFreeAt amfM oAMF (s1.mem.blocks.size + 2) x ∧
    StrAccCall amfM oAMF s1.mem.blocks.size x ∧
    ¬ StrAccCall amfM oAMF (s1.mem.blocks.size + 2) x := by
  have h := amfCheckB_eq
  unfold amfCheckB at h
  split at h
  · rename_i l s1 hinit
    split at h
    · rename_i x hx
      have hp := of_heapFreeB (beq_iff_eq.1 h)
      refine ⟨l, s1, x, hinit, reach_at hx, hp, strAccCall_of_heapFreeAt hp ?_,
        not_strAccCall_of_heapFreeAt hp ?_⟩
      · simp [argvBlks]
      · simp [argvBlks]
    · cases h
  · cases h

/-! ## The ChainF6 route at a heap `free` head -/

section ChainRoute

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Denotation
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Equiv.Corr (FnWit)
open Equiv.Whole.F6 (oracleOf6)
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **Under C, a reached heap `free` head is off the `argv` blocks.** In the setting `ChainSetting`,
`ChainStmt` gives `StrAccCall` at every reached configuration of the `"todo"` run at `oracleOf6`
(`strAccCall_of_chainStmt`). So, at a reached `HeapFreeAt` head, the freed block is not an `argv`
block: `not_strAccCall_of_heapFreeAt` is the contrapositive. This is the ChainF6 side of
`malloc_free_reached`, whose instance holds at `oAMF`. -/
theorem heapFree_off_argv_of_chainStmt (hS : ChainStmt) {p : Equiv.Fragment.Prog}
    {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue}
    {f : FnId} {fn : Func} {l : List Event} {s1 : St} (hset : ChainSetting p ws m F genv f fn l s1)
    {y : MCfg} (hy : ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y)
    {b : BlockId} (hh : HeapFreeAt m (oracleOf6 p m "todo") b y) :
    b ∉ argvBlks s1.mem.blocks.size :=
  fun hb => not_strAccCall_of_heapFreeAt hh hb (strAccCall_of_chainStmt hS hset hy)

/-- **The ChainF6 route at `amfM`**: under `ChainStmt` and any `ChainSetting` at
`argc_malloc_free.ll`, every reached configuration of the `"todo"` run at `oracleOf6` satisfies
`StrAccCall`, and a reached `free` head of a heap pointer frees a block off the `argv` blocks. -/
theorem amf_strAccCall_of_chainStmt (hS : ChainStmt) {p : Equiv.Fragment.Prog}
    {ws : List FnWit}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue}
    {f : FnId} {fn : Func} {l : List Event} {s1 : St}
    (hset : ChainSetting p ws amfM F genv f fn l s1)
    {y : MCfg} (hy : ReachL amfM f (argcArgsL "todo") (oracleOf6 p amfM "todo") y) :
    StrAccCall amfM (oracleOf6 p amfM "todo") s1.mem.blocks.size y ∧
      ∀ b, HeapFreeAt amfM (oracleOf6 p amfM "todo") b y →
        b ∉ argvBlks s1.mem.blocks.size :=
  ⟨strAccCall_of_chainStmt hS hset hy, fun _ hh => heapFree_off_argv_of_chainStmt hS hset hy hh⟩

end ChainRoute

end Equiv.Whole.ArgvStrChainAccCallEx
