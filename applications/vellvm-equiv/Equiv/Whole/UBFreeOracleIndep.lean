import Equiv.Differences.MemKit
import Equiv.Whole.UBFreeF4
import Equiv.Whole.Glue
import Equiv.Whole.UBFreeF4Examples
import Equiv.Whole.UBFreeF4AlignLExamples

/-!
# UB-freedom at `Orc.zero` gives `UBFreeL` (statement only)

**Status: statement only**.
The generic lemma is a `Prop`-valued `def …_stmt`; no proof is attempted and there is no
`sorry`. The rule-6 mutations and instance are proved.

## What varies between `LibOk` oracles

`LibOk m file o` (`Equiv/Whole/Defs.lean:203`) is `(∀ n, o.int n ≠ 1) ∧ (∀ n, o.env n = 0)`. Every
environment answer is fixed (`env = 0`: `puts`/`putchar` succeed, `allocSucceeds` says yes), and so
is every binary internal choice that `1` would flip. What a `LibOk` oracle still chooses is the
**placement** of blocks (`chooseInt` answers): `alloca` (`IR/Sem/Step.lean:903`), globals and
functions (`IR/Spec/Run.lean`), the `malloc` address (`IR/Sem/Libc/Stdlib.lean:27`) and `byval`
copies (`Step.lean:435`). A placement answer can also make an allocation fail (`oom`, an allowed
end that `UBFreeL` does not count).

So `UBFreeL` follows from UB-freedom at `Orc.zero` exactly when (i) the program cannot observe
where its blocks are, and (ii) no other placement turns an `oom`-free run into a UB one. F4's syntax
(`InF4`, inside `UBFreeF4.Setting`) gives (i) up to one exception: no `ptrtoint`, `inttoptr` or
pointer `icmp`, but `getelementptr nusw`/`nuw` without `inbounds`, on a step out of its object,
is poison exactly when address plus offset wraps (`IR/Sem/Gep.lean`, the `blockAddr?` branch),
which reads the address. This is reachable in F4 (`nusw_wrap.ll`, `not_ubfreeL_nw`), so (A) and
(B) carry the syntactic premise `NoWrapGep p`: no
such `getelementptr` anywhere in `p`. Alignment is not an address read (`Mem.alignedAt` uses the
block's alignment and the offset).

## The statements

* `UBFreeZ m file`: `main`'s run at `Orc.zero` does not end in UB.
* `NoOomZ m file`: `main`'s run at `Orc.zero` does not end in `oom` (with it, a placement that
  succeeds at zero is not the reason another succeeds).
* `NoWrapGep p`: no `getelementptr` with `nusw`/`nuw` and without `inbounds` in `p` (decidable).
* **(A)** `ubfreeL_of_zero_stmt`: `Setting p m file → NoWrapGep p → UBFreeZ m file → NoOomZ m file →
  UBFreeL m file`.
* **(B)** `ubfreeL_of_zero_noalloc_stmt`: (A) restricted to programs with no `alloca` and no
  `malloc` call (`NoDynAlloc p`), where only globals and functions are placed, once, by `runSetup`.

## Rule 6

* Mutation (proved): `oracle_addr.ll` observes its
  `alloca`'s address with `ptrtoint` (outside F4). At `Orc.zero` it returns 0 (`oa_ret_zero`, so
  `UBFreeZ`, `ubfreeZ_oa`); at the `LibOk` oracle `Orc.ofList [2] []` the block moves and the run
  loads `null`: UB (`oa_ub_moved`). Hence `¬ UBFreeL` (`not_ubfreeL_oa`): without (i) the
  implication fails, and the `LibOk` placement answers are what break it.
* Mutation for `NoWrapGep` (proved): `nusw_wrap.ll` meets `Setting`
  (`setting_nw`), `NoDynAlloc`, `UBFreeZ` and `NoOomZ`, and is not `UBFreeL`: at the `LibOk` oracle
  `Orc.ofList [2^40, 8] []` its `getelementptr nusw … -16` wraps and the load is UB
  (`not_ubfreeL_nw`). Only `NoWrapGep` fails on it (`not_noWrapGep_nw`).
* Instance: `align_structglobal.ll` (`UBFreeF4Examples.sgM`) meets every premise of (A) and (B):
  `setting_sg`, `noWrapGep_sg`, `noDynAlloc_sg`, `ubfreeZ_sg`. Its every-oracle `UBFreeL` is proved
  per program, so the conclusion is true there.
-/

namespace Equiv.Whole.UBFreeOracleIndep

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit Equiv.Whole

set_option autoImplicit false

/-- **UB-freedom at the zero oracle**: `main`'s run at `Orc.zero` does not end in UB. -/
def UBFreeZ (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∀ f args, startL m file = some (f, args) →
    ∀ evs why s, runL m f args Orc.zero ≠ .ret evs (.error (.ub why), s)

/-- The zero run does not run out of memory. -/
def NoOomZ (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∀ f args, startL m file = some (f, args) →
    ∀ evs s, runL m f args Orc.zero ≠ .ret evs (.error .oom, s)

/-- No dynamic allocation in the Vellvm program: no `alloca` (`FragX.hasAllocaDef`) and no call to
`@malloc` in any definition (`calloc`/`realloc` are not F4 heads). Then only globals and functions are
placed, once, before `main`. Decidable, a syntactic check. -/
def noDynAlloc (p : Equiv.Fragment.Prog) : Bool :=
  (Equiv.Fragment.defs p).all fun d => !Equiv.FragX.hasAllocaDef d &&
    (Equiv.FragX.blocksOf d).all fun b => b.blk_code.all fun
      | ((_, Vellvm.Syntax.LLVMAst.instr.INSTR_Call (_, Vellvm.Syntax.LLVMAst.exp.EXP_Ident
          (Vellvm.Syntax.LLVMAst.ident.ID_Global f)) _ _ _), _) => f != Equiv.FragX.nm "malloc"
      | _ => true

def NoDynAlloc (p : Equiv.Fragment.Prog) : Prop := noDynAlloc p = true

/-! ### No address-wrap check

`getelementptr` with `nusw` or `nuw` but without `inbounds` is poison when address plus offset wraps,
and for a step out of its object LLVM2Lean decides that on this run's address (`IR/Sem/Gep.lean`,
the `blockAddr?` branch). So the placement oracle can change the outcome (`nusw_wrap.ll`, below).
`noWrapGep p` excludes it syntactically: no such `getelementptr`, at any depth, in any operand of a
definition (φ-nodes, instructions, terminators) or in a global's initializer. -/

/-- A `getelementptr` whose flags make LLVM2Lean read the address: `nusw` or `nuw`, no `inbounds`. -/
def gepReadsAddr (fl : Vellvm.Syntax.LLVMAst.gep_flags) : Bool :=
  !fl.gep_inbounds && (fl.gep_nusw || fl.gep_nuw)

open Vellvm.Syntax.LLVMAst in
mutual
/-- `e` has no address-reading `getelementptr` (`gepReadsAddr`), at any depth. -/
def noWrapGepE : exp typ → Bool
  | OP_GetElementPtr fl _ (_, p) idxs => !gepReadsAddr fl && noWrapGepE p && noWrapGepL idxs
  | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs =>
      noWrapGepL fs
  | OP_IBinop _ _ a b | OP_ICmp _ _ _ a b | OP_FBinop _ _ _ a b | OP_FCmp _ _ _ a b =>
      noWrapGepE a && noWrapGepE b
  | OP_Fneg _ (_, a) | OP_Conversion _ _ a _ | OP_Freeze (_, a) | OP_ExtractValue (_, a) _
  | EXP_Splat (_, a) => noWrapGepE a
  | OP_ExtractElement (_, a) (_, b) | OP_InsertValue (_, a) (_, b) _ =>
      noWrapGepE a && noWrapGepE b
  | OP_InsertElement (_, a) (_, b) (_, c) | OP_ShuffleVector (_, a) (_, b) (_, c)
  | OP_Select _ (_, a) (_, b) (_, c) => noWrapGepE a && noWrapGepE b && noWrapGepE c
  | _ => true
def noWrapGepL : List (typ × exp typ) → Bool
  | [] => true
  | (_, e) :: r => noWrapGepE e && noWrapGepL r
end

open Vellvm.Syntax.LLVMAst in
/-- The instruction's expressions have no address-reading `getelementptr`. -/
def noWrapGepI : instr typ → Bool
  | INSTR_Op e => noWrapGepE e
  | INSTR_Call (_, f) args _ _ => noWrapGepE f && args.all (fun ((_, e), _) => noWrapGepE e)
  | INSTR_Load _ (_, p) _ => noWrapGepE p
  | INSTR_Store (_, v) (_, p) _ => noWrapGepE v && noWrapGepE p
  | _ => true

open Vellvm.Syntax.LLVMAst in
def noWrapGepT : terminator typ → Bool
  | TERM_Ret (_, v) | TERM_Br (_, v) _ _ | TERM_Switch (_, v) _ _ => noWrapGepE v
  | _ => true

/-- **No address-wrap check in `p`** (decidable, syntactic): every definition's φ-nodes,
instructions and terminators, and every global's initializer, are free of `getelementptr`
with `nusw`/`nuw` and without `inbounds`. -/
def noWrapGep (p : Equiv.Fragment.Prog) : Bool :=
  (Equiv.Fragment.defs p).all (fun d => (Equiv.FragX.blocksOf d).all fun b =>
    b.blk_phis.all (fun ((_, Vellvm.Syntax.LLVMAst.phi.Phi _ _ args), _) =>
        args.all (fun (_, e) => noWrapGepE e))
    && b.blk_code.all (fun ((_, i), _) => noWrapGepI i)
    && noWrapGepT b.blk_term.1.2)
  && (Equiv.FragX.globals p).all (fun g => match g.g_exp with
    | some e => noWrapGepE e
    | none => true)

def NoWrapGep (p : Equiv.Fragment.Prog) : Prop := noWrapGep p = true

/-- **(A), generic**: in the setting of `equiv_F4`, UB-freedom at `Orc.zero` (with no `oom` there)
gives UB-freedom at every `LibOk` oracle. -/
def ubfreeL_of_zero_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → NoWrapGep p → UBFreeZ m file → NoOomZ m file →
    UBFreeF4.UBFreeL m file

/-- **(B), no dynamic allocation**: (A) for programs whose only placed blocks are globals and
functions. -/
def ubfreeL_of_zero_noalloc_stmt : Prop :=
  ∀ p m file, UBFreeF4.Setting p m file → NoWrapGep p → NoDynAlloc p → UBFreeZ m file →
    NoOomZ m file → UBFreeF4.UBFreeL m file

/-! ## Rule 6, mutation (proved) -/

def oaM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/oracle-indep/oracle_addr.ll"

/-- The moving oracle: the first placement answer is `2` (not `1`, so `LibOk`). -/
def orcMove : Orc := Orc.ofList [2] []

theorem libOk_move : LibOk oaM "oracle_addr.ll" orcMove := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · simp only [orcMove, Orc.ofList_int]
    rcases n with _ | n <;> simp
  · simp [orcMove]

set_option maxRecDepth 100000 in
theorem oa_ret_zero : retOf (Exec.run {} oaM (Exec.callSetup oaM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem oa_ub_moved : ubOf (Exec.run {} oaM (Exec.callSetup oaM 0 []) orcMove
    (fun _ _ _ => ()) 1000 ()) = some "null pointer dereference" := by decide +kernel

def oaP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/oracle-indep/oracle_addr.v.ast"

/-- The mutation is outside F4 (its `ptrtoint`), so `Setting` fails on it: the premise that
excludes it. -/
theorem not_inF4_oa : ¬ Equiv.Fragment.InF4 oaP := by decide +kernel

theorem start_oa : startL oaM "oracle_addr.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := oaM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- At `Orc.zero` the run returns 0: no UB and no `oom`. -/
theorem ubfreeZ_oa : UBFreeZ oaM "oracle_addr.ll" ∧ NoOomZ oaM "oracle_addr.ll" := by
  obtain ⟨evs, s, hr⟩ := runAt_ret oa_ret_zero
  constructor
  · intro f args hs evs' why s' h
    rw [start_oa] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h
  · intro f args hs evs' s' h
    rw [start_oa] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h

/-- **Rule 6, mutation (proved)**: `oracle_addr.ll` is UB-free at `Orc.zero` (and does not run out
of memory there), yet not at the `LibOk` oracle `orcMove`, which places its `alloca` elsewhere: the
implication of `ubfreeL_of_zero_stmt` fails once the program can observe an address, which `Setting`
(`InF4`, `not_inF4_oa`) excludes. -/
theorem not_ubfreeL_oa :
    UBFreeZ oaM "oracle_addr.ll" ∧ NoOomZ oaM "oracle_addr.ll" ∧
      ¬ UBFreeF4.UBFreeL oaM "oracle_addr.ll" := by
  refine ⟨ubfreeZ_oa.1, ubfreeZ_oa.2, fun h => ?_⟩
  obtain ⟨evs, s, hr⟩ := runAt_ub oa_ub_moved
  exact h 0 (pure []) start_oa orcMove libOk_move evs _ s
    (by rw [Equiv.Whole.Glue.runL_nil]; exact hr)

/-! ## Rule 6, instance: (A)'s and (B)'s premises hold on `align_structglobal.ll` -/

theorem start_sg : startL UBFreeF4Examples.sgM "align_structglobal.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := UBFreeF4Examples.sgM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `align_structglobal.ll` (a `{i32, i32}` global, no `alloca`, no `malloc`) returns 1 at
`Orc.zero`: (A)'s run premises hold; its every-oracle `UBFreeL` has a per-program proof. -/
theorem ubfreeZ_sg : UBFreeZ UBFreeF4Examples.sgM "align_structglobal.ll" ∧ NoOomZ UBFreeF4Examples.sgM "align_structglobal.ll" := by
  obtain ⟨evs, s, hr⟩ := runAt_ret UBFreeF4Examples.sg_ret
  constructor
  · intro f args hs evs' why s' h
    rw [start_sg] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h
  · intro f args hs evs' s' h
    rw [start_sg] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h

/-- (B)'s syntactic premise holds on `align_structglobal.ll` and fails on `D-0050.ll`
(`alloca {i8}`) and `oracle_addr.ll` (`alloca i32`). -/
theorem noDynAlloc_sg : NoDynAlloc UBFreeF4Examples.sgP := by unfold NoDynAlloc; decide +kernel
/-- (A)'s and (B)'s new premise `NoWrapGep` holds on `align_structglobal.ll` (no `getelementptr`). -/
theorem noWrapGep_sg : NoWrapGep UBFreeF4Examples.sgP := by unfold NoWrapGep; decide +kernel

/-- `Setting` holds on `align_structglobal.ll`: `InF4` (`inF4_sg`), scalar
parameters, `CorrP` (via `lower_sg`), `FileOk` and `ArgcFileOk` (`main` takes no argument). With
`ubfreeZ_sg`, `noWrapGep_sg` and `noDynAlloc_sg` every premise of (A) and (B) holds on it. -/
theorem setting_sg : UBFreeF4.Setting UBFreeF4Examples.sgP UBFreeF4Examples.sgM "align_structglobal.ll" :=
  ⟨UBFreeF4Examples.inF4_sg, by decide +kernel,
    ⟨UBFreeF4AlignLExamples.lower_sg ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
      Equiv.Corr.protoRel?_sound (by decide +kernel)⟩,
    by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_of_main0 (f := 0) (fn := UBFreeF4Examples.sgM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)⟩
theorem not_noDynAlloc_d50 : ¬ NoDynAlloc Equiv.Differences.Vellvm.D0050.d50P := by
  unfold NoDynAlloc; decide +kernel
theorem not_noDynAlloc_oa : ¬ NoDynAlloc oaP := by unfold NoDynAlloc; decide +kernel

/-! ## Rule 6, mutation for `NoWrapGep` (proved)

`nusw_wrap.ll` is the counterexample without its global `align` annotations, so in F4:
`getelementptr nusw i8, ptr @g2, i64 -16` then `+16` and a load. At `Orc.zero` it returns 2; at the
`LibOk` oracle `Orc.ofList [2^40, 8] []` (`@g1` at `2^40`, `@g2` at `8`) the first step wraps below
0, the `nusw` address check makes it poison, and the load is UB. So without `NoWrapGep` (A) and (B)
are false; `nusw_wrap.ll` meets every other premise of both. -/

section NuswWrap
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv.Corr

@[local simp] private theorem t2d_I (env) (sz) :
    typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] private theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def nwP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/ubfree/oracle-indep/nusw_wrap.v.ast"
def nwV : VProg := vellvm_prog% "docs/hypotheses/ubfree/oracle-indep/nusw_wrap.v.ast"
def nwM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/oracle-indep/nusw_wrap.ll"

set_option maxRecDepth 10000 in
theorem lower_nw : lower nwP = nwV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [nwP, nwV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

/-- `nusw_wrap.ll` is in the setting of (A)/(B): F4, `CorrP`, and the rest. -/
theorem setting_nw : UBFreeF4.Setting nwP nwM "nusw_wrap.ll" :=
  ⟨by decide +kernel, by decide +kernel,
    ⟨lower_nw ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩,
    by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_of_main0 (f := 0) (fn := nwM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)⟩

/-- `NoWrapGep` is the premise that excludes it; `NoDynAlloc` holds (no `alloca`, no `malloc`). -/
theorem not_noWrapGep_nw : ¬ NoWrapGep nwP := by unfold NoWrapGep; decide +kernel
theorem noDynAlloc_nw : NoDynAlloc nwP := by unfold NoDynAlloc; decide +kernel

/-- The wrapping oracle: `@g1` at `2^40`, `@g2` at `8` (no answer is `1`, so `LibOk`). -/
def orcWrap : Orc := Orc.ofList [2 ^ 40, 8] []

theorem libOk_wrap : LibOk nwM "nusw_wrap.ll" orcWrap := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · simp only [orcWrap, Orc.ofList_int]
    rcases n with _ | _ | n <;> simp
  · simp [orcWrap]

set_option maxRecDepth 100000 in
theorem nw_ret_zero : retOf (Exec.run {} nwM (Exec.callSetup nwM 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

set_option maxRecDepth 100000 in
theorem nw_ub_wrap : ubOf (Exec.run {} nwM (Exec.callSetup nwM 0 []) orcWrap
    (fun _ _ _ => ()) 1000 ()) = some "memory access through a poison pointer" := by decide +kernel

theorem start_nw : startL nwM "nusw_wrap.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := nwM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **Rule 6, mutation for `NoWrapGep` (proved)**: `nusw_wrap.ll` meets `Setting`, `NoDynAlloc`,
`UBFreeZ` and `NoOomZ`, yet is not `UBFreeL`; only `NoWrapGep` fails. So (A) and (B) without
`NoWrapGep` are false, and the premise is needed. -/
theorem not_ubfreeL_nw :
    UBFreeF4.Setting nwP nwM "nusw_wrap.ll" ∧ NoDynAlloc nwP ∧ ¬ NoWrapGep nwP ∧
      UBFreeZ nwM "nusw_wrap.ll" ∧ NoOomZ nwM "nusw_wrap.ll" ∧
      ¬ UBFreeF4.UBFreeL nwM "nusw_wrap.ll" := by
  obtain ⟨evs, s, hr⟩ := runAt_ret nw_ret_zero
  refine ⟨setting_nw, noDynAlloc_nw, not_noWrapGep_nw, ?_, ?_, fun h => ?_⟩
  · intro f args hs evs' why s' h
    rw [start_nw] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h
  · intro f args hs evs' s' h
    rw [start_nw] at hs; cases hs
    rw [Equiv.Whole.Glue.runL_nil, hr] at h; cases h
  · obtain ⟨evs, s, hu⟩ := runAt_ub nw_ub_wrap
    exact h 0 (pure []) start_nw orcWrap libOk_wrap evs _ s
      (by rw [Equiv.Whole.Glue.runL_nil]; exact hu)

end NuswWrap

end Equiv.Whole.UBFreeOracleIndep
