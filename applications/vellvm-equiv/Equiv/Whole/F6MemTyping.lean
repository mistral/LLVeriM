import Equiv.Whole.F6
import Equiv.Whole.F6Cover
import Equiv.Whole.F6Mutations
import Equiv.Whole.F6CoverageCex
import Equiv.Whole.F6Typing
import Equiv.Whole.F6MemTypingStep
import Equiv.Whole.F6MemTypingEntry

/-!
# (ii): Vellvm's pointer bytes avoid `unnamed_addr` allocations

Part (ii), the memory half of `TypedRunF4`
(`F6Cover.lean`). It serves only clause 4's load arm (`NoUnnamedAddrObs`, the second disjunct of
`BadUnnamedObs`: a non-`ptr` load reads a `BYTE_Pointer` byte whose pointee is an `UnnamedAid`).
Clause 6 (`NoPtrMix`) needs no memory invariant (`F6Cover.noPtrMix_of_loadsPtrFree`).

**The invariant** `PtrBytesAvoid q s` is the pointee form: every `BYTE_Pointer` byte of Vellvm's
memory, in any block, has a pointee that is not an `UnnamedAid q s`. It is stated in the vocabulary
of `BadUnnamedObs` itself (`read_byte_raw_mem (vmem _)`, `BYTE_Pointer`, `ptrOf`), and it is the
weakest per-byte form that excludes the load arm: `badUnnamedObs_addr_of_ptrBytesAvoid` turns any
`BadUnnamedObs` into its first (address-observation) arm, with no other fact.

A location form ("pointer bytes sit only in `argv`'s array") would not survive `llvm.memcpy`,
which copies bytes unchanged. The pointee form does: copied bytes keep their pointee. On F4/F5,
`argvUnused` (`FragmentX.lean`) already forbids copying out of `argv`: the control
`argvMemcpyP` (`data/f6-cov/argv_memcpy.ll`) is in neither F4 nor F5.

**Preservation** along `Reach6` (`ptrBytesAvoid_reach6`), with the global environment fixed by
`VStep6` (so `UnnamedAid q y.st = UnnamedAid q x.st`):

* entry: the only pointer bytes are `argv`'s array (pointee aid 2, `MemInvInitMain.a4_ptr`) and
  `@main`'s varargs block (pointee aid 1), neither a global's allocation; `CorrP` rejects pointers
  in global initialisers (`PtrInitF4Examples.not_corrP_pun`);
* `store`: the stored value has no pointer leaf and no byte leaf (`StoreNoPtr p`, part (i)'s
  `F6Typing.store_noPtr_stmt` at `p`, `storeNoPtr_of_stmt`). `ptrLeaves v = []` alone is not enough: a
  `DVALUE_B` leaf holding `BYTE_Pointer` serializes to pointer bytes (`MemoryBytes.lean`,
  `memory_byte_of_dvalue_bv`), hence `noBV`;
* `memcpy`/`memmove` copy bytes unchanged; `memset` writes integer bytes;
* `alloca`, `malloc` and call frames write poison; `free` and `ret` remove bytes.

The result for part (i) is `unnamedLoad_of_store_noPtr : store_noPtr_stmt → unnamedLoad_stmt`
(`F6Typing`, consumed by `F6CoverTyped.typedRunF4_of`). `StoreNoPtr p` is part (i)'s statement at
one program. None of this is a premise of a `_stmt` or `equiv_*` theorem.

Rule 6:
* `F6Typing.noBV` (part (i)'s definition, used here): `noBV_int` / `noBV_ptrByte`;
* `StoreNoPtr`: `storeNoPtr_unnamedLoad` (no `store`, `storeNoPtr_of_noStore`) /
  `not_storeNoPtr_sir_store_wrap` (`F6Mutations.sir_store_wrap_reach_bad`);
* `PtrBytesAvoid`, `ptrBytesAvoid_reach6`: `unnamedLoadP` (`data/f6-cov/unnamed_load.ll`, F4's
  `global_const.ll` with `@k` `unnamed_addr`, then a load of `@k`'s bytes) meets every premise
  (`inF4_unnamedLoad`, `corrP_unnamedLoad`, `storeNoPtr_unnamedLoad`), and `UnnamedAid` is not empty
  at its entry (`unnamedLoad_entry`); `not_ptrBytesAvoid_mut`: one `BYTE_Pointer` byte into `@k`
  written into that entry's memory breaks `PtrBytesAvoid`;
* control: `not_inF4_argvMemcpy`, `not_inF5_argvMemcpy`.
-/

namespace Equiv.Whole.F6MemTyping

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Corr (CorrP lower)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo ptrOf)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Definitions -/

/-- **Every stored value of `p`'s run is pointer-free**: at a reached `store`, the stored operand's
value has no pointer leaf and no byte leaf (`F6Typing.noBV`). Part (i)'s `F6Typing.store_noPtr_stmt`
at one program (`storeNoPtr_of_stmt`). -/
def StoreNoPtr (p : Equiv.Fragment.Prog) : Prop :=
  ∀ (F : FTab) (x : VPos) (id : instr_id) (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue),
    Reach6 p F x → x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c →
    EvalTo F (some t) ev x.st v → ptrLeaves v = [] ∧ F6Typing.noBV v = true

/-- **Part (i)'s statement gives `StoreNoPtr`** at every F4/F5 program in correspondence. -/
theorem storeNoPtr_of_stmt (hs : F6Typing.store_noPtr_stmt) {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} (hc : CorrP p m)
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) : StoreNoPtr p :=
  fun F x id t ev pa anns md c v hx hh he => hs p m F x id t ev pa anns md c v hc hp hx hh he

/-- **Vellvm's pointer bytes avoid `unnamed_addr` allocations**: every `BYTE_Pointer` byte of
Vellvm's memory at `s`, in any block, points to an allocation that is not an `UnnamedAid q s`
(the pointee form; `BadUnnamedObs`'s load arm with the load dropped). -/
def PtrBytesAvoid (q : mcfg dtyp) (s : FusedS) : Prop :=
  ∀ (a : Z) (pp : ptr) (idx : N) (aid' : Option N) (c : Z) (aid : N),
    read_byte_raw_mem (vmem s.1) a = some (BYTE_Pointer pp idx, aid') →
    ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) → ¬ UnnamedAid q s aid

/-! ## The use: `PtrBytesAvoid` excludes the load arm of `BadUnnamedObs` -/

/-- **The load and puts arms are impossible under `PtrBytesAvoid`**: a `BadUnnamedObs` is then an
address observation (its first arm). Both `BadUnnamedLoad` and `BadUnnamedPuts` end in a
`BYTE_Pointer` byte of Vellvm's memory whose pointee is an `UnnamedAid`, which `PtrBytesAvoid`
excludes. -/
theorem badUnnamedObs_addr_of_ptrBytesAvoid {q : mcfg dtyp} {F : FTab} {x : VPos}
    (h : PtrBytesAvoid q x.st) (hB : BadUnnamedObs q F x) :
    ∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z) (aid : N), o ∈ headAddrObs x ∧
      EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid) ∧ UnnamedAid q x.st aid := by
  rcases hB with hB | ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c, aid, -, -, -, -, -, -, hr, hmb, hp, hu⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hr, hp, hu⟩
  · exact hB
  · subst hmb; exact absurd hu (h _ _ _ _ _ _ hr hp)
  · exact absurd hu (h _ _ _ _ _ _ hr hp)

/-! ## Preservation along `Reach6` -/

/-- **Entry**: at `Reach6`'s entry position (no step taken), Vellvm's only pointer bytes are
`argv`'s array and `@main`'s varargs block, whose pointees are not globals' allocations. -/
theorem ptrBytesAvoid_entry {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {F : FTab}
    {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (he : Equiv.Whole.RunHypF3.VMainEntry (lower p) F fv a s0 x0)
    (h1 : GlueF4.EntryPinF4 (lower p) s0) (h2 : GlueF4.GenvPin (lower p) s0)
    (h3 : Equiv.Whole.RunHypF3.ArgsPin a) (h4 : GlueF4.PinF4 (lower p) F s0 a) :
    PtrBytesAvoid (lower p) x0.st := by
  have hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m :=
    hp.elim (fun h => Equiv.Ops.MemInvInitF4.modF4_of_inF4 h hc)
      (fun h => Equiv.Ops.MemInvInitF4.modF4_of_inF5 h hc)
  have hba : mcfg_block_addresses (lower p) = [] :=
    hp.elim (Equiv.Whole.BaFX.mcfg_ba_F4 p) (Equiv.Whole.BaFX.mcfg_ba_F5 p)
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, hcl, hA, hS, rfl⟩ := he
  subst ha
  have hP0 := ptrTo2_s0 hM hba hV
  have hG := genv_aid_gt2 hM hba hV
  -- the varargs `alloca` keeps every pointer byte of `s0`
  have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
    cases vs <;> rfl
  have hA1 := (Equiv.Ops.MemInvInitMain.alloca_bytes_back _ 1 none hnv
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA)).1
  -- the varargs `store` writes only `argv`'s array pointer `(8, some [1])`
  obtain ⟨sb, hsb, hk⟩ := Equiv.Whole.RelF4.store_kept σ1 _ _ _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  have hser := serChk_varargs _ hcl
  intro z pp idx aid' c aid hz hpp hU
  obtain ⟨n, gv, c', -, hl, hgv⟩ := hU
  have hgt := hG n gv c' aid hl hgv
  have hpp' : pp = (Z.ofInt 8, some [N.ofNat 1]) ∨ pp = (Z.ofInt 16, some [N.ofNat 2]) := by
    rcases hk z _ hz with h | h
    · exact .inr (hP0 z pp idx aid' (hA1 z pp idx aid' h))
    · exact .inl (serChk_ptr hser hsb h)
  rcases hpp' with rfl | rfl <;>
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hpp <;>
    (obtain ⟨-, rfl⟩ := hpp; exact absurd hgt (by decide))

/-- `StoreNoPtr p` gives the step's `StoreClean` at a reached position. -/
theorem storeClean_of_storeNoPtr {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hS : StoreNoPtr p) (hx : Reach6 p F x) : StoreClean F x :=
  fun t ev v ⟨id, pa, anns, md, c, hh, he⟩ => let h := hS F x id t ev pa anns md c v hx hh he; ⟨h.2, h.1⟩

/-- **Step**: one `VStep6` from a reached position keeps `PtrBytesAvoid` (with `StoreNoPtr p` at a
`store`). -/
theorem ptrBytesAvoid_step {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {F : FTab}
    {x y : VPos} (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (hS : StoreNoPtr p) (hx : Reach6 p F x) (hxy : VStep6 (lower p) F x y)
    (h : PtrBytesAvoid (lower p) x.st) : PtrBytesAvoid (lower p) y.st := by
  have hN := (memStep_bytes (hp.elim (·.inF5.inF6) (·.inF6)) hx hxy).noNewPtr
    (storeClean_of_storeNoPtr hS hx)
  have hg : y.st.2.2 = x.st.2.2 := hxy.2
  intro a pp idx aid' c aid hr hpo hu
  obtain ⟨z', o', hz'⟩ := hN a pp idx aid' hr
  refine h z' pp idx o' c aid hz' hpo ?_
  obtain ⟨n, gv, c', hd, hl, hpg⟩ := hu
  exact ⟨n, gv, c', hd, hg ▸ hl, hpg⟩

/-- **`PtrBytesAvoid` along `p`'s run** (F4/F5 in correspondence, with part (i)'s `StoreNoPtr`). -/
theorem ptrBytesAvoid_reach6 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {F : FTab}
    {x : VPos} (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (hS : StoreNoPtr p) (hx : Reach6 p F x) : PtrBytesAvoid (lower p) x.st := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hx
  have h0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  have hI := ptrBytesAvoid_entry hc hp he h1 h2 h3 h4
  clear ht he
  induction hs with
  | refl => exact hI
  | step hxy _ ih =>
    exact ih (F6Mutations.Reach6.steps h0 (.step hxy (.refl _))) (ptrBytesAvoid_step hc hp hS h0 hxy hI)

/-- **Clause 4 reduced to its address arm** on F4/F5 programs in correspondence: at every reached
position, a `BadUnnamedObs` is an address observation (`ptrtoint`/`icmp`), which part (i)
excludes. -/
theorem badUnnamedObs_addr_of_corrP {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) (hS : StoreNoPtr p)
    {F : FTab} {x : VPos} (hx : Reach6 p F x) (hB : BadUnnamedObs (lower p) F x) :
    ∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z) (aid : N), o ∈ headAddrObs x ∧
      EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid) ∧ UnnamedAid (lower p) x.st aid :=
  badUnnamedObs_addr_of_ptrBytesAvoid (ptrBytesAvoid_reach6 hc hp hS hx) hB

/-- **4b, part (i)'s target** (`F6Typing.unnamedLoad_stmt`): no non-`ptr` load at a reached
position reads a pointer byte into an `unnamed_addr` allocation, from part (i)'s `store_noPtr_stmt`
through `PtrBytesAvoid`. -/
theorem unnamedLoad_of_store_noPtr (hs : F6Typing.store_noPtr_stmt) : F6Typing.unnamedLoad_stmt := by
  intro p m F x hc hp hx hL
  have hA := ptrBytesAvoid_reach6 hc hp (storeNoPtr_of_stmt hs hc hp) hx
  rcases hL with ⟨t, k, du, e, v, a, j, mb, aid', pp, idx, c, aid, -, -, -, -, -, -, hr, hmb, hpp, hu⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hr, hpp, hu⟩
  · subst hmb
    exact hA _ _ _ _ _ _ hr hpp hu
  · exact hA _ _ _ _ _ _ hr hpp hu

/-! ## Rule 6 -/

/-! ### `noBV` -/

/-- **Instance**: an integer has no byte leaf. -/
theorem noBV_int : F6Typing.noBV (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 0))) = true := rfl

/-- **Mutation**: a byte value holding a pointer byte is a byte leaf. -/
theorem noBV_ptrByte (pp : ptr) :
    F6Typing.noBV (DVALUE_Base (DVALUE_B 8 (BYTE_Pointer pp 0))) = false := rfl

/-! ### `StoreNoPtr` -/

/-- A program with no `store` meets `StoreNoPtr` (every `Reach6` head is an instruction of the
program, `Reach4.head_mem`). -/
theorem storeNoPtr_of_noStore {p : Equiv.Fragment.Prog}
    (h : F6Cover.noStoreD (lower p) = true) : StoreNoPtr p := by
  intro F x id t ev pa anns md c v hx hc _
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h d hd) b hb) _ hi
  simp [F6Cover.noStoreI] at this

/-- **Mutation**: `sir_store_wrap.ll` stores a pointer (`F6Mutations.sir_store_wrap_reach_bad`). -/
theorem not_storeNoPtr_sir_store_wrap : ¬ StoreNoPtr F6Corpus.sir_store_wrapP := by
  intro h
  obtain ⟨F, x, hR, id, t, ev, pa, anns, md, c, v, a, hc, he, ha, -⟩ :=
    F6Mutations.sir_store_wrap_reach_bad
  have := (h F x id t ev pa anns md c v hR hc he).1
  rw [this] at ha; cases ha

/-! ### Control: `argv_memcpy.ll` is in neither F4 nor F5 -/

/-- `data/f6-cov/argv_memcpy.ll`: `@main` copies `argv`'s array with `llvm.memcpy`, then loads the
copied bytes at `i64`. -/
def argvMemcpyP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/argv_memcpy.ll.v.ast"

/-- **Control**: `argvUnused` rejects it, so no F4 program moves `argv`'s pointer bytes. -/
theorem not_inF4_argvMemcpy : ¬ Equiv.Fragment.InF4 argvMemcpyP := by decide +kernel

/-- **Control**: the same for F5. -/
theorem not_inF5_argvMemcpy : ¬ Equiv.Fragment.InF5 argvMemcpyP := by decide +kernel

/-! ### Instance and mutation: `unnamed_load.ll` -/

/-- `data/f6-cov/unnamed_load.ll`: F4's `global_const.ll` with `@k` `unnamed_addr`; `@main` loads
an `i16` of `@k`. -/
def unnamedLoadP : Equiv.Fragment.Prog := vellvm_ast% "data/f6-cov/unnamed_load.ll.v.ast"
def unnamedLoadV : Equiv.Corr.VProg := vellvm_prog% "data/f6-cov/unnamed_load.ll.v.ast"
def unnamedLoadM : LLVM2Lean.IR.Module := ll_file% "data/f6-cov/unnamed_load.ll"

theorem inF4_unnamedLoad : Equiv.Fragment.InF4 unnamedLoadP := by decide +kernel
theorem inF5_unnamedLoad : Equiv.Fragment.InF5 unnamedLoadP := by decide +kernel

section Corpus
open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Sim
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct ExamplesRunCommon.t2d_Vector_I
  ExamplesRunCommon.t2d_FP

set_option maxRecDepth 10000 in
theorem lower_unnamedLoad : lower unnamedLoadP = unnamedLoadV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [unnamedLoadP, unnamedLoadV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp]

theorem corrP_unnamedLoad : CorrP unnamedLoadP unnamedLoadM :=
  ⟨lower_unnamedLoad ▸ Equiv.Corr.corr?_sound' (by decide +kernel),
    Equiv.Corr.protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
/-- **Instance**: `unnamed_load.ll` has no `store`, so `StoreNoPtr` holds. -/
theorem storeNoPtr_unnamedLoad : StoreNoPtr unnamedLoadP :=
  storeNoPtr_of_noStore (by rw [lower_unnamedLoad]; decide +kernel)

def ulG : global dtyp := unnamedLoadV.m_globals[0]!
def ulDf : definition dtyp (cfg dtyp) := unnamedLoadV.m_definitions[0]!
def ulB0 : block dtyp := (blks (df_instrs ulDf))[0]!

set_option maxRecDepth 10000 in
theorem ul_facts : unnamedLoadV.m_globals = [ulG] ∧ unnamedLoadV.m_definitions = [ulDf] ∧
    ulG.g_constant = true ∧ (g_unnamed_addr ulG).isSome ∧ df_args ulDf = [] ∧
    RM.find (init (df_instrs ulDf)) (ocfg_map (blks (df_instrs ulDf))) = some ulB0 :=
  ⟨by unfold ulG unnamedLoadV; rfl, by unfold ulDf unnamedLoadV; rfl, by decide +kernel,
    by decide +kernel, by unfold ulDf unnamedLoadV; rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- **Instance** (rule 6): `unnamed_load.ll` reaches `@main`'s entry, where `@k` is an
`UnnamedAid`: the premises of `ptrBytesAvoid_reach6` hold (`inF4_unnamedLoad`,
`corrP_unnamedLoad`, `storeNoPtr_unnamedLoad`) at a position whose `UnnamedAid` is not empty. -/
theorem unnamedLoad_entry : ∃ F x a aid, Reach6 unnamedLoadP F x ∧
    Maps.lookup ulG.g_ident x.st.2.2 = some (Equiv.Ops.vptr (a, some [aid])) ∧
    UnnamedAid (lower unnamedLoadP) x.st aid := by
  obtain ⟨hgl, hdf, hcst, hun, hargs, hfind⟩ := ul_facts
  obtain ⟨F, x, hR, -, hG, -⟩ := F6Mutations.reach6_main0_entry unnamedLoadP unnamedLoadM ulDf ulB0
    (Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_unnamedLoad corrP_unnamedLoad)
    (by rw [lower_unnamedLoad]; decide +kernel) (by rw [lower_unnamedLoad]; decide +kernel)
    (by rw [lower_unnamedLoad]; decide +kernel) (by rw [lower_unnamedLoad]; decide +kernel)
    (by rw [lower_unnamedLoad, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ulDf unnamedLoadV; rfl) hargs hfind
  have hg : ulG ∈ (lower unnamedLoadP).m_globals := by
    rw [lower_unnamedLoad, hgl]; exact List.mem_singleton_self _
  obtain ⟨a, aid, hl, -, -⟩ := hG ulG hg
  exact ⟨F, x, a, aid, hR, hl, ulG.g_ident, _, a, .inl ⟨ulG, hg, rfl, hcst, hun⟩, hl,
    by simp [ptrOf, Equiv.Bridge.VPtr.aid?]⟩

/-- **Instance** (rule 6, N1): `PtrBytesAvoid` holds at `unnamed_load.ll`'s reached entry,
where `UnnamedAid` is not empty (`unnamedLoad_entry`). -/
theorem ptrBytesAvoid_unnamedLoad : ∃ F x aid, Reach6 unnamedLoadP F x ∧
    UnnamedAid (lower unnamedLoadP) x.st aid ∧ PtrBytesAvoid (lower unnamedLoadP) x.st := by
  obtain ⟨F, x, -, aid, hR, -, hU⟩ := unnamedLoad_entry
  exact ⟨F, x, aid, hR, hU, ptrBytesAvoid_reach6 corrP_unnamedLoad (.inl inF4_unnamedLoad)
    storeNoPtr_unnamedLoad hR⟩

/-- `x` with one `BYTE_Pointer` byte to `(a, some [aid])` written at address `0` (in block `aid`).
The resulting state is not claimed to be reached: it only mutates `PtrBytesAvoid`'s argument. -/
def ptrByteTo (a : Z) (aid : N) (x : VPos) : VPos :=
  { x with st := ({ x.st.1 with state_memory_stack := { x.st.1.state_memory_stack with
      Memory_stack_memory := set_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
        (Z.ofInt 0) (BYTE_Pointer (a, some [aid]) 0, some aid) } }, x.st.2) }

/-- **Mutation** (rule 6): at `unnamed_load.ll`'s reached entry, one pointer byte into `@k`
breaks `PtrBytesAvoid`. The global environment, hence `UnnamedAid`, is unchanged. -/
theorem not_ptrBytesAvoid_mut : ∃ F x a aid, Reach6 unnamedLoadP F x ∧
    ¬ PtrBytesAvoid (lower unnamedLoadP) (ptrByteTo a aid x).st := by
  obtain ⟨F, x, a, aid, hR, -, hU⟩ := unnamedLoad_entry
  refine ⟨F, x, a, aid, hR, fun h => h (Z.ofInt 0) (a, some [aid]) 0 (some aid) a aid ?_
    (by simp [ptrOf, Equiv.Bridge.VPtr.aid?]) hU⟩
  simp only [ptrByteTo, vmem, read_byte_raw_mem, set_byte_raw_mem, Equiv.Bridge.IM_find_add', ite_true]

end Corpus

end Equiv.Whole.F6MemTyping
