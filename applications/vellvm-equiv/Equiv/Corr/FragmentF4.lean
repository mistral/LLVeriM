import Equiv.Corr.FragmentF3
import Equiv.Corr.Obligations
import Equiv.Corr.GcostF4

/-!
# F4 on both sides: `InF4D`, `InF4L`

F4 (`Equiv.FragmentX.fxfr? 4`; `CLAIMS.md`, "The fragments") is F3 with module-level entities:
global variables (`globalOk`), the library declarations of `libDecls` (`malloc`, `free`, `puts`,
`putchar`, the `llvm.memcpy`/`memmove`/`memset` variants) and calls of them, and the address of a
global as an atom (`atomX 4`). As for F2 and F3 (`Equiv.Corr.FragmentF2`/`FragmentF3`), the fragment
is restated on the two sides the proofs run on:

* `InF4D q` on Vellvm's `mcfg dtyp` (the image of `lower`), mirroring `f3frD?` with globals and
  declarations allowed, the global addresses of the module among the atoms (`atomD4 gl`), and calls
  to a definition or a declaration of the module (`callOkD4`), with `libArgsOk`'s argument rules
  (`libArgsOkD`). D-0046's `is_intrinsic` clause stays on the definitions' names. The name clause
  is in the order of `interpreter_main_entry_F4`'s `hnd` (declarations, definitions, globals).
  A lowered call of a memory intrinsic carries `immarg` on its last argument (`callee_attrs` merges
  the declaration's parameter attributes into the call's), so `callOkD4` admits `immarg` argument
  attributes, and `declOkD` the declarations' `immarg` (as `FragmentX.declOk`).
* `InF4L m` on LLVM2Lean's `IR.Module` (the `Corr` image): `bodyL4?` is `bodyL3?` with the globals
  (`globalL4`), declarations, `Const.global` operands and calls to an external callee;
  `sigF4L` is `sigF3L` (F4 adds no parameter or result type).
  Call sites of the mem intrinsics `llvm.memcpy`/`llvm.memmove`/`llvm.memset`, whose callee is
  `.intrinsic` in LLVM2Lean (`CalleeRel.intrinsic`), are admitted by `callL4` on `bodyL4?`.
  The declarations' prototypes come from `InF4D`'s
  `libDeclsOk` or Corr's `DeclRel`; `InF4L` adds no free-standing prototype
  assumption.

The D side also restates `FragmentX`'s D-0019 (`outputUnusedD`: the results of `puts`/`putchar`
are unused) and D-0042 (`freeOkD`: `free` takes a local holding a `malloc` result syntactically),
which `RelF4` reads from `InF4D`. Not restated: D-0027 (`padFree`), which stays with `InF4 p`.
`calloc`/`realloc` are not in F4 (`FragmentX.libDecls`).

`sigL4?` is `sigL3?` (F4 adds no parameter or result type), and its transfer takes F3's
`scalarParamsD p`.

**Status:** the deciders and statements; `inF4D_of_inF3D`,
`sigF4L_of_protoRel(_fr)` and `lower_F4(_fr)` are proved. `bodyF4L_of_corr(_fr)` is proved
(section `BodyProofsF4`), with no `sorry`: that a declaration of F4 is its library built-in at
the C prototype (so not variadic) is `declsBuiltin_of_corr`, from `DeclRel`'s prototypes.
`declL4` checks the calling convention and the default `memory` on `he`. `callL4` admits Corr's
intrinsic callees `memcpy`/`memmove`/`memset` (`CalleeRel.intrinsic`).
-/

namespace Equiv.Corr

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

/-! ### The globals bound (`globalsSmallD`)

Vellvm's addresses are unbounded integers. Each non-intrinsic declaration or definition takes a
16-byte slot (alignment 8 and 8 bytes), and each global takes its preferred alignment plus its
store size. LLVM2Lean gives code a 0-size block and places globals below `2^63`. So `GlobalsLow`
(each global's Vellvm address `a` has `a + 2·size < 2^63`, `MemInvInitF4.memInv_init_F4_main0`)
does not follow from `InF4` and `CorrP`. Counterexamples: `2^60` definitions, many zero-size
globals with a large alignment, or one `[2^62 x i8]` global, which passes `globalOk`. It is a
clause of `InF4D`: no globals, or `lowBoundD q < 2^21`; under `2^62` a `[2^47 x i8]` global is in
F4 and LLVM2Lean's `initModule` ends in `oom`. `lowBoundD` has the same body as
`MemInvInitF4.lowBound` (`declTab` is the `filter`/`map` below, `gcost` the summand), so
`globalsSmallD q = true` gives `MemInvInitF4.globalsSmall q = true` for a module with a global,
proved in `FragmentF4Low` (`lowBoundD_eq`, `globalsSmall_of_inF4D`). Measured cost: 0 of the 69
corpus programs in F4|F4fr and 0 of the 9100 generated F4* programs are rejected (largest bound
197). -/

/-- The module-size bound: `build_main_args`' keys (below 21), 16 per non-intrinsic declaration
or definition slot, and per global its preferred alignment plus its store size. -/
def lowBoundD (q : VProg) : Nat :=
  21 + 16 * ((q.m_declarations ++ q.m_definitions.map Vellvm.Syntax.LLVMAst.df_prototype).filter
      fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic
        (Vellvm.Syntax.LLVMAst.dc_name d)).length +
    (q.m_globals.map fun g =>
      (@Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment
        Vellvm.Semantics.Implementations.Sizeof.SizeofV g.g_typ).preferred_alignment.toNat +
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat).sum

/-- **The globals clause of `InF4D`**: a module with a global has its module-size bound below
`2^21` (a total over its globals' alignment and bytes, as `FragX.globalsSmallX`). The `isEmpty` disjunct mirrors FragX's `globalsSmallX`, so that `LowerF4` can carry
the clause across lowering: a module without globals but with many definitions is in FragX's F4.
`GlobalsLow` is vacuous without globals, so the consumer case-splits: empty globals by vacuity,
otherwise `globalsSmallD_bound` feeds `MemInvInitF4.globalsLow_of_small`.
`LowerF4`'s globals part: on a `padFree` memory type, `gcostX t` *is* the
summand of `lowBoundD` on the lowered type (`GcostF4.gcostX_eq`: `layoutPF`'s size and alignment
are Vellvm's store size and preferred alignment), so `lowBoundD (lower p) = lowBoundX p`
(`LowerF4.lowBoundD_lower`) and `lower_f4fr` carries `globalsSmallX p` to `globalsSmallD`. -/
def globalsSmallD (q : VProg) : Bool := q.m_globals.isEmpty || decide (lowBoundD q < 2 ^ 21)

/-- The bound itself, for a module with a global. -/
theorem globalsSmallD_bound {q : VProg} (h : globalsSmallD q = true) (hne : q.m_globals ≠ []) :
    lowBoundD q < 2 ^ 21 := by
  unfold globalsSmallD at h
  cases hg : q.m_globals with
  | nil => exact absurd hg hne
  | cons g gs => simp [hg] at h; exact h

section D4

open Vellvm.Syntax.LLVMAst

/-- The register types of F4 are F3's (`tyOk 4 = tyOk 3`). -/
abbrev tyD4 : dtyp → Bool := tyD3

mutual
/-- The atoms of F4 (`FragmentX.atomX 4`): F3's, and the address `@g` of a global `g ∈ gl` of the
module. -/
def atomD4 (gl : List global_id) : exp dtyp → Bool
  | EXP_Struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs => atomD4L gl fs
  | EXP_Zero_initializer => true
  | EXP_Null => true
  | EXP_Ident (ID_Global g) => gl.contains g
  | e => atomD e
def atomD4L (gl : List global_id) : List (dtyp × exp dtyp) → Bool
  | [] => true
  | (t, e) :: r => tyD3 t && atomD4 gl e && atomD4L gl r
end

/-- A typed atom of F4. -/
def tatomD4 (gl : List global_id) : dtyp × exp dtyp → Bool
  | (t, e) => tyD3 t && atomD4 gl e

/-- The operations of F4: F3's (`opOkD3`) with F4's atoms. `freeze` (only at `fr`) takes a
pointer-free type (`tyD2`, `FragmentX.frzNoPtr`), as F3's `opOkD3`. -/
def opOkD4 (fr : Bool) (gl : List global_id) (e : exp dtyp) : Bool :=
  opOkD fr e ||
  match e with
  | OP_IBinop _ t a b => vecIntD t && atomD4 gl a && atomD4 gl b
  | OP_ICmp _ _ t a b => vecIntD t && atomD4 gl a && atomD4 gl b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t'
  | OP_Conversion (CONV_Pure Sext) t a t' => vecIntD t && vecIntD t' && atomD4 gl a
  | OP_Select fm (tc, c) x y =>
      fm.isEmpty && (i1TyD tc || vecI1D tc) && atomD4 gl c && tatomD4 gl x && tatomD4 gl y
  | OP_ExtractValue v _ => tatomD4 gl v
  | OP_InsertValue v x _ => tatomD4 gl v && tatomD4 gl x
  | OP_ExtractElement v i => vecIntD v.1 && tatomD4 gl v && intTyD i.1 && atomD4 gl i.2
  | OP_InsertElement v x i =>
      vecIntD v.1 && tatomD4 gl v && tatomD4 gl x && intTyD i.1 && atomD4 gl i.2
  | OP_ShuffleVector v w m =>
      vecIntD v.1 && tatomD4 gl v && tatomD4 gl w && vecIntD m.1 && atomD4 gl m.2
  | OP_Freeze x => fr && tyD2 x.1 && atomD4 gl x.2
  | OP_GetElementPtr _ t (pt, p) idxs =>
      memTyD t && ptrD pt && atomD4 gl p && !idxs.isEmpty
      && idxs.all (fun (ti, i) => intTyD ti && atomD4 gl i) && gepSizeD t
  | _ => false

/-- `FragmentX.falseLit` on `exp dtyp`. -/
def falseLitD : exp dtyp → Bool
  | EXP_Bool b => !b
  | EXP_Integer x => Equiv.FragX.litInt x == 0
  | _ => false

/-- `FragmentX.libArgsOk` on `exp dtyp`: `malloc` of a literal whose `i64` value, the literal mod
`2^64`, is `> 0`, `puts` of a global of the module, a memory
intrinsic with `isvolatile` the literal `false`. -/
def libArgsOkD (libs : List function_id) (gl : List global_id) (f : function_id)
    (args : List (exp dtyp)) : Bool :=
  if !libs.contains f then true
  else if f == Equiv.FragX.nm "malloc" then
    (match args with
     | [EXP_Integer x] => Equiv.FragX.litInt x % 2 ^ 64 > 0
     | _ => false)
  else if f == Equiv.FragX.nm "puts" then
    (match args with
     | [EXP_Ident (ID_Global g)] => gl.contains g
     | _ => false)
  else if Equiv.FragX.memIntrinsic f then
    (match args.getLast? with
     | some e => falseLitD e
     | none => false)
  else true

/-- The `malloc` arm of `libArgsOkD`: a declared `malloc`'s argument is
an integer literal whose `i64` value (the literal mod `2^64`, as both front ends wrap it) is
positive, so `malloc_sim4` can read the size from `InF4D` with widening. -/
theorem libArgsOkD_malloc {libs : List function_id} {gl : List global_id}
    {args : List (exp dtyp)} (hl : libs.contains (Equiv.FragX.nm "malloc") = true)
    (h : libArgsOkD libs gl (Equiv.FragX.nm "malloc") args = true) :
    ∃ x, args = [EXP_Integer x] ∧ 0 < Equiv.FragX.litInt x % 2 ^ 64 := by
  unfold libArgsOkD at h
  simp only [hl, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at h
  match args, h with
  | [EXP_Integer x], h =>
    simp only [decide_eq_true_eq] at h
    exact ⟨x, rfl, h⟩

/-- `immarg`, the only parameter attribute of F4's declarations (`FragmentX.declOk`). -/
def immargD : param_attr → Bool
  | PARAMATTR_Immarg => true
  | _ => false

/-- The shape `FragmentX.sigX` gives a call of a memory intrinsic declaration (`libDecls`' prototypes
`void (ptr, ptr|i8, i64|i32, i1)`): `void` into an `IVoid` id, four arguments, the last of type `i1`.
`memIntrCallOk` needs it on the lowered call, where `sigX` is gone. -/
def memIntrShapeD (t : dtyp) (id : instr_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) : Bool :=
  (match t, id with
   | .DTYPE_Base .DTYPE_Void, IVoid _ => true
   | _, _ => false)
  && args.length == 4
  && (match args.getLast? with
      | some ((.DTYPE_Base (.DTYPE_I .xH), _), _) => true
      | _ => false)

/-- The shape `FragmentX.sigX` gives a call of the declared `malloc` or `free` (`libDecls`'
prototypes `ptr (i64)` and `void (ptr)`): `malloc` into an `IId` id, `free` as `void` into an `IVoid`
id with one argument of type `ptr`. The heap call sites (`mallocCallOk`/`freeCallOk`, `heapShapesD`) need it on the lowered call, where
`sigX` is gone; as `memIntrShapeD`.
The `malloc` half checks only the `IId` result: `malloc`'s argument list (one integer literal, wrapped
positive) comes from `libArgsOkD`'s malloc arm, and the sites read neither the result type nor the
argument's type (`MallocSim4.mallocCallOk`). -/
def heapShapeD (libs : List function_id) (f : function_id) (t : dtyp) (id : instr_id)
    (args : List ((dtyp × exp dtyp) × List param_attr)) : Bool :=
  (!(libs.contains f && f == Equiv.FragX.nm "malloc") ||
    (match id with
     | IId _ => true
     | _ => false))
  && (!(libs.contains f && f == Equiv.FragX.nm "free") ||
    (match t, id, args with
     | .DTYPE_Base .DTYPE_Void, IVoid _, [((.DTYPE_Base .DTYPE_Pointer, _), _)] => true
     | _, _, _ => false))

/-- A direct call of F4: to a definition or a declaration of the module (`names`), with
`libArgsOkD` for a declared callee (`libs`), typed atom arguments of F4 whose attributes are at
most `immarg` (what `callee_attrs` merges in from a memory intrinsic's declaration), no bundles,
`tail` only in a function without `alloca` (`ha = false`, D-0021) and never on a declared memory
intrinsic (`FragmentX.memIntrNoTail`, like the notail-only `memIntrCallOk`) or on a declared
`malloc`/`free` (`FragmentX.heapNoTail`), and a declared memory intrinsic
called at `libDecls`' shape (`memIntrShapeD`, from `FragmentX.sigX`), and a
declared `malloc`/`free` likewise (`heapShapeD`; nested in the same
conjunct, so the conjuncts' positions are unchanged). -/
def callOkD4 (names libs : List function_id) (gl : List global_id) (ha : Bool) (id : instr_id) :
    instr dtyp → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      names.contains f
      && libArgsOkD libs gl f (args.map fun ((_, e), _) => e)
      && obs.isEmpty
      && args.all (fun (a, attrs) => tatomD4 gl a && attrs.all immargD)
      && anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | .DTYPE_Base .DTYPE_Void, IId _ => false
          | t, IId _ => tyD3 t
          | _, _ => false)
      && ((!(libs.contains f && Equiv.FragX.memIntrinsic f) || memIntrShapeD t id args)
          && heapShapeD libs f t id args)
      && Equiv.FragX.memIntrNoTail libs f anns
      && Equiv.FragX.heapNoTail libs f anns
  | _ => false

/-- An instruction of F4 (`ha`: the function has an `alloca`). -/
def instrOkD4 (fr : Bool) (names libs : List function_id) (gl : List global_id) (ha : Bool) :
    instr_id × instr dtyp → Bool
  | (_, INSTR_Comment _) => true
  | (IId _, INSTR_Op op) => opOkD4 fr gl op
  | (id, i@(INSTR_Call ..)) => callOkD4 names libs gl ha id i
  | (IId _, INSTR_Alloca t anns) => memTyD t && anns.all allocaAnnD
  | (IId _, INSTR_Load t (pt, p) anns) =>
      memTyD t && ptrD pt && atomD4 gl p && accessAnnOkD anns
  | (IVoid _, INSTR_Store (t, v) (pt, p) anns) =>
      memTyD t && atomD4 gl v && ptrD pt && atomD4 gl p && accessAnnOkD anns
  | _ => false

/-- A terminator of F4: F1's, or a `ret` of a typed atom of F4. -/
def termOkD4 (gl : List global_id) : terminator dtyp → Bool
  | TERM_Ret v => tatomD4 gl v
  | t => termOkD true t

/-- A φ-node of F4. -/
def phiOkD4 (gl : List global_id) : phi dtyp → Bool
  | Phi fm t args => fm.isEmpty && tyD3 t && args.all (fun (_, e) => atomD4 gl e)

def blockOkD4 (fr : Bool) (names libs : List function_id) (gl : List global_id) (ha : Bool)
    (b : block dtyp) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOkD4 gl ph && mdPosOnly md)
  && b.blk_code.all (fun (i, md) => instrOkD4 fr names libs gl ha i && mdPosOnly md)
  && (let ((_, t), md) := b.blk_term; termOkD4 gl t && mdPosOnly md)

/-- `FragmentX.outputUnused` on `mcfg dtyp` (D-0019): the results of `puts`/`putchar` (when
declared, `libs`) are unused. -/
def outputUnusedD (libs : List function_id) (d : VDef) : Bool :=
  let bs := d.df_instrs.blks
  let outs := bs.flatMap fun b => b.blk_code.filterMap fun
    | ((IId x, INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _), _) =>
        if Equiv.FragX.outputFn f && libs.contains f then some x else none
    | _ => none
  outs.all fun x => !bs.any (blockMentionsD x)

/-- The locals that hold a `puts`/`putchar` result (when declared, `libs`): the list
`outputUnusedD` reads. D-0019: their values differ between the two semantics, and no instruction,
φ-node or terminator of `d` may read them, so `RelF4`'s scopes mask them (`RelF4.maskSc`). -/
def outputsD (libs : List function_id) (d : VDef) : List local_id :=
  d.df_instrs.blks.flatMap fun b => b.blk_code.filterMap fun
    | ((IId x, INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _), _) =>
        if Equiv.FragX.outputFn f && libs.contains f then some x else none
    | _ => none

/-- `outputUnusedD` over `outputsD`. -/
theorem outputUnusedD_eq (libs : List function_id) (d : VDef) :
    outputUnusedD libs d =
      (outputsD libs d).all fun x => !d.df_instrs.blks.any (blockMentionsD x) := rfl

/-- `FragmentX.mallocStep` on `mcfg dtyp`. -/
def mallocStepD (bs : List (block dtyp)) (S : List local_id) : List local_id :=
  bs.flatMap fun b =>
    (b.blk_phis.filterMap fun ((x, Phi _ _ args), _) =>
      if !args.isEmpty && args.all (fun
          | (_, EXP_Ident (ID_Local y)) => S.contains y
          | _ => false) then some x else none)
    ++ (b.blk_code.filterMap fun
      | ((IId x, INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _), _) =>
          if f == Equiv.FragX.nm "malloc" then some x else none
      | ((IId x, INSTR_Op (OP_Select _ _ (_, EXP_Ident (ID_Local a)) (_, EXP_Ident (ID_Local b)))),
          _) => if S.contains a && S.contains b then some x else none
      | _ => none)

/-- `FragmentX.mallocRoots` on `mcfg dtyp`. -/
def mallocRootsD (d : VDef) : List local_id :=
  let bs := d.df_instrs.blks
  let n := bs.foldl (fun n b => n + b.blk_phis.length + b.blk_code.length) 0
  (List.range (n + 1)).foldl (fun S _ => mallocStepD bs S) []

/-- `FragmentX.freeOk` on `mcfg dtyp` (D-0042): every `free` (when declared) takes a local of
`mallocRootsD`. -/
def freeOkD (libs : List function_id) (d : VDef) : Bool :=
  !libs.contains (Equiv.FragX.nm "free") ||
  let roots := mallocRootsD d
  d.df_instrs.blks.all fun b => b.blk_code.all fun
    | ((_, INSTR_Call (_, EXP_Ident (ID_Global f)) args _ _), _) =>
        f != Equiv.FragX.nm "free" || (match args with
          | [((_, EXP_Ident (ID_Local x)), _)] => roots.contains x
          | _ => false)
    | _ => true

/-- `defOkD3` with F4's blocks, D-0019 (`outputUnusedD`) and D-0042 (`freeOkD`). -/
def defOkD4 (fr : Bool) (names libs : List function_id) (gl : List global_id) (d : VDef) : Bool :=
  let dc := d.df_prototype
  dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
  && dc.dc_attrs.all Equiv.Fragment.inertFnAttr && dc.dc_annotations.all defAnnOkD
  && d.df_instrs.blks.all (blockOkD4 fr names libs gl (hasAllocaD d))
  && outputUnusedD libs d && freeOkD libs d

/-- `FragmentX.globalAnnOk` on `dtyp`. -/
def globalAnnOkD : annotation dtyp → Bool
  | ANN_linkage _ | ANN_preemption_specifier _ | ANN_visibility _ | ANN_unnamed_addr _ => true
  | _ => false

/-- **No tail padding**: Vellvm's `alloc_size_dtyp t` is its
`Store_size_dtyp t`. LLVM2Lean's block of a global is `ty.allocSize` bytes, Vellvm's object
`Store_size` bytes; `LayoutMemTy.alloc_eq` makes the first Vellvm's `alloc_size_dtyp`. On
`memTyD` types the two differ only at a top-level vector whose byte size is not a power of two
(`<3 x i32>`: 12 against 16), which `FragX.padFree` excludes on the `Prog` side
(`allocEqD_ft`); a puts read past such a global would be UB on Vellvm and read LLVM2Lean's zero
padding. -/
def allocEqD (t : dtyp) : Bool :=
  @Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp
      Vellvm.Semantics.Implementations.Sizeof.SizeofV t ==
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t

/-- A global of F4 (`FragmentX.globalOk 4`; of `padFree`, only its consequence `allocEqD`): not
an alias, not `externally_initialized`, of a memory type without tail padding, initialised by an
atom of F4. -/
def globalOkD (gl : List global_id) (g : global dtyp) : Bool :=
  !g.g_alias && !g.g_externally_initialized && memTyD g.g_typ
  && (match g.g_exp with
      | some e => atomD4 gl e
      | none => false)
  && g.g_annotations.all globalAnnOkD
  && allocEqD g.g_typ

/-- A declaration of F4 (`FragmentX.declOk`; the prototype is erased by `typ_to_dtyp`): one of
`libDecls`' names, `immarg` parameter attributes only, inert function attributes; `free`'s not
`nofree` (`FragX.noNofreeAttr`). -/
def declOkD (d : declaration dtyp) : Bool :=
  (Equiv.FragX.libDecls.map (·.1)).contains d.dc_name
  && d.dc_param_attrs.1.isEmpty
  && d.dc_param_attrs.2.all (fun as => as.all immargD)
  && d.dc_attrs.all Equiv.Fragment.inertFnAttr && d.dc_annotations.all defAnnOkD
  && (d.dc_name != Equiv.FragX.nm "free" || d.dc_attrs.all Equiv.FragX.notNofree)

/-- The names of the declarations. -/
def declNamesD (q : VProg) : List function_id := q.m_declarations.map (·.dc_name)

/-- **D-0019's dead locals of `d` in `q`**: the locals holding the result of a call of a declared
`puts`/`putchar` (`outputsD` at `declNamesD q`, `defOkD4`'s `libs`). -/
def deadF4 (q : VProg) (d : VDef) : List local_id := outputsD (declNamesD q) d

/-- The names of the globals. -/
def globNamesD (q : VProg) : List global_id := q.m_globals.map (·.g_ident)

/-- F4 on `mcfg dtyp`, with `freeze` or not (`fr`). -/
def f4frD? (fr : Bool) (q : VProg) : Bool :=
  globalsSmallD q && q.m_globals.all (globalOkD (globNamesD q)) && q.m_declarations.all declOkD
  && (defNamesD q).contains (Name (string% "main"))
  && (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup
  && q.m_definitions.all
      (defOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q))
  && ((defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)
    && (q.m_definitions.all argvUnusedD && q.m_definitions.all ptrConstOkD))

/-- **The `freeze` arm is dead at `fr = false`**: the arm's guard is `fr &&`, so
`opOkD4 false` and with it `f4frD? false` (`InF4D`) do not depend on the arm's right-hand side. -/
theorem opOkD4_freeze_false (gl : List global_id) (x : dtyp × exp dtyp) :
    opOkD4 false gl (OP_Freeze x) = false := by
  simp [opOkD4, opOkD]

/-- **`InF4D q`**: the lowered program `q` is in F4. -/
def InF4D (q : VProg) : Prop := f4frD? false q = true
def InF4frD (q : VProg) : Prop := f4frD? true q = true

instance (q : VProg) : Decidable (InF4D q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF4frD q) := inferInstanceAs (Decidable (_ = true))

/-! ### `f4frD?`'s clauses by name

Callers read `f4frD?`'s clauses through these lemmas, not through positions in its `&&` chain:
each is proved by `simp` on the conjunction, so a new clause of `f4frD?` changes none of them and
none of their callers. -/

section Clauses
variable {fr : Bool} {q : VProg} (h : f4frD? fr q = true)
include h

/-- The globals bound (`globalsSmallD`). -/
theorem f4frD?_globalsSmall : globalsSmallD q = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- Every global passes `globalOkD`. -/
theorem f4frD?_globalOk : q.m_globals.all (globalOkD (globNamesD q)) = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- Every declaration passes `declOkD`. -/
theorem f4frD?_declOk : q.m_declarations.all declOkD = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- A definition is named `main`. -/
theorem f4frD?_main : (defNamesD q).contains (Name (string% "main")) = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

/-- The names of the declarations, definitions and globals are distinct. -/
theorem f4frD?_nodup : (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup := by
  unfold f4frD? at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2

/-- Every definition passes `defOkD4`. -/
theorem f4frD?_defOk :
    q.m_definitions.all (defOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q))
      = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- No definition is named as a Vellvm intrinsic (D-0046). -/
theorem f4frD?_notIntr :
    (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- Every definition leaves `argv` unused. -/
theorem f4frD?_argvUnused : q.m_definitions.all argvUnusedD = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- No definition has an aggregate constant with a pointer leaf. -/
theorem f4frD?_ptrConstOk : q.m_definitions.all ptrConstOkD = true := by
  unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

end Clauses

/-- `f4frD?` is the conjunction of its named clauses (to build an `f4frD?` proof by name). -/
theorem f4frD?_of_clauses {fr : Bool} {q : VProg} (hs : globalsSmallD q = true)
    (hg : q.m_globals.all (globalOkD (globNamesD q)) = true)
    (hdc : q.m_declarations.all declOkD = true)
    (hm : (defNamesD q).contains (Name (string% "main")) = true)
    (hnd : (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup)
    (hd : q.m_definitions.all
      (defOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q)) = true)
    (hi : (defNamesD q).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (ha : q.m_definitions.all argvUnusedD = true) (hp : q.m_definitions.all ptrConstOkD = true) :
    f4frD? fr q = true := by
  unfold f4frD?
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨hs, hg⟩, hdc⟩, hm⟩, hnd⟩, hd⟩, hi, ha, hp⟩

/-! The same clauses from `InF4D q` and `InF4frD q`, as `InF4D.declOk h` etc. -/

theorem InF4D.globalsSmall {q : VProg} (h : InF4D q) :
    globalsSmallD q = true :=
  f4frD?_globalsSmall h
theorem InF4D.globalOk {q : VProg} (h : InF4D q) :
    q.m_globals.all (globalOkD (globNamesD q)) = true :=
  f4frD?_globalOk h
theorem InF4D.declOk {q : VProg} (h : InF4D q) :
    q.m_declarations.all declOkD = true :=
  f4frD?_declOk h
theorem InF4D.main {q : VProg} (h : InF4D q) :
    (defNamesD q).contains (Name (string% "main")) = true :=
  f4frD?_main h
theorem InF4D.nodup {q : VProg} (h : InF4D q) :
    (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup :=
  f4frD?_nodup h
theorem InF4D.defOk {q : VProg} (h : InF4D q) :
    q.m_definitions.all
      (defOkD4 false (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q)) = true :=
  f4frD?_defOk h
theorem InF4D.notIntr {q : VProg} (h : InF4D q) :
    (defNamesD q).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true :=
  f4frD?_notIntr h
theorem InF4D.argvUnused {q : VProg} (h : InF4D q) :
    q.m_definitions.all argvUnusedD = true :=
  f4frD?_argvUnused h
theorem InF4D.ptrConstOk {q : VProg} (h : InF4D q) :
    q.m_definitions.all ptrConstOkD = true :=
  f4frD?_ptrConstOk h

theorem InF4frD.globalsSmall {q : VProg} (h : InF4frD q) :
    globalsSmallD q = true :=
  f4frD?_globalsSmall h
theorem InF4frD.globalOk {q : VProg} (h : InF4frD q) :
    q.m_globals.all (globalOkD (globNamesD q)) = true :=
  f4frD?_globalOk h
theorem InF4frD.declOk {q : VProg} (h : InF4frD q) :
    q.m_declarations.all declOkD = true :=
  f4frD?_declOk h
theorem InF4frD.main {q : VProg} (h : InF4frD q) :
    (defNamesD q).contains (Name (string% "main")) = true :=
  f4frD?_main h
theorem InF4frD.nodup {q : VProg} (h : InF4frD q) :
    (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup :=
  f4frD?_nodup h
theorem InF4frD.defOk {q : VProg} (h : InF4frD q) :
    q.m_definitions.all
      (defOkD4 true (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q)) = true :=
  f4frD?_defOk h
theorem InF4frD.notIntr {q : VProg} (h : InF4frD q) :
    (defNamesD q).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true :=
  f4frD?_notIntr h
theorem InF4frD.argvUnused {q : VProg} (h : InF4frD q) :
    q.m_definitions.all argvUnusedD = true :=
  f4frD?_argvUnused h
theorem InF4frD.ptrConstOk {q : VProg} (h : InF4frD q) :
    q.m_definitions.all ptrConstOkD = true :=
  f4frD?_ptrConstOk h

/-- `InF4D` gives the globals bound (what `MemInvInitF4.globalsLow_of_small` takes). -/
theorem globalsSmallD_of_inF4D {q : VProg} (h : InF4D q) : globalsSmallD q = true :=
  f4frD?_globalsSmall h

theorem globalsSmallD_of_inF4frD {q : VProg} (h : InF4frD q) : globalsSmallD q = true :=
  f4frD?_globalsSmall h

/-- `callOkD4`'s conjuncts on a direct call, by name. Callers read
`callOkD4` through `callOkD4_parts` and these fields, not through positional destructuring, so a
conjunct appended to `callOkD4` breaks only `callOkD4_parts`. -/
structure CallOkD4Parts (names libs : List function_id) (gl : List global_id) (ha : Bool)
    (id : instr_id) (t : dtyp) (f : function_id) (args : List (texp dtyp × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) : Prop where
  name : names.contains f = true
  libArgs : libArgsOkD libs gl f (args.map fun ((_, e), _) => e) = true
  obsEmpty : obs.isEmpty = true
  argsOk : args.all (fun (a, attrs) => tatomD4 gl a && attrs.all immargD) = true
  annsOk : anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false) = true
  ty : (match t, id with
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | .DTYPE_Base .DTYPE_Void, IId _ => false
          | t, IId _ => tyD3 t
          | _, _ => false) = true
  memIntrShape : (!(libs.contains f && Equiv.FragX.memIntrinsic f) || memIntrShapeD t id args) = true
  heapShape : heapShapeD libs f t id args = true
  memIntrNoTail : Equiv.FragX.memIntrNoTail libs f anns = true
  heapNoTail : Equiv.FragX.heapNoTail libs f anns = true

theorem callOkD4_parts {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {t : dtyp} {f : function_id} {args anns obs}
    (h : callOkD4 names libs gl ha id (INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs) = true) :
    CallOkD4Parts names libs gl ha id t f args anns obs := by
  simp only [callOkD4, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- `callOkD4`'s heap clauses by name: a call accepted by `callOkD4` has
`heapShapeD`'s `malloc`/`free` shape, arguments whose attributes are at most `immarg`, and (for a
declared `malloc`/`free`) no `tail`. Callers read these through this lemma, not through positions. -/
theorem callOkD4_heap {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {t : dtyp} {f : function_id} {args anns obs}
    (h : callOkD4 names libs gl ha id (INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs) = true) :
    heapShapeD libs f t id args = true ∧ args.all (fun x => x.2.all immargD) = true ∧
      Equiv.FragX.heapNoTail libs f anns = true := by
  have p := callOkD4_parts h
  have hargs := p.argsOk
  simp only [Bool.and_eq_true, List.all_eq_true] at hargs
  exact ⟨p.heapShape, List.all_eq_true.2 fun x hx => List.all_eq_true.2 (hargs x hx).2,
    p.heapNoTail⟩

end D4

section L4

open LLVM2Lean.IR

mutual
/-- A constant of F4: F3's at F3's register types, and the address of a global (space 0). -/
def constL4 : Const → Bool
  | .int _ _ => true
  | .null 0 => true
  | .global _ 0 => true
  | .undef t | .poison t | .zero t => tyL3 t
  | .vec t cs | .arr t cs => tyL3 t && constL4L cs
  | .struct false cs => constL4L cs
  | _ => false
def constL4L : List Const → Bool
  | [] => true
  | c :: cs => constL4 c && constL4L cs
end

/-- An operand of F4: a local or a constant of F4. -/
def opdL4 : Opd → Bool
  | .loc _ => true
  | .const c => constL4 c

/-- A direct call of F4: `callL3` with F4's operands and a defined or external callee, or a
memory intrinsic (`memcpy`, `memmove`, `memset`: Corr's `CalleeRel.intrinsic`), never
`tail` (as `callOkD4`'s `memIntrNoTail`; `memIntrCallOk` is notail only). -/
def callL4 (ha : Bool) (c : Call) : Bool :=
  (match c.callee with
   | .defined _ | .external _ => true
   | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memset => true
   | _ => false)
  && c.args.all (fun a => tyL3 a.ty && opdL4 a.val && decide (a.attrs = {}))
  && decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone
  && decide (c.tail = .none ∨ (c.tail = .tail ∧ ha = false) ∨ c.tail = .notail)
  && !c.fty.varargs && c.fty.params.all tyL3
  && (tyL3 c.fty.ret || decide (c.fty.ret = .void))
  && (match c.callee with
      | .intrinsic _ => decide (c.tail ≠ .tail)
      | _ => true)

/-- An instruction of F4: `instL3` with F4's operands and calls. -/
def instL4 (fr ha : Bool) : Inst → Bool
  | .bin _ _ _ a b _ => opdL4 a && opdL4 b
  | .icmp _ _ t a b => intOrVecL t && opdL4 a && opdL4 b
  | .cast op _ s d a =>
      decide (op = .trunc ∨ op = .zext ∨ op = .sext) && intOrVecL s && intOrVecL d && opdL4 a
  | .select ct t c a b => condTyL2 ct && tyL3 t && opdL4 c && opdL4 a && opdL4 b
  | .freeze t a => fr && tyL3 t && opdL4 a
  | .extractValue t a _ => tyL3 t && opdL4 a
  | .insertValue t a et v _ => tyL3 t && opdL4 a && tyL3 et && opdL4 v
  | .extractElement t v _ i => vecIntL t && opdL4 v && opdL4 i
  | .insertElement t v x _ i => vecIntL t && opdL4 v && opdL4 x && opdL4 i
  | .shuffleVector t a b _ => vecIntL t && opdL4 a && opdL4 b
  | .call c => callL4 ha c
  | .alloca t _ count _ sd => memTyL t && opdL4 count && !sd
  | .load t p _ vol md atm sp =>
      memTyL t && opdL4 p && !vol && decide (md = {}) && atm.isNone && decide (sp = {})
  | .store t v p _ vol atm sp =>
      memTyL t && opdL4 v && opdL4 p && !vol && atm.isNone && decide (sp = {})
  | .gep _ t b is as => memTyL t && opdL4 b && is.all (fun (_, i) => opdL4 i) && as == 0
  | _ => false

def jumpL4 (j : Jump) : Bool := j.args.all opdL4

/-- A terminator of F4. -/
def termL4 : Term → Bool
  | .ret (some o) => opdL4 o
  | .ret none => true
  | .br j => jumpL4 j
  | .condBr c j1 j2 => opdL c && jumpL4 j1 && jumpL4 j2
  | .switch _ c jd cs => opdL c && jumpL4 jd && cs.all (fun (_, j) => jumpL4 j)
  | .unreachable => true
  | _ => false

def blockL4 (fr ha : Bool) (l : Nat) (b : Block) : Bool :=
  (l == 0 || b.params.all tyL3) && b.landing.isNone
  && b.insts.all (instL4 fr ha) && termL4 b.term

/-- An F4 function: F3's (`funcL3`) with F4's blocks. Its attributes are inert (`inertAttrsL`:
`nounwind`, `nofree`, `nosync`, `noInfer`), as in F3; `nofree` is admitted: a `nofree` function
that calls `free` is LLVM2Lean UB, handled with the `free` step. -/
def funcL4 (fr : Bool) (fn : Func) : Bool :=
  inertAttrsL fn.attrs && fn.cc.isNone && fn.personality.isNone && fn.deadLabels == 0
  && decide (fn.retAttrs = {}) && fn.paramAttrs.all (decide <| · = {})
  && (fn.blocks.toList.zipIdx).all (fun (b, l) => blockL4 fr (hasAllocaL fn) l b)
  && argvUnusedL fn

/-- A global of F4 on LLVM2Lean's side (the `GlobalRel` image of `globalOkD`): a memory type, a
constant initialiser of F4, address space 0, an ordinary global. -/
def globalL4 (g : Global) : Bool :=
  memTyL g.ty
  && (match g.init with
      | some c => constL4 c
      | none => false)
  && g.space == 0 && decide (g.kind = .plain)

/-- A declaration of F4 on LLVM2Lean's side: the C calling convention, and the default `memory`
(no `memory(…)` attribute). The second clause mirrors `declOkD`'s `inertFnAttr` on Vellvm's side
(`decl_ok4`, through `declAttrs_mem_of_inert`); it is what makes an F4 built-in call push a
`readwrite` activation (`AccessFreeF4Frames.he_of_meet`). Its prototype is not
constrained here: that a declaration is the built-in at its C prototype, and so
not variadic, is `declsBuiltin_of_corr` (from `DeclRel`). -/
def declL4 (d : Decl) : Bool :=
  d.cc.isNone && decide (d.attrs.mem = {})

/-- **The bodies of F4 on LLVM2Lean's side** (`bodyL3?` with globals, declarations and F4's
functions). -/
def bodyL4? (fr : Bool) (m : Module) : Bool :=
  m.globals.all globalL4 && m.decls.all declL4 && m.kernels.isEmpty
  && m.mpLatches.isEmpty && m.mpOpen.isEmpty
  && m.funcs.all (funcL4 fr)

def bodyF4L (m : Module) : Prop := bodyL4? false m = true
def bodyF4frL (m : Module) : Prop := bodyL4? true m = true
/-- **The signatures of F4 on LLVM2Lean's side**: F3's (`sigL3?`); the declarations' types are
not constrained here (`declL4`). -/
def sigL4? (m : Module) : Bool := sigL3? m
def sigF4L (m : Module) : Prop := sigL4? m = true

/-- **`InF4L m`**: the module `m` is in F4. -/
def InF4L (m : Module) : Prop := bodyL4? false m = true ∧ sigL4? m = true
def InF4frL (m : Module) : Prop := bodyL4? true m = true ∧ sigL4? m = true

instance (m : Module) : Decidable (InF4L m) :=
  inferInstanceAs (Decidable (bodyL4? false m = true ∧ sigL4? m = true))
instance (m : Module) : Decidable (InF4frL m) :=
  inferInstanceAs (Decidable (bodyL4? true m = true ∧ sigL4? m = true))

/-- Every declaration of a module of F4 has the default `memory` (`declL4`). The F4 built-in call
then pushes a `readwrite` activation: with `AccessFreeF4Frames.he_of_meet`, this is the `he`
premise of `accessFree_builtin_F4`, from `InF4L`. -/
theorem decl_mem_of_bodyL4 {fr m} (h : bodyL4? fr m = true) {d : Nat} {dc : Decl}
    (hd : m.decls[d]? = some dc) : dc.attrs.mem = {} := by
  simp only [bodyL4?, Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.1.1.1.1.2 dc (Array.mem_of_getElem? hd)
  simp only [declL4, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem decl_mem_of_inF4L {m} (h : InF4L m) {d : Nat} {dc : Decl}
    (hd : m.decls[d]? = some dc) : dc.attrs.mem = {} := decl_mem_of_bodyL4 h.1 hd

end L4

/-- **Lemma (c), F4**: lowering keeps a program of F4 in F4. -/
def LowerF4 : Prop := ∀ p : Equiv.Fragment.Prog, Equiv.Fragment.InF4 p → InF4D (lower p)

/-- **Lemma (c), F4 with `freeze`**. -/
def LowerF4fr : Prop := ∀ p : Equiv.Fragment.Prog, Equiv.Fragment.InF4fr p → InF4frD (lower p)

/-! ## F3 ⊆ F4 on the D side -/

section Mono4
open Vellvm.Syntax.LLVMAst

mutual
theorem atomD4_of_atomD3 (gl : List global_id) : (e : exp dtyp) → atomD3 e = true →
    atomD4 gl e = true
  | EXP_Struct fs, h | EXP_Array fs, h | EXP_Vector fs, h | EXP_Cstring fs, h => by
    simp only [atomD3, atomD4] at h ⊢; exact atomD4L_of_atomD3L gl fs h
  | EXP_Zero_initializer, _ => rfl
  | EXP_Null, _ => rfl
  | EXP_Ident (ID_Global _), h => by simp [atomD3, atomD] at h
  | e, h => by
    cases e <;> first
      | (simp_all [atomD3, atomD4]; done)
      | (simp only [atomD3, atomD4] at h ⊢; exact atomD4L_of_atomD3L gl _ h)
      | (rename_i x; cases x <;> simp_all [atomD3, atomD4, atomD])
termination_by e => sizeOf e
theorem atomD4L_of_atomD3L (gl : List global_id) : (fs : List (dtyp × exp dtyp)) →
    atomD3L fs = true → atomD4L gl fs = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomD3L, atomD4L, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, atomD4_of_atomD3 gl e h.1.2⟩, atomD4L_of_atomD3L gl r h.2⟩
termination_by fs => sizeOf fs
end

theorem tatomD4_of_tatomD3 (gl : List global_id) {x : dtyp × exp dtyp} (h : tatomD3 x = true) :
    tatomD4 gl x = true := by
  rcases x with ⟨t, e⟩
  simp only [tatomD3, tatomD4, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, atomD4_of_atomD3 gl e h.2⟩

theorem opOkD4_of_opOkD3 {fr} (gl : List global_id) {e : exp dtyp} (h : opOkD3 fr e = true) :
    opOkD4 fr gl e = true := by
  unfold opOkD3 at h
  unfold opOkD4
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl h
  · right
    cases e <;> simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢ <;>
      first
      | (simp at h; done)
      | skip
    case OP_Conversion conv _ _ _ =>
      cases conv <;> try (simp at h; done)
      rename_i c
      cases c <;> simp_all [atomD4_of_atomD3]
    case OP_GetElementPtr =>
      simp only [List.all_eq_true, Bool.and_eq_true, Prod.forall] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1, atomD4_of_atomD3 gl _ h.1.1.1.2⟩, h.1.1.2⟩,
        fun a b hab => ⟨(h.1.2 a b hab).1, atomD4_of_atomD3 gl b (h.1.2 a b hab).2⟩⟩, h.2⟩
    case OP_Freeze x =>
      rcases x with ⟨t, e⟩
      simp only at h ⊢
      exact ⟨h.1, atomD4_of_atomD3 gl e h.2⟩
    all_goals simp_all [atomD4_of_atomD3, tatomD4_of_tatomD3]

theorem instrOkD4_of_instrOkD3 {fr defs ha} (gl : List global_id)
    {i : instr_id × instr dtyp} (h : instrOkD3 fr defs ha i = true) :
    instrOkD4 fr (defs ++ []) [] gl ha i = true := by
  rcases i with ⟨id, i⟩
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨ft, fe⟩
    cases fe <;> try (simp [instrOkD3, callOkD3] at h; done)
    rename_i x
    cases x <;> try (simp [instrOkD3, callOkD3] at h; done)
    simp only [instrOkD3, instrOkD4, callOkD3, callOkD4, Bool.and_eq_true, List.all_eq_true]
      at h ⊢
    refine ⟨⟨⟨⟨⟨⟨⟨⟨by simpa using h.1.1.1.1, by simp [libArgsOkD]⟩, h.1.1.1.2⟩, fun a ha => ?_⟩,
      h.1.2⟩, h.2⟩, by simp [heapShapeD]⟩, by simp [Equiv.FragX.memIntrNoTail]⟩, by simp [Equiv.FragX.heapNoTail]⟩
    have := h.1.1.2 a ha
    rcases a with ⟨a, at'⟩
    simp only [List.isEmpty_iff] at this ⊢
    exact ⟨tatomD4_of_tatomD3 gl this.1, by simp [this.2]⟩
  | INSTR_Op op => cases id <;> simp_all [instrOkD3, instrOkD4, opOkD4_of_opOkD3]
  | INSTR_Load t p anns =>
    rcases p with ⟨pt, p⟩
    cases id <;> simp_all [instrOkD3, instrOkD4, atomD4_of_atomD3]
  | INSTR_Store v p anns =>
    rcases v with ⟨t, v⟩; rcases p with ⟨pt, p⟩
    cases id <;> simp_all [instrOkD3, instrOkD4, atomD4_of_atomD3]
  | _ => cases id <;> simp_all [instrOkD3, instrOkD4]

theorem blockOkD4_of_blockOkD3 {fr defs ha} (gl : List global_id) {b : block dtyp}
    (h : blockOkD3 fr defs ha b = true) : blockOkD4 fr (defs ++ []) [] gl ha b = true := by
  rcases b with ⟨_, phis, code, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD3, blockOkD4, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · rcases x with ⟨⟨_, ⟨fm, t, args⟩⟩, md⟩
    have := hph _ hx
    simp only [phiOkD3, phiOkD4, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨this.1.1, fun a ha => atomD4_of_atomD3 gl _ (this.1.2 a ha)⟩, this.2⟩
  · rcases x with ⟨i, md⟩
    have := hcode _ hx
    exact ⟨instrOkD4_of_instrOkD3 gl this.1, this.2⟩
  · refine ⟨?_, hterm.2⟩
    have := hterm.1
    cases t <;> simp_all [termOkD3, termOkD4, tatomD4_of_tatomD3]

end Mono4

/-- Without declarations, D-0019's clause holds. -/
theorem outputUnusedD_nil (d : VDef) : outputUnusedD [] d = true := by
  unfold outputUnusedD
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_filterMap]
  rintro x ⟨b, -, i, -, hi⟩
  split at hi <;> simp at hi

/-- Every definition of an F4 program passes `defOkD4` at the program's names. -/
theorem defOkD4_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) :
    defOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) d = true :=
  List.all_eq_true.1 (f4frD?_defOk h) d hd

/-- **The `call` of a block of an F4 definition passes `callOkD4`** (`RelF3Lock.callOkD3_of_inF3D`
for F4). -/
theorem callOkD4_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {vb : Vellvm.Syntax.LLVMAst.block dtyp} (hvb : vb ∈ d.df_instrs.blks)
    {id : Vellvm.Syntax.LLVMAst.instr_id} {i : Vellvm.Syntax.LLVMAst.instr dtyp} {md : VMd}
    (hi : ((id, i), md) ∈ vb.blk_code) (hc : ∃ fn args anns obs, i = .INSTR_Call fn args anns obs) :
    callOkD4 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) id i =
      true := by
  have hok := defOkD4_of_f4frD h hd
  simp only [defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hb := hok.1.1.2 vb hvb
  simp only [blockOkD4, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨fn, args, anns, obs, rfl⟩ := hc
  exact (hb.1.2 _ hi).1

/-- Every definition of an F4 program leaves `argv` unused (`argvUnusedD`, F3's clause). -/
theorem argvUnusedD_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) : argvUnusedD d = true := by
  exact List.all_eq_true.1 (f4frD?_argvUnused h) d hd

/-- Every definition of an F4 program has no aggregate constant with a pointer leaf
(`ptrConstOkD`, F3's clause). -/
theorem ptrConstOkD_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) : ptrConstOkD d = true := by
  exact List.all_eq_true.1 (f4frD?_ptrConstOk h) d hd

/-- **D-0019, no dead local is read**: in an F4 program, no block of a definition `d` (its φ-nodes,
code or terminator) mentions a local of `deadF4 q d`, from `defOkD4`'s `outputUnusedD`. -/
theorem noDead_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) {d : VDef}
    (hd : d ∈ q.m_definitions) {x : Vellvm.Syntax.LLVMAst.local_id} (hx : x ∈ deadF4 q d) {b : Vellvm.Syntax.LLVMAst.block dtyp}
    (hb : b ∈ d.df_instrs.blks) : blockMentionsD x b = false := by
  have hok := defOkD4_of_f4frD h hd
  simp only [defOkD4, Bool.and_eq_true] at hok
  have hu := hok.1.2
  rw [outputUnusedD_eq, List.all_eq_true] at hu
  have := hu x hx
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  simpa using this b hb

/-- F3 ⊆ F4 on `mcfg dtyp`. -/
theorem inF4D_of_inF3D {q : VProg} (h : InF3D q) : InF4D q := by
  unfold InF3D f3frD? at h
  unfold InF4D f4frD?
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h ⊢
  obtain ⟨⟨⟨⟨⟨hg, hdc⟩, hn⟩, hnd⟩, hdefs⟩, hi, hx⟩ := h
  have hdn : declNamesD q = [] := by simp [declNamesD, hdc]
  have hgn : globNamesD q = [] := by simp [globNamesD, hg]
  refine ⟨⟨⟨⟨⟨⟨by simp [globalsSmallD, hg], by simp [hg]⟩, by simp [hdc]⟩, hn⟩,
    by simpa [hdn, hgn] using hnd⟩, fun d hd => ?_⟩, hi, hx⟩
  have h3 := hdefs d hd
  rw [hdn, hgn]
  simp only [defOkD3, defOkD4, Bool.and_eq_true, List.all_eq_true] at h3 ⊢
  exact ⟨⟨⟨h3.1, fun b hb => blockOkD4_of_blockOkD3 [] (h3.2 b hb)⟩, outputUnusedD_nil d⟩,
    by simp [freeOkD]⟩

/-! ## (b') for F4: the signatures

F4's prototypes are F3's (`tyOk 4 = tyOk 3`, `protoX 4 = protoX 3`), so the proof is `sig3_of`'s
with `fxfr? 4`. -/

section Sig4
open Vellvm.Syntax.LLVMAst Equiv.Bridge
open Equiv.Fragment (defs defNames isMain mainProtoOk)

mutual
theorem tyOk4_eq : (t : typ) → Equiv.FragX.tyOk 4 t = Equiv.FragX.tyOk 3 t
  | TYPE_I _ => rfl
  | TYPE_Vector _ t => by cases t <;> rfl
  | TYPE_Array _ t => by simp only [Equiv.FragX.tyOk, tyOk4_eq t]; rfl
  | TYPE_Struct ts => by simp only [Equiv.FragX.tyOk, tyOkL4_eq ts]; rfl
  | TYPE_Pointer _ => rfl
  | TYPE_FP f => by cases f <;> rfl
  | TYPE_B _ | TYPE_Iptr | TYPE_Void | TYPE_Label | TYPE_Token | TYPE_Metadata | TYPE_X86_mmx
  | TYPE_Function _ _ _ | TYPE_Packed_struct _ | TYPE_Opaque | TYPE_Identified _ => rfl
theorem tyOkL4_eq : (ts : List typ) → Equiv.FragX.tyOkL 4 ts = Equiv.FragX.tyOkL 3 ts
  | [] => rfl
  | t :: ts => by simp only [Equiv.FragX.tyOkL, tyOk4_eq t, tyOkL4_eq ts]
end

theorem protoX4_eq (t : typ) : Equiv.FragX.protoX 4 t = Equiv.FragX.protoX 3 t := by
  unfold Equiv.FragX.protoX
  split
  · rw [tyOkL4_eq]
    split
    · split <;> simp [tyOk4_eq]
    · rfl
  · rfl

theorem defX4_proto {p fr env} {d : definition typ (block typ × List (block typ))}
    (h : Equiv.FragX.defX 4 p fr env d = true) :
    (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
    (isMain d.df_prototype.dc_name = false → Equiv.FragX.protoX 3 d.df_prototype.dc_type ≠ none) := by
  unfold Equiv.FragX.defX at h
  simp only at h
  split at h
  · cases h
  · next rt hrt =>
    constructor
    · intro hm
      simp only [hm, ↓reduceIte] at hrt
      cases hc : mainProtoOk d.df_prototype.dc_type
      · simp [hc] at hrt
      · rfl
    · intro hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hrt
      rw [← protoX4_eq, hrt]; simp

theorem sig4_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {fr : Bool}
    (hp : Equiv.FragX.fxfr? 4 fr p = true) (hs : scalarParamsD p = true) (h : ProtoRel p m) :
    sigL4? m = true := by
  unfold sigL4?
  unfold Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨dm, hdm, hdmn⟩ := hmain
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  unfold sigL3?
  have hname : ∀ {d fn}, (d, fn) ∈ (defs p).zip m.funcs.toList →
      (isMain d.df_prototype.dc_name = true ↔ fn.name = "main") := by
    intro d fn hm
    rw [(hz _ hm).1]; exact name_main_iff
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨fn, hfn⟩ := mem_zip_left hlen' hdm
    have hm : isMain dm.df_prototype.dc_name = true := by
      rw [hdmn]; unfold isMain; simp
    rw [Array.any_eq_true']
    exact ⟨fn, Array.mem_toList_iff.1 (List.of_mem_zip hfn).2, by simpa using (hname hfn).1 hm⟩
  · rw [Array.all_eq_true']
    intro fn hfn
    obtain ⟨d, hdz⟩ := mem_zip_right hlen' (Array.mem_toList_iff.2 hfn)
    have hd := (List.of_mem_zip hdz).1
    have hp := hz _ hdz
    obtain ⟨hmain, hother⟩ := defX4_proto (hdefs d hd)
    by_cases hn : fn.name = "main"
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact mainSig_of (hmain ((hname hdz).2 hn)) hp.2
    · have hn' : (fn.name == "main") = false := by simpa using hn
      have hm' : isMain d.df_prototype.dc_name = false := by
        cases h : isMain d.df_prototype.dc_name
        · rfl
        · exact absurd ((hname hdz).1 h) hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      refine otherSig3_of (hother hm') ?_ hp.2
      intro r ps va hty
      have := List.all_eq_true.1 hs d hd
      rw [hm', hty] at this
      simpa using this

end Sig4

/-! ## Lemma (c) for F4: `lower_F4`

`LowerF3.lower_f3fr` extended to the module level. The blocks go through `blockX4_ft` (F3's
transport plus the library calls of `callX 4`, whose `immarg` argument attributes come from the
callee attributes, `CalleesImm`); D-0019 and D-0042 transfer exactly (`outputUnused_low`,
`freeOk_low`: the lowering keeps the call targets, the argument expressions' locals and the block
lengths, so `mallocRoots` is the same list); the globals and declarations through `global_ok4` and
`decl_ok4`; the name clause is `fxfr?`'s up to a permutation. -/

section LowerF4Proof

namespace LowerF4
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Corr.LowerF2 (SigsIn anns_of_callX bare_of_defX)

mutual
theorem memTyOk4_eq : (t : typ) → memTyOk 4 t = memTyOk 3 t
  | TYPE_I _ => rfl
  | TYPE_Vector _ t => by cases t <;> rfl
  | TYPE_Array _ t => by simp only [memTyOk, memTyOk4_eq t]
  | TYPE_Struct ts => by simp only [memTyOk, memTyOkL4_eq ts]
  | TYPE_Pointer _ => rfl
  | TYPE_FP f => by cases f <;> rfl
  | TYPE_B _ | TYPE_Iptr | TYPE_Void | TYPE_Label | TYPE_Token | TYPE_Metadata | TYPE_X86_mmx
  | TYPE_Function _ _ _ | TYPE_Packed_struct _ | TYPE_Opaque | TYPE_Identified _ => rfl
theorem memTyOkL4_eq : (ts : List typ) → memTyOkL 4 ts = memTyOkL 3 ts
  | [] => rfl
  | t :: ts => by simp only [memTyOkL, memTyOk4_eq t, memTyOkL4_eq ts]
end

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

theorem tyD4_ft (t : typ) (h : tyOk 4 t = true) : tyD3 (τ t) = true :=
  LowerF3.tyD3_ft env t (by rw [← tyOk4_eq]; exact h)

theorem memTyD4_ft (t : typ) (h : memTyOk 4 t = true) : memTyD (τ t) = true :=
  LowerF3.memTyD_ft env t (by rw [← memTyOk4_eq]; exact h)

mutual
theorem atomD4_ft (gl : List global_id) : (e : exp typ) → atomX 4 gl e = true →
    atomD4 gl (ft_exp (τ) e) = true
  | EXP_Struct fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD4, tfmap_TFunctor_list]; exact atomD4L_ft gl fs h.2
  | EXP_Array fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD4, tfmap_TFunctor_list]; exact atomD4L_ft gl fs h.2
  | EXP_Vector fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD4, tfmap_TFunctor_list]; exact atomD4L_ft gl fs h.2
  | EXP_Cstring fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD4, tfmap_TFunctor_list]; exact atomD4L_ft gl fs h.2
  | EXP_Zero_initializer, _ => by rw [ft_exp]; rfl
  | EXP_Null, _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Local _), _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Global g), h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; exact h.2
  | EXP_Integer _, _ => by rw [ft_exp]; rfl
  | EXP_Bool _, _ => by rw [ft_exp]; rfl
  | EXP_Undef, _ => by rw [ft_exp]; rfl
  | EXP_Poison, _ => by rw [ft_exp]; rfl
  | EXP_Float (FS_decimal _), h => by simp [atomX] at h
  | EXP_Float (FS_hex t _), h => by cases t <;> simp [atomX, atom] at h
  | e, h => by
    cases e <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl) | skip
    all_goals first
      | (rename_i id; cases id <;>
          first
          | (simp [atomX, atom] at h; done)
          | (rw [ft_exp]; rfl)
          | (simp only [atomX, Bool.and_eq_true] at h; rw [ft_exp]; simpa [atomD4, endo] using h))
      | (rename_i fs; simp only [atomX, Bool.and_eq_true] at h
         rw [ft_exp]; simp only [atomD4, tfmap_TFunctor_list]; exact atomD4L_ft gl fs h.2)
      | (rename_i f; rcases f with _ | ⟨t, _⟩ <;> try cases t
         all_goals (simp [atomX, atom] at h; done))
termination_by e => sizeOf e
theorem atomD4L_ft (gl : List global_id) : (fs : List (typ × exp typ)) → atomXL 4 gl fs = true →
    atomD4L gl (fs.map (ft_exp.ftexp (τ))) = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomXL, Bool.and_eq_true] at h
    simp only [List.map_cons, ft_exp.ftexp, atomD4L, Bool.and_eq_true]
    exact ⟨⟨tyD4_ft env t h.1.1, atomD4_ft gl e h.1.2⟩, atomD4L_ft gl r h.2⟩
termination_by fs => sizeOf fs
end

theorem tatom4_ft (gl : List global_id) (x : typ × exp typ) (h : tatom 4 gl x = true) :
    tatomD4 gl (τ x.1, ft_exp (τ) x.2) = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h
  simp only [tatomD4, Bool.and_eq_true]
  exact ⟨tyD4_ft env t h.1, atomD4_ft env gl e h.2⟩

theorem opF2_4_ft (gl : List global_id) (fr) (e : exp typ) (h : opF2 4 fr gl e = true) :
    opOkD4 fr gl (ft_exp (τ) e) = true := by
  unfold opOkD4
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_IBinop _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, atomD4_ft env gl _ h.1.2⟩, atomD4_ft env gl _ h.2⟩
  | OP_ICmp _ _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, atomD4_ft env gl _ h.1.2⟩, atomD4_ft env gl _ h.2⟩
  | OP_Conversion conv t a t' =>
    cases conv with
    | CONV_Pure c =>
      cases c <;> simp only [opF2, Bool.and_eq_true] at h <;> try (simp at h; done)
      all_goals (rw [ft_exp]; simp only [Bool.and_eq_true]
                 exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, LowerF2.vecInt_ft env _ h.1.2⟩,
                   atomD4_ft env gl _ h.2⟩)
    | _ => simp [opF2] at h
  | OP_Select fm c x y =>
    rcases c with ⟨tc, c⟩
    simp only [opF2, Bool.and_eq_true, Bool.or_eq_true] at h; rw [ft_exp]
    simp only [ft_exp.ftexp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨h.1.1.1.1, ?_⟩, atomD4_ft env gl _ h.1.1.2⟩, tatom4_ft env gl _ h.1.2⟩, tatom4_ft env gl _ h.2⟩
    rcases h.1.1.1.2 with h1 | h1
    · left; exact Lower.i1Ty_ft env _ h1
    · right; exact LowerF2.vecI1_ft env _ h1
  | OP_ExtractValue v _ =>
    simp only [opF2] at h; rw [ft_exp]; simp only [ft_exp.ftexp]; exact tatom4_ft env gl _ h
  | OP_InsertValue v x _ =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨tatom4_ft env gl _ h.1, tatom4_ft env gl _ h.2⟩
  | OP_ExtractElement v i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1, tatom4_ft env gl _ h.1.1.2⟩, Lower.intTy_ft env _ h.1.2⟩,
      atomD4_ft env gl _ h.2⟩
  | OP_InsertElement v x i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1.1, tatom4_ft env gl _ h.1.1.1.2⟩, tatom4_ft env gl _ h.1.1.2⟩,
      Lower.intTy_ft env _ h.1.2⟩, atomD4_ft env gl _ h.2⟩
  | OP_ShuffleVector v w m =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1.1, tatom4_ft env gl _ h.1.1.1.2⟩, tatom4_ft env gl _ h.1.1.2⟩,
      LowerF2.vecInt_ft env _ h.1.2⟩, atomD4_ft env gl _ h.2⟩
  | OP_Freeze x =>
    simp only [opF2, tatom, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨h.1.1, LowerF2.tyD2_ft env _ (LowerF3.tyOk2_of_frz _ (by rw [← tyOk4_eq]; exact h.1.2.1) h.2)⟩,
      atomD4_ft env gl _ h.1.2.2⟩
  | _ => simp [opF2] at h

theorem opF3_4_ft (gl : List global_id) (fr) (e : exp typ) (h : opF3 4 gl e = true) :
    opOkD4 fr gl (ft_exp (τ) e) = true := by
  unfold opOkD4
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_GetElementPtr fl t p idxs =>
    rcases p with ⟨pt, p⟩
    simp only [opF3, Bool.and_eq_true, List.all_eq_true] at h
    rw [ft_exp]
    simp only [ft_exp.ftexp, tfmap_TFunctor_list, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨⟨⟨⟨memTyD4_ft env t h.1.1.1.1.1, LowerF3.ptrD_ft env pt h.1.1.1.1.2⟩,
      atomD4_ft env gl p h.1.1.1.2⟩, by simpa using h.1.1.2⟩, ?_⟩,
      LowerF3.gepSize_ft env t (by rw [← memTyOk4_eq]; exact h.1.1.1.1.1) h.2⟩
    rintro _ ⟨⟨ti, i⟩, hm, rfl⟩
    have := h.1.2 _ hm
    simp only at this
    simp only
    exact ⟨Lower.intTy_ft env _ this.1, atomD4_ft env gl _ this.2⟩
  | _ => simp [opF3] at h

theorem opX4_ft (gl : List global_id) (fr) (e : exp typ) (h : opX 4 fr gl e = true) :
    opOkD4 fr gl (ft_exp (τ) e) = true := by
  simp only [opX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨h5, -⟩) | ⟨h6, -⟩
  · exact opOkD4_of_opOkD3 gl (LowerF3.opOkD3_of_opOkD (Lower.opOk_ft env fr e h))
  · exact opF2_4_ft env gl fr e h
  · exact opF3_4_ft env gl fr e h
  · exact absurd h5 (by decide)
  · exact absurd h6 (by decide)


end Env
end LowerF4

namespace LowerF4
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Corr.LowerF2 (SigsIn anns_of_callX bare_of_defX)

/-- `Lower.CalleesBare` weakened for F4: a declared memory intrinsic's parameters carry `immarg`
(`FragmentX.declOk`), so the callee attributes are no return attributes and `immarg`-only
parameter attributes. -/
def CalleesImm (C : CA) : Prop :=
  ∀ f v, Vellvm.Syntax.RawIdMaps.rid_lookup f C = some v → v.1 = [] ∧ v.2.all (·.all immargD)

def ImmP (pa : List param_attr × List (List param_attr)) : Prop :=
  pa.1 = [] ∧ pa.2.all (·.all immargD)

attribute [local instance] lexOrd in
local instance : Std.TransCmp Vellvm.Syntax.RawIdMaps.RM.cmp := Lower.rm_cmp_eq ▸ inferInstance

theorem callees_imm (p : Prog) (h : ∀ t ∈ p, (∀ d, t = TLE_Declaration d → ImmP d.dc_param_attrs) ∧
      ∀ d, t = TLE_Definition d → ImmP d.df_prototype.dc_param_attrs) :
    CalleesImm (callee_attrs p) := by
  unfold callee_attrs
  have h0 : CalleesImm Vellvm.Syntax.RawIdMaps.RM.empty := by
    intro f v hv
    simp [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find,
      Vellvm.Syntax.RawIdMaps.RM.empty] at hv
  revert h0
  generalize (Vellvm.Syntax.RawIdMaps.RM.empty : CA) = C
  induction p generalizing C with
  | nil => exact id
  | cons t l ih =>
    intro hC
    simp only [List.foldl_cons]
    apply ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    cases t <;> try exact hC
    · rename_i d
      intro f v hv
      rw [Lower.rm_lookup_add] at hv
      split at hv
      · cases hv; exact h1 d rfl
      · exact hC f v hv
    · rename_i d
      intro f v hv
      rw [Lower.rm_lookup_add] at hv
      split at hv
      · cases hv; exact h2 d rfl
      · exact hC f v hv

/-- Instance of `callees_imm`: the declaration
`declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1 immarg)`. -/
def memcpyDecl : declaration typ :=
  mk_declaration (Name (string% "llvm.memcpy.p0.p0.i64"))
    (TYPE_Function TYPE_Void [TYPE_Pointer none, TYPE_Pointer none, TYPE_I 64, TYPE_I 1] false)
    ([], [[], [], [], [PARAMATTR_Immarg]]) [] []

/-- The one-declaration module of `memcpyDecl`. -/
def memcpyP : Prog := [TLE_Declaration memcpyDecl]

/-- `CalleesImm` holds for `memcpyP`, through `callees_imm`. -/
theorem calleesImm_memcpy : CalleesImm (callee_attrs memcpyP) :=
  callees_imm memcpyP (by
    intro t ht
    simp only [memcpyP, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    refine ⟨fun d hd => ?_, fun d hd => nomatch hd⟩
    cases hd; exact ⟨rfl, by decide⟩)

/-- F1's `Lower.CalleesBare` fails on `memcpyP`, so F4 needs the weaker `CalleesImm`. -/
theorem not_calleesBare_memcpy : ¬ Lower.CalleesBare (callee_attrs memcpyP) := by
  intro h
  have := h (Name (string% "llvm.memcpy.p0.p0.i64")) ([], [[], [], [], [PARAMATTR_Immarg]])
    (by rfl)
  simp at this

theorem merge_arg_fst (args : List (texp typ × List param_attr)) (as : List (List param_attr)) :
    (merge_arg_attrs args as).map Prod.fst = args.map Prod.fst := by
  induction args generalizing as with
  | nil => cases as <;> rfl
  | cons a args ih =>
    cases as with
    | nil => rfl
    | cons x as => rcases a with ⟨a, at'⟩; simp [merge_arg_attrs, ih]

theorem merge_arg_imm (args : List (texp typ × List param_attr)) (as : List (List param_attr))
    (h : ∀ x ∈ args, x.2.all immargD = true) (has : as.all (·.all immargD) = true) :
    ∀ x ∈ merge_arg_attrs args as, x.2.all immargD = true := by
  induction args generalizing as with
  | nil => cases as <;> simp [merge_arg_attrs]
  | cons a args ih =>
    cases as with
    | nil => exact h
    | cons y as =>
      rcases a with ⟨a, at'⟩
      simp only [List.all_cons, Bool.and_eq_true] at has
      simp only [merge_arg_attrs, List.mem_cons, forall_eq_or_imp, List.all_append,
        Bool.and_eq_true]
      exact ⟨⟨h _ List.mem_cons_self, has.1⟩,
        ih as (fun x hx => h x (List.mem_cons_of_mem _ hx)) has.2⟩

theorem resolve_call4 (G : GR) (C : CA) (hC : CalleesImm C) (fn args anns obs)
    (hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true) :
    ∃ args', resolve_instr G C (INSTR_Call (T := typ) fn args anns obs) =
      INSTR_Call fn args' anns obs ∧ args'.map Prod.fst = args.map Prod.fst ∧
      ((∀ x ∈ args, x.2.all immargD = true) → ∀ x ∈ args', x.2.all immargD = true) := by
  have hexp : expand_annotations G anns = anns := by
    unfold expand_annotations
    induction anns with
    | nil => rfl
    | cons a anns ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hanns
      rw [List.flatMap_cons, ih hanns.2]
      cases a <;> simp_all
  simp only [resolve_instr, merge_callee_attrs]
  split
  · split
    · rename_i f _ ra _ hl
      obtain ⟨h1, h2⟩ := hC _ _ hl
      simp at h1; subst h1
      exact ⟨_, by simp [hexp], merge_arg_fst _ _, fun h => merge_arg_imm _ _ h h2⟩
    · exact ⟨_, by simp [hexp], rfl, id⟩
  · exact ⟨_, by simp [hexp], rfl, id⟩

/-- `libDecls`' prototype of a memory intrinsic: `void (_, _, _, i1)`, not variadic. -/
def memProtoOk : typ → Bool
  | TYPE_Function TYPE_Void [_, _, _, TYPE_I 1] false => true
  | _ => false

theorem libDecls_mem_proto : libDecls.all (fun l => !memIntrinsic l.1 || memProtoOk l.2) = true := by
  decide +kernel

theorem libDecls_mem_intr :
    (libDecls.drop 4).all (fun l => Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic l.1) = true := by
  decide +kernel

theorem memIntrinsic_intr {f : function_id} (h : memIntrinsic f = true) :
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic f = true := by
  unfold memIntrinsic at h
  obtain ⟨l, hl, he⟩ := List.any_eq_true.1 h
  simp only [beq_iff_eq] at he; subst he
  exact List.all_eq_true.1 libDecls_mem_intr l hl

theorem memProto_eq {ft : typ} (hf : memProtoOk ft = true) :
    ∃ a b c, ft = TYPE_Function TYPE_Void [a, b, c, TYPE_I 1] false := by
  unfold memProtoOk at hf; split at hf <;> simp at hf
  exact ⟨_, _, _, rfl⟩

theorem memProto_of_match {a b c dt : typ}
    (h : (match TYPE_Function TYPE_Void [a, b, c, TYPE_I 1] false, dt with
      | TYPE_Function r ps va, TYPE_Function r' ps' va' => va == va' && tyEq r r' && tyEqL ps ps'
      | _, _ => false) = true) : memProtoOk dt = true := by
  cases dt with
  | TYPE_Function r ps va =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, hr⟩, hp⟩ := h
    cases va <;> simp at hv
    cases r <;> simp [tyEq] at hr
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, ps⟩⟩⟩⟩⟩ <;> simp [tyEqL] at hp
    obtain ⟨-, -, -, hd⟩ := hp
    cases d <;> simp [tyEq] at hd
    subst hd; rfl
  | _ => simp at h

theorem memProto_of_declOk {p : Equiv.Fragment.Prog} {d : declaration typ} (h : declOk p d = true)
    (hm : memIntrinsic d.dc_name = true) : memProtoOk d.dc_type = true := by
  simp only [declOk, Bool.and_eq_true] at h
  have h := h.1.1.1.1.1
  revert h
  cases hfd : libDecls.find? (fun l => l.1 == d.dc_name) with
  | none => simp
  | some l =>
    intro h
    have hl := List.mem_of_find?_eq_some hfd
    have he := List.find?_some hfd
    simp only [beq_iff_eq] at he
    have := List.all_eq_true.1 libDecls_mem_proto l hl
    rw [he, hm] at this
    rcases l with ⟨_, ft⟩
    obtain ⟨a, b, c, rfl⟩ := memProto_eq (by simpa using this)
    exact memProto_of_match h

theorem sig_mem {ft t : typ} {tys : List typ} (hm : memProtoOk ft = true) (h : sigX ft t tys = true) :
    t = TYPE_Void ∧ ∃ a b c, tys = [a, b, c, TYPE_I 1] := by
  unfold memProtoOk at hm
  split at hm <;> simp at hm
  simp only [sigX, Bool.and_eq_true] at h
  obtain ⟨ht, hp⟩ := h
  cases t <;> simp [tyEq] at ht
  refine ⟨rfl, ?_⟩
  rcases tys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, ps⟩⟩⟩⟩⟩ <;> simp [tyEqL] at hp
  obtain ⟨-, -, -, hd⟩ := hp
  cases d <;> simp [tyEq] at hd
  subst hd; exact ⟨a, b, c, rfl⟩

/-- The memory intrinsics among the library callees have `libDecls`' prototype in `sigs`. -/
def MemSigs (envX : Equiv.FragX.Env) : Prop :=
  ∀ f, envX.libs.contains f = true → memIntrinsic f = true →
    ∀ x, envX.sigs.find? (fun d => d.1 == f) = some x → memProtoOk x.2 = true

/-- `libDecls`' prototype of `malloc` (`ptr (i64)`), as far as `heapShapeD` needs it: a pointer
result. -/
def mallocProtoOk : typ → Bool
  | TYPE_Function (TYPE_Pointer _) _ false => true
  | _ => false

/-- `libDecls`' prototype of `free`: `void (ptr)`. -/
def freeProtoOk : typ → Bool
  | TYPE_Function TYPE_Void [TYPE_Pointer _] false => true
  | _ => false

theorem libDecls_malloc :
    (libDecls.find? (fun l => l.1 == nm "malloc")).all (fun x => mallocProtoOk x.2) = true := by
  decide +kernel

theorem libDecls_free :
    (libDecls.find? (fun l => l.1 == nm "free")).all (fun x => freeProtoOk x.2) = true := by
  decide +kernel

theorem mallocProto_of_match {ft dt : typ}
    (h : (match ft, dt with
      | TYPE_Function r ps va, TYPE_Function r' ps' va' => va == va' && tyEq r r' && tyEqL ps ps'
      | _, _ => false) = true) (hf : mallocProtoOk ft = true) : mallocProtoOk dt = true := by
  unfold mallocProtoOk at hf; split at hf <;> simp at hf
  cases dt with
  | TYPE_Function r ps va =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, hr⟩, -⟩ := h
    cases va <;> simp at hv
    cases r <;> simp [tyEq] at hr
    rfl
  | _ => simp at h

theorem freeProto_of_match {ft dt : typ}
    (h : (match ft, dt with
      | TYPE_Function r ps va, TYPE_Function r' ps' va' => va == va' && tyEq r r' && tyEqL ps ps'
      | _, _ => false) = true) (hf : freeProtoOk ft = true) : freeProtoOk dt = true := by
  unfold freeProtoOk at hf; split at hf <;> simp at hf
  cases dt with
  | TYPE_Function r ps va =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, hr⟩, hp⟩ := h
    cases va <;> simp at hv
    cases r <;> simp [tyEq] at hr
    rcases ps with _ | ⟨a, _ | ⟨b, ps⟩⟩ <;> simp [tyEqL] at hp
    cases a <;> simp [tyEq] at hp
    rfl
  | _ => simp at h

theorem mallocProto_of_declOk {p : Equiv.Fragment.Prog} {d : declaration typ}
    (h : declOk p d = true) (hm : d.dc_name = nm "malloc") : mallocProtoOk d.dc_type = true := by
  simp only [declOk, Bool.and_eq_true] at h
  have h := h.1.1.1.1.1
  have hl := libDecls_malloc
  rw [hm] at h
  revert h hl
  cases libDecls.find? (fun l => l.1 == nm "malloc") with
  | none => simp
  | some l => intro h hl; rcases l with ⟨_, ft⟩; exact mallocProto_of_match h (by simpa using hl)

theorem freeProto_of_declOk {p : Equiv.Fragment.Prog} {d : declaration typ}
    (h : declOk p d = true) (hm : d.dc_name = nm "free") : freeProtoOk d.dc_type = true := by
  simp only [declOk, Bool.and_eq_true] at h
  have h := h.1.1.1.1.1
  have hl := libDecls_free
  rw [hm] at h
  revert h hl
  cases libDecls.find? (fun l => l.1 == nm "free") with
  | none => simp
  | some l => intro h hl; rcases l with ⟨_, ft⟩; exact freeProto_of_match h (by simpa using hl)

theorem sig_malloc {ft t : typ} {tys : List typ} (hm : mallocProtoOk ft = true)
    (h : sigX ft t tys = true) : ∃ u, t = TYPE_Pointer u := by
  unfold mallocProtoOk at hm
  split at hm <;> simp at hm
  simp only [sigX, Bool.and_eq_true] at h
  cases t <;> simp [tyEq] at h
  exact ⟨_, rfl⟩

theorem sig_free {ft t : typ} {tys : List typ} (hm : freeProtoOk ft = true)
    (h : sigX ft t tys = true) : t = TYPE_Void ∧ ∃ u, tys = [TYPE_Pointer u] := by
  unfold freeProtoOk at hm
  split at hm <;> simp at hm
  simp only [sigX, Bool.and_eq_true] at h
  obtain ⟨ht, hp⟩ := h
  cases t <;> simp [tyEq] at ht
  refine ⟨rfl, ?_⟩
  rcases tys with _ | ⟨a, _ | ⟨b, ps⟩⟩ <;> simp [tyEqL] at hp
  cases a <;> simp [tyEq] at hp
  exact ⟨_, rfl⟩

/-- `malloc` and `free` among the library callees have `libDecls`' prototype in `sigs`. -/
def HeapSigs (envX : Equiv.FragX.Env) : Prop :=
  ∀ f, envX.libs.contains f = true → ∀ x, envX.sigs.find? (fun d => d.1 == f) = some x →
    (f = nm "malloc" → mallocProtoOk x.2 = true) ∧ (f = nm "free" → freeProtoOk x.2 = true)

theorem malloc_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (nm "malloc") = true := by
  decide +kernel

theorem free_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (nm "free") = true := by
  decide +kernel

section Env2
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

theorem falseLitD_ft (e : exp typ) (h : falseLit e = true) : falseLitD (ft_exp (τ) e) = true := by
  cases e <;> simp [falseLit] at h <;> rw [ft_exp] <;> simp [falseLitD, h]

theorem libArgsOkD_ft (libs : List function_id) (gl : List global_id) (f : function_id)
    (es : List (exp typ)) (h : libArgsOk libs gl f es = true) :
    libArgsOkD libs gl f (es.map (ft_exp (τ))) = true := by
  unfold libArgsOk at h; unfold libArgsOkD
  split
  · rfl
  rename_i hl; simp only [hl] at h
  split
  · rename_i hm; simp only [hm, ite_true] at h
    match es, h with
    | [EXP_Integer x], h => rw [List.map_cons, List.map_nil, ft_exp]; exact h
  rename_i hm; simp only [hm] at h
  split
  · rename_i hp; simp only [hp, ite_true] at h
    match es, h with
    | [EXP_Ident (ID_Global g)], h => rw [List.map_cons, List.map_nil, ft_exp]; exact h
  rename_i hp; simp only [hp] at h
  split
  · rename_i hi; simp only [hi, ite_true] at h
    rw [List.getLast?_map]
    revert h; cases es.getLast? with
    | none => simp
    | some e => exact falseLitD_ft env e
  · rfl

/-- `memIntrNoTail` is invariant under the type translation: `tfmap` keeps each `tail` annotation. -/
theorem memIntrNoTail_ft {libs f} {anns : List (annotation typ)}
    (h : Equiv.FragX.memIntrNoTail libs f anns = true) :
    Equiv.FragX.memIntrNoTail libs f (tfmap (T := fun T => List (annotation T)) (τ) anns) = true := by
  unfold Equiv.FragX.memIntrNoTail at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · right
    induction anns with
    | nil => rfl
    | cons a anns ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      have := ih h.2
      simp only [tfmap, List.map_cons, List.all_cons] at this ⊢
      rw [this]; have h1 := h.1; cases a <;> simp_all
      rename_i t; cases t <;> simp_all

/-- `heapNoTail` is invariant under the type translation: `tfmap` keeps each `tail` annotation. -/
theorem heapNoTail_ft {libs f} {anns : List (annotation typ)}
    (h : Equiv.FragX.heapNoTail libs f anns = true) :
    Equiv.FragX.heapNoTail libs f (tfmap (T := fun T => List (annotation T)) (τ) anns) = true := by
  unfold Equiv.FragX.heapNoTail at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · right
    induction anns with
    | nil => rfl
    | cons a anns ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      have := ih h.2
      simp only [tfmap, List.map_cons, List.all_cons] at this ⊢
      rw [this]; have h1 := h.1; cases a <;> simp_all
      rename_i t; cases t <;> simp_all

theorem callX4_ft (G : GR) (C : CA) (hC : CalleesImm C) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : MemSigs envX)
    (hhs : HeapSigs envX) (ha : Bool)
    (id : instr_id) (i : instr typ) (h : callX 4 envX ha id i = true) :
    callOkD4 names envX.libs envX.gl ha id (tfmap (T := instr) (τ) (resolve_instr G C i)) = true := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    cases e <;> try (simp [callX] at h; done)
    rename_i idt; cases idt <;> try (simp [callX] at h; done)
    rename_i f
    simp only [callX, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hf, hlib⟩, hobs⟩, hargs⟩, hanns⟩, hty⟩, hnt⟩, hht⟩ := h
    obtain ⟨args', hr, hfst, himm⟩ := resolve_call4 G C hC _ args anns obs (anns_of_callX ha anns hanns)
    rw [hr]
    have hfs : (envX.sigs.find? (fun d => d.1 == f)).isSome := by
      revert hf; cases envX.sigs.find? (fun d => d.1 == f) <;> simp
    have hg : ft_exp (τ) (EXP_Ident (ID_Global f)) = EXP_Ident (ID_Global f) := by
      rw [ft_exp]; rfl
    have hmem : ∀ x ∈ args', x.1 ∈ args.map Prod.fst := by
      intro x hx; rw [← hfst]; exact List.mem_map_of_mem hx
    simp only [List.all_eq_true, Bool.and_eq_true] at hargs
    simp only [tfmap, hg, callOkD4, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hs f hfs, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩, memIntrNoTail_ft env hnt⟩,
      heapNoTail_ft env hht⟩
    rotate_left 5
    rotate_left 1
    · obtain ⟨⟨xn, xft⟩, hx⟩ := Option.isSome_iff_exists.1 hfs
      rw [hx] at hf; dsimp only at hf
      have hA : (args'.map fun x => x.1.1) = args.map fun x => x.1.1 := by
        have h1 : List.map (Prod.fst ∘ Prod.fst) args' = List.map (Prod.fst ∘ Prod.fst) args := by
          rw [← List.map_map, hfst, List.map_map]
        exact h1
      simp only [heapShapeD, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases hl : envX.libs.contains f <;> cases hm : (f == nm "malloc") <;>
          simp only [Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_or, Bool.not_true,
            Bool.false_or, Bool.and_self]
        have := (hhs f hl _ hx).1 (by simpa using hm)
        obtain ⟨u, rfl⟩ := sig_malloc this hf
        cases id with
        | IId _ => rfl
        | IVoid _ => simp at hty
      · cases hl : envX.libs.contains f <;> cases hm : (f == nm "free") <;>
          simp only [Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_or, Bool.not_true,
            Bool.false_or, Bool.and_self]
        have := (hhs f hl _ hx).2 (by simpa using hm)
        obtain ⟨rfl, u, hu⟩ := sig_free this hf
        rw [← hA] at hu
        rcases args' with _ | ⟨⟨⟨t1, e1⟩, a1⟩, _ | ⟨x2, _⟩⟩ <;> simp at hu
        subst hu
        have hp : τ (TYPE_Pointer u) = DTYPE_Base DTYPE_Pointer := by
          rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
        rw [Lower.typ_Void]
        cases id with
        | IId _ => simp at hty
        | IVoid _ => simp only [List.map_cons, List.map_nil, hp]
    rotate_right 1
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases hlm : envX.libs.contains f = true ∧ memIntrinsic f = true
      · right
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hfs
        have hpm := hms f hlm.1 hlm.2 x hx
        rw [hx] at hf
        obtain ⟨rfl, a, b, c, hab⟩ := sig_mem hpm hf
        have hlen := congrArg List.length hab
        have hlast := congrArg List.getLast? hab
        simp only [List.length_map] at hlen
        have hf2 := congrArg (List.map Prod.fst) hfst
        simp only [List.map_map] at hf2
        rw [Lower.typ_Void]
        cases id with
        | IId _ => simp at hty
        | IVoid _ =>
          have hA : (args'.map fun x => x.1.1) = [a, b, c, TYPE_I 1] := by
            have h1 : List.map (Prod.fst ∘ Prod.fst) args' = List.map (Prod.fst ∘ Prod.fst) args := by
              rw [← List.map_map, hfst, List.map_map]
            exact h1.trans hab
          rcases args' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _⟩⟩⟩⟩⟩ <;> simp at hA
          rcases x4 with ⟨⟨t4, e4⟩, a4⟩
          simp only at hA; obtain ⟨-, -, -, rfl⟩ := hA
          simp only [memIntrShapeD, Lower.typ_I, Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · trivial
          · rfl
          · simp only [List.map_cons, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
              Option.map_some]
            rw [Lower.typ_I]; rfl
      · rw [not_and] at hlm
        cases hmi : memIntrinsic f
        · simp [hmi]
        · have hc : envX.libs.contains f = false := by
            cases hc : envX.libs.contains f
            · rfl
            · exact absurd hmi (hlm hc)
          left; simpa using hc
    · have h2 := congrArg (List.map (fun x : texp typ => ft_exp (τ) x.2)) hfst
      simp only [List.map_map] at h2
      have := libArgsOkD_ft env envX.libs envX.gl f _ hlib
      simp only [List.map_map] at this ⊢
      refine (congrArg (libArgsOkD envX.libs envX.gl f) ?_).trans this
      refine Eq.trans ?_ (h2.trans ?_)
      · apply List.map_congr_left; rintro ⟨⟨_, _⟩, _⟩ _; rfl
      · apply List.map_congr_left; rintro ⟨⟨_, _⟩, _⟩ _; rfl
    · simpa using hobs
    · simp only [List.all_map, List.all_eq_true]
      rintro ⟨a, at'⟩ hm
      simp only [Function.comp, Bool.and_eq_true]
      obtain ⟨⟨a0, b0⟩, hm0, he⟩ := List.mem_map.1 (hmem _ hm)
      have h0 := hargs _ hm0
      simp only at he; subst he
      refine ⟨?_, ?_⟩
      · exact tatom4_ft env envX.gl a0 h0.1
      · exact himm (fun x hx => by
          have := (hargs x hx).2; simp at this; simp [this]) _ hm
    · exact LowerF3.anns_ha_ft env ha anns hanns
    · by_cases hv : t = TYPE_Void
      · subst hv; rw [Lower.typ_Void]; cases id <;> simp_all
      · cases id with
        | IVoid _ => revert hty; split <;> simp_all
        | IId _ =>
          have ht : tyOk 4 t = true := by revert hty; split <;> simp_all
          have := tyD4_ft env t ht
          revert this; generalize τ t = dt; intro this
          split <;> simp_all [tyD3]
  | _ => simp [callX] at h

theorem instrX4_ft (G : GR) (C : CA) (hC : CalleesImm C) (fr) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : MemSigs envX)
    (hhs : HeapSigs envX) (ha : Bool)
    (x : instr_id × instr typ) (h : instrX 4 fr envX ha x = true) :
    instrOkD4 fr names envX.libs envX.gl ha
      (endo x.1, tfmap (T := instr) (τ) (resolve_instr G C x.2)) = true := by
  rcases x with ⟨id, i⟩
  simp only [Lower.endo_iid]
  simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at h
  cases i with
  | INSTR_Comment s => simp [resolve_instr, tfmap, instrOkD4]
  | INSTR_Op op =>
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      simp only [resolve_instr, tfmap, instrOkD4]
      rcases h with (h | h) | ⟨-, h⟩
      · exact opOkD4_of_opOkD3 envX.gl
          (LowerF3.opOkD3_of_opOkD (Lower.opOk_ft env fr op (by simpa [instrOk] using h)))
      · exact opX4_ft env envX.gl fr op h
      · simp [instrF3] at h
  | INSTR_Call fn args anns obs =>
    rcases h with (h | h) | ⟨-, h⟩
    · simp [instrOk] at h
    · have := callX4_ft env G C hC envX names hs hms hhs ha id (INSTR_Call fn args anns obs)
        (by cases id <;> exact h)
      revert this
      cases resolve_instr G C (INSTR_Call fn args anns obs) <;> simp [tfmap, instrOkD4, callOkD4]
    · cases id <;> simp [instrF3] at h
  | INSTR_Alloca t anns =>
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true, List.all_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD4, Bool.and_eq_true, List.all_eq_true,
          List.mem_map]
        refine ⟨memTyD4_ft env t h.1, ?_⟩
        rintro _ ⟨a, ha', rfl⟩
        exact LowerF3.allocaAnn_ft env a (h.2 a ha')
  | INSTR_Load t p anns =>
    rcases p with ⟨pt, p⟩
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD4, Bool.and_eq_true]
        exact ⟨⟨⟨memTyD4_ft env t h.1.1.1, LowerF3.ptrD_ft env pt h.1.1.2⟩,
          atomD4_ft env envX.gl p h.1.2⟩, LowerF3.accessAnnOk_ft env anns h.2⟩
  | INSTR_Store v p anns =>
    rcases v with ⟨t, v⟩
    rcases p with ⟨pt, p⟩
    cases id with
    | IId _ => simp [instrOk, instrF3] at h
    | IVoid _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD4, Bool.and_eq_true]
        exact ⟨⟨⟨⟨memTyD4_ft env t h.1.1.1.1, atomD4_ft env envX.gl v h.1.1.1.2⟩,
          LowerF3.ptrD_ft env pt h.1.1.2⟩, atomD4_ft env envX.gl p h.1.2⟩,
          LowerF3.accessAnnOk_ft env anns h.2⟩
  | _ => rcases h with (h | h) | ⟨-, h⟩ <;> cases id <;> simp [instrOk, instrF3] at h

theorem termX4_ft (G : GR) (C : CA) (gl : List global_id) (rt : Option typ) (t : terminator typ)
    (h : termX 4 gl rt t = true) :
    termOkD4 gl (tfmap (T := terminator) (τ) (resolve_terminator G C t)) = true := by
  simp only [termX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := Lower.term_ok env G C (rt.map fun _ => ()) true (fun _ => rfl) t h
    revert this
    cases t <;> simp only [resolve_terminator, tfmap, termOkD, termOkD4] <;> try exact id
    · exact fun h => tatomD4_of_tatomD3 gl (LowerF3.tatomD3_of_intAtomD h)
    all_goals simp
  · cases t <;> simp at h
    simp only [resolve_terminator, tfmap, termOkD4]
    exact tatom4_ft env gl _ h.2

theorem phiX4_ft (gl : List global_id) (ph : phi typ) (h : phiX 4 gl ph = true) :
    phiOkD4 gl (tfmap (T := phi) (τ) ph) = true := by
  simp only [phiX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := LowerF3.phiX3_ft env ph (by simp [phiX, h])
    rcases ph with ⟨fm, t, args⟩
    simp only [tfmap, phiOkD3, phiOkD4, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨this.1, fun a ha => atomD4_of_atomD3 gl _ (this.2 a ha)⟩
  · rcases ph with ⟨fm, t, args⟩
    simp only [List.all_eq_true] at h
    simp only [tfmap, phiOkD4, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨h.1.1, tyD4_ft env _ h.1.2⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact atomD4_ft env gl _ (h.2 x hx)

theorem blockX4_ft (D : MD) (G : GR) (C : CA) (hC : CalleesImm C) (fr) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : MemSigs envX)
    (hhs : HeapSigs envX) (ha : Bool)
    (rt : Option typ) (fn : function_id) (b : block typ) (h : blockX 4 fr envX ha rt b = true) :
    blockOkD4 fr names envX.libs envX.gl ha
      (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))) = true := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hp, hcode⟩, ht, htmd⟩ := h
  have hann : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩ := by
    cases t <;> simp [termX, termOk] at ht <;> rfl
  rw [hann]
  simp only [resolve_block, tfmap, blockOkD4, Bool.and_eq_true, List.all_eq_true, List.map_map,
    List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨⟨pid, ph⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [Function.comp]
    exact ⟨phiX4_ft env envX.gl ph this.1, Lower.md_ok env D md this.2⟩
  · rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    have := hcode _ hm
    simp only [Function.comp]
    exact ⟨instrX4_ft env G C hC fr envX names hs hms hhs ha (iid, i) this.1, Lower.md_ok env D md this.2⟩
  · exact termX4_ft env G C envX.gl rt t ht
  · exact Lower.md_ok env D tmd htmd

mutual
theorem mentions_ft (x : local_id) : (e : exp typ) → mentionsD x (ft_exp (τ) e) = mentions x e
  | EXP_Struct fs | EXP_Packed_struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs => by
    rw [ft_exp]; simp only [mentionsD, mentions, tfmap_TFunctor_list]; exact mentionsL_ft x fs
  | OP_IBinop _ _ a b | OP_ICmp _ _ _ a b | OP_FBinop _ _ _ a b | OP_FCmp _ _ _ a b => by
    rw [ft_exp]; simp only [mentionsD, mentions]; rw [mentions_ft x a, mentions_ft x b]
  | OP_Conversion _ _ a _ => by
    rw [ft_exp]; simp only [mentionsD, mentions]; rw [mentions_ft x a]
  | OP_Fneg _ (_, a) | OP_Freeze (_, a) | OP_ExtractValue (_, a) _ | EXP_Splat (_, a) => by
    rw [ft_exp]; simp only [mentionsD, mentions, ft_exp.ftexp]; rw [mentions_ft x a]
  | OP_GetElementPtr _ _ (_, p) idxs => by
    rw [ft_exp]; simp only [mentionsD, mentions, ft_exp.ftexp, tfmap_TFunctor_list]
    rw [mentions_ft x p, mentionsL_ft x idxs]
  | OP_ExtractElement (_, a) (_, b) | OP_InsertValue (_, a) (_, b) _ => by
    rw [ft_exp]; simp only [mentionsD, mentions, ft_exp.ftexp]; rw [mentions_ft x a, mentions_ft x b]
  | OP_InsertElement (_, a) (_, b) (_, c) | OP_ShuffleVector (_, a) (_, b) (_, c)
  | OP_Select _ (_, a) (_, b) (_, c) => by
    rw [ft_exp]; simp only [mentionsD, mentions, ft_exp.ftexp]
    rw [mentions_ft x a, mentions_ft x b, mentions_ft x c]
  | EXP_Ident (ID_Local y) => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Global y) => by rw [ft_exp]; rfl
  | EXP_Integer _ | EXP_Float _ | EXP_Bool _ | EXP_Null | EXP_Zero_initializer | EXP_Undef
  | EXP_Poison | EXP_Asm .. | EXP_Metadata _ | EXP_BlockAddress .. => by rw [ft_exp]; rfl
termination_by e => sizeOf e
theorem mentionsL_ft (x : local_id) : (fs : List (typ × exp typ)) →
    mentionsDL x (fs.map (ft_exp.ftexp (τ))) = mentionsL x fs
  | [] => rfl
  | (t, e) :: r => by
    simp only [List.map_cons, ft_exp.ftexp, mentionsDL, mentionsL]
    rw [mentions_ft x e, mentionsL_ft x r]
termination_by fs => sizeOf fs
end

theorem instrMentions_ft (G : GR) (C : CA) (x : local_id) (i : instr typ) :
    instrMentionsD x (tfmap (T := instr) (τ) (resolve_instr G C i)) = instrMentions x i := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, f⟩
    simp only [resolve_instr, merge_callee_attrs]
    have key : ∀ args' : List (texp typ × List param_attr), args'.map Prod.fst = args.map Prod.fst →
        instrMentionsD x (tfmap (T := instr) (τ) (INSTR_Call (t, f) args' anns obs)) =
          instrMentions x (INSTR_Call (t, f) args anns obs) := by
      intro args' h
      simp only [tfmap, instrMentionsD, instrMentions]
      rw [mentions_ft]
      congr 1
      have h2 := congrArg (fun l => (List.map (fun a : texp typ => mentions x a.2) l).any id) h
      simp only [List.map_map, List.any_map] at h2
      simp only [List.any_map]
      refine Eq.trans ?_ (h2.trans ?_)
      · congr 1; funext y; rcases y with ⟨⟨_, e⟩, _⟩; simp [Function.comp, mentions_ft]
      · congr 1
    split
    · split
      · exact key _ (merge_arg_fst _ _)
      · exact key _ rfl
    · exact key _ rfl
  | _ => simp [resolve_instr, tfmap, instrMentionsD, instrMentions, mentions_ft]

theorem resolve_call_any (G : GR) (C : CA) (fn : texp typ) (args anns obs) :
    ∃ args' anns', resolve_instr G C (INSTR_Call fn args anns obs) = INSTR_Call fn args' anns' obs ∧
      args'.map Prod.fst = args.map Prod.fst := by
  simp only [resolve_instr, merge_callee_attrs]
  split
  · split
    · exact ⟨_, _, rfl, merge_arg_fst _ _⟩
    · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

/-- The lowering of a block. -/
abbrev lowB (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) : block dtyp :=
  tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))

theorem lowB_code (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) :
    (lowB env D G C fn b).blk_code = b.blk_code.map (fun e =>
      ((endo e.1.1, tfmap (T := instr) (τ) (resolve_instr G C e.1.2)),
        tfmap (T := fun T => List (metadata T)) (τ) (resolve_metadata_list D e.2))) := by
  have hc : (annotate_indirectbr fn (resolve_block D G C b)).blk_code =
      (resolve_block D G C b).blk_code := by
    unfold annotate_indirectbr; split <;> rfl
  have : (lowB env D G C fn b).blk_code =
      tfmap (T := code) (τ) (annotate_indirectbr fn (resolve_block D G C b)).blk_code := rfl
  rw [this, hc]
  simp only [resolve_block, tfmap, List.map_map]
  rfl

theorem lowB_phis (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) :
    (lowB env D G C fn b).blk_phis = b.blk_phis.map (fun e =>
      ((endo e.1.1, tfmap (T := phi) (τ) e.1.2),
        tfmap (T := fun T => List (metadata T)) (τ) (resolve_metadata_list D e.2))) := by
  have hc : (annotate_indirectbr fn (resolve_block D G C b)).blk_phis =
      (resolve_block D G C b).blk_phis := by
    unfold annotate_indirectbr; split <;> rfl
  have : (lowB env D G C fn b).blk_phis = (annotate_indirectbr fn (resolve_block D G C b)).blk_phis.map
      (fun e => ((endo e.1.1, tfmap (T := phi) (τ) e.1.2),
        tfmap (T := fun T => List (metadata T)) (τ) e.2)) := rfl
  rw [this, hc]
  simp only [resolve_block, List.map_map]
  rfl

theorem termMentions_low (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ)
    (x : local_id) : termMentionsD x (lowB env D G C fn b).blk_term.1.2 =
      termMentions x b.blk_term.1.2 := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  cases t <;> first
    | (simp [lowB, annotate_indirectbr, resolve_block, resolve_terminator, tfmap, termMentionsD,
        termMentions, mentions_ft]; done)
    | skip
  all_goals (simp only [lowB, annotate_indirectbr, resolve_block, resolve_terminator]; rfl)

theorem phiArgs_ft (x : local_id) (ph : phi typ) :
    (match tfmap (T := phi) (τ) ph with | Phi _ _ args => args.any (fun (_, e) => mentionsD x e)) =
      (match ph with | Phi _ _ args => args.any (fun (_, e) => mentions x e)) := by
  rcases ph with ⟨fm, t, args⟩
  simp only [tfmap, List.any_map]
  congr 1; funext y; rcases y with ⟨_, e⟩; simp [Function.comp, mentions_ft]

theorem blockMentions_low (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ)
    (x : local_id) : blockMentionsD x (lowB env D G C fn b) = blockMentions x b := by
  unfold blockMentionsD blockMentions
  rw [lowB_code, lowB_phis, termMentions_low, List.any_map, List.any_map]
  congr 2
  · congr 1; funext y; rcases y with ⟨⟨_, ph⟩, _⟩; exact phiArgs_ft env x ph
  · congr 1; funext y; rcases y with ⟨⟨_, i⟩, _⟩; exact instrMentions_ft env G C x i

theorem lowerDef_blks (D : MD) (G : GR) (C : CA) (d : definition typ (block typ × List (block typ))) :
    (Lower.lowerDef env D G C d).df_instrs.blks =
      (blocksOf d).map (lowB env D G C (expand_declaration G d.df_prototype).dc_name) := by
  rcases d with ⟨dc, args, b0, bs⟩
  have hb : (Lower.lowerDef env D G C ⟨dc, args, b0, bs⟩).df_instrs.blks =
      (b0 :: bs).map fun b => tfmap (T := block) (τ)
        (annotate_indirectbr (expand_declaration G dc).dc_name (resolve_block D G C b)) := by
    simp [Lower.lowerDef, resolve_definition, cfg_of_definition, tfmap]
  rw [hb]; rfl

theorem outputUnused_low (libs : List function_id) (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) :
    outputUnusedD libs (Lower.lowerDef env D G C d) = outputUnused libs d := by
  unfold outputUnusedD outputUnused
  simp only [lowerDef_blks, List.flatMap_map, List.any_map, Function.comp_def,
    blockMentions_low]
  congr 1
  congr 1; funext b
  rw [lowB_code, List.filterMap_map]
  congr 1; funext e
  rcases e with ⟨⟨id, i⟩, md⟩
  simp only [Function.comp, Lower.endo_iid]
  cases i with
  | INSTR_Call fn args anns obs =>
    obtain ⟨args', anns', hr, -⟩ := resolve_call_any G C fn args anns obs
    rw [hr]; rcases fn with ⟨t, f⟩
    cases id <;> simp only [tfmap] <;> try rfl
    cases f <;> rw [ft_exp] <;> try rfl
    rename_i i; cases i <;> rfl
  | _ => cases id <;> rfl

/-- The local named by an expression, if it is one. -/
def asLoc {T} : exp T → Option local_id
  | EXP_Ident (ID_Local y) => some y
  | _ => none

theorem asLoc_ft (e : exp typ) : asLoc (ft_exp (τ) e) = asLoc e := by
  cases e <;> rw [ft_exp] <;> try rfl
  rename_i i; cases i <;> rfl

theorem match_loc {T} (S : List local_id) (e : exp T) :
    (match e with | EXP_Ident (ID_Local y) => S.contains y | _ => false) =
      (match asLoc e with | some y => S.contains y | none => false) := by
  cases e <;> try rfl
  rename_i i; cases i <;> rfl

theorem phiStep_ft (S : List local_id) (args : List (local_id × exp typ)) :
    (args.map (fun x => (endo x.1, ft_exp (τ) x.2))).all (fun
      | (_, EXP_Ident (ID_Local y)) => S.contains y
      | _ => false) = args.all (fun
      | (_, EXP_Ident (ID_Local y)) => S.contains y
      | _ => false) := by
  rw [List.all_map]
  congr 1; funext x; rcases x with ⟨_, e⟩
  simp only [Function.comp]
  cases e <;> rw [ft_exp] <;> try rfl
  rename_i i; cases i <;> rfl

/-- The callee name of a call, if direct. -/
def callee? {T} : instr T → Option function_id
  | INSTR_Call (_, EXP_Ident (ID_Global f)) _ _ _ => some f
  | _ => none

theorem callee?_low (G : GR) (C : CA) (i : instr typ) :
    callee? (tfmap (T := instr) (τ) (resolve_instr G C i)) = callee? i := by
  cases i with
  | INSTR_Call fn args anns obs =>
    obtain ⟨args', anns', hr, -⟩ := resolve_call_any G C fn args anns obs
    rw [hr]; rcases fn with ⟨t, f⟩
    simp only [tfmap]
    cases f <;> rw [ft_exp] <;> try rfl
    rename_i i; cases i <;> rfl
  | _ => rfl

/-- The two locals of a `select` on locals. -/
def selLoc? {T} : instr T → Option (local_id × local_id)
  | INSTR_Op (OP_Select _ _ (_, EXP_Ident (ID_Local a)) (_, EXP_Ident (ID_Local b))) => some (a, b)
  | _ => none

theorem selLoc?_low (G : GR) (C : CA) (i : instr typ) :
    selLoc? (tfmap (T := instr) (τ) (resolve_instr G C i)) = selLoc? i := by
  cases i with
  | INSTR_Call fn args anns obs =>
    obtain ⟨args', anns', hr, -⟩ := resolve_call_any G C fn args anns obs
    rw [hr]; rfl
  | INSTR_Op e =>
    simp only [resolve_instr, tfmap]
    cases e <;> rw [ft_exp] <;> try rfl
    rename_i c a b
    rcases a with ⟨ta, a⟩; rcases b with ⟨tb, b⟩
    simp only [ft_exp.ftexp, selLoc?]
    cases a <;> rw [ft_exp] <;> (try rfl)
    all_goals (rename_i ia; cases b <;> rw [ft_exp] <;> (try (cases ia <;> rfl)))
    all_goals (rename_i ib; cases ia <;> cases ib <;> rfl)
  | _ => rfl

theorem mallocStep_low (D : MD) (G : GR) (C : CA) (fn : function_id) (bs : List (block typ))
    (S : List local_id) : mallocStepD (bs.map (lowB env D G C fn)) S = mallocStep bs S := by
  unfold mallocStepD mallocStep
  rw [List.flatMap_map]
  congr 1; funext b
  rw [lowB_code, lowB_phis, List.filterMap_map, List.filterMap_map]
  congr 1
  · congr 1; funext e
    rcases e with ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩
    simp only [Function.comp, tfmap, List.isEmpty_map, List.all_map]
    have hx : (endo x : local_id) = x := rfl
    rw [hx]
    congr 3
    apply List.all_congr rfl
    intro y; rcases y with ⟨_, e⟩
    simp only [Function.comp]
    cases e <;> rw [ft_exp] <;> try rfl
    rename_i i; cases i <;> rfl
  · congr 1; funext e
    rcases e with ⟨⟨id, i⟩, md⟩
    simp only [Function.comp, Lower.endo_iid]
    cases i with
    | INSTR_Call fn args anns obs =>
      obtain ⟨args', anns', hr, -⟩ := resolve_call_any G C fn args anns obs
      rw [hr]; rcases fn with ⟨t, f⟩
      cases id <;> simp only [tfmap] <;> try rfl
      cases f <;> rw [ft_exp] <;> try rfl
      rename_i i; cases i <;> rfl
    | INSTR_Op e =>
      cases id with
      | IVoid _ => rfl
      | IId x =>
        simp only [resolve_instr, tfmap]
        cases e <;> rw [ft_exp] <;> try rfl
        rename_i fm c a b
        rcases a with ⟨ta, a⟩; rcases b with ⟨tb, b⟩
        simp only [ft_exp.ftexp]
        cases a <;> rw [ft_exp] <;> (try rfl)
        all_goals (rename_i ia; cases b <;> rw [ft_exp] <;> (try (cases ia <;> rfl)))
        all_goals (rename_i ib; cases ia <;> cases ib <;> rfl)
    | _ => cases id <;> rfl

theorem lowB_len (D : MD) (G : GR) (C : CA) (fn : function_id) (b : block typ) :
    (lowB env D G C fn b).blk_phis.length + (lowB env D G C fn b).blk_code.length =
      b.blk_phis.length + b.blk_code.length := by
  rw [lowB_code, lowB_phis, List.length_map, List.length_map]

theorem mallocRoots_low (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) :
    mallocRootsD (Lower.lowerDef env D G C d) = mallocRoots d := by
  unfold mallocRootsD mallocRoots
  simp only [lowerDef_blks, mallocStep_low]
  congr 3
  rw [List.foldl_map]
  congr 1; funext n b
  rw [Nat.add_assoc, Nat.add_assoc, ← lowB_len env D G C]


/-- The single local argument of a call, if it is one. -/
def oneLoc? {T A} : List ((T × exp T) × A) → Option local_id
  | [((_, EXP_Ident (ID_Local x)), _)] => some x
  | _ => none

theorem oneLoc?_some {T A} (xs : List ((T × exp T) × A)) (x : local_id) :
    oneLoc? xs = some x ↔ ∃ t a, xs = [((t, EXP_Ident (ID_Local x)), a)] := by
  constructor
  · intro h
    unfold oneLoc? at h
    split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨t, a, rfl⟩; rfl

theorem oneLoc?_match {T A} (roots : List local_id) (xs : List ((T × exp T) × A)) :
    (match xs with
      | [((_, EXP_Ident (ID_Local x)), _)] => roots.contains x
      | _ => false) = (match oneLoc? xs with | some x => roots.contains x | none => false) := by
  unfold oneLoc?
  split <;> split <;> simp_all

theorem oneLoc?_ft {A} (xs : List ((typ × exp typ) × A)) :
    oneLoc? (xs.map (fun x => ((τ x.1.1, ft_exp (τ) x.1.2), x.2))) = oneLoc? xs := by
  rcases xs with _ | ⟨⟨⟨t, e⟩, a⟩, tl⟩
  · rfl
  · simp only [List.map_cons]
    cases e <;> rw [ft_exp] <;> try (cases tl <;> rfl)
    rename_i i; cases i <;> cases tl <;> rfl

theorem oneLoc?_fst {T A B} (xs : List ((T × exp T) × A)) (ys : List ((T × exp T) × B))
    (h : xs.map Prod.fst = ys.map Prod.fst) : oneLoc? xs = oneLoc? ys := by
  rcases xs with _ | ⟨⟨⟨t, e⟩, a⟩, tl⟩ <;> rcases ys with _ | ⟨⟨⟨t', e'⟩, b⟩, tl'⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rfl
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    cases e <;> (try (cases tl <;> cases tl' <;> simp at h <;> rfl))
    rename_i i; cases i <;> cases tl <;> cases tl' <;> simp at h <;> rfl

theorem freeOk_low (libs : List function_id) (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) :
    freeOkD libs (Lower.lowerDef env D G C d) = freeOk libs d := by
  unfold freeOkD freeOk
  simp only [mallocRoots_low]
  congr 1
  simp only [lowerDef_blks, List.all_map]
  congr 1; funext b
  simp only [Function.comp]
  rw [lowB_code, List.all_map]
  congr 1; funext e
  rcases e with ⟨⟨id, i⟩, md⟩
  simp only [Function.comp]
  cases i with
  | INSTR_Call fn args anns obs =>
    obtain ⟨args', anns', hr, hf⟩ := resolve_call_any G C fn args anns obs
    rw [hr]; rcases fn with ⟨t, f⟩
    simp only [tfmap]
    cases f <;> rw [ft_exp] <;> try rfl
    rename_i i; cases i <;> try rfl
    rename_i g
    rw [show (endo (ID_Global g) : ident) = ID_Global g from rfl]
    dsimp only
    have ho := (oneLoc?_ft env args').trans (oneLoc?_fst _ _ hf)
    generalize List.map (fun x => ((τ x.1.fst, ft_exp (τ) x.1.snd), x.snd)) args' = A at ho ⊢
    congr 1
    split <;> split <;> simp_all [oneLoc?]
  | _ => rfl

theorem def_ok4 (D : MD) (G : GR) (C : CA) (hC : CalleesImm C) (p : Prog)
    (hG : Lower.GroupsInert p G) (fr) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : MemSigs envX)
    (hhs : HeapSigs envX) (d : definition typ (block typ × List (block typ))) (h : defX 4 p fr envX d = true) :
    defOkD4 fr names envX.libs envX.gl (Lower.lowerDef env D G C d) = true := by
  have hou := outputUnused_low env envX.libs D G C d
  have hfo := freeOk_low env envX.libs D G C d
  unfold defOkD4
  rw [LowerF3.hasAlloca_lower env D G C d, hou, hfo]
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  rename_i rt hrt
  simp only [Bool.and_eq_true, List.all_eq_true, show ¬ (6 ≤ 4) from by decide,
    decide_false, Bool.false_and, Bool.false_or] at h
  obtain ⟨⟨⟨⟨⟨⟨hpa1, hpa2⟩, hat⟩, han⟩, hbs⟩, hout⟩, hfree⟩ := h
  simp only [hout, hfree, Bool.and_true]
  generalize hasAllocaDef d = ha at hbs ⊢
  rcases d with ⟨dc, args, b0, bs⟩
  simp only [blocksOf, List.mem_cons] at hbs
  simp only [Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    Bool.and_eq_true, List.all_eq_true, List.map_map, List.mem_map, List.mem_cons,
    Lower.endo_pa, Lower.endo_fa]
  refine ⟨⟨⟨⟨hpa1, hpa2⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [List.all_eq_true] using Lower.expand_inert p G hG _ (List.all_eq_true.2 hat)
  · rintro _ ⟨a, ha, rfl⟩; exact Lower.ann_ok env a (han a ha)
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with rfl | hb
    · exact blockX4_ft env D G C hC fr envX names hs hms hhs _ rt _ _ (hbs _ (.inl rfl))
    · obtain ⟨b', hb', rfl⟩ := hb
      exact blockX4_ft env D G C hC fr envX names hs hms hhs _ rt _ _ (hbs b' (.inr hb'))

end Env2

end LowerF4

namespace LowerF4
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Corr.LowerF2 (SigsIn anns_of_callX bare_of_defX)

theorem globals_resolve (p : Prog) :
    (resolve_module_refs p).flatMap globals_of = globals p := by
  unfold resolve_module_refs
  generalize metadata_defs p = D; generalize attribute_groups p = G; generalize callee_attrs p = C
  induction p with
  | nil => rfl
  | cons t q ih => cases t <;> simp_all [globals_of, globals]

theorem decls_resolve (p : Prog) :
    (resolve_module_refs p).flatMap declarations_of =
      (decls p).map (expand_declaration (attribute_groups p)) := by
  unfold resolve_module_refs
  generalize metadata_defs p = D; generalize attribute_groups p = G; generalize callee_attrs p = C
  induction p with
  | nil => rfl
  | cons t q ih => cases t <;> simp_all [declarations_of, decls]

theorem lower_globals' (p : Prog) :
    (lower p).m_globals = (globals p).map
      (tfmap (T := global) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))) := by
  rw [Lower.lower_eq]
  conv => lhs; simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities]
  rw [globals_resolve]
  rfl

theorem lower_decls' (p : Prog) :
    (lower p).m_declarations = (decls p).map
      (fun d => tfmap (T := declaration) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (expand_declaration (attribute_groups p) d)) := by
  rw [Lower.lower_eq]
  conv => lhs; simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities]
  rw [decls_resolve, List.map_map]
  rfl

theorem declNamesD_lower (p : Prog) : declNamesD (lower p) = (decls p).map (·.dc_name) := by
  rw [declNamesD, lower_decls', List.map_map]; rfl

theorem globNamesD_lower (p : Prog) : globNamesD (lower p) = (globals p).map (·.g_ident) := by
  rw [globNamesD, lower_globals', List.map_map]; rfl


section Env3
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

/-- `padFree` gives `allocEqD` after lowering: `layoutPF`'s alignment divides its size, and they
are Vellvm's preferred alignment and store size (`GcostF4.lay_ft`), so `pad_to` adds nothing. -/
theorem allocEqD_ft (t : typ) (h : memTyOk 4 t = true) (hp : padFree t = true) :
    allocEqD (τ t) = true := by
  unfold padFree at hp
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨⟨hs, ha⟩, -, hd⟩ := GcostF4.lay_ft env t h sz al hl
  simp only [allocEqD, beq_iff_eq]
  apply Equiv.Bridge.Num.N_toNat_inj
  have hd' : (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment (τ t))).toNat ∣
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (τ t)).toNat := by
    rw [ha, hs]; exact hd
  exact GcostF4.pad_to_dvd hd'

theorem global_ok4 (gl : List global_id) (g : global typ) (h : globalOk 4 gl g = true) :
    globalOkD gl (tfmap (T := global) (τ) g) = true := by
  rcases g with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  simp only [globalOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hal, hext⟩, hmem⟩, hpf⟩, he⟩, hann⟩ := h
  simp only [globalOkD, tfmap, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨hal, hext⟩, memTyD4_ft env gt hmem⟩, ?_⟩, ?_⟩, allocEqD_ft env gt hmem hpf⟩
  · cases ge with
    | none => simp at he
    | some e => exact atomD4_ft env gl e he
  · simp only [List.all_eq_true, List.mem_map] at hann ⊢
    rintro _ ⟨a, ha, rfl⟩
    have := hann a ha
    cases a <;> simp_all [globalAnnOk, globalAnnOkD]

open Vellvm.Utils.IntMaps in
/-- A group found by `attribute_groups`' fold satisfies `P` when every copy of it does. -/
theorem groups_foldl_P (P : List fn_attr → Prop) (n : Z) (l : Prog) (M : GR)
    (hM : ∀ v, lookup n M = some v → P v)
    (h : ∀ t ∈ l, ∀ attrs, t = TLE_Attribute_group n attrs → P attrs) :
    ∀ v, lookup n (l.foldl (fun m tle =>
                match tle with
                | TLE_Attribute_group n attrs => add n attrs m
                | _ => m) M) = some v → P v := by
  induction l generalizing M with
  | nil => simpa using hM
  | cons t l ih =>
    simp only [List.foldl_cons]
    have hl := fun t ht => h t (List.mem_cons_of_mem _ ht)
    cases t with
    | TLE_Attribute_group m attrs =>
      have hla : ∀ x, lookup x (add m attrs M) = if m = x then some attrs else lookup x M := by
        intro x
        have := Std.TreeMap.getElem?_insert (t := M) (k := m) (a := x) (v := attrs)
        simp only [Lower.im_cmp_eq] at this
        exact this
      apply ih _ _ hl
      intro v hv; rw [hla] at hv; split at hv
      · cases hv; subst ‹m = n›; exact h _ List.mem_cons_self attrs rfl
      · exact hM v hv
    | _ => exact ih _ hM hl

/-- The groups of `G` keep `noNofreeAttr`: a group attribute that passes it expands to attributes
other than `nofree`. -/
def GroupsNoNofree (p : Prog) (G : GR) : Prop :=
  ∀ a, noNofreeAttr p a = true → (expand_fn_attrs G [a]).all notNofree = true

open Vellvm.Utils.IntMaps in
theorem groups_noNofree (p : Prog) : GroupsNoNofree p (attribute_groups p) := by
  intro a ha
  cases a with
  | FNATTR_Attr_grp n =>
    simp only [noNofreeAttr, List.all_eq_true] at ha
    have hfold := groups_foldl_P (fun v => v.all notNofree = true) n p empty
      (by intro v hv; simp [lookup, empty, IM.find, IM.empty] at hv)
      (by
        rintro t ht attrs rfl
        have := ha _ ht; simpa using this)
    simp only [expand_fn_attrs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    cases hv : lookup n (attribute_groups p) with
    | none => simp [notNofree]
    | some v =>
      simp only
      rw [Lower.ag_eq] at hv
      exact hfold v hv
  | _ => simpa [expand_fn_attrs, noNofreeAttr] using ha

theorem expand_noNofree (p : Prog) (G : GR) (hG : GroupsNoNofree p G) (attrs : List fn_attr)
    (h : attrs.all (noNofreeAttr p) = true) : (expand_fn_attrs G attrs).all notNofree = true := by
  induction attrs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := hG a h.1
    simp only [expand_fn_attrs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 ih ⊢
    simp [List.all_append, h1, ih h.2]

theorem decl_ok4 (p : Prog) (G : GR) (hG : Lower.GroupsInert p G)
    (hN : GroupsNoNofree p G) (d : declaration typ)
    (h : declOk p d = true) :
    declOkD (tfmap (T := declaration) (τ) (expand_declaration G d)) = true := by
  rcases d with ⟨dn, dt, ⟨pa1, pa2⟩, dat, dann⟩
  simp only [declOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hf, hpa1⟩, hpa2⟩, hat⟩, han⟩, hnf⟩ := h
  simp only [declOkD, expand_declaration, tfmap, Bool.and_eq_true, List.all_eq_true,
    Lower.endo_pa, Lower.endo_fa, List.mem_map]
  refine ⟨⟨⟨⟨⟨?_, hpa1⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hl : libDecls.find? (fun l => l.1 == dn) with
    | none => simp [hl] at hf
    | some l =>
      have h1 := List.mem_of_find?_eq_some hl
      have h2 := List.find?_some hl
      simp only [beq_iff_eq] at h2
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨l, h1, h2⟩
  · intro as has x hx
    have := hpa2 as has x hx
    cases x <;> simp_all [immargD]
  · simpa [List.all_eq_true] using Lower.expand_inert p G hG _ (List.all_eq_true.2 hat)
  · rintro _ ⟨a, ha, rfl⟩; exact Lower.ann_ok env a (han a ha)
  · rcases Bool.or_eq_true_iff.1 hnf with hn | hn
    · exact Bool.or_eq_true_iff.2 (Or.inl hn)
    · exact Bool.or_eq_true_iff.2 (Or.inr (by
        simpa [List.all_eq_true] using expand_noNofree p G hN dat (by simpa [List.all_eq_true] using hn)))

end Env3


theorem mem_globals {p : Prog} {g : global typ} (h : g ∈ globals p) : TLE_Global g ∈ p := by
  unfold globals at h
  rw [List.mem_filterMap] at h
  obtain ⟨t, ht, e⟩ := h
  cases t <;> simp at e
  subst e; exact ht

theorem mem_decls {p : Prog} {d : declaration typ} (h : d ∈ decls p) : TLE_Declaration d ∈ p := by
  unfold decls at h
  rw [List.mem_filterMap] at h
  obtain ⟨t, ht, e⟩ := h
  cases t <;> simp at e
  subst e; exact ht

theorem mem_defs {p : Prog} {d} (h : d ∈ defs p) : TLE_Definition d ∈ p := by
  unfold defs at h
  rw [List.mem_filterMap] at h
  obtain ⟨t, ht, e⟩ := h
  cases t <;> simp at e
  subst e; exact ht

theorem imm_of_declOk {p : Prog} {d : declaration typ} (h : declOk p d = true) :
    ImmP d.dc_param_attrs := by
  rcases d with ⟨dn, dt, ⟨pa1, pa2⟩, dat, dann⟩
  simp only [declOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, -⟩, -⟩, -⟩ := h
  refine ⟨List.isEmpty_iff.1 hpa1, ?_⟩
  simp only [List.all_eq_true]
  intro as has x hx
  have := hpa2 as has x hx
  cases x <;> simp_all [immargD]

theorem x3Ok_of_defX4 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 4 p fr envX d = true) : x3Ok d = true := by
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1.2.2
theorem argvUnused_of_defX4 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 4 p fr envX d = true) : argvUnused d = true := by
  have := x3Ok_of_defX4 h
  simp only [x3Ok, Bool.and_eq_true] at this; exact this.1
theorem ptrConstOk_of_defX4 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 4 p fr envX d = true) : ptrConstOk d = true := by
  have := x3Ok_of_defX4 h
  simp only [x3Ok, Bool.and_eq_true] at this; exact this.2

/-- The module-size bound of the lowered module is FragX's, computed on the source
(`GcostF4.gcostX_eq` per global; the slots are the same names). -/
theorem lowBoundD_lower (p : Prog)
    (hgl : ∀ g ∈ globals p, memTyOk 4 g.g_typ = true ∧ padFree g.g_typ = true) :
    lowBoundD (lower p) = lowBoundX p := by
  unfold lowBoundD lowBoundX
  have hslots : (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).filter
      fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic d.dc_name).length =
      (((decls p).map (·.dc_name) ++ defNames p).filter
        fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n).length := by
    have e : (decls p).map (·.dc_name) ++ defNames p =
        ((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map (·.dc_name) := by
      rw [List.map_append, ← declNamesD_lower, ← Lower.defNamesD_lower, List.map_map]; rfl
    rw [e, List.filter_map, List.length_map]; rfl
  rw [hslots, lower_globals', List.map_map]
  congr 2
  apply List.map_congr_left
  intro g hg
  obtain ⟨hm, hp⟩ := hgl g hg
  rw [GcostF4.gcostX_eq _ g.g_typ hm hp]
  rcases g with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  rfl

theorem lower_f4fr (fr : Bool) (p : Prog) (h : fxfr? 4 fr p = true) :
    f4frD? fr (lower p) = true := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, hmain⟩, hnd⟩, hd⟩, hni⟩, hgs, -⟩ := h
  have hgl : ∀ g ∈ globals p, globalOk 4 ((globals p).map (·.g_ident)) g = true := by
    intro g hg
    have := htle _ (mem_globals hg)
    simpa [tleX, tleOk] using this
  have hgsD : globalsSmallD (lower p) = true := by
    have hb := lowBoundD_lower p (fun g hg => by
      have := hgl g hg
      simp only [globalOk, Bool.and_eq_true] at this
      exact ⟨this.1.1.1.2, this.1.1.2⟩)
    unfold globalsSmallX at hgs
    unfold globalsSmallD
    rw [hb, lower_globals']
    simpa [List.isEmpty_iff] using hgs
  have hdc : ∀ d ∈ decls p, declOk p d = true := by
    intro d hd'
    have := htle _ (mem_decls hd')
    simpa [tleX, tleOk] using this
  have hC : CalleesImm (callee_attrs p) := by
    apply callees_imm
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro d rfl
      have := htle _ ht
      exact imm_of_declOk (by simpa [tleX, tleOk] using this)
    · rintro d rfl
      have hd' : d ∈ defs p := by
        unfold defs; rw [List.mem_filterMap]; exact ⟨_, ht, rfl⟩
      obtain ⟨h1, h2⟩ := bare_of_defX (hd d hd')
      refine ⟨h1, ?_⟩
      simp only [List.all_eq_true] at h2 ⊢
      intro as has
      simp [List.isEmpty_iff.1 (h2 as has)]
  simp only [f4frD?, Bool.and_eq_true, List.all_eq_true, Lower.defNamesD_lower,
    declNamesD_lower, globNamesD_lower]
  refine ⟨⟨⟨⟨⟨⟨hgsD, ?_⟩, ?_⟩, hmain⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [lower_globals']
    rintro _ hg
    rw [List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    exact global_ok4 _ _ g (hgl g hg)
  · rw [lower_decls']
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    exact decl_ok4 _ p _ (Lower.groups_inert p) (groups_noNofree p) d (hdc d hd')
  · rw [decide_eq_true_eq] at hnd ⊢
    refine List.Nodup.perm hnd ?_
    exact List.Perm.append_right _ List.perm_append_comm
  · rw [Lower.lower_defs]
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    have hs : SigsIn (defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)))
        (defNames p ++ (decls p).map (·.dc_name)) := by
      intro f hf
      rw [List.find?_append] at hf
      simp only [List.contains_append, Bool.or_eq_true]
      cases h1 : (defSigs p).find? (fun d => d.1 == f) with
      | some x =>
        left
        have := Lower.calls_rel p f (by rw [h1]; rfl)
        rwa [Lower.defNamesD_lower] at this
      | none =>
        right
        rw [h1] at hf
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
        simp only [Option.none_or] at hx
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [List.mem_map] at hm
        obtain ⟨d, hd, rfl⟩ := hm
        simp only [beq_iff_eq] at he
        simp only [List.contains_iff_mem, List.mem_map]
        exact ⟨d, hd, he⟩
    have hms : MemSigs (Equiv.FragX.Env.mk (defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)))
        ((globals p).map (·.g_ident)) ((decls p).map (·.dc_name))) := by
      intro f _ hmf x hx
      simp only at hx
      rw [List.find?_append] at hx
      cases h1 : (defSigs p).find? (fun d => d.1 == f) with
      | some y =>
        exfalso
        have hm := List.mem_of_find?_eq_some h1
        have he := List.find?_some h1
        simp only [beq_iff_eq] at he
        simp only [defSigs, List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        have hn : d0.df_prototype.dc_name ∈ defNames p := by
          rw [Lower.defNames_eq]; exact List.mem_map_of_mem hd0
        have := hni _ hn
        simp only at he; rw [he, memIntrinsic_intr hmf] at this; cases this
      | none =>
        rw [h1, Option.none_or] at hx
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [beq_iff_eq] at he
        simp only [List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        simp only at he ⊢
        exact memProto_of_declOk (hdc d0 hd0) (by rw [he]; exact hmf)
    have hhs : HeapSigs (Equiv.FragX.Env.mk (defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)))
        ((globals p).map (·.g_ident)) ((decls p).map (·.dc_name))) := by
      intro f _ x hx
      simp only at hx
      rw [List.find?_append] at hx
      cases h1 : (defSigs p).find? (fun d => d.1 == f) with
      | some y =>
        have hm := List.mem_of_find?_eq_some h1
        have he := List.find?_some h1
        simp only [beq_iff_eq] at he
        simp only [defSigs, List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        have hn : d0.df_prototype.dc_name ∈ defNames p := by
          rw [Lower.defNames_eq]; exact List.mem_map_of_mem hd0
        have := hni _ hn
        simp only at he; rw [he] at this
        constructor <;> rintro rfl
        · rw [malloc_intr] at this; cases this
        · rw [free_intr] at this; cases this
      | none =>
        rw [h1, Option.none_or] at hx
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [beq_iff_eq] at he
        simp only [List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        simp only at he ⊢
        exact ⟨fun hf => mallocProto_of_declOk (hdc d0 hd0) (he.trans hf),
          fun hf => freeProto_of_declOk (hdc d0 hd0) (he.trans hf)⟩
    exact def_ok4 _ _ _ _ hC p (Lower.groups_inert p) fr
      { sigs := defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)),
        gl := (globals p).map (·.g_ident), libs := (decls p).map (·.dc_name) } _ hs hms hhs d (hd d hd')
  · intro n hn
    exact hni n hn
  · rw [Lower.lower_defs]
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    rw [LowerF3.argvUnusedD_lower]
    exact argvUnused_of_defX4 (hd d hd')
  · rw [Lower.lower_defs]
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    exact LowerF3.ptrConstOkD_lower _ _ _ _ d (ptrConstOk_of_defX4 (hd d hd'))

end LowerF4

end LowerF4Proof

/-- **(c)**, F4: the lowering of a program of F4 is in F4. -/
theorem lower_F4 : LowerF4 := fun p h => LowerF4.lower_f4fr false p h

theorem lower_F4fr : LowerF4fr := fun p h => LowerF4.lower_f4fr true p h

/-! ## Lemma (b) for F4: the proofs

`body_of_f3` (section `BodyProofsF3`) with F4's atoms, calls, globals and declarations:
* an atom `@g` (`atomD4`, `g` a global of the module) is related by `ConstRel.global` only: the
  module's names are distinct (`CorrWith`) and `g` is a global's (`GlobalRel`), so `ConstRel.func`
  and `ConstRel.decl` do not apply (`GlobOnly`, `globOnly_of`);
* a call's callee is a definition, a declaration or a memory intrinsic (`CalleeRel`);
  its arguments' attributes are `immarg` at most on Vellvm's side, which `pAttr?` does not relate, so
  the call site's are empty on LLVM2Lean's (`immarg_attrs`); a call of a declaration is not variadic
  because the declaration is not (`Call.shapeOk`: `dc.ty = c.fty`);
* a global is `globalL4` by `GlobalRel`, a declaration has the C calling convention by `DeclRel`.

A declaration of the module is its library built-in at the C prototype
(`declsBuiltin_of_corr`, which gives `declsNoVarargs_of_corr`). `DeclRel` does not compare a
declaration's type (Vellvm's `dc_type` is `DTYPE_Pointer` after `convert_types`), but
the prototypes of `malloc`/`free`/`puts`/`putchar` are pinned (`pinnedFn?`, `Corr.decl_builtin`),
so an uncalled `declare i32 @puts(ptr, ...)` is not `Corr`
(`ExamplesDeclType`). -/

section BodyProofsF4

open Vellvm.Syntax.LLVMAst
open Equiv.Bridge (TyRel TyRelList)

/-- The global names `gl` of the atoms (`atomD4`) name neither a function nor a declaration of the
module. -/
def GlobOnly (m : LLVM2Lean.IR.Module) (gl : List global_id) : Prop :=
  ∀ s, Name s ∈ gl →
    (∀ (f : Nat) (fn : LLVM2Lean.IR.Func), m.funcs[f]? = some fn → string.ofString fn.name ≠ s) ∧
    (∀ (d : Nat) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → string.ofString dc.name ≠ s)

theorem forall2_mem_left {α β} {R : α → β → Prop} {as bs} (h : Forall2 R as bs) :
    ∀ a ∈ as, ∃ b ∈ bs, R a b := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, h⟩ := ih a ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall2_mem_right {α β} {R : α → β → Prop} {as bs} (h : Forall2 R as bs) :
    ∀ b ∈ bs, ∃ a ∈ as, R a b := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, h⟩ := ih b hb; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem globOnly_of {q : VProg} {m : LLVM2Lean.IR.Module}
    (hg : Forall2 (GlobalRel m) q.m_globals m.globals.toList)
    (hn : (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
      m.funcs.toList.map (·.name)).Nodup) : GlobOnly m (globNamesD q) := by
  intro s hs
  obtain ⟨g, hgq, hgs⟩ := List.mem_map.1 hs
  obtain ⟨gl, hgl, hr⟩ := forall2_mem_left hg g hgq
  have hs' : string.ofString gl.name = s := by
    have := hr.1; rw [hgs] at this; cases this; rfl
  subst hs'
  rw [List.nodup_append, List.nodup_append] at hn
  have hglm : gl.name ∈ m.globals.toList.map (·.name) := List.mem_map_of_mem hgl
  constructor
  · intro f fn hf hfn
    have hfm : fn.name ∈ m.funcs.toList.map (·.name) :=
      List.mem_map_of_mem (Array.mem_toList_iff.2 (Array.mem_of_getElem? hf))
    exact hn.2.2 gl.name (List.mem_append_left _ hglm) fn.name hfm (ofString_inj hfn).symm
  · intro d dc hd hdc
    have hdm : dc.name ∈ m.decls.toList.map (·.name) :=
      List.mem_map_of_mem (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))
    exact hn.1.2.2 gl.name hglm dc.name hdm (ofString_inj hdc).symm

mutual
theorem constL4_of_constL3 : (c : LLVM2Lean.IR.Const) → constL3 c = true → constL4 c = true
  | .int _ _, _ => rfl
  | .null 0, _ => rfl
  | .undef _, h | .poison _, h | .zero _, h => by simpa [constL3, constL4] using h
  | .vec _ cs, h | .arr _ cs, h => by
    simp only [constL3, constL4, Bool.and_eq_true] at h ⊢; exact ⟨h.1, constL4L_of_constL3L cs h.2⟩
  | .struct false cs, h => by
    simp only [constL3, constL4] at h ⊢; exact constL4L_of_constL3L cs h
  | .struct true _, h => by simp [constL3] at h
  | .null (_ + 1), h => by simp [constL3] at h
  | .global _ _, h | .func _, h | .extern _, h | .blockaddr .., h | .bin .., h | .cast .., h
  | .gep .., h => by simp [constL3] at h
theorem constL4L_of_constL3L : (cs : List LLVM2Lean.IR.Const) → constL3L cs = true →
    constL4L cs = true
  | [], _ => rfl
  | c :: cs, h => by
    simp only [constL3L, constL4L, Bool.and_eq_true] at h ⊢
    exact ⟨constL4_of_constL3 c h.1, constL4L_of_constL3L cs h.2⟩
end

theorem opdL4_of_opdL3 {o} (h : opdL3 o = true) : opdL4 o = true := by
  cases o with
  | loc => rfl
  | const c => exact constL4_of_constL3 c h

mutual
theorem constL4_of_rel {m gl} (hG : GlobOnly m gl) : ∀ {dt e c}, ConstRel m dt e c →
    atomD4 gl e = true → tyD3 dt = true → constL4 c = true
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ | _, _, _, .null, _, _ => by simp [constL4]
  | _, _, _, .undef ht, _, hd | _, _, _, .poison ht, _, hd => by
      simpa [constL4] using tyRel_tyL3 ht hd
  | _, _, _, .zero ht hz, _, hd => by
      have := tyRel_tyL3 ht hd
      cases hz with
      | zero => simpa [constL4] using this
      | int => simp [constL4]
      | null as => cases as <;> simp_all [constL4, tyL3]
  | _, _, _, .struct _ hcs, ha, _ => by
      simp only [atomD4, constL4] at ha ⊢; exact constsL4_of_rel hG hcs ha
  | _, _, _, .packedStruct _ _, _, hd => by simp [tyD3] at hd
  | _, _, _, .array ht _ _ _ hcs, ha, hd | _, _, _, .cstring ht _ _ hcs, ha, hd => by
      simp only [atomD4, tyD3, constL4, Bool.and_eq_true] at ha hd ⊢
      exact ⟨tyRel_tyL3 ht hd, constsL4_of_rel hG hcs ha⟩
  | _, _, _, .vector (de := de) ht _ _ hcs, ha, hd => by
      have hde : tyD3 de = true := by
        cases ht <;> simp_all [tyD3]
      simp only [atomD4, constL4, Bool.and_eq_true] at ha ⊢
      exact ⟨tyRel_tyL3 ht hde, constsL4_of_rel hG hcs ha⟩
  | _, _, _, .global _ _, _, _ => by simp [constL4]
  | _, _, _, .func hf hn, ha, _ => by
      simp only [atomD4, List.contains_iff_mem] at ha
      exact absurd hn ((hG _ ha).1 _ _ hf)
  | _, _, _, .decl hd hn _, ha, _ => by
      simp only [atomD4, List.contains_iff_mem] at ha
      exact absurd hn ((hG _ ha).2 _ _ hd)
  | _, _, _, .fp _ _, ha, _ | _, _, _, .splat _ _ _ _, ha, _ => by
      simp [atomD4, atomD] at ha
theorem constsL4_of_rel {m gl} (hG : GlobOnly m gl) : ∀ {fs cs}, ConstsRel m fs cs →
    atomD4L gl fs = true → constL4L cs = true
  | _, _, .nil, _ => by simp [constL4L]
  | _, _, .cons h hs, ha => by
      simp only [atomD4L, constL4L, Bool.and_eq_true] at ha ⊢
      exact ⟨constL4_of_rel hG h ha.1.2 ha.1.1, constsL4_of_rel hG hs ha.2⟩
end

theorem opdL4_of_rel {m gl sc dt e o} (hG : GlobOnly m gl) (h : OpdRel m sc dt e o)
    (ha : atomD4 gl e = true) (ht : tyD3 dt = true) : opdL4 o = true := by
  cases h with
  | loc => rfl
  | const h => exact constL4_of_rel hG h ha ht

theorem callL4_of_callL3 {ha c} (h : callL3 ha c = true) : callL4 ha c = true := by
  simp only [callL3, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have h1' : (match c.callee with
      | .defined _ | .external _ => true
      | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memset => true
      | _ => false) = true := by
    split at h1 <;> simp_all
  have h2' : c.args.all (fun a => tyL3 a.ty && opdL4 a.val && decide (a.attrs = {})) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true] at h2 ⊢
    intro a ha'
    exact ⟨⟨(h2 a ha').1.1, opdL4_of_opdL3 (h2 a ha').1.2⟩, (h2 a ha').2⟩
  have h11 : (match c.callee with
      | .intrinsic _ => decide (c.tail ≠ .tail)
      | _ => true) = true := by
    revert h1; cases c.callee <;> simp
  simp only [callL4, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1', h2'⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩

mutual
/-- F3's `freeze` reads `tyL2`; a `tyL2` type is a `tyL3` one. -/
theorem tyL3_of_tyL2_trunk : ∀ (t : LLVM2Lean.IR.Ty), tyL2 t = true → tyL3 t = true
  | .arr _ t, h => by simp only [tyL2, tyL3] at h ⊢; exact tyL3_of_tyL2_trunk t h
  | .struct false ts, h => by simp only [tyL2, tyL3] at h ⊢; exact tyL3L_of_tyL2L_trunk ts h
  | .int _, _ => by simp [tyL3]
  | .vec _ t, h => by cases t <;> simp_all [tyL2, tyL3]
  | .ptr _, h => by simp [tyL2] at h
  | .struct true _, h => by simp [tyL2] at h
  | .void, h => by simp [tyL2] at h
  | .byte _, h => by simp [tyL2] at h
  | .fp _, h => by simp [tyL2] at h
theorem tyL3L_of_tyL2L_trunk : ∀ (ts : List LLVM2Lean.IR.Ty), tyL2L ts = true → tyL3L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyL2L, tyL3L, Bool.and_eq_true] at h ⊢
    exact ⟨tyL3_of_tyL2_trunk t h.1, tyL3L_of_tyL2L_trunk ts h.2⟩
end

theorem instL4_of_instL3 {fr ha i} (h : instL3 fr ha i = true) : instL4 fr ha i = true := by
  unfold instL3 at h
  split at h <;> simp_all [instL4, opdL4_of_opdL3, callL4_of_callL3] <;>
    first
      | exact fun a b hab => opdL4_of_opdL3 (h.1.2 a b hab)
      | exact tyL3_of_tyL2_trunk _ h.1.2
      | exact tyL3_of_tyL2_trunk _ h.2.1
      | exact tyL3_of_tyL2_trunk _ h.1
      | exact ⟨tyL3_of_tyL2_trunk _ h.1.2, opdL4_of_opdL3 h.2⟩
      | exact ⟨tyL3_of_tyL2_trunk _ h.2.1, opdL4_of_opdL3 h.2.2⟩
      | exact ⟨tyL3_of_tyL2_trunk _ h.1, opdL4_of_opdL3 h.2⟩

theorem gepIdxs_ok4 {m gl sc idxs is} (hG : GlobOnly m gl) (h : GepIdxsRel m sc idxs is)
    (hok : idxs.all (fun (ti, i) => intTyD ti && atomD4 gl i) = true) :
    is.all (fun (_, i) => opdL4 i) = true := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨opdL4_of_rel hG ho hok.1.2 (intTyD_tyD3 hok.1.1), ih hok.2⟩

theorem expInst_ok4 {fr ha m gl sc e i} (hG : GlobOnly m gl) (h : ExpInstRel m sc e i) (hok : opOkD4 fr gl e = true) :
    instL4 fr ha i = true := by
  unfold opOkD4 at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · exact instL4_of_instL3 (instL3_of_instL (expInst_ok (calls := false) h hok))
  cases h with
  | bin => simp [vecIntD] at hok
  | icmp ht h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD3 hok.1.1
    simp [instL4, intOrVecL, tyRel_vecIntL ht hok.1.1, opdL4_of_rel hG h1 hok.1.2 hd,
      opdL4_of_rel hG h2 hok.2 hd]
  | cast hc hs hd ha =>
    rename_i conv _ _ _ _ _ _ _ _
    simp only [instL4, Bool.and_eq_true, decide_eq_true_eq, intOrVecL, Bool.or_eq_true]
    rcases conv with _ | c | c <;> try simp at hok
    rcases c <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at hok <;>
      simp only [convTr, Option.some.injEq, Prod.mk.injEq] at hc <;>
      obtain ⟨rfl, rfl⟩ := hc <;>
      exact ⟨⟨⟨by simp, .inr (tyRel_vecIntL hs hok.1.1)⟩, .inr (tyRel_vecIntL hd hok.1.2)⟩,
        opdL4_of_rel hG ha hok.2 (vecIntD_tyD3 hok.1.1)⟩
  | select hc ht h0 h1 h2 =>
    rename_i dc _ _ _ _ _ _ _ _ _
    simp only [tatomD4, List.isEmpty_nil, Bool.and_eq_true, Bool.true_and] at hok
    simp only [instL4, Bool.and_eq_true]
    have hcd : tyD3 dc = true := by
      rcases Bool.or_eq_true_iff.1 hok.1.1.1 with h | h
      · exact intTyD_tyD3 (i1_int h)
      · exact vecI1D_tyD3 h
    exact ⟨⟨⟨⟨tyRel_condTyL2 hc hok.1.1.1, tyRel_tyL3 ht hok.1.2.1⟩, opdL4_of_rel hG h0 hok.1.1.2 hcd⟩,
      opdL4_of_rel hG h1 hok.1.2.2 hok.1.2.1⟩, opdL4_of_rel hG h2 hok.2.2 hok.1.2.1⟩
  | freeze ht ha =>
    simp only [Bool.and_eq_true] at hok
    have h3 := tyD3_of_tyD2 _ hok.1.2
    simp [instL4, hok.1.1, tyRel_tyL3 ht h3, opdL4_of_rel hG ha hok.2 h3]
  | vbin h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD3 hok.1.1
    simp [instL4, opdL4_of_rel hG h1 hok.1.2 hd, opdL4_of_rel hG h2 hok.2 hd]
  | extractValue ht ha _ =>
    simp only [tatomD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_tyL3 ht hok.1, opdL4_of_rel hG ha hok.2 hok.1]
  | insertValue ht het ha hx _ =>
    simp only [tatomD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_tyL3 ht hok.1.1, tyRel_tyL3 het hok.2.1, opdL4_of_rel hG ha hok.1.2 hok.1.1,
      opdL4_of_rel hG hx hok.2.2 hok.2.1]
  | extractElement ht ha hi =>
    simp only [tatomD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_vecIntL ht hok.1.1.1, opdL4_of_rel hG ha hok.1.1.2.2 hok.1.1.2.1,
      opdL4_of_rel hG hi hok.2 (intTyD_tyD3 hok.1.2)]
  | insertElement ht hte ha hx hi =>
    simp only [tatomD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_vecIntL ht hok.1.1.1.1, opdL4_of_rel hG ha hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL4_of_rel hG hx hok.1.1.2.2 hok.1.1.2.1, opdL4_of_rel hG hi hok.2 (intTyD_tyD3 hok.1.2)]
  | shuffleVector ht h1 h2 _ =>
    simp only [tatomD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_vecIntL ht hok.1.1.1.1, opdL4_of_rel hG h1 hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL4_of_rel hG h2 hok.1.1.2.2 hok.1.1.2.1]
  | gep ht hb hidx =>
    simp only [Bool.and_eq_true] at hok
    simp only [instL4, Bool.and_eq_true, beq_self_eq_true, and_true]
    exact ⟨⟨tyRel_memTyL ht hok.1.1.1.1.1, opdL4_of_rel hG hb hok.1.1.1.2 rfl⟩, gepIdxs_ok4 hG hidx hok.1.2⟩
  | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp at hok
  | fptoi ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [fptoiTr]
  | itofp ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [itofpTr]

theorem immarg_eq {x : param_attr} (h : immargD x = true) : x = .PARAMATTR_Immarg := by
  cases x <;> simp_all [immargD]

/-- A Vellvm attribute list of `immarg`s only is related to no call-site attribute: `pAttr?` does
not relate `immarg`, so the call site's part of the split is empty. -/
theorem immarg_site {t : LLVM2Lean.IR.Ty} {l : List param_attr} {site callee}
    (hl : l.all immargD = true) (h : PSplitRel t l site callee) : site = {} := by
  obtain ⟨s, c, rfl, h1, _⟩ := h
  cases s with
  | nil => exact h1.nil_eq
  | cons x s =>
    simp only [List.cons_append, List.all_cons, Bool.and_eq_true] at hl
    rw [immarg_eq hl.1] at h1
    simp [PAttrRel, pAttrs?, pAttr?] at h1

theorem args_ok4 {m gl sc cps args cs} (hG : GlobOnly m gl) (h : ArgsRel m sc cps args cs)
    (hok : args.all (fun (a, attrs) => tatomD4 gl a && attrs.all immargD) = true) :
    cs.all (fun a => tyL3 a.ty && opdL4 a.val && decide (a.attrs = {})) = true ∧
    (cs.map (·.ty)).all tyL3 = true := by
  induction h with
  | nil => simp
  | cons hp _ ht ho _ ih =>
    simp only [List.all_cons, tatomD4, Bool.and_eq_true] at hok
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
    have := ih hok.2
    exact ⟨⟨⟨⟨tyRel_tyL3 ht hok.1.1.1, opdL4_of_rel hG ho hok.1.1.2 hok.1.1.1⟩,
      immarg_site hok.1.2 hp⟩, this.1⟩, tyRel_tyL3 ht hok.1.1.1, this.2⟩

/-- The declarations of the module are not variadic. -/
def DeclsNoVarargs (m : LLVM2Lean.IR.Module) : Prop :=
  ∀ (d : Nat) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.ty.varargs = false

/-- Every `libDecls` name that is a memory intrinsic of `memIntr?` is one of `memIntrinsic`'s. -/
theorem libDecls_memIntr :
    Equiv.FragX.libDecls.all (fun l => match l.1 with
      | Name s => !(memIntr? s).isSome || Equiv.FragX.memIntrinsic l.1
      | _ => true) = true := by decide +kernel

theorem memIntr_is_intrinsic (s : string) (h : (memIntr? s).isSome = true) :
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (Name s) = true := by
  unfold memIntr? at h
  simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic]
  split at h <;> simp_all

/-- **The callees of F4 that are memory intrinsics are declared ones**: given `f4frD?`'s
declarations (`declOkD`) and that no definition is an intrinsic, a callee name (`defNamesD q ++
declNamesD q`) with `memIntr?` is a declaration and one of `memIntrinsic`'s `libDecls`. -/
theorem memIntr_hdecl_of {q : VProg} (hd : q.m_declarations.all declOkD = true)
    (hni : (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) :
    ∀ s, Name s ∈ defNamesD q ++ declNamesD q → (memIntr? s).isSome = true →
      (declNamesD q).contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true := by
  intro s hs hm
  rw [List.all_eq_true] at hd hni
  rcases List.mem_append.1 hs with hs | hs
  · have := hni _ hs
    rw [memIntr_is_intrinsic s hm] at this; cases this
  · refine ⟨List.contains_iff_mem.2 hs, ?_⟩
    obtain ⟨vd, hvd, hn⟩ := List.mem_map.1 hs
    have hdo := hd vd hvd
    simp only [declOkD, Bool.and_eq_true] at hdo
    have hc := hdo.1.1.1.1.1
    rw [hn] at hc
    obtain ⟨l, hl, hl1⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
    have := List.all_eq_true.1 libDecls_memIntr l hl
    rw [hl1] at this
    simp only [hm, Bool.not_true, Bool.false_or] at this
    exact this

theorem memIntr_hdecl {fr : Bool} {q : VProg} (h : f4frD? fr q = true) :
    ∀ s, Name s ∈ defNamesD q ++ declNamesD q → (memIntr? s).isSome = true →
      (declNamesD q).contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true := by
  simp only [f4frD?, Bool.and_eq_true] at h
  exact memIntr_hdecl_of h.1.1.1.1.2 h.2.1

/-- A memory-intrinsic call accepted by `memIntrNoTail` is not `tail` on LLVM2Lean's side. -/
theorem tailTr_ne_tail {libs f} {anns : List (annotation dtyp)}
    (hl : (libs.contains f && Equiv.FragX.memIntrinsic f) = true)
    (h : Equiv.FragX.memIntrNoTail libs f anns = true) :
    tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) ≠ .tail := by
  unfold Equiv.FragX.memIntrNoTail at h
  rw [hl] at h
  simp only [Bool.not_true, Bool.false_or] at h
  induction anns with
  | nil => simp [Vellvm.Utils.ListUtil.find_option, tailTr]
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    have h1 := h.1
    simp only [Vellvm.Utils.ListUtil.find_option]
    rcases a <;> simp only [ann_tail] <;> try exact ih
    rename_i t
    rcases t <;> simp_all [tailTr]

theorem call_ok4 {m gl sc md dt f args anns obs c names libs id haD haL} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hha : haL = true → haD = true)
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hw : LLVM2Lean.IR.Inst.shapeOk m (.call c) = .ok ())
    (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD4 names libs gl haD id (.INSTR_Call (dt, f) args anns obs) = true) :
    callL4 haL c = true := by
  obtain ⟨s, rfl, _, hcallee, hty', hargs, _, _, hcc, hfa,
    hra, _, hmd, htail⟩ := h
  simp only [callOkD4, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, _⟩, _⟩, hargs'⟩, hanns⟩, hty⟩, -⟩, hnt⟩, -⟩ := hok
  have hw' : LLVM2Lean.IR.Call.shapeOk m c = .ok () := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.Check.bind_eq_ok] at hw; exact hw.1
  have hva : c.fty.varargs = false := by
    cases hv : c.fty.varargs
    · rfl
    · have := hty'; simp only [CallTyRel, hv, ite_true] at this
      obtain ⟨⟨d, hd⟩, _⟩ := this
      rw [hd] at hcallee
      cases hcallee with
      | external hdc _ =>
        simp only [LLVM2Lean.IR.Call.shapeOk, hd, hdc, FVM.FrontendKit.Check.bind_eq_ok,
          FVM.FrontendKit.Check.req_eq_ok, beq_iff_eq] at hw'
        rw [← hw'.1, hdv _ _ hdc] at hv; cases hv
  have hty'' := hty'
  simp only [CallTyRel, hva] at hty''
  obtain ⟨hret, hparams⟩ := hty''
  have ha := args_ok4 hG hargs hargs'
  have ht := tail_ok3 hanns
  have hra : c.retAttrs = {} := by
    have hnil : ann_ret_attributes anns = [] := by
      simp only [ann_ret_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [ann_ret_attribute]
    rw [hnil] at hra
    exact hra.nil_eq.1
  have hattrs : c.attrs = {} := by
    have hnil : ann_fun_attributes anns = [] := by
      simp only [ann_fun_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [ann_fun_attribute]
    rw [hnil] at hfa
    exact hfa.nil_call_eq
  rw [htail] at ht
  have ht' : c.tail = .none ∨ (c.tail = .tail ∧ haL = false) ∨ c.tail = .notail := by
    rcases ht with h | ⟨h, h'⟩ | h
    · exact .inl h
    · refine .inr (.inl ⟨h, ?_⟩)
      cases haL
      · rfl
      · rw [hha rfl] at h'; cases h'
    · exact .inr (.inr h)
  have hr : (tyL3 c.fty.ret || decide (c.fty.ret = .void)) = true := by
    split at hty
    · rw [(hret.unique .void)]; simp
    · cases hty
    · simp [tyRel_tyL3 hret hty]
    · cases hty
  simp only [callL4, hcc, hattrs, hra, hmd, hva, hparams, ha.1, ha.2, hr,
    Option.isNone_none, Bool.not_false, Bool.and_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
  have hnt' : (match c.callee with
      | .intrinsic _ => decide (c.tail ≠ .tail)
      | _ => true) = true := by
    have hc' := hcallee
    generalize c.callee = cl at hc' ⊢
    cases hc' with
    | defined => rfl
    | external => rfl
    | intrinsic hi =>
      have hm : (memIntr? s).isSome = true := by rw [hi]; rfl
      obtain ⟨hl, hmi⟩ := hdecl s (List.contains_iff_mem.1 hn) hm
      have hlm : (libs.contains (Name s) && Equiv.FragX.memIntrinsic (Name s)) = true := by
        rw [hl, hmi]; rfl
      rw [← htail]; simpa using tailTr_ne_tail hlm hnt
  refine ⟨⟨?_, ht'⟩, hnt'⟩
  generalize c.callee = cl at hcallee
  cases hcallee with
  | defined => rfl
  | external => rfl
  | intrinsic hi =>
    unfold memIntr? at hi
    split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;> rfl
theorem inst_ok4 {fr names libs gl haD haL m sc id ins md i} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true) (hw : i.shapeOk m = .ok ())
    (hha : haL = true → haD = true) (h : InstRel m sc id ins md i)
    (hok : instrOkD4 fr names libs gl haD (id, ins) = true) : instL4 fr haL i = true := by
  cases h with
  | op he => exact expInst_ok4 hG he (by simpa [instrOkD4] using hok)
  | call hc =>
    simp only [instrOkD4] at hok
    simp only [instL4]
    exact call_ok4 hG hdv hha hdecl hw hc hok
  | alloca ht _ hcount _ =>
    simp only [instrOkD4, Bool.and_eq_true] at hok
    rw [numElems_none hok.2] at hcount
    cases hcount
    simp [instL4, tyRel_memTyL ht hok.1, opdL4, constL4]
  | load ht _ hp _ _ =>
    simp only [instrOkD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_memTyL ht hok.1.1.1, opdL4_of_rel hG hp hok.1.2 rfl]
  | store ht _ hv hp _ =>
    simp only [instrOkD4, Bool.and_eq_true] at hok
    simp [instL4, tyRel_memTyL ht hok.1.1.1.1,
      opdL4_of_rel hG hv hok.1.1.1.2 (memTyD_tyD3 _ hok.1.1.1.1), opdL4_of_rel hG hp hok.1.2 rfl]

theorem code_ok4 {fr names libs gl haD haL m sc code is} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true) (hW : ∀ i ∈ is, i.shapeOk m = .ok ())
    (hha : haL = true → haD = true) (h : CodeRel m sc code is)
    (hok : code.all (fun (i, md) => instrOkD4 fr names libs gl haD i && mdPosOnly md) = true) :
    is.all (instL4 fr haL) = true := by
  induction h with
  | nil => rfl
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨inst_ok4 hG hdv hdecl (hW _ (List.mem_cons_self ..)) hha hi hok.1.1,
      ih (fun i hi => hW i (List.mem_cons_of_mem _ hi)) hok.2⟩


/-- The φ-nodes of a block of F4. -/
def PhisOk4 (gl : List global_id) (bs : List VBlock) : Prop :=
  ∀ tgt b, findBlock tgt bs = some b → b.blk_phis.all (fun ((_, ph), _) => phiOkD4 gl ph) = true

theorem phiArgs_ok4 {m gl sc src phis os} (hG : GlobOnly m gl) (h : PhiArgsRel m sc src phis os)
    (hok : phis.all (fun ((_, ph), _) => phiOkD4 gl ph) = true) : os.all opdL4 = true := by
  induction h with
  | nil => rfl
  | cons ha ho _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD4] at hok ⊢
    refine ⟨opdL4_of_rel hG ho ?_ hok.1.1.2, ih hok.2⟩
    obtain ⟨⟨x, e'⟩, hx, rfl⟩ := List.mem_map.1 (assoc_mem ha)
    exact (List.all_eq_true.1 hok.1.2) _ hx

theorem jump_ok4 {m gl bs w sc src tgt j} (hG : GlobOnly m gl) (hp : PhisOk4 gl bs) (h : JumpRel m bs w sc src tgt j) :
    jumpL4 j = true := by
  obtain ⟨_, _, b, hb, ha⟩ := h
  exact phiArgs_ok4 hG ha (hp _ _ hb)

theorem cases_ok4 {m gl bs w sc src sz brs cs} (hG : GlobOnly m gl) (hp : PhisOk4 gl bs)
    (h : CasesRel m bs w sc src sz brs cs) : cs.all (fun (_, j) => jumpL4 j) = true := by
  induction h with
  | nil => rfl
  | cons hj _ ih => simp only [List.all_cons, Bool.and_eq_true]; exact ⟨jump_ok4 hG hp hj, ih⟩

theorem term_ok4 {m gl bs w sc src ret t t'} (hG : GlobOnly m gl) (hp : PhisOk4 gl bs) (h : TermRel m bs w sc src ret t t')
    (hok : termOkD4 gl t = true) : termL4 t' = true := by
  cases h with
  | ret ht ho =>
    simp only [termOkD4, tatomD4, Bool.and_eq_true] at hok
    exact opdL4_of_rel hG ho hok.2 hok.1
  | retVoid _ => rfl
  | condBr hc h1 h2 =>
    simp only [termOkD4, termOkD, Bool.and_eq_true] at hok
    simp only [termL4, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 rfl, jump_ok4 hG hp h1⟩, jump_ok4 hG hp h2⟩
  | br hj => exact jump_ok4 hG hp hj
  | switch hc hd hcs =>
    simp only [termOkD4, termOkD, intAtomD, Bool.and_eq_true] at hok
    simp only [termL4, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 hok.1, jump_ok4 hG hp hd⟩, cases_ok4 hG hp hcs⟩
  | unreachable => rfl

theorem phiParams_ok4 {gl phis ts} (h : PhiParamsRel phis ts)
    (hok : phis.all (fun ((_, ph), _) => phiOkD4 gl ph) = true) : ts.all tyL3 = true := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD4] at hok ⊢
    exact ⟨tyRel_tyL3 ht hok.1.1.2, ih hok.2⟩

theorem phis_of_blockOk4 {fr names libs gl ha} {b : VBlock} (h : blockOkD4 fr names libs gl ha b = true) :
    b.blk_phis.all (fun ((_, ph), _) => phiOkD4 gl ph) = true := by
  simp only [blockOkD4, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.1 x hx).1

theorem block_ok4 {fr names libs gl haD haL m bs w args ret l vb b} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true) (hW : ∀ i ∈ b.insts, LLVM2Lean.IR.Inst.shapeOk m i = .ok ())
    (hha : haL = true → haD = true) (hp : PhisOk4 gl bs)
    (h : BlockRel m bs w args ret l vb b) (hok : blockOkD4 fr names libs gl haD vb = true) :
    blockL4 fr haL l b = true := by
  obtain ⟨sc0, hhead, hland, _, hcode, _, hterm⟩ := h
  have hph := phis_of_blockOk4 hok
  simp only [blockOkD4, Bool.and_eq_true] at hok
  obtain ⟨⟨_, hc⟩, ht⟩ := hok
  simp only [blockL4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hland, Option.isNone_none,
    and_true]
  refine ⟨⟨?_, code_ok4 hG hdv hdecl hW hha hcode hc⟩, term_ok4 hG hp hterm (by simpa using ht.1)⟩
  by_cases hl : l = 0
  · exact .inl hl
  · simp only [hl, ↓reduceIte] at hhead
    obtain ⟨_, _, _, _, _, hpp, _⟩ := hhead
    exact .inr (phiParams_ok4 hpp hph)

/-! ### `argvUnusedL` for F4 (F3's `argvUnusedL_of_corr` with `instrOkD4`) -/

theorem inst_noloc4 {m sc id ins md i fr names libs gl ha} {av : LocalId} (h : InstRel m sc id ins md i)
    (hs : sc[1]? = some (some av)) (hok : instrOkD4 fr names libs gl ha (id, ins) = true)
    (hm : instrMentionsD av ins = false) : instUsesLoc 1 i = false := by
  cases h with
  | op he =>
    simp only [instrMentionsD] at hm
    have hx : ∀ {dt e o}, OpdRel m sc dt e o → mentionsD av e = false → opdIsLoc 1 o = false :=
      fun h hm => opd_noloc h hs hm
    cases he with
    | bin h1 h2 | vbin h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | icmp _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | shuffleVector _ h1 h2 _ =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2]
    | extractElement _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | insertValue _ _ h1 h2 _ =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | cast _ _ _ h1 | bitcastF _ _ _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | freeze _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | extractValue _ h1 _ =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | select _ _ h1 h2 h3 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | insertElement _ _ h1 h2 h3 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | gep _ h1 hi =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      have := gepIdxs_noloc hi hs hm.2
      simp only [List.any_map, Function.comp_def, List.any_eq_false] at this
      simp only [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, List.any_cons, List.any_map,
        Function.comp_def, hx h1 hm.1, Bool.false_or, List.any_eq_false]
      exact this
    | fneg _ _ h1 | fpext _ h1 | fptrunc _ _ h1 | fptoi _ _ h1 | itofp _ _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | fcmp _ _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | fbin => simp [instrOkD4, opOkD4, opOkD] at hok
  | call hc =>
    obtain ⟨s, rfl, -, hcal, -, hargs, -⟩ := hc
    simp only [instrMentionsD, Bool.or_eq_false_iff] at hm
    have hA := args_noloc hargs hs hm.2
    simp only [List.any_map, Function.comp_def] at hA
    simp only [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]
    split
    · rename_i p he; rw [he] at hcal; cases hcal
    · simpa [Function.comp_def] using hA
  | alloca _ _ hcnt _ =>
    simp only [instrOkD4, Bool.and_eq_true] at hok
    rw [count_none_of_allocaAnnD hok.2] at hcnt
    cases hcnt
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opdIsLoc]
  | load _ _ ho =>
    simp only [instrMentionsD] at hm
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opd_noloc ho hs hm]
  | store _ _ hv hp =>
    simp only [instrMentionsD, Bool.or_eq_false_iff] at hm
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opd_noloc hv hs hm.1, opd_noloc hp hs hm.2]

theorem code_noloc4 {m fr names libs gl ha} {av : LocalId} : ∀ {sc code is}, CodeRel m sc code is →
    sc[1]? = some (some av) →
    code.all (fun (i, md) => instrOkD4 fr names libs gl ha i && mdPosOnly md) = true →
    code.any (fun ((_, i), _) => instrMentionsD av i) = false → is.any (instUsesLoc 1) = false
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons hi _ hr, hs, hok, hm => by
    simp only [List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_false_iff] at hok hm ⊢
    exact ⟨inst_noloc4 hi hs hok.1.1 hm.1, code_noloc4 hr (getElem1_append hs) hok.2 hm.2⟩

theorem argvUnusedL_of_corr4 {m w d fn fr names libs gl} (hR : FuncRel m w d fn)
    (hW : LLVM2Lean.IR.Func.wf m fn = .ok ()) (hok : defOkD4 fr names libs gl d = true)
    (hav : argvUnusedD d = true) : argvUnusedL fn = true := by
  unfold argvUnusedL
  by_cases hn : fn.name = "main"
  · by_cases hl : fn.ty.params.length = 2
    · simp only [hn, hl, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false]
      have hlen := hR.len; rw [hl] at hlen
      obtain ⟨a0, av, hargs⟩ : ∃ a0 av, d.df_args = [a0, av] := by
        match h : d.df_args, hlen with
        | [a0, av], _ => exact ⟨a0, av, rfl⟩
      have hmain : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
        rw [hR.name, hn]; exact name_main_iff.2 rfl
      have hargv : argvOf d = some av := by simp [argvOf, hmain, hargs]
      have h0 := argvUnusedD_of hav hargv
      rw [List.any_eq_false] at h0
      have hBs : ∀ vb ∈ d.df_instrs.blks, blockMentionsD av vb = false :=
        fun vb hvb => Bool.eq_false_iff.2 (h0 vb hvb)
      simp only [defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
      intro b hb
      obtain ⟨l, hlb⟩ := List.getElem?_of_mem hb
      rw [Array.getElem?_toList] at hlb
      obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hlb
      have hvb := List.mem_of_find?_eq_some hf
      obtain ⟨sc0, h1, hC, -, hT⟩ :=
        sc0_argv hR hW hargs (fun p _ => scope_argv hR hW hargs p) hlb hB
      have hbo := hok.1.1.2 vb hvb
      simp only [blockOkD4, Bool.and_eq_true] at hbo
      have hvm := hBs vb hvb
      simp only [blockMentionsD, Bool.or_eq_false_iff] at hvm
      simp only [blockUsesLoc, Bool.or_eq_true, not_or, Bool.not_eq_true]
      exact ⟨code_noloc4 hC h1 hbo.1.2 hvm.1.2,
        term_noloc hT (getElem1_append h1) hBs hvm.2⟩
    · simp [hl]
  · simp [hn]

theorem func_ok4 {fr names libs gl m w d fn} (hG : GlobOnly m gl) (hdv : DeclsNoVarargs m)
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hW : ∀ b ∈ fn.blocks.toList, ∀ i ∈ b.insts, LLVM2Lean.IR.Inst.shapeOk m i = .ok ()) (h : FuncRel m w d fn)
    (hok : defOkD4 fr names libs gl d = true) (hWf : LLVM2Lean.IR.Func.wf m fn = .ok ())
    (hav : argvUnusedD d = true) : funcL4 fr fn = true := by
  have hargv := argvUnusedL_of_corr4 h hWf hok hav
  obtain ⟨_, _, _, hra, hpa, hat, _, hcc, hpers, hdead, _, _, _, _, _, _, hblk⟩ := h
  have hha : hasAllocaL fn = true → hasAllocaD d = true := hasAllocaL_le hblk
  simp only [defOkD4, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hia⟩, _⟩, hbs⟩, _⟩, _⟩ := hok
  have hat : inertAttrsL fn.attrs = true := hat.inert hia
  have hpa := hpa.all_empty hp2
  have hra : fn.retAttrs = {} := by
    rw [List.isEmpty_iff.1 hp1] at hra; exact hra.nil_eq
  have hbs := List.all_eq_true.1 hbs
  have hp : PhisOk4 gl d.df_instrs.blks := fun tgt b hb =>
    phis_of_blockOk4 (hbs b (List.mem_of_find?_eq_some hb))
  simp only [funcL4, Bool.and_eq_true, decide_eq_true_eq, hat, hcc, hpers, hdead, hra,
    Option.isNone_none, beq_self_eq_true, List.all_eq_true, true_and, hargv, and_true]
  refine ⟨?_, ?_⟩
  · simpa [List.all_eq_true] using hpa
  · rintro ⟨b, l⟩ hx
    rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
    obtain ⟨bid, vb, _, hf, hbr⟩ := hblk l b hx
    exact block_ok4 hG hdv hdecl (hW b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hx))) hha hp hbr
      (hbs vb (List.mem_of_find?_eq_some hf))

theorem global_ok4 {m gl g g'} (hG : GlobOnly m gl) (h : GlobalRel m g g')
    (hok : globalOkD gl g = true) : globalL4 g' = true := by
  obtain ⟨_, hty, _, _, _, ⟨e, c, he, hc, hcr⟩, _, _, _, hsp, hk, _⟩ := h
  simp only [globalOkD, Bool.and_eq_true, he] at hok
  have hmt := hok.1.1.1.2
  simp only [globalL4, Bool.and_eq_true, hc, hsp, hk, beq_self_eq_true, decide_true, and_true]
  exact ⟨tyRel_memTyL hty hmt, constL4_of_rel hG hcr hok.1.1.2 (memTyD_tyD3 _ hmt)⟩

/-! ### The `memory` of a declaration

`declOkD` admits inert function attributes only (`inertFnAttr`), none of which is `memory(…)` or a
legacy memory keyword, so the elaborated declaration keeps the default `memory`. -/

/-- One inert attribute leaves `mem` unchanged. -/
theorem applyFnAttr_mem_of_inert {f : Vellvm.Syntax.LLVMAst.fn_attr}
    (hi : Equiv.Fragment.inertFnAttr f = true) {r} (hr : fnRaw? true f = some r)
    {a b : LLVM2Lean.IR.FnAttrs}
    (h : LLVM2Lean.Frontend.Elab.applyFnAttr .env a r = .ok b) : b.mem = a.mem := by
  cases f <;> simp [Equiv.Fragment.inertFnAttr] at hi <;>
    simp [fnRaw?, fnEnumName] at hr <;> (try split at hr) <;> (try simp at hr) <;>
    (try obtain ⟨-, rfl⟩ := hr) <;> (try subst hr) <;>
    simp [LLVM2Lean.Frontend.Elab.applyFnAttr, pure, Except.pure] at h <;> (try split at h) <;>
    (try simp_all [LLVM2Lean.Frontend.Elab.fnAttrsDropped]) <;> (try subst h; rfl) <;>
    (try (cases h; rfl))

/-- A list of inert attributes leaves `mem` unchanged. -/
theorem foldl_mem_of_inert : ∀ (l : List Vellvm.Syntax.LLVMAst.fn_attr)
    (rs : List LLVM2Lean.Frontend.Raw.Attr) (a b : LLVM2Lean.IR.FnAttrs),
    l.all Equiv.Fragment.inertFnAttr = true → l.mapM (fnRaw? true) = some rs →
    rs.foldlM (LLVM2Lean.Frontend.Elab.applyFnAttr .env) a = .ok b → b.mem = a.mem
  | [], rs, a, b, _, hm, h => by
    simp at hm; subst hm; simp [List.foldlM, pure, Except.pure] at h; subst h; rfl
  | f :: l, rs, a, b, hi, hm, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hi
    simp only [List.mapM_cons] at hm
    cases hr : fnRaw? true f with
    | none => rw [hr] at hm; cases hm
    | some r =>
    cases hrs' : List.mapM (fnRaw? true) l with
    | none => rw [hr, hrs'] at hm; cases hm
    | some rs' =>
    rw [hr, hrs'] at hm
    cases hm
    simp only [List.foldlM_cons] at h
    cases ha : LLVM2Lean.Frontend.Elab.applyFnAttr .env a r with
    | error e => rw [ha] at h; cases h
    | ok c =>
      rw [ha] at h
      exact (foldl_mem_of_inert l rs' c b hi.2 hrs' h).trans
        (applyFnAttr_mem_of_inert hi.1 hr ha)

/-- A declaration's attributes related to inert Vellvm ones carry the default `memory`. -/
theorem declAttrs_mem_of_inert {l : List Vellvm.Syntax.LLVMAst.fn_attr}
    {a : LLVM2Lean.IR.FnAttrs}
    (hi : l.all Equiv.Fragment.inertFnAttr = true) (h : FnAttrRel .env true l a) :
    a.mem = {} := by
  unfold FnAttrRel fnAttrs? at h
  cases hm : l.mapM (fnRaw? true) with
  | none => rw [hm] at h; cases h
  | some rs =>
    rw [hm] at h
    simp only [Bool.and_eq_true] at h
    cases he : LLVM2Lean.Frontend.Elab.elabFnAttrs .env rs with
    | error e => rw [he] at h; simp at h
    | ok b =>
      rw [he] at h
      have hab := of_decide_eq_true h.2
      simp only [ite_true] at hab
      subst hab
      exact foldl_mem_of_inert l rs {} b hi hm he

theorem decl_ok4 {d d'} (h : DeclRel d d') (hok : declOkD d = true) : declL4 d' = true := by
  obtain ⟨_, _, _, hfa, _, hcc, _⟩ := h
  simp only [declOkD, Bool.and_eq_true] at hok
  simp [declL4, hcc, declAttrs_mem_of_inert hok.1.1.2 hfa]

/-- The declarations of the module are F4's library built-ins (`malloc`, `free`, `puts`,
`putchar`) at their C prototypes (`Decl.builtin?`). The F4 glue's `LibStep` reads `puts`/`putchar`
from it. -/
def DeclsBuiltin (m : LLVM2Lean.IR.Module) : Prop :=
  ∀ (d : Nat) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
    ∃ f, dc.builtin? = some f ∧ (f = .malloc ∨ f = .free ∨ f = .puts ∨ f = .putchar)

/-- A built-in declaration has the built-in's prototype. -/
theorem ty_of_builtin {dc : LLVM2Lean.IR.Decl} {f} (h : dc.builtin? = some f) : dc.ty = f.ty := by
  unfold LLVM2Lean.IR.Decl.builtin? at h
  exact (beq_iff_eq.1 (Option.filter_eq_some_iff.1 h).2).symm

theorem declsNoVarargs_of_builtin {m} (h : DeclsBuiltin m) : DeclsNoVarargs m := by
  intro d dc hd
  obtain ⟨f, hb, hf⟩ := h d dc hd
  rw [ty_of_builtin hb]
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

/-- With `Corr`, every declaration of the module of a
program of F4 is a library built-in at its C prototype. `DeclRel` pins `malloc`/`free`/`puts`/
`putchar` (`pinnedFn?`, `Corr.decl_builtin`), and `f4frD?`'s `libDeclsOk` admits only `libDecls`'
names, whose non-intrinsic ones are exactly the pinned set (`pinnedFn?_isSome_iff`).
(Instance: `corr_uncalled`, `data/decltype/uncalled.ll`, an uncalled `declare i32 @puts(ptr)`.) -/
theorem declsBuiltin_of_corr {fr q m} (hc : Corr q m) (hq : f4frD? fr q = true) :
    DeclsBuiltin m := by
  intro d dc hd
  have hl : ∀ vd ∈ q.m_declarations,
      (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    intro vd hvd
    have := List.all_eq_true.1 (f4frD?_declOk hq) vd hvd
    simp only [declOkD, Bool.and_eq_true] at this
    exact this.1.1.1.1.1
  obtain ⟨ws, hw⟩ := hc
  obtain ⟨vd, hk, hr⟩ := CorrWith.decl_at hw hd
  have hmem : vd ∈ q.m_declarations := (List.mem_filter.1 hk).1
  obtain ⟨s, f, hn, hf⟩ := pinned_of_libDecls hk (hl vd hmem)
  have hs : s = dc.name := by
    have := hr.1; rw [hn] at this; injection this with h; exact ofString_inj h
  subst hs
  refine ⟨f, Corr.decl_builtin ⟨ws, hw⟩ hd hf, ?_⟩
  unfold pinnedFn? at hf
  have h2 := (Option.filter_eq_some_iff.1 hf).2
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with ((h | h) | h) | h <;> simp [h]

theorem declsNoVarargs_of_corr {fr q m} (hc : Corr q m) (hq : f4frD? fr q = true) :
    DeclsNoVarargs m :=
  declsNoVarargs_of_builtin (declsBuiltin_of_corr hc hq)

theorem body_of_corr4 {fr : Bool} {q m} (hc : Corr q m) (hdv : DeclsNoVarargs m)
    (hgs : q.m_globals.all (globalOkD (globNamesD q)) = true)
    (hds : q.m_declarations.all declOkD = true)
    (hdefs : ∀ d ∈ q.m_definitions,
      defOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) d = true)
    (hni : (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hav : ∀ d ∈ q.m_definitions, argvUnusedD d = true) :
    bodyL4? fr m = true := by
  have hdecl := memIntr_hdecl_of hds hni
  obtain ⟨ws, hm, _, hg, _, _, hd, hn, _, hk, hf, hloop⟩ := hc
  have hG := globOnly_of hg hn
  obtain ⟨_, hmem⟩ := forall3_mem hf
  have hlat : m.mpLatches = [] := by
    match hl : m.mpLatches with
    | [] => rfl
    | (k, l) :: _ =>
      exfalso
      obtain ⟨d, w, bid, vb, hd, _, _, hfb, hpos⟩ := hloop.1 k l (by simp [hl])
      have hok := hdefs d (List.mem_of_getElem? hd)
      simp only [defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
      have hb := hok.1.1.2 vb (List.mem_of_find?_eq_some hfb)
      simp only [blockOkD4, Bool.and_eq_true] at hb
      rw [hb.2.2] at hpos; cases hpos
  have hopen : m.mpOpen = [] := by
    match ho : m.mpOpen with
    | [] => rfl
    | (k, h) :: _ =>
      exfalso
      obtain ⟨l, hl⟩ := hloop.2 k h (by simp [ho])
      rw [hlat] at hl; cases hl
  simp only [bodyL4?, Bool.and_eq_true, hk, hlat, hopen,
    List.isEmpty_nil, Array.all_eq_true', and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g' hg'
    obtain ⟨g, hgq, hr⟩ := forall2_mem_right hg g' (Array.mem_toList_iff.2 hg')
    exact global_ok4 hG hr (List.all_eq_true.1 hgs g hgq)
  · intro d' hd'
    obtain ⟨d, hk, hr⟩ := forall2_mem_right hd d' (Array.mem_toList_iff.2 hd')
    exact decl_ok4 hr (List.all_eq_true.1 hds d (List.mem_filter.1 hk).1)
  · intro fn hfn
    have hfn' := Array.mem_toList_iff.2 hfn
    obtain ⟨d, w, hdm, hr⟩ := hmem fn hfn'
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hfn'
    rw [Array.getElem?_toList] at hk
    have hW := LLVM2Lean.IR.Module.wf_func ((LLVM2Lean.IR.Module.check_iff m).1 hm) hk
    exact func_ok4 hG hdv hdecl (fun b hb i hi => shapeOk_of_check hm hfn' hb hi) hr
      (hdefs d hdm) hW (hav d hdm)

theorem body_of_f4 {fr q m} (hc : Corr q m) (hq : f4frD? fr q = true) : bodyL4? fr m = true := by
  have hdv := declsNoVarargs_of_corr hc hq
  exact body_of_corr4 hc hdv (f4frD?_globalOk hq) (f4frD?_declOk hq)
    (List.all_eq_true.1 (f4frD?_defOk hq)) (f4frD?_notIntr hq)
    (List.all_eq_true.1 (f4frD?_argvUnused hq))

end BodyProofsF4

/-! ## Lemma (b) for F4 -/

/-- **(b)**, F4: on the `Corr` image of a program of F4, the module's bodies are in F4
(`body_of_f4`), with `declsBuiltin_of_corr`. -/
theorem bodyF4L_of_corr {q m} (hc : Corr q m) (hq : InF4D q) : bodyF4L m := body_of_f4 hc hq

theorem bodyF4frL_of_corr {q m} (hc : Corr q m) (hq : InF4frD q) : bodyF4frL m := body_of_f4 hc hq

/-- **(b')**, F4: the prototypes of a program of F4 make the module's signatures F4's. -/
theorem sigF4L_of_protoRel {p m} (hp : Equiv.Fragment.InF4 p) (hs : scalarParamsD p = true)
    (h : ProtoRel p m) : sigF4L m :=
  sig4_of hp hs h

theorem sigF4L_of_protoRel_fr {p m} (hp : Equiv.Fragment.InF4fr p) (hs : scalarParamsD p = true)
    (h : ProtoRel p m) : sigF4L m :=
  sig4_of hp hs h

/-- With (c) (`lower_F4`), the module of a `CorrP` pair in F4 is in F4. -/
theorem inF4L_of_corrP {p m} (hd : InF4D (lower p)) (hp : Equiv.Fragment.InF4 p)
    (hi : scalarParamsD p = true) (h : CorrP p m) : InF4L m :=
  ⟨bodyF4L_of_corr h.1 hd, sigF4L_of_protoRel hp hi h.2⟩

theorem inF4frL_of_corrP {p m} (hd : InF4frD (lower p)) (hp : Equiv.Fragment.InF4fr p)
    (hi : scalarParamsD p = true) (h : CorrP p m) : InF4frL m :=
  ⟨bodyF4frL_of_corr h.1 hd, sigF4L_of_protoRel_fr hp hi h.2⟩

end Equiv.Corr
