import Equiv.Whole.F6

/-!
# Value typing along F6's run (statements)

`F6Cover.TypedRunF4` (clauses 2 and 4 of `RunHypF6`) rests on value typing: an F4/F5 `store` has a
pointer-free memory type and an F4/F5 `icmp` integer operands, but `f4?`/`f5?` check constructs, not
types (`F6CoverageCex.storeIllTypedP`, `unnamedIcmpP`). This file states the typing facts the
reduction `F6CoverTyped.typedRunF4_of` needs, and the invariant they are meant to be proved from.

* **`TyOkD q`**, a static check of the lowered program, decided by the kernel. Each local gets one
  type from its definition (`defTyI`, `phi`, and for a parameter the argument types at the
  definition's call sites, `paramTys`, with `@main`'s pinned by its arity: none, or `i32, ptr` as
  `mainArgs`); every typed
  operand `(t, e)` of an instruction or terminator of a **reachable** block (`reachB`: from `init`
  through `findBlock ∘ termSuccs`), and every `φ` entry of a reachable edge (`phiEdgesOk`), agrees
  with it (`opTyOk`): a local at its
  type, a global or `null` only at `ptr`, an aggregate literal at an aggregate type with the same
  field/element types. Every call (in a reachable block) of a definition passes arguments of its
  parameter types, and every reachable `ret` of a definition has its call sites' result type.
  Unreachable blocks are not checked: `Corr` does not relate them (`data/f6-cov/dead_illtyped.ll`).
* **`fitsD t v`**: the value `v` fits the type `t` leaf by leaf. A `ptr` leaf is a pointer or
  `poison`; a non-`ptr` base leaf is neither a pointer nor a `DVALUE_B`; aggregates field by field
  (or `poison`). At a memory type of F4/F5 (`memTyD`, `memTyD5`, no `ptr`, no `b` type) it gives
  `ptrLeaves v = []` and `noBV v = true`.
* **`LocalsFit q x`**: every frame of `x` (the top one in `x.st`, each caller's in its call state)
  belongs to a definition `d` of `q` (its block map) whose locals fit `tyEnv q d`.

The statements (`def … _stmt : Prop`):

* `tyOk_of_corrP_stmt`: `CorrP p m` and `InF4 p ∨ InF5 p` give `TyOkD (lower p)`: LLVM2Lean's
  `m.check` types every operand, and `CorrP` relates the two programs' types.
* `localsFit_reach6_stmt`: `LocalsFit` holds at every `Reach6` position (entry: `mainArgs`; steps:
  `VStep4`'s cases, the call case by `CallPin`).
* `store_noPtr_stmt`: the value an F4/F5 `store` writes has no pointer leaf and no `DVALUE_B` leaf
  (a `DVALUE_B` leaf holding `BYTE_Pointer` serializes to pointer bytes,
  `MemoryBytes.lean:136-140`, which `ptrLeaves` does not see).
* `StoreNoBV p` (shared) and its per-position form `StoreNoBVAt F x`:
  the value a reached `store` writes has no `DVALUE_B` leaf, for `MemPtrsStepF6.storeOk_of` (any
  fragment; at F4/F5 `F6TypingProof.storeNoBV_of_frmTyped`).
* `addrObs_noPtr_stmt`: an address-observing operand (`headAddrObs`) of a reached F4/F5 position
  evaluates to a non-pointer (`ptrOf v = none`). Only `icmp` contributes: F4/F5 have no `ptrtoint`
  (`opOkD4`/`opOkD5`), and their `icmp` has an integer type (`vecIntD`/`intTyD`).

Rule 6: `F6TypingExamples` decides `TyOkD` on `callchain.ll`, on `main_selfcall.ll` (an `i32 ()`
`@main` that calls itself, true: `mainParamTys` is `[]` there) and on `dead_illtyped.ll` (true: its
ill-typed block is unreachable), and on the two ill-typed F4 programs of `F6CoverageCex` (false: the
`ptr` local `%q` is used at `i64` in a reachable block).
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Values -/

mutual
/-- **No `DVALUE_B` leaf** (the byte type's carrier), through structs and arrays as `ptrLeaves`. -/
def noBV : dvalue → Bool
  | DVALUE_Base (DVALUE_B _ _) => false
  | DVALUE_Base _ => true
  | DVALUE_Struct _ fs => noBVL fs
  | DVALUE_Array _ es => noBVL es
def noBVL : List dvalue → Bool
  | [] => true
  | v :: vs => noBV v && noBVL vs
end

/-- A base value that is neither a pointer nor a `DVALUE_B`. -/
def plainBase : dvalue_base → Bool
  | DVALUE_Pointer _ => false
  | DVALUE_B _ _ => false
  | _ => true

mutual
/-- **`v` fits `t` leaf by leaf**: at `ptr` a pointer or `poison`; at another base type a base
value that is neither a pointer nor a `DVALUE_B`; at a struct or array type `poison` or an aggregate
whose fields fit. It is width-blind: a base leaf is not checked against its integer width or float
kind (an `i32` slot accepts an `i8` value), because the invariant only has to separate pointers
(and `DVALUE_B`) from the rest. -/
def fitsD : dtyp → dvalue → Bool
  | DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer _) => true
  | DTYPE_Base DTYPE_Pointer, DVALUE_Base DVALUE_Poison => true
  | DTYPE_Base DTYPE_Pointer, _ => false
  | DTYPE_Base _, DVALUE_Base b => plainBase b
  | DTYPE_Struct _ ts, DVALUE_Struct _ vs => fitsDL ts vs
  | DTYPE_Array _ _ t, DVALUE_Array _ vs => fitsDA t vs
  | DTYPE_Struct _ _, DVALUE_Base DVALUE_Poison => true
  | DTYPE_Array _ _ _, DVALUE_Base DVALUE_Poison => true
  | _, _ => false
def fitsDL : List dtyp → List dvalue → Bool
  | [], [] => true
  | t :: ts, v :: vs => fitsD t v && fitsDL ts vs
  | _, _ => false
def fitsDA (t : dtyp) : List dvalue → Bool
  | [] => true
  | v :: vs => fitsD t v && fitsDA t vs
end

/-! ## Types -/

mutual
/-- Structural equality of `dtyp`s, as a `Bool` the kernel reduces (`DecidableEq dtyp` is not
derived). -/
def dtEq : dtyp → dtyp → Bool
  | DTYPE_Base a, DTYPE_Base b => decide (a = b)
  | DTYPE_Struct p ts, DTYPE_Struct p' us => p == p' && dtEqL ts us
  | DTYPE_Array v n t, DTYPE_Array v' n' u => v == v' && decide (n = n') && dtEq t u
  | _, _ => false
def dtEqL : List dtyp → List dtyp → Bool
  | [], [] => true
  | t :: ts, u :: us => dtEq t u && dtEqL ts us
  | _, _ => false
end

/-- `i1`. -/
def i1D : dtyp := DTYPE_Base (DTYPE_I 1)

/-- The type at the index path `is` of `t` (`extractvalue`). -/
def pathTy : dtyp → List int_syntax → Option dtyp
  | t, [] => some t
  | DTYPE_Struct _ ts, i :: is => (ts[(Equiv.Corr.litInt i).toNat]?).bind (pathTy · is)
  | DTYPE_Array _ _ t, _ :: is => pathTy t is
  | _, _ :: _ => none

/-- The element type of a vector type. -/
def vecElt : dtyp → Option dtyp
  | DTYPE_Array true _ t => some t
  | _ => none

/-- The result type of a comparison at operand type `t`: `i1`, or `<n x i1>` at a vector type. -/
def cmpTy : dtyp → dtyp
  | DTYPE_Array true n _ => DTYPE_Array true n i1D
  | _ => i1D

/-- **The type an operation defines**, from its syntax. -/
def opTy : exp dtyp → Option dtyp
  | OP_IBinop _ t _ _ => some t
  | OP_ICmp _ _ t _ _ => some (cmpTy t)
  | OP_FBinop _ _ t _ _ => some t
  | OP_Fneg _ (t, _) => some t
  | OP_FCmp _ _ t _ _ => some (cmpTy t)
  | OP_Conversion _ _ _ t' => some t'
  | OP_GetElementPtr _ _ _ _ => some (DTYPE_Base DTYPE_Pointer)
  | OP_ExtractElement (t, _) _ => vecElt t
  | OP_InsertElement (t, _) _ _ => some t
  | OP_ShuffleVector (t, _) _ (DTYPE_Array true n _, _) => (vecElt t).map (DTYPE_Array true n)
  | OP_ExtractValue (t, _) is => pathTy t is
  | OP_InsertValue (t, _) _ _ => some t
  | OP_Select _ _ (t, _) _ => some t
  | OP_Freeze (t, _) => some t
  | _ => none

/-- **The type an instruction defines** (`IId` instructions). -/
def defTyI : instr dtyp → Option dtyp
  | INSTR_Op op => opTy op
  | INSTR_Call (t, _) _ _ _ => some t
  | INSTR_Alloca _ _ => some (DTYPE_Base DTYPE_Pointer)
  | INSTR_Load t _ _ => some t
  | _ => none

/-! ## Reachable blocks

`Corr` relates only the blocks LLVM2Lean's elaborator keeps, the ones reachable from the entry
(`Corr/Defs.lean`, "Blocks by label"), and `m.check` sees no other. So `TyOkD` checks only these:
a dead block may use a local at a wrong type (`data/f6-cov/dead_illtyped.ll`,
`F6TypingDeadCex`, a refutation of the first statement), and the run never enters it. -/

/-- One breadth-first step: the ids of `S`, then the successors (`termSuccs`) of the blocks they
find (`findBlock`, the first block of an id, as `ocfg_map`) that are not yet in `S`. -/
def reachStep (bs : List (block dtyp)) (S : List block_id) : List block_id :=
  S ++ (S.filterMap (Equiv.Corr.findBlock · bs)).flatMap fun b =>
    (Equiv.Corr.termSuccs b.blk_term.1.2).filter fun l => !S.contains l

/-- `n` steps of `reachStep`. -/
def reachIdsF (bs : List (block dtyp)) : Nat → List block_id → List block_id
  | 0, S => S
  | n + 1, S => reachIdsF bs n (reachStep bs S)

/-- **The block ids reachable from `init`** through `findBlock ∘ termSuccs`. `bs.length + 1` steps
suffice: the list only grows, and once a step adds no id that finds a block not found before (it may
add only dangling targets, which find none), the next step adds nothing and the list is closed. So
every step before the closing one adds an id that finds a new block (`findBlock` returns the first
block per id, so distinct ids find distinct blocks), and there are at most `bs.length` blocks. -/
def reachIds (bs : List (block dtyp)) (init : block_id) : List block_id :=
  reachIdsF bs (bs.length + 1) [init]

/-- **The reachable blocks** of a body: the blocks its reachable ids find. -/
def reachB (c : cfg dtyp) : List (block dtyp) :=
  (reachIds (blks c) (init c)).filterMap (Equiv.Corr.findBlock · (blks c))

/-- The calls of `q` to a global name, in reachable blocks: callee, result type, argument types. -/
def callSites (q : mcfg dtyp) : List (function_id × dtyp × List dtyp) :=
  q.m_definitions.flatMap fun d => (reachB (df_instrs d)).flatMap fun b =>
    b.blk_code.filterMap fun ((_, i), _) => match i with
      | INSTR_Call (t, EXP_Ident (ID_Global g)) args _ _ => some (g, t, args.map fun a => a.1.1)
      | _ => none

/-- **The parameter types of `@main`**, from its own arity: none for `i32 ()`, else `mainArgs`'
`i32`, `ptr` (`mainProtoOk` admits only these two prototypes). -/
def mainParamTys (q : mcfg dtyp) (f : function_id) : List dtyp :=
  match q.m_definitions.find? (fun d => dc_name (df_prototype d) == f) with
  | some d => if (df_args d).isEmpty then [] else [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer]
  | none => []

/-- **The parameter types of `f`**: `@main`'s are `mainParamTys` (from its arity, so that a call of
`i32 ()` `@main` with no argument is typed); another definition's are the argument types at its
first call site in a reachable block (`TyOkD` checks the others agree). -/
def paramTys (q : mcfg dtyp) (f : function_id) : List dtyp :=
  if Equiv.Fragment.isMain f then mainParamTys q f
  else match (callSites q).find? (fun c => c.1 == f) with
    | some (_, _, ts) => ts
    | none => []

/-- **The static type environment of `d`**: its parameters (`paramTys`), its `φ`s and its `IId`
instructions, each with the type it defines, over all blocks (`Corr`'s `defsNodup` is over all
blocks, so each local has one entry). -/
def tyEnv (q : mcfg dtyp) (d : definition dtyp (cfg dtyp)) : List (raw_id × dtyp) :=
  (df_args d).zip (paramTys q (dc_name (df_prototype d))) ++
  (blks (df_instrs d)).flatMap fun b =>
    (b.blk_phis.map fun ((x, Phi _ t _), _) => (x, t)) ++
    b.blk_code.filterMap fun ((id, i), _) => match id, defTyI i with
      | IId x, some t => some (x, t)
      | _, _ => none

/-- The type of `x` in `env`. -/
def envTy (env : List (raw_id × dtyp)) (x : raw_id) : Option dtyp :=
  (env.find? fun e => e.1 == x).map Prod.snd

mutual
/-- **A typed operand agrees with `env`**: a local at its type, a global or `null` at `ptr`, an
aggregate literal at an aggregate type whose field/element types are its elements' types (each
recursively); integer and float literals at any type but `ptr`, boolean literals at a base type
but `ptr` (Vellvm's `true`/`false` is `DVALUE_I 1` at every type, `denote_exp'_true`, so at an
aggregate type it would not fit); `undef`, `poison` and `zeroinitializer` at any type. -/
def opTyOk (env : List (raw_id × dtyp)) : dtyp × exp dtyp → Bool
  | (t, EXP_Ident (ID_Local x)) => match envTy env x with
      | some u => dtEq t u
      | none => false
  | (t, EXP_Ident (ID_Global _)) => dtEq t (DTYPE_Base DTYPE_Pointer)
  | (t, EXP_Null) => dtEq t (DTYPE_Base DTYPE_Pointer)
  | (DTYPE_Base DTYPE_Pointer, EXP_Integer _) | (DTYPE_Base DTYPE_Pointer, EXP_Float _)
  | (DTYPE_Base DTYPE_Pointer, EXP_Bool _) => false
  | (DTYPE_Struct _ _, EXP_Bool _) | (DTYPE_Array _ _ _, EXP_Bool _) => false
  | (DTYPE_Struct _ ts, EXP_Struct fs) | (DTYPE_Struct _ ts, EXP_Packed_struct fs) =>
      dtEqL ts (fs.map Prod.fst) && opTyOkL env fs
  | (DTYPE_Array _ _ u, EXP_Array fs) | (DTYPE_Array _ _ u, EXP_Vector fs)
  | (DTYPE_Array _ _ u, EXP_Cstring fs) => fs.all (fun f => dtEq f.1 u) && opTyOkL env fs
  | (_, EXP_Struct _) | (_, EXP_Packed_struct _) | (_, EXP_Array _) | (_, EXP_Vector _)
  | (_, EXP_Cstring _) => false
  | _ => true
def opTyOkL (env : List (raw_id × dtyp)) : List (dtyp × exp dtyp) → Bool
  | [] => true
  | o :: os => opTyOk env o && opTyOkL env os
end

/-- The typed operands of an operation. -/
def opOperands : exp dtyp → List (dtyp × exp dtyp)
  | OP_IBinop _ t a b | OP_ICmp _ _ t a b | OP_FBinop _ _ t a b | OP_FCmp _ _ t a b => [(t, a), (t, b)]
  | OP_Fneg _ v | OP_Freeze v => [v]
  | OP_Conversion _ t a _ => [(t, a)]
  | OP_GetElementPtr _ _ p is => p :: is
  | OP_ExtractElement v i => [v, i]
  | OP_InsertElement v x i => [v, x, i]
  | OP_ShuffleVector v w m => [v, w, m]
  | OP_ExtractValue v _ => [v]
  | OP_InsertValue v x _ => [v, x]
  | OP_Select _ c x y => [c, x, y]
  | _ => []

/-- The typed operands of an instruction. -/
def instrOperands : instr dtyp → List (dtyp × exp dtyp)
  | INSTR_Op op => opOperands op
  | INSTR_Call _ args _ _ => args.map Prod.fst
  | INSTR_Load _ p _ => [p]
  | INSTR_Store v p _ => [v, p]
  | _ => []

/-- The typed operands of a terminator. -/
def termOperands : terminator dtyp → List (dtyp × exp dtyp)
  | TERM_Ret v | TERM_Br v _ _ | TERM_Switch v _ _ => [v]
  | _ => []

/-- `select`'s arms have one type. -/
def selectOk : instr dtyp → Bool
  | INSTR_Op (OP_Select _ _ x y) => dtEq x.1 y.1
  | _ => true

/-- **The `φ` entries of the reachable edges agree with `env`**: for each block `sb` of `rb` and
each successor `tgt` of its terminator, the entries of the block `tgt` finds whose source is
`sb`'s id. These are the entries `Corr`'s `PhiArgsRel` relates (`JumpRel` uses the same
`findBlock tgt`); a source id alone is not enough, since block ids need not be distinct (a dead
block may reuse a live block's id and add an edge). -/
def phiEdgesOk (env : List (raw_id × dtyp)) (bs rb : List (block dtyp)) : Bool :=
  rb.all fun sb => (Equiv.Corr.termSuccs sb.blk_term.1.2).all fun tgt =>
    match Equiv.Corr.findBlock tgt bs with
    | some tb => tb.blk_phis.all fun ((_, Phi _ t args), _) =>
        args.all fun (src, e) => !(src == sb.blk_id) || opTyOk env (t, e)
    | none => true

/-- **Every typed operand of a reachable block of `d` agrees with `tyEnv q d`**, and `select`'s arms
have one type; `φ` entries edge by edge (`phiEdgesOk`). -/
def defTyOk (q : mcfg dtyp) (d : definition dtyp (cfg dtyp)) : Bool :=
  let env := tyEnv q d
  (reachB (df_instrs d)).all (fun b =>
    b.blk_code.all (fun ((_, i), _) => (instrOperands i).all (opTyOk env) && selectOk i) &&
    (termOperands b.blk_term.1.2).all (opTyOk env)) &&
  phiEdgesOk env (blks (df_instrs d)) (reachB (df_instrs d))

/-- **The calls of `q` agree with its definitions**: a call of a definition `d` passes one argument
per parameter, at `paramTys`, and every `ret` of a reachable block of `d` returns the call's result
type. -/
def callTyOk (q : mcfg dtyp) : Bool :=
  (callSites q).all fun (g, t, ts) =>
    q.m_definitions.all fun d =>
      !(dc_name (df_prototype d) == g) ||
        (ts.length == (df_args d).length && dtEqL ts (paramTys q g) &&
          (reachB (df_instrs d)).all fun b => match b.blk_term.1.2 with
            | TERM_Ret (u, _) => dtEq u t
            | _ => true)

/-- **A live definition**: `@main`, or the callee of a call of `q`. The run enters no other
definition (`VMainEntry`, `CallPin`), so `TyOkD` checks only these: a dead definition's parameters
have no call site to take their types from. -/
def liveD (q : mcfg dtyp) (d : definition dtyp (cfg dtyp)) : Bool :=
  Equiv.Fragment.isMain (dc_name (df_prototype d)) ||
    (callSites q).any fun c => c.1 == dc_name (df_prototype d)

/-- **The static type check** of a lowered program (decided by the kernel on examples). -/
def TyOkD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all (fun d => !liveD q d || defTyOk q d) && callTyOk q

/-! ## The run invariant -/

/-- **The locals `l` fit `env`**: a local with a static type holds a value that fits it. -/
def EnvFits (env : List (raw_id × dtyp)) (l : Vellvm.Semantics.Handlers.Local.local_env) : Prop :=
  ∀ (x : raw_id) (v : dvalue) (t : dtyp), Maps.lookup x l = some v → envTy env x = some t →
    fitsD t v = true

/-- **A frame and its locals fit `q`**: the frame's block map is some definition's, whose static
environment the locals fit. -/
def FrmFits (q : mcfg dtyp) (fr : Equiv.Whole.RunHypF3.VFrm)
    (l : Vellvm.Semantics.Handlers.Local.local_env) : Prop :=
  ∃ d ∈ q.m_definitions, fr.bmap = ocfg_map (blks (df_instrs d)) ∧ EnvFits (tyEnv q d) l

/-- **LocalsFit**: the top frame (locals in `x.st`) and every caller (locals in its call state)
fit `q`. -/
def LocalsFit (q : mcfg dtyp) (x : VPos) : Prop :=
  FrmFits q x.top (locals x.st) ∧ ∀ c ∈ x.callers, FrmFits q c.frm (locals c.st)

/-! ## Statements -/

/-- **`CorrP` types the program**: on F4/F5, LLVM2Lean's `m.check` gives Vellvm's lowered program
`TyOkD`. -/
def tyOk_of_corrP_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true

/-- **`LocalsFit` along the run** of a typed F4/F5 program with `CorrP` (without it, false:
`F6TypingLocalsFitCex.not_localsFit_reach6_noCorr`, a local bound twice). No consumer needs it: the
two statements below follow from `F6TypingProof.frmTyped_reach6_stmt`, its top-frame form; the
same induction derives this one (every frame). -/
def localsFit_reach6_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → LocalsFit (Equiv.Corr.lower p) x

/-- **A stored value has no pointer and no `DVALUE_B` leaf** (clause 2). -/
def store_noPtr_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos) (id : instr_id)
    (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue),
    CorrP p m → (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → Reach6 p F x →
    x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c → EvalTo F (some t) ev x.st v →
    ptrLeaves v = [] ∧ noBV v = true

/-- **The value a `store` at the head of `x` writes has no `DVALUE_B` leaf**: `StoreNoBV p` at one
position. A `DVALUE_B` leaf holding a `BYTE_Pointer` would serialize to pointer bytes that
`ptrLeaves`/`dvAids` do not see (`MemoryBytes.lean:136-140`). Per-position, so that an F6 step can
supply it from its own operand relation (a `ValRel`-related value is `noBV`). -/
def StoreNoBVAt (F : FTab) (x : VPos) : Prop :=
  ∀ (id : instr_id) (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue),
    x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c → EvalTo F (some t) ev x.st v →
    noBV v = true

/-- **Every stored value of `p`'s run has no `DVALUE_B` leaf** (the shared `StoreNoBV`):
at `StoreNoPtr`'s binders, at every `Reach6` position. It is
`StoreNoBVAt` at every reached position (`storeNoBV_iff`). Discharges: `storeNoBV_of_storeNoPtr`
and `storeNoBV_of_frmTyped` (F4/F5, `F6TypingProof`). -/
def StoreNoBV (p : Equiv.Fragment.Prog) : Prop :=
  ∀ (F : FTab) (x : VPos) (id : instr_id) (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue),
    Equiv.Whole.F6.Reach6 p F x → x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c →
    EvalTo F (some t) ev x.st v → F6Typing.noBV v = true

theorem storeNoBV_iff (p : Equiv.Fragment.Prog) :
    StoreNoBV p ↔ ∀ F x, Equiv.Whole.F6.Reach6 p F x → StoreNoBVAt F x :=
  ⟨fun h F x hx id t ev pa anns md c v => h F x id t ev pa anns md c v hx,
    fun h F x id t ev pa anns md c v hx => h F x hx id t ev pa anns md c v⟩

/-- **An address-observing operand is not a pointer** (clause 4, first arm). -/
def addrObs_noPtr_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos)
    (o : dtyp × exp dtyp) (v : dvalue),
    CorrP p m → (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → Reach6 p F x →
    o ∈ headAddrObs x → EvalTo F (some o.1) o.2 x.st v → ptrOf v = none

/-- **A non-`ptr` load of a byte of a pointer into an `unnamed_addr` symbol** at the head of `x`:
the second arm of `BadUnnamedObs` (`badUnnamedObs_iff`). -/
def BadUnnamedLoad (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  ∃ (t : dtyp) (k : N) (du : dtyp) (e : exp dtyp) (v : dvalue) (a : Z) (j : Nat) (mb : dvalue_bv 8)
      (aid' : Option N) (pp : ptr) (idx : N) (c : Z) (aid : N),
    Equiv.Whole.RunHypF3.headAccess x = some (t, k, du, e) ∧ (∃ id anns md cc, x.top.code =
      ((IId id, INSTR_Load t (du, e) anns), md) :: cc) ∧ t ≠ DTYPE_Base DTYPE_Pointer ∧
    EvalTo F (some du) e x.st v ∧ (∃ b, v = DVALUE_Base (DVALUE_Pointer b) ∧ b.1 = a) ∧
    j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∧
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (a.toInt + j)) = some (mb, aid') ∧
    mb = BYTE_Pointer pp idx ∧ ptrOf (DVALUE_Base (DVALUE_Pointer pp)) = some (c, aid) ∧
    UnnamedAid q x.st aid

/-- `BadUnnamedObs` is an observing operand at an `unnamed_addr` pointer, `BadUnnamedLoad` or
`BadUnnamedPuts`. -/
theorem badUnnamedObs_iff (q : mcfg dtyp) (F : FTab) (x : VPos) :
    BadUnnamedObs q F x ↔
      (∃ (o : dtyp × exp dtyp) (v : dvalue) (c : Z) (aid : N), o ∈ headAddrObs x ∧
        EvalTo F (some o.1) o.2 x.st v ∧ ptrOf v = some (c, aid) ∧ UnnamedAid q x.st aid) ∨
      BadUnnamedLoad q F x ∨ BadUnnamedPuts q F x :=
  Iff.rfl

/-- **No load or `puts` read observes an `unnamed_addr` pointer's bytes** (clause 4, second and
third arms: `BadUnnamedLoad`, a non-`ptr` load, and `BadUnnamedPuts`, `puts`'s C-string read).
Its consumers (`F6CoverTyped`, `F6MemTyping.unnamedLoad_of_store_noPtr`) refer to it. The statement
in `F6MemTyping` follows from
`PtrBytesAvoid` (no Vellvm `BYTE_Pointer` byte points into an `UnnamedAid`), which
`store_noPtr_stmt` keeps along `store`s; both arms end in such a byte. -/
def unnamedLoad_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos),
    CorrP p m → (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → Reach6 p F x →
    ¬ (BadUnnamedLoad (Equiv.Corr.lower p) F x ∨ BadUnnamedPuts (Equiv.Corr.lower p) F x)

end Equiv.Whole.F6Typing
