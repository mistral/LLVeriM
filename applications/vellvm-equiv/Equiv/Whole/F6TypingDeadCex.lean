import Equiv.Whole.F6TypingExamples

/-!
# `dead_illtyped.ll` is `CorrP`-related

`Corr` relates only the blocks that LLVM2Lean's elaborator keeps: it drops the unreachable ones
(`Elab.Cfg`; `Corr/Defs.lean`, "Blocks by label"), and `m.check` never sees them.
`data/f6-cov/dead_illtyped.ll` (not valid LLVM) has an unreachable block `%dead` that adds the `ptr`
local `%p` at `i64`. Its `@main` is related (`corrP_dead`) to the module of the same `@main` without
`%dead`, and it is in F4 and F5 (`F6TypingExamples.inF4_dead`/`inF5_dead`).

Against the first `TyOkD`, which checked every block, this program refuted `tyOk_of_corrP_stmt`.
That refutation is kept as a theorem: `OldTyOk` is a verbatim copy of `F6Typing`'s checker (only
`F6Typing.`-qualified references to the unchanged helpers `dtEq`, `dtEqL`, `opTy`, `defTyI`),
`TyOkAllBlocksStmt` is `tyOk_of_corrP_stmt` over it, and `not_tyOk_of_corrP_allBlocks` refutes it on
this program. `TyOkD` checks only the reachable blocks (`reachB`), and `F6TypingExamples.tyOk_dead`
decides it true here.
-/

namespace Equiv.Whole.F6TypingDeadCex
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Whole.F6TypingExamples (deadP lower_dead)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG

ll_def deadM "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %p = alloca i64, align 8
  ret i32 0
}
"

theorem corrP_dead : CorrP deadP deadM :=
  ⟨lower_dead ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

/-! ## The first `TyOkD` (over every block) -/

namespace OldTyOk

/-- The calls of `q` to a global name: callee, result type, argument types. -/
def callSites (q : mcfg dtyp) : List (function_id × dtyp × List dtyp) :=
  q.m_definitions.flatMap fun d => (blks (df_instrs d)).flatMap fun b =>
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
first call site (`TyOkD` checks the others agree). -/
def paramTys (q : mcfg dtyp) (f : function_id) : List dtyp :=
  if Equiv.Fragment.isMain f then mainParamTys q f
  else match (callSites q).find? (fun c => c.1 == f) with
    | some (_, _, ts) => ts
    | none => []

/-- **The static type environment of `d`**: its parameters (`paramTys`), its `φ`s and its `IId`
instructions, each with the type it defines. -/
def tyEnv (q : mcfg dtyp) (d : definition dtyp (cfg dtyp)) : List (raw_id × dtyp) :=
  (df_args d).zip (paramTys q (dc_name (df_prototype d))) ++
  (blks (df_instrs d)).flatMap fun b =>
    (b.blk_phis.map fun ((x, Phi _ t _), _) => (x, t)) ++
    b.blk_code.filterMap fun ((id, i), _) => match id, F6Typing.defTyI i with
      | IId x, some t => some (x, t)
      | _, _ => none

/-- The type of `x` in `env`. -/
def envTy (env : List (raw_id × dtyp)) (x : raw_id) : Option dtyp :=
  (env.find? fun e => e.1 == x).map Prod.snd

mutual
/-- **A typed operand agrees with `env`**: a local at its type, a global or `null` at `ptr`, an
aggregate literal at an aggregate type whose field/element types are its elements' types (each
recursively); integer, float and boolean literals at any type but `ptr`; `undef`, `poison` and
`zeroinitializer` at any type. -/
def opTyOk (env : List (raw_id × dtyp)) : dtyp × exp dtyp → Bool
  | (t, EXP_Ident (ID_Local x)) => match envTy env x with
      | some u => F6Typing.dtEq t u
      | none => false
  | (t, EXP_Ident (ID_Global _)) => F6Typing.dtEq t (DTYPE_Base DTYPE_Pointer)
  | (t, EXP_Null) => F6Typing.dtEq t (DTYPE_Base DTYPE_Pointer)
  | (DTYPE_Base DTYPE_Pointer, EXP_Integer _) | (DTYPE_Base DTYPE_Pointer, EXP_Float _)
  | (DTYPE_Base DTYPE_Pointer, EXP_Bool _) => false
  | (DTYPE_Struct _ ts, EXP_Struct fs) | (DTYPE_Struct _ ts, EXP_Packed_struct fs) =>
      F6Typing.dtEqL ts (fs.map Prod.fst) && opTyOkL env fs
  | (DTYPE_Array _ _ u, EXP_Array fs) | (DTYPE_Array _ _ u, EXP_Vector fs)
  | (DTYPE_Array _ _ u, EXP_Cstring fs) => fs.all (fun f => F6Typing.dtEq f.1 u) && opTyOkL env fs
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
  | INSTR_Op (OP_Select _ _ x y) => F6Typing.dtEq x.1 y.1
  | _ => true

/-- **Every typed operand of `d` agrees with `tyEnv q d`**, and `select`'s arms have one type. -/
def defTyOk (q : mcfg dtyp) (d : definition dtyp (cfg dtyp)) : Bool :=
  let env := tyEnv q d
  (blks (df_instrs d)).all fun b =>
    b.blk_phis.all (fun ((_, Phi _ t args), _) => args.all fun (_, e) => opTyOk env (t, e)) &&
    b.blk_code.all (fun ((_, i), _) => (instrOperands i).all (opTyOk env) && selectOk i) &&
    (termOperands b.blk_term.1.2).all (opTyOk env)

/-- **The calls of `q` agree with its definitions**: a call of a definition `d` passes one argument
per parameter, at `paramTys`, and every `ret` of `d` returns the call's result type. -/
def callTyOk (q : mcfg dtyp) : Bool :=
  (callSites q).all fun (g, t, ts) =>
    q.m_definitions.all fun d =>
      !(dc_name (df_prototype d) == g) ||
        (ts.length == (df_args d).length && F6Typing.dtEqL ts (paramTys q g) &&
          (blks (df_instrs d)).all fun b => match b.blk_term.1.2 with
            | TERM_Ret (u, _) => F6Typing.dtEq u t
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


end OldTyOk

/-- **`tyOk_of_corrP_stmt` with the first `TyOkD`** (every block checked, its first version). -/
def TyOkAllBlocksStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → OldTyOk.TyOkD (Equiv.Corr.lower p) = true

set_option maxRecDepth 100000 in
/-- The first `TyOkD` rejects `dead_illtyped.ll`: its unreachable `%dead` uses `ptr` `%p` at `i64`. -/
theorem not_oldTyOk_dead : OldTyOk.TyOkD (lower deadP) = false := by
  rw [lower_dead]; decide +kernel

/-- **The first statement was false**: `dead_illtyped.ll` is `CorrP` and in F4, and the first `TyOkD`
rejects it. This is why `TyOkD` checks only reachable blocks. -/
theorem not_tyOk_of_corrP_allBlocks : ¬ TyOkAllBlocksStmt := fun h => by
  have := h deadP deadM corrP_dead (.inl Equiv.Whole.F6TypingExamples.inF4_dead)
  rw [not_oldTyOk_dead] at this; exact Bool.false_ne_true this

end Equiv.Whole.F6TypingDeadCex
