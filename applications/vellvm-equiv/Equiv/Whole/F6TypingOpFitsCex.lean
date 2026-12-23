import Equiv.Whole.F6TypingOpFits

/-!
# `opResult_fits_stmt` needs `opEltOk`'s `shufflevector` arm

`opEltOk` (`F6TypingLocalsFit.lean`) asks, at `shufflevector`, that the second vector have the
first's type (`Corr`'s `ExpInstRel.shuffleVector` relates only that case). Rule 6 for
that arm, on the counterexample:

* **Counterexample** `not_opResultFitsNoShuf`: without the arm (`opEltOkNoShuf`), the statement
  (`OpResultFitsNoShufStmt`) is false. The operation is
  `shufflevector <2 x i32> %a, [2 x {i32}] [{i32} {1}, {i32} {2}], <1 x i32> <i32 2>`.
  `opOkD5`, `tyD5` and `opTyOk` accept a vector literal at any array type, and Vellvm's
  `shuffle_vector` reads both operands' elements without looking at the second's type. So lane 2
  of the result is the struct `{i32 1}`, and `fitsD <1 x i32>` of it is false. The second operand
  is a vector literal of struct literals (`EXP_Vector [({i32}, EXP_Struct [(i32, 1)]), ...]`): the
  statement's `opTyOk` asks an aggregate operand at a struct type to be a struct literal.
* **Instance** `opResult_fits_shuf_instance`: the same operation with the second vector at
  `<2 x i32>` (`<i32 1, i32 2>`) satisfies every premise, including `opEltOk`. `opResult_fits` gives
  `fitsD`, and the value Vellvm computes (`opVal2`) is `<i32 1>`, which fits.

Both use one state: empty globals, `%a = <i32 1, i32 2>`, and `env = [(%a, <2 x i32>)]`.
-/

namespace Equiv.Whole.F6TypingOpFitsCex

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf)
open Equiv.Whole.RelF4 (KeepS GlobPtrs vrun_bind_ret vrun_ret_ret vrun_eou_ret vrun_lread_ret
  vrun_gread_ret)
open Equiv.Whole.F6 Equiv.Whole.F6Typing

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The statement without the `shufflevector` arm -/

/-- **`opEltOk` without its `shufflevector` arm** (its earlier text): `insertvalue`'s
element at the type of its path, `insertelement`'s at the vector's element type. -/
def opEltOkNoShuf : exp dtyp → Prop
  | OP_InsertValue (dt, _) (det, _) idxs => pathTy dt idxs = some det
  | OP_InsertElement (dt, _) (dte, _) _ => vecElt dt = some dte
  | _ => True

/-- **`opResult_fits_stmt` with `opEltOkNoShuf` for `opEltOk`**: the text that
`not_opResultFitsNoShuf` refutes. -/
def OpResultFitsNoShufStmt : Prop :=
  ∀ (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos), GlobPtrs q x →
    ∀ (env : List (raw_id × dtyp)), EnvFits env (Equiv.Sim.VInstr.locals x.st) →
    ∀ (op : exp dtyp) (t : dtyp) (s1 : FusedS) (v : dvalue),
      Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD q) op = true →
      (∀ o ∈ opOperands op, opTyOk env o = true) →
      selectOk (INSTR_Op op) = true →
      opEltOkNoShuf op →
      opTy op = some t →
      TauTo (VRun ctx (denote_exp' none op) x.st) (Ret (s1, v)) →
      fitsD t v = true

/-! ## The setup -/

/-- `i32`. -/
def i32 : dtyp := DTYPE_Base (DTYPE_I 32)
/-- `<2 x i32>`. -/
def v2 : dtyp := DTYPE_Array true 2 i32
/-- `<1 x i32>`. -/
def v1 : dtyp := DTYPE_Array true 1 i32
/-- `{i32}`. -/
def s1T : dtyp := DTYPE_Struct false [i32]
/-- `[2 x {i32}]`. -/
def a2s : dtyp := DTYPE_Array false 2 s1T

/-- The literal `1`. -/
def lit1 : exp dtyp := EXP_Integer (.IntDecimal (.Pos (.D1 .Nil)))
/-- The literal `2`. -/
def lit2 : exp dtyp := EXP_Integer (.IntDecimal (.Pos (.D2 .Nil)))

/-- `%a`. -/
def aId : raw_id := Name (string.ofString "a")
/-- `%a`'s value, `<i32 1, i32 2>`. -/
def aVal : dvalue := DVALUE_Array true
  [DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1)),
    DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 2))]
/-- The locals: `%a` only. -/
def locs : Vellvm.Semantics.Handlers.Local.local_env := Maps.add aId aVal Maps.empty
/-- The static environment: `%a : <2 x i32>`. -/
def env : List (raw_id × dtyp) := [(aId, v2)]

/-- Vellvm's state: the initial memory, one frame holding `locs`, no globals. -/
def st0 : FusedS :=
  (initial_state, ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame locs none none, []), Maps.empty))

/-- A position with state `st0` (its frame is not used). -/
def x0 : VPos :=
  ⟨⟨Maps.empty, none, aId, [], ((IVoid 0, TERM_Ret_void), [])⟩, [], st0, fun _ => none⟩

/-- `x0`'s globals are empty, so `GlobPtrs` holds for a module without globals. -/
theorem globPtrs_x0 : GlobPtrs (default : mcfg dtyp) x0 := fun _ h => by cases h

/-- `locs` fits `env`. -/
theorem envFits_x0 : EnvFits env (Equiv.Sim.VInstr.locals x0.st) := by
  intro y v t hl he
  by_cases hy : y = aId
  · subst hy
    have hv : v = aVal := by
      have : Maps.lookup aId locs = some aVal := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
      exact Option.some.inj (hl.symm.trans this)
    have ht : t = v2 := by
      have : envTy env aId = some v2 := by decide +kernel
      exact Option.some.inj (he.symm.trans this)
    subst hv ht; decide +kernel
  · have : envTy env y = none := by
      simp only [envTy, env, List.find?, Option.map_eq_none_iff]
      split
      · rename_i h; exact absurd (beq_iff_eq.1 h).symm hy
      · rfl
    rw [this] at he; cases he

/-- **An operation whose `opVal2` is a value runs to it**, from `x0`'s state. -/
theorem run_of_opVal2 (ctx : CallE ~> CFGtop) (op : exp dtyp) (v : dvalue)
    (h : Equiv.Sim.InstrF2.opVal2 locs op = some (raise_ret v)) :
    TauTo (VRun ctx (denote_exp' none op) x0.st) (Ret (x0.st, v)) := by
  have hr := Equiv.Sim.InstrF2.VRun_op2 (VRunner ctx dvalue) op Ret x0.st _ h
  simp only [VRunner, bind_ret_r] at hr
  refine hr.trans (.of_eq ?_)
  rw [show (EOU_to_itree (raise_ret v) : CFGtop dvalue) = Ret v from rfl, VRun_ret]

/-! ## Mutation: the second vector at `[2 x {i32}]` -/

/-- Operation:
`shufflevector <2 x i32> %a, [2 x {i32}] [{1}, {2}], <1 x i32> <i32 2>`. -/
def shufBad : exp dtyp :=
  OP_ShuffleVector (v2, EXP_Ident (ID_Local aId))
    (a2s, EXP_Vector [(s1T, EXP_Struct [(i32, lit1)]), (s1T, EXP_Struct [(i32, lit2)])])
    (v1, EXP_Vector [(i32, lit2)])

/-- `opVal2`'s value of `shufBad` does not fit `<1 x i32>` (as a `Bool` the kernel evaluates). -/
def badChk : Bool :=
  match Equiv.Sim.InstrF2.opVal2 locs shufBad with
  | some (raise_ret v) => !fitsD v1 v
  | _ => false

theorem badChk_true : badChk = true := by decide +kernel

theorem shufBad_val : ∃ v, Equiv.Sim.InstrF2.opVal2 locs shufBad = some (raise_ret v) ∧
    fitsD v1 v = false := by
  have h := badChk_true
  unfold badChk at h
  split at h
  · rename_i v hv; exact ⟨v, hv, by simpa using h⟩
  · cases h

/-- **`opResult_fits_stmt` without `opEltOk`'s `shufflevector` arm is false**: `shufBad` at `x0`
meets every premise (`opEltOkNoShuf` is `True` at `shufflevector`), and its value has a struct
lane, which does not fit `<1 x i32>`. -/
theorem not_opResultFitsNoShuf : ¬ OpResultFitsNoShufStmt := fun h => by
  obtain ⟨v, hv, hfit⟩ := shufBad_val
  have hF : Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD (default : mcfg dtyp)) shufBad = true := by
    decide +kernel
  have hO : (opOperands shufBad).all (opTyOk env) = true := by decide +kernel
  have ht : opTy shufBad = some v1 := by decide +kernel
  have := h (mcfg_ctx default) default x0 globPtrs_x0 env envFits_x0 shufBad v1
    x0.st v hF (fun o ho => List.all_eq_true.1 hO o ho) rfl trivial ht
    (run_of_opVal2 _ _ _ hv)
  rw [hfit] at this; cases this

/-! ## Instance: the second vector at `<2 x i32>` -/

/-- The fixed operation: `shufflevector <2 x i32> %a, <2 x i32> <i32 1, i32 2>,
<1 x i32> <i32 2>`. -/
def shufGood : exp dtyp :=
  OP_ShuffleVector (v2, EXP_Ident (ID_Local aId)) (v2, EXP_Vector [(i32, lit1), (i32, lit2)])
    (v1, EXP_Vector [(i32, lit2)])

/-- `opVal2`'s value of `shufGood` fits `<1 x i32>` (as a `Bool` the kernel evaluates). -/
def goodChk : Bool :=
  match Equiv.Sim.InstrF2.opVal2 locs shufGood with
  | some (raise_ret v) => fitsD v1 v
  | _ => false

theorem goodChk_true : goodChk = true := by decide +kernel

/-- **Instance** of `opResult_fits_stmt` at `shufflevector`: `shufGood` at `x0` meets every premise,
including `opEltOk` (both vectors at `<2 x i32>`), and runs to a value, which fits `<1 x i32>`
(by `opResult_fits`, and by evaluation). -/
theorem opResult_fits_shuf_instance :
    ∃ v, opEltOk shufGood ∧ opTy shufGood = some v1 ∧
      TauTo (VRun (mcfg_ctx default) (denote_exp' none shufGood) x0.st)
        (Ret (x0.st, v)) ∧ fitsD v1 v = true := by
  have h := goodChk_true
  unfold goodChk at h
  split at h
  · rename_i v hv
    have hF : Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD (default : mcfg dtyp)) shufGood = true := by
      decide +kernel
    have hO : (opOperands shufGood).all (opTyOk env) = true := by decide +kernel
    have ht : opTy shufGood = some v1 := by decide +kernel
    have hrun := run_of_opVal2 (mcfg_ctx default) _ _ hv
    refine ⟨v, rfl, ht, hrun, ?_⟩
    exact opResult_fits _ default x0 globPtrs_x0 env envFits_x0 shufGood v1 x0.st v hF
      (fun o ho => List.all_eq_true.1 hO o ho) rfl rfl ht hrun
  · cases h

end Equiv.Whole.F6TypingOpFitsCex
