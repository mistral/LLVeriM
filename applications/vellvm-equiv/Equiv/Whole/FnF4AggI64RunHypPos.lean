import Equiv.Whole.FnF4AggI64Examples
import Equiv.Whole.FnF4AggVecExamples

/-!
# Positions of `@h0(i64 7)` in F4ca-14

Code facts and the reachable positions of the memory-using callee `@h0` of
`data/fn-call/fn_call_agg14.ll`, used by `FnF4AggI64RunHyp.runHyp_h0_7`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypPos

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples
open ITree Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000
set_option autoImplicit false

noncomputable def h0Df : definition dtyp (cfg dtyp) := i64V.m_definitions[0]!
noncomputable def h0B0 : block dtyp := (blks (df_instrs h0Df))[0]!
theorem fdefs : i64V.m_definitions = [h0Df, i64V.m_definitions[1]!] := rfl

theorem h0_unique (d : definition dtyp (cfg dtyp)) (hd : d ∈ (Equiv.Corr.lower i64P).m_definitions)
    (hn : dc_name (df_prototype d) = Name (string.ofString "h0")) : d = h0Df := by
  rw [lower_i64, fdefs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rfl
  · exact absurd hn (by decide +kernel)

theorem h0_find : RM.find (init (df_instrs h0Df)) (ocfg_map (blks (df_instrs h0Df))) = some h0B0 := rfl

theorem h0_len : h0B0.blk_code.length = 18 := rfl

/-! ## The code of `@h0` -/

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
abbrev v1i64 : dtyp := DTYPE_Array true 1 i64
abbrev dec (d : Decimal.uint) : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos d))
abbrev al (d : Decimal.uint) : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos d))
abbrev gepIB : gep_flags := { gep_inbounds := true, gep_nusw := false, gep_nuw := false }

abbrev iP1 : instr dtyp := INSTR_Alloca v1i64 [al Decimal.Nil.D8.D2.D1]
abbrev iSt1 : instr dtyp := INSTR_Store (v1i64, EXP_Vector [(i64, dec Decimal.Nil.D3.D1)]) (ptrT, EXP_Ident (ID_Local (Name (string% "p1"))))
  [al Decimal.Nil.D8]
abbrev iV2 : instr dtyp := INSTR_Load v1i64 (ptrT, EXP_Ident (ID_Local (Name (string% "p1")))) [al Decimal.Nil.D8]
abbrev iP4 : instr dtyp := INSTR_Alloca i8 [al Decimal.Nil.D6.D1]
abbrev iSt4 : instr dtyp := INSTR_Store (i8, dec Decimal.Nil.D4.D1) (ptrT, EXP_Ident (ID_Local (Name (string% "p4")))) [al Decimal.Nil.D1]
abbrev iV5 : instr dtyp := INSTR_Load i8 (ptrT, EXP_Ident (ID_Local (Name (string% "p4")))) [al Decimal.Nil.D1]
abbrev iH6 : instr dtyp := INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "malloc")))) [((i64, dec Decimal.Nil.D8), [])] [] []
abbrev iCpy : instr dtyp := INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "llvm.memcpy.p0.p0.i64"))))
  [((ptrT, EXP_Ident (ID_Local (Name (string% "h6")))), []), ((ptrT, EXP_Ident (ID_Global (Name (string% "g1")))), []), ((i64, dec Decimal.Nil.D8), []),
   ((DTYPE_Base (DTYPE_I 1), EXP_Bool false), [])] [] []
abbrev iQ7 : instr dtyp := INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local (Name (string% "h6")))) [(i64, dec Decimal.Nil.D2)])
abbrev iSt7 : instr dtyp := INSTR_Store (i8, dec Decimal.Nil.D4.D4) (ptrT, EXP_Ident (ID_Local (Name (string% "q7")))) [al Decimal.Nil.D1]
abbrev iQ8 : instr dtyp := INSTR_Op (OP_GetElementPtr gepIB i8 (ptrT, EXP_Ident (ID_Local (Name (string% "h6")))) [(i64, dec Decimal.Nil.D6)])
abbrev iV9 : instr dtyp := INSTR_Load i8 (ptrT, EXP_Ident (ID_Local (Name (string% "q8")))) [al Decimal.Nil.D1]
abbrev iFree : instr dtyp := INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "free"))))
  [((ptrT, EXP_Ident (ID_Local (Name (string% "h6")))), [])] [] []

set_option maxRecDepth 100000 in
/-- The code of `@h0`: fourteen memory or call instructions, then four quiet ones and `ret`. -/
theorem h0_code : ∃ m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 i15 i16 i17 i18,
    h0B0.blk_code = [((IId (Name (string% "p1")), iP1), m1), ((IVoid 0, iSt1), m2), ((IId (Name (string% "v2")), iV2), m3),
      ((IId (Name (string% "v3")), INSTR_Op (OP_IBinop (ibinop.Mul false false) i64 (EXP_Ident (ID_Local (Name (string% "a0")))) (EXP_Ident (ID_Local (Name (string% "a0")))))), m4),
      ((IId (Name (string% "p4")), iP4), m5), ((IVoid 1, iSt4), m6), ((IId (Name (string% "v5")), iV5), m7),
      ((IId (Name (string% "h6")), iH6), m8), ((IVoid 2, iCpy), m9), ((IId (Name (string% "q7")), iQ7), m10),
      ((IVoid 3, iSt7), m11), ((IId (Name (string% "q8")), iQ8), m12), ((IId (Name (string% "v9")), iV9), m13),
      ((IVoid 4, iFree), m14), i15, i16, i17, i18] ∧
    metadata_range m8 = none ∧ metadata_range m9 = none ∧ metadata_range m14 = none ∧
    (∃ iid dt op mdT, h0B0.blk_term = ((iid, TERM_Ret (dt, op)), mdT)) ∧ df_args h0Df = [Name (string% "a0")] ∧
    (∀ i ∈ [i15, i16, i17, i18], isCall i = false ∧ GlueF4.libIntr? i = none) := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ⟨_, _, _, _, rfl⟩, rfl, ?_⟩ <;>
    decide +kernel

end Equiv.Whole.FnF4AggI64RunHypPos
