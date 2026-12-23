import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0044

`differences/D-0044.ll` (a): `malloc(8)`, `free`, then `load {}` through the freed pointer.
A `load`/`store` in Vellvm reads or writes byte by byte over `get_consecutive_ptrs p
(store_size_dtyp t)`, which is empty for a zero-size type, so no byte and no block is checked and
each program returns `i32 0`, as its `.vellvm-i.json` records. `D0044` is `differences/D-0044.ll` (from
`vellvm -print-ast`, with its source positions), translated mechanically from Rocq term
syntax. The proof is symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`): no kernel
evaluation of the tree.

The entry's other programs, beside it in `differences/` (`.v.ast` and `.vellvm-i.json`
beside each), are proved the same way below: (b) `D-0044-b.ll`, (c) `D-0044-c.ll`, (d)
`D-0044-d.ll` and the control `D-0044-ctl.ll`, all `i32 0`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0044
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `memory_bytes_to_dvalue` at an array and at a struct type: its generated equations (well-founded,
as `Equiv.Sim.memory_bytes_to_dvalue_base_eq`), for the zero-size `[0 x i32]` and `{}` loads. -/
abbrev memory_bytes_to_dvalue_array_eq := @Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.eq_2
abbrev memory_bytes_to_dvalue_struct_eq := @Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue.eq_3

/-- `default_dvalue_of_dtyp`'s generated equations (well-founded, like `memory_bytes_to_dvalue`), for the
`zeroinitializer` operands of the zero-size stores. -/
abbrev default_dvalue_of_dtyp_base_eq := @Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp.eq_1
abbrev default_dvalue_of_dtyp_struct_eq := @Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp.eq_2
abbrev default_dvalue_of_dtyp_array_eq := @Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp.eq_3

/-- `differences/D-0044.ll`. -/
def D0044 : ll_toplevel_entities :=
 [(TLE_Declaration (mk_declaration (Name (string.ofString "malloc")) (TYPE_Function ((TYPE_Pointer none))
        [(TYPE_I 64)] false) ([], [[]]) [] [])),(TLE_Declaration (mk_declaration (Name (string.ofString "free")) (TYPE_Function (TYPE_Void)
        [(TYPE_Pointer none)] false) ([], [[]]) [] [])),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "malloc"))))) [(((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044.ll") (5) (6) (5) (30)))]), (((IVoid (0)), (INSTR_Call (TYPE_Void, (EXP_Ident (ID_Global (Name (string.ofString "free"))))) [(((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))), [])] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044.ll") (5) (30) (6) (25)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_Struct []) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044.ll") (7) (7) (7) (22)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044.ll") (8) (2) (8) (11)))]) none), [])))]

open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0044 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [],
      m_declarations :=
        [{ dc_name := Name (string.ofString "malloc"), dc_type := DTYPE_Base DTYPE_Pointer,
            dc_param_attrs := ([], [[]]), dc_attrs := [], dc_annotations := [] },
          { dc_name := Name (string.ofString "free"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], [[]]),
            dc_attrs := [], dc_annotations := [] }],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
                                [((DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))),
                                    [])]
                                [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044.ll", start_line := 5,
                                  start_col := 6, end_line := 5, end_col := 30 }]),
                          ((IVoid 0,
                              INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string.ofString "free"))))
                                [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))), [])] []
                                []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044.ll", start_line := 5,
                                  start_col := 30, end_line := 6, end_col := 25 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load
                                (DTYPE_Struct false (Vellvm.Utils.ListUtil.map_In [] fun t x => typ_to_dtyp [] t))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044.ll", start_line := 7,
                                  start_col := 7, end_line := 7, end_col := 22 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0044.ll", start_line := 8,
                                start_col := 2, end_line := 8, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0044, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0044, Vellvm side**: (a) a zero-size `load {}` through a freed `malloc` pointer accesses no byte, so `main` returns `i32 0` (argv `["todo"]`, as `vellvm -i`). -/
theorem obs_D0044 : ObsV (interpreter [string.ofString "todo"] D0044) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0044, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `differences/D-0044-b.ll`. -/
def D0044_b : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-b.ll") (3) (7) (3) (26)))]), (((IId (Name (string.ofString "q"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D8 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-b.ll") (4) (7) (4) (38)))]), (((IVoid (0)), (INSTR_Store ((TYPE_Array (0) ((TYPE_I 32))), EXP_Zero_initializer) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-b.ll") (5) (2) (5) (41)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-b.ll") (6) (2) (6) (11)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0044_b : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_b)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "a")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-b.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 26 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-b.ll", start_line := 4,
                                  start_col := 7, end_line := 4, end_col := 38 }]),
                          ((IVoid 0,
                              INSTR_Store (DTYPE_Array false 0 (DTYPE_Base (DTYPE_I 32)), EXP_Zero_initializer)
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-b.ll", start_line := 5,
                                  start_col := 2, end_line := 5, end_col := 41 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0044-b.ll", start_line := 6,
                                start_col := 2, end_line := 6, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0044_b, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0044-b, Vellvm side**: (b) a zero-size `store [0 x i32]` at an `alloca i32` + 8 writes no byte; `i32 0`. -/
theorem obs_D0044_b : ObsV (interpreter [string.ofString "todo"] D0044_b) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0044_b, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `differences/D-0044-c.v.ast`. -/
def D0044_c : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "f")) (TYPE_Function ((TYPE_Pointer none))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-c.ll") (3) (7) (3) (26)))])] (((IVoid (0)), (TERM_Ret ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-c.ll") (4) (2) (4) (12)))]) none), []))),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "p"))), (INSTR_Call ((TYPE_Pointer none), (EXP_Ident (ID_Global (Name (string.ofString "f"))))) [] [] [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-c.ll") (8) (6) (8) (20)))]), (((IVoid (0)), (INSTR_Store ((TYPE_Struct []), EXP_Zero_initializer) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "p"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-c.ll") (9) (2) (9) (34)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-c.ll") (10) (2) (10) (11)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0044_c : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_c)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "f"), dc_type := DTYPE_Base DTYPE_Pointer, dc_param_attrs := ([], []),
                dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "a")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-c.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 26 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a"))))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0044-c.ll", start_line := 4,
                                start_col := 2, end_line := 4, end_col := 12 }]),
                      blk_comments := none }],
                args := [] } },
          {
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")),
                              INSTR_Call (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global (Name (string.ofString "f"))))
                                [] [] []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-c.ll", start_line := 8,
                                  start_col := 6, end_line := 8, end_col := 20 }]),
                          ((IVoid 0,
                              INSTR_Store
                                (DTYPE_Struct false (Vellvm.Utils.ListUtil.map_In [] fun t x => typ_to_dtyp [] t),
                                  EXP_Zero_initializer)
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "p")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-c.ll", start_line := 9,
                                  start_col := 2, end_line := 9, end_col := 34 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0044-c.ll", start_line := 10,
                                start_col := 2, end_line := 10, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0044_c, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0044-c, Vellvm side**: (c) a zero-size `store {}` through a returned callee's `alloca` writes no byte; `i32 0`. -/
theorem obs_D0044_c : ObsV (interpreter [string.ofString "todo"] D0044_c) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0044_c, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `differences/D-0044-d.v.ast`. -/
def D0044_d : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_Struct []) ((TYPE_Pointer none), EXP_Null) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-d.ll") (3) (7) (3) (24)))]), (((IVoid (0)), (INSTR_Store ((TYPE_Array (0) ((TYPE_I 32))), EXP_Zero_initializer) ((TYPE_Pointer none), EXP_Null) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-d.ll") (4) (2) (4) (43)))])] (((IVoid (1)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-d.ll") (5) (2) (5) (11)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0044_d : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_d)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "v")),
                              INSTR_Load
                                (DTYPE_Struct false (Vellvm.Utils.ListUtil.map_In [] fun t x => typ_to_dtyp [] t))
                                (DTYPE_Base DTYPE_Pointer, EXP_Null) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-d.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 24 }]),
                          ((IVoid 0,
                              INSTR_Store (DTYPE_Array false 0 (DTYPE_Base (DTYPE_I 32)), EXP_Zero_initializer)
                                (DTYPE_Base DTYPE_Pointer, EXP_Null) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-d.ll", start_line := 4,
                                  start_col := 2, end_line := 4, end_col := 43 }])],
                      blk_term :=
                        ((IVoid 1,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0044-d.ll", start_line := 5,
                                start_col := 2, end_line := 5, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0044_d, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0044-d, Vellvm side**: (d) a zero-size `load {}` and `store [0 x i32]` through `null` access no byte; `i32 0`. -/
theorem obs_D0044_d : ObsV (interpreter [string.ofString "todo"] D0044_d) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0044_d, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

/-- `differences/D-0044-ctl.ll`. -/
def D0044_ctl : ll_toplevel_entities :=
 [(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Name (string.ofString "entry")) [] [(((IId (Name (string.ofString "a"))), (INSTR_Alloca (TYPE_I 32) [ANN_align (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (3) (7) (3) (26)))]), (((IVoid (0)), (INSTR_Store ((TYPE_Array (0) ((TYPE_I 32))), EXP_Zero_initializer) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (4) (2) (4) (41)))]), (((IId (Name (string.ofString "v"))), (INSTR_Load (TYPE_Struct []) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (5) (7) (5) (22)))]), (((IId (Name (string.ofString "q"))), (INSTR_Op (OP_GetElementPtr (mk_gep_flags false false false) (TYPE_I 8) (((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "a")))))) [((TYPE_I 64), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D4 Decimal.uint.Nil)))))]))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (6) (7) (6) (38)))]), (((IVoid (1)), (INSTR_Store ((TYPE_Struct []), EXP_Zero_initializer) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (7) (2) (7) (34)))]), (((IId (Name (string.ofString "w"))), (INSTR_Load (TYPE_Array (0) ((TYPE_I 32))) ((TYPE_Pointer none), (EXP_Ident (ID_Local (Name (string.ofString "q"))))) [])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (8) (7) (8) (29)))])] (((IVoid (2)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0044-ctl.ll") (9) (2) (9) (11)))]) none), [])))]

set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0044_ctl : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_ctl)) =
    { m_name := none, m_target := none, m_datalayout := none, m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Name (string.ofString "entry"),
                blks :=
                  [{ blk_id := Name (string.ofString "entry"), blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "a")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 3,
                                  start_col := 7, end_line := 3, end_col := 26 }]),
                          ((IVoid 0,
                              INSTR_Store (DTYPE_Array false 0 (DTYPE_Base (DTYPE_I 32)), EXP_Zero_initializer)
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 4,
                                  start_col := 2, end_line := 4, end_col := 41 }]),
                          ((IId (Name (string.ofString "v")),
                              INSTR_Load
                                (DTYPE_Struct false (Vellvm.Utils.ListUtil.map_In [] fun t x => typ_to_dtyp [] t))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 5,
                                  start_col := 7, end_line := 5, end_col := 22 }]),
                          ((IId (Name (string.ofString "q")),
                              INSTR_Op
                                (OP_GetElementPtr { gep_inbounds := false, gep_nusw := false, gep_nuw := false }
                                  (DTYPE_Base (DTYPE_I 8))
                                  (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "a"))))
                                  [(DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)))])),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 6,
                                  start_col := 7, end_line := 6, end_col := 38 }]),
                          ((IVoid 1,
                              INSTR_Store
                                (DTYPE_Struct false (Vellvm.Utils.ListUtil.map_In [] fun t x => typ_to_dtyp [] t),
                                  EXP_Zero_initializer)
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 7,
                                  start_col := 2, end_line := 7, end_col := 34 }]),
                          ((IId (Name (string.ofString "w")),
                              INSTR_Load (DTYPE_Array false 0 (DTYPE_Base (DTYPE_I 32)))
                                (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local (Name (string.ofString "q")))) []),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 8,
                                  start_col := 7, end_line := 8, end_col := 29 }])],
                      blk_term :=
                        ((IVoid 2,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0044-ctl.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0044_ctl, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_exp.ftexp, ft_metadata, userdecl_defined_in, List.any]

set_option maxRecDepth 200000 in
/-- **D-0044-ctl, Vellvm side**: the control: zero-size accesses at an `alloca i32`'s start and one past its end; `i32 0` (as LLVM2Lean). -/
theorem obs_D0044_ctl : ObsV (interpreter [string.ofString "todo"] D0044_ctl) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [conv_D0044_ctl, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0044
