import Equiv.Sim.VExamples

/-!
# The Vellvm side of D-0036

`differences/D-0036.ll`: `%p = alloca i32, i64 -1` then `ret i32 0`. Vellvm reads the count
`-1` as the unsigned `2^64 - 1` and allocates `(2^64 - 1) * 4` bytes; its pointers are unbounded and
no rule bounds the size, so the alloca succeeds and `main` returns 0. The executables cannot show
this (DIFFERENCES.md, D-0036): `vellvm -i` is killed by its 30 s timeout and Vellvm in Lean runs out
of memory. `D0036` is `differences/D-0036.ll` (from `vellvm -print-ast`, with its source positions),
translated mechanically from Rocq term syntax. argv is `["todo"]`.

**Proof.** Symbolic execution by `vstep` (`Equiv/Sim/VTactic.lean`), with the alloca's memory
operation held opaque:
- `big_eq` folds `allocate_dtyp dt (2^64 - 1) a` into the irreducible `bigAlloc dt a`, so `vstep`
  does not unfold the `2^64 - 1`-element byte list (plain `vstep` is killed for lack of memory
  after about 5 minutes, inside `allocate_dtyp`'s `repeatN`/`concat_acc`).
- `allocate_dtyp_run` (`Equiv.Sim.VAlloc`, VMem.lean) is the proved, general result of
  `allocate_dtyp` on a state with a frame:
  the block's pointer is `next_key_with_alignment m a` with the next provenance, and the memory,
  the frame and the provenance become `allocMem`, `allocPtrs ... ++ f` and `next_provenance p`.
  `allocMem`/`allocPtrs` are irreducible names for the memory and the pointer list
  (`allocPtrs` by `Classical.choose`, from `consecutive_ret`: `get_consecutive_ptrs` never fails).
- `vstep` then runs to the `ret`; the pop of the frame folds over the opaque list, and the final
  state does not matter to `ObsV`.

Cost: about 20 s for the theorem (`lake env lean`), standard axioms only.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim Equiv.Sim.Examples
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
set_option autoImplicit false

namespace Equiv.Differences.Vellvm.D0036
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `main`'s alloca, held opaque. -/
@[irreducible] def bigAlloc [Pa : Vellvm.Semantics.Interfaces.Params.Params] [MMP : Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives Pa] (dt : Vellvm.Syntax.DynamicTypes.dtyp) (a : _root_.N) :=
  @Vellvm.Semantics.Implementations.Memory.allocate_dtyp Pa MMP dt (Npos (xH.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI)) a
theorem big_eq [Pa : Vellvm.Semantics.Interfaces.Params.Params] [MMP : Vellvm.Semantics.Interfaces.Memory.MemoryModelPrimitives Pa] (dt : Vellvm.Syntax.DynamicTypes.dtyp) (a : _root_.N) :
  @Vellvm.Semantics.Implementations.Memory.allocate_dtyp Pa MMP dt (Npos (xH.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI)) a = bigAlloc dt a := by unfold bigAlloc; rfl

/-- `differences/D-0036.ll`. -/
def D0036 : ll_toplevel_entities :=
 [(TLE_Datalayout (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128")),(TLE_Target (string.ofString "x86_64-unknown-linux-gnu")),(TLE_Definition (mk_definition (mk_declaration (Name (string.ofString "main")) (TYPE_Function ((TYPE_I 32))
        [] false) ([], []) [] []) [] ((mk_block (Anon (0)) [] [(((IId (Name (string.ofString "p"))), (INSTR_Alloca (TYPE_I 32) [ANN_num_elements ((TYPE_I 64), (EXP_Integer (Number.IntDecimal (Decimal.Neg (Decimal.D1 Decimal.Nil)))))])), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0036.ll") (8) (7) (8) (25)))])] (((IVoid (0)), (TERM_Ret ((TYPE_I 32), (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil))))))), [(METADATA_File_info (mk_file_info (string.ofString "equiv/differences/D-0036.ll") (9) (2) (9) (11)))]) none), [])))]
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
set_option maxRecDepth 100000 in
/-- Its converted `mcfg`. -/
theorem conv_D0036 : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0036)) =
    { m_name := none, m_target := some (string.ofString "x86_64-unknown-linux-gnu"),
      m_datalayout :=
        some (string.ofString "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"),
      m_type_defs := [], m_globals := [], m_declarations := [],
      m_definitions :=
        [{
            df_prototype :=
              { dc_name := Name (string.ofString "main"), dc_type := DTYPE_Base DTYPE_Pointer,
                dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] },
            df_args := [],
            df_instrs :=
              { init := Anon 0,
                blks :=
                  [{ blk_id := Anon 0, blk_phis := [],
                      blk_code :=
                        [((IId (Name (string.ofString "p")),
                              INSTR_Alloca (DTYPE_Base (DTYPE_I 32))
                                [ANN_num_elements
                                    (DTYPE_Base (DTYPE_I 64),
                                      EXP_Integer (Number.IntDecimal (Decimal.Neg Decimal.Nil.D1)))]),
                            [METADATA_File_info
                                { filename := string.ofString "equiv/differences/D-0036.ll", start_line := 8,
                                  start_col := 7, end_line := 8, end_col := 25 }])],
                      blk_term :=
                        ((IVoid 0,
                            TERM_Ret
                              (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))),
                          [METADATA_File_info
                              { filename := string.ofString "equiv/differences/D-0036.ll", start_line := 9,
                                start_col := 2, end_line := 9, end_col := 11 }]),
                      blk_comments := none }],
                args := [] } }] }
 := by
  simp [convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS, D0036, defines_decl,
    flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ, tfmap, typ_to_dtyp,
    typ_to_dtyp_base_option, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, ft_metadata]

open Vellvm.Semantics.EOU Vellvm.Semantics.MemoryBytes
-- `allocate_dtyp_run`, `allocMem`, `allocPtrs`: `Equiv.Sim.VAlloc` (VMem.lean).
open Equiv.Sim.VAlloc

theorem bigAlloc_run {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] {Y : Type}
    (a : _root_.N) (k : ptr → memM Y) (m : memory) (s : Framestack) (f : Frame) (h : Heap) (p : provenance) :
    memM_interp (E := E) (memS_bind (bigAlloc (DTYPE_Base (DTYPE_I (xH.xO.xO.xO.xO.xO))) a) k) (mkState (mkMemoryStack m (.Snoc s f) h) p) =
      memM_interp (k (next_key_with_alignment m a, allocation_id_to_prov (provenance_to_allocation_id (next_provenance p))))
        (mkState (mkMemoryStack (allocMem (DTYPE_Base (DTYPE_I (xH.xO.xO.xO.xO.xO))) (Npos (xH.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI)) a m p) (.Snoc s ((allocPtrs (DTYPE_Base (DTYPE_I (xH.xO.xO.xO.xO.xO))) (Npos (xH.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI.xI)) a m p).reverse ++ f)) h) (next_provenance p)) := by
  unfold bigAlloc; exact allocate_dtyp_run _ rfl _ a k m s f h p

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **D-0036, Vellvm side**: the alloca of `(2^64 - 1) * 4` bytes succeeds in Vellvm and the
program returns 0. -/
theorem obs_D0036 : ObsV (interpreter [string.ofString "todo"] D0036) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  vstep [↓ big_eq, conv_D0036]
  erw [bigAlloc_run]
  vstep [memM_interp_Mret, conv_D0036]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.Vellvm.D0036
