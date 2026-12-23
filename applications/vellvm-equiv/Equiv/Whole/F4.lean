import Equiv.Whole.F3
import Equiv.Whole.RelF4Lock
import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.HniFX
import Equiv.Corr.FragmentF4
import Equiv.Whole.EntryF4

/-!
# The flagship theorem for F4: statement

`equiv_F4` is assembled like `equiv_F3` (`Whole/F3.lean`) from
`entry_of_F4`, the F4 glue (`GlueF4.e1ok_main0_F4`/`e1ok_main_argc_F4`) and `RelF4`'s locks, so its
own body has no `sorry`; it depends on the `sorry`s of those files and of `Corr/FragmentF4.lean`.

```
equiv_F4 : InF4 p → scalarParamsD p → CorrP p m → FileOk file → ArgcFileOk m file → RunHypF4 p →
  E1ok ι p m file
```

* **Notion: `E1ok`**, E1 at the oracles `LibOk` under which LLVM2Lean's `malloc` succeeds
  and its output built-ins write everything (`GlueF4` docstring, 3). Plain E1 is false for F4:
  LLVM2Lean's `malloc` may return null and `puts`/`putchar` may fail, at some oracles, where
  Vellvm's do not. `E1ok` implies E2 and E3 (`E1ok.E2`, `E1ok.E3`), as `Orc.zero` is `LibOk`.
  The excluded oracles are a both-allowed D-entry.
* **Run hypotheses** `GlueF4.RunHypF4`: F3's (D-0007, D-0009, D-0045), `NoConstWrite`
  (D-0008, a store to a `constant` global) and `MallocBound` (H2, D-0036):
  F3's `RunHypF3.MemBound` for `malloc`, so Vellvm's allocations fit LLVM2Lean's memory; a `malloc`
  of `2^63` bytes is null and an allocation for which no address is left is `oom` (fragmentation
  can cause this far below `2^47`) in LLVM2Lean at every oracle,
  `LibOk` ones included, `GlueF4` docstring, 5), `PutsDefined` (D-0049) and `FreeOk` (D-0042's
  run-time forms: a `free` of a stale pointer whose address a later `malloc` reused,
  `dfree_direct.ll`).
* **Parameters**: F3's `Corr.scalarParamsD` (non-main parameters are integers or pointers).
* **`argv[0]`**: F3's `GlueF3.ArgcFileOk m file` (H13): for `i32 main(i32, ptr)`, `file = "todo"`.
* `@main`'s signature is F1's. The entry facts are `entry_of_F1`'s without "no globals, no
  declarations": F4 has both, and the glue reads them from `InF4D` and
  `interpreter_main_entry_F4`.
* `hni` comes from `HniFX.hni_of_F4` (D-0046).
-/

namespace Equiv.Whole

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP InF4D InF4L lower)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM Equiv.Whole.Glue

/-- **The entry of `equiv_F4`**: `entry_of_F3`'s conclusion without the empty globals and
declarations, with the F4 name condition (declarations, definitions and globals distinct). -/
theorem entry_of_F4 (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF4 p) (hc : CorrP p m) (hd : InF4D (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map dc_name ++
        (lower p).m_globals.map (·.g_ident)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.kernels = [] ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) :=
  EntryF4.entry_of_F4_ba p m hp hc hd (BaFX.mcfg_ba_F4 p hp)

/-- **F4: globals, the heap and output** (`E1ok` under `RunHypF4`). The assembly is `equiv_F3`'s
with F4's lowering, entry, glue and locks.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF4 p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4.RunHypF4 p) :
    E1ok ι p m file := by
  have hd := Equiv.Corr.lower_F4 p hp
  obtain ⟨df, f, fn, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hk,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F4 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F4 p hp
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF4.e1ok_main0_F4 ι p m file _ df b0 rfl hd hc.1 hp hc hmain hn hba hni hnd hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hk hrun
      (RelF4.lock_main0_F4 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF4.e1ok_main_argc_F4 ι p m file _ df b0 rfl hd hc.1 hp hc hmain hn hba hni hnd hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hk hrun
      (RelF4.lock_main_argc_F4 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

/-- `equiv_F4` as inclusion (E3), the target where LLVM2Lean has choices.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_E3 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF4 p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4.RunHypF4 p) : E3 ι p m file :=
  (equiv_F4 ι p m file hp hi hc hf hav hrun).E3

/-- `equiv_F4` at the deterministic oracle (E2).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_E2 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF4 p) (hi : Equiv.Corr.scalarParamsD p = true) (hc : CorrP p m)
    (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file) (hrun : GlueF4.RunHypF4 p) : E2 ι p m file :=
  (equiv_F4 ι p m file hp hi hc hf hav hrun).E2

end Equiv.Whole
