import Equiv.Whole.F0
import Equiv.Whole.RelF3Lock
import Equiv.Whole.HniFX
import Equiv.Corr.FragmentF3
import Equiv.Whole.EntryF3

/-!
# The flagship theorem for F3: statement

`equiv_F3` is assembled like `equiv_F2` (`Whole/F2.lean`) from
`entry_of_F3`, the F3 glue (`GlueF3.e1_main0_F3`/`e1_main_argc_F3`) and `RelF3`'s locks, so its
own body has no `sorry`; it depends on the `sorry`s of those files and of `Corr/FragmentF3.lean`.

```
equiv_F3 : InF3 p → CorrP p m → FileOk file → ArgcFileOk m file → scalarParamsD p → RunHypF3 p →
  E1 ι p m file
```

* Notion: **E1 under the run hypotheses** `GlueF3.RunHypF3` (D-0007, D-0009, D-0045). D-0009
  stays E1 under `AlignedRun`: LLVM2Lean's check is oracle-independent, so E3
  would not help. With `MemBound`, the hypotheses are defined over the syntactic positions of
  Vellvm's run in `Equiv/Whole/RunHypF3.lean`.
* `@main`'s signature is F1's; the entry facts are `entry_of_F1`'s, at F3.
* `hav : ArgcFileOk m file` (H13, class harness): for
  `i32 main(i32, ptr)`, `file = "todo"`, Vellvm's `argv[0]`, so that `argv`'s string blocks relate.
  Vacuous for `i32 main()`.
* `hni` comes from `HniFX.hni_of_F3` (D-0046).
* `hs : scalarParamsD p`: non-main parameters are integers or pointers (`InF3` also admits
  aggregate ones, which LLVM2Lean's `entryOKr` does not pass; F2's `intParamsD`).
-/

namespace Equiv.Whole

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF3)
open Equiv.Corr (CorrP InF3D InF3L lower defNamesD)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM Equiv.Whole.Glue

/-- **The entry of `equiv_F3`**: `EntryF1.entry_of_F1`'s conclusion, for a program of F3. -/
theorem entry_of_F3 (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF3 p) (hc : CorrP p m) (hd : InF3D (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_globals = [] ∧ (lower p).m_declarations = [] ∧
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (defNamesD (lower p)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.globals = #[] ∧ m.kernels = [] ∧
      m.decls.size = 0 ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) :=
  EntryF3.entry_of_F3_ba p m hp hc (EntryF3.mcfg_ba_F3 hd)

/-- **F3: stack memory** (E1 under `RunHypF3`). The assembly is `equiv_F2`'s with F3's
lowering, entry, glue and locks.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F3 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF3 p) (hc : CorrP p m) (hf : FileOk file) (hav : GlueF3.ArgcFileOk m file)
    (hs : Equiv.Corr.scalarParamsD p = true) (hrun : GlueF3.RunHypF3 p) :
    E1 ι p m file := by
  have hd := Equiv.Corr.lower_F3 p hp
  obtain ⟨df, f, fn, hg, hdc, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, -,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F3 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF3L m := Equiv.Corr.inF3L_of_corrP hd hp hs hc
  have hni := HniFX.hni_of_F3 p hp
  have hnd' : ((lower p).m_definitions.map fun d => dc_name (df_prototype d)).Nodup := hnd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF3.e1_main0_F3 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hgl hk hrun
      (RelF3.lock_main0_F3 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF3.e1_main_argc_F3 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hgl hk hrun
      (RelF3.lock_main_argc_F3 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

end Equiv.Whole
