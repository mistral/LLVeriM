import Equiv.Whole.F0
import Equiv.Whole.RelF2
import Equiv.Whole.HniFX
import Equiv.Corr.FragmentF2
import Equiv.Whole.EntryF2

/-!
# The flagship theorem for F2

**Status: proved (no `sorry`; propext, Classical.choice, Quot.sound).** `equiv_F2` is assembled
like `equiv_F1` (`Whole/F0.lean`) from `RelF2.blockLockF2_of_sim` (over `Sim/InstrF2.lean`),
`lower_F2`, `bodyF2L_of_corr`, `sigF2L_of_protoRel` and `entry_of_F2`.

```
equiv_F2 : InF2 p → CorrP p m → FileOk file → E1 ι p m file
```

* Notion: **E1**, as F0/F1 (F2 adds aggregate and integer-vector values in registers and no
  memory, so observations are exactly related).
* `InF2` (`Equiv/FragmentXMono.lean`) is decidable on `p`; `lower_F2` carries it to `InF2D`
  (`Equiv/Corr/FragmentF2.lean`), and `inF2L_of_corrP` to LLVM2Lean's side.
* The glue is F1's (`GlueF1.e1_main0_F1`/`e1_main_argc_F1`, generic in the lock); `@main`'s
  signature is F1's (no aggregate argument or return), so the entry facts are `entry_of_F1`'s.
* `hni` comes from `HniFX.hni_of_F2` (D-0046).
* The freeze variant `equiv_F2fr` (E2 at `Orc.zero`, F2fr for F2, same other premises) is stated
  and proved in `Whole/RelF2fr.lean`, next to its locks.
* Call boundary: non-main definitions may take by-value aggregate and
  integer-vector parameters (`sigL2?`'s `tyL2`, from `CorrP`'s `ProtoRel` through
  `Corr.params2_of`); the callee's entry is `Sim.L.entryOKa` (`Equiv/Sim/EntryA.lean`), which
  accepts pointer-free arguments with empty parameter attributes. `@main`'s parameters stay F1's.

**Coverage.** `CorrP`'s `protoRel?` (`typToTy?`) admits int, ptr, aggregate and
vector parameters and returns; `InF2` excludes pointer parameters on non-main definitions
(`tyOk 2`), so every `CorrP` program of `InF2` is covered.
-/

namespace Equiv.Whole

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF2 InF2fr)
open Equiv.Corr (CorrP InF2D InF2L lower defNamesD)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM Equiv.Whole.Glue

/-- **The entry of `equiv_F2`**: `EntryF1.entry_of_F1`'s conclusion, for a program of F2. -/
theorem entry_of_F2 (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF2 p) (hc : CorrP p m) (hd : InF2D (lower p)) :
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
  EntryF2.entry_of_F2_ba p m hp hc (EntryF2.mcfg_ba_F2 hd)

/-- **F2: aggregates and integer vectors in registers** (E1). The assembly is `equiv_F1`'s with
F2's lowering, entry, `hni` and locks.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F2 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF2 p) (hc : CorrP p m) (hf : FileOk file) :
    E1 ι p m file := by
  have hd := Equiv.Corr.lower_F2 p hp
  obtain ⟨df, f, fn, hg, hdc, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, -,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F2 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF2L m := Equiv.Corr.inF2L_of_corrP hd hp hc
  have hni := HniFX.hni_of_F2 p hp
  have hnd' : ((lower p).m_definitions.map fun d => dc_name (df_prototype d)).Nodup := hnd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF1.e1_main0_F1 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hgl hk
      (RelF2.lock_main0_F2 ι _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF1.e1_main_argc_F1 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hlen hb0 f fn hf hmi hfn hty hlpa hnr hsp hmem hgl hk
      (RelF2.lock_main_argc_F2 ι _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty)

end Equiv.Whole
