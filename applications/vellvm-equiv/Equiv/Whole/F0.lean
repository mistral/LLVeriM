import Equiv.Whole.Defs
import Equiv.Whole.Glue
import Equiv.Whole.Entry
import Equiv.Whole.Rel
import Equiv.Whole.F0fr
import Equiv.Corr.Lower
import Equiv.Whole.GlueF1
import Equiv.Whole.EntryF1
import Equiv.Whole.RelF1
import Equiv.Whole.RelF1fr

/-!
# The flagship theorems for F0 and F1 — statements

**Status: `equiv_F0` and `equiv_F0fr` are proved (no `sorry` on their paths; `equiv_F0fr` is
`F0fr.equiv_F0fr'`). `equiv_F1` is assembled (`entry_of_F1`, `lower_F1`,
`GlueF1.e1_main0_F1`/`e1_main_argc_F1`,
`RelF1.lock_main0_F1`/`lock_main_argc_F1`) and proved: `hni_of_F1` comes from F1's D-0046 clause
(no definition is named as a Vellvm intrinsic), axioms propext, Classical.choice, Quot.sound.
`equiv_F1fr` is `F1fr.equiv_F1fr'`, proved with the same axioms. No `sorry` remains.**

```
equiv_F0 : InF0 p → CorrP p m → FileOk file → E1 ι p m file
equiv_F1 : InF1 p → CorrP p m → FileOk file → E1 ι p m file
equiv_F0fr / equiv_F1fr : … → E2 ι p m file     (with `freeze`, at `Orc.zero`)
```

* `p` is the program Vellvm parses (the `.v.ast` dump), `m` the module LLVM2Lean's front end
  makes of the same file; `CorrP p m` (`Equiv/Corr/Fragment.lean`) is `Corr (lower p) m` together
  with the prototypes `lower` erases.
* `InF0`/`InF1` (`Equiv/Fragment.lean`) are decidable on `p`. Their exclusions are audited
  against every difference entry (D-0001..D-0038: no program of an entry is in F0 or F1, each cause
  is excluded by an existing clause).
* **F0/F1 exclude `mustprogress` (`inertFnAttr`, `mdOk`), because Vellvm diverges where LLVM2Lean
  gives UB (D-0035).** A non-progress loop without the attribute stays in F0, and the theorem
  covers its divergence on both sides: `stage0/fidelity/infloop.ll`, `loop.ll`, and the D-0035
  ablation.
* `freeze` is not in F0/F1: Vellvm answers `freeze poison` with 0, LLVM2Lean asks the oracle
  (D-0037), so E1 fails. The fr fragments get E2 at `Orc.zero` (E-0006).
* Fixed assumptions: LLVM2Lean's configuration `{}` (no stack budget: frame pushes cannot fail,
  `charge_none_ne`), Vellvm's interpreter parameters `IPZ` (infinite pointers: no `oom` on calls,
  `VCall.alloca_ok`), `argc = 1` on both sides for `i32 main(i32, ptr)`; `i32 main()` is called
  with no argument by LLVM2Lean and with `(1, argv)` as varargs by Vellvm (`Equiv.Whole.Defs`).

The proof proceeds with entry (`VMain.interpreter_main_entry`, `L.mainSetupL_argc1`), then the call
of `main` (`VRun_call` / `L.run_call_ret`), whose body is related block by block (`Run_ocfg_jump` /
`L.runBM_jump` under `EnvRel ι`), by induction for terminating runs and by the chain lemmas
(`ObsV_div_of_blocks` / `L.ObsL_runAt_div_of_blocks`) for divergence; F1 adds calls by induction on
depth.
-/

namespace Equiv.Whole

open Equiv.Bridge (PtrMap)
open Equiv.Fragment (InF0 InF1 InF0fr InF1fr)
open Equiv.Corr (CorrP)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM Equiv.Whole.Glue
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The block locks (`Equiv/Whole/Rel.lean`)

`lock_main0`/`lock_main_argc` are exactly the `hlock` premises of `Glue.e1_main0` and
`Glue.e1_main_argc`, under `equiv_F0`'s hypotheses plus what `entry_of_F0` gives. They are
proved in `Equiv/Whole/Rel.lean` with its `R` and `blockLock_of_sim` (from
`code_sim`/`term_sim_edge`); here they are restated under the names `equiv_F0` uses. -/

/-- The lock for `i32 main()`. -/
theorem lock_main0 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF0 p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df])
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (o : Orc) (s0 : FusedS) (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callStV s0 σ2 [])
          ((0, #[]), haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLock ι (ocfg_map (blks (df_instrs df))) (some va) s0 (mainBody m f fn) o R cv j s :=
  Rel.lock_main0 ι p m hp hc df f fn hdefs hmi hf hargs hty

/-- The lock for `i32 main(i32, ptr)` (`argc = 1`). -/
theorem lock_main_argc (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF0 p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdefs : (Equiv.Corr.lower p).m_definitions = [df])
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    ∀ (o : Orc) (s0 : FusedS) (pv : ptr) (pl : Ptr) (s1 : St),
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      ∃ R : BCfgV → (Label × Env) × St → Prop,
        R (init (df_instrs df), init (df_instrs df), callSt s0 df (mainArgs pv))
          ((0, #[.int 32 (.val 1), .ptr (.val pl)]),
            haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1) ∧
        ∀ cv j s, R cv (j, s) →
          BlockLock ι (ocfg_map (blks (df_instrs df))) (some (callVa s0)) s0 (mainBody m f fn) o R cv j s :=
  Rel.lock_main_argc ι p m hp hc df f fn hdefs hmi hf hlen hty

/-- **F0: one function.** The assembly: `entry_of_F0` (with lemma (c), `lower_F0`) gives the
syntactic hypotheses of the glue; `e1_main0`/`e1_main_argc` give `E1` from the block lock.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0 (`fvm-v0.6.0`). -/
theorem equiv_F0 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF0 p) (hc : CorrP p m) (hf : FileOk file) : E1 ι p m file := by
  obtain ⟨df, f, fn, hg, hd, hdefs, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, hcase⟩ :=
    Equiv.Whole.Entry.entry_of_F0 p m hp hc (Equiv.Corr.lower_F0 p hp)
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact e1_main0 ι p m file _ df rfl hg hd hdefs hn hba hcc hra hpa hfa hargs f fn hmi hfn hty hok
      hgl hk (lock_main0 ι p m hp hc df f fn hdefs hmi hfn hargs hty)
  · exact e1_main_argc ι p m file _ df rfl hg hd hdefs hn hba hcc hra hpa hfa hlen f fn hf hmi hfn
      hty hlpa hnr hsp hmem hgl hk (lock_main_argc ι p m hp hc df f fn hdefs hmi hfn hlen hty)

/-- **No definition has a Vellvm intrinsic name** (D-0046, scope): `GlueF1`'s `hni`. Vellvm gives
no address to a definition named `malloc`, `free` or `llvm.*`; `f1fr?`'s clause
`(defNames p).all (!is_intrinsic ·)` excludes them, and `lower_F1` carries it to `f1frD?`. -/
theorem hni_of_F1 (p : Equiv.Fragment.Prog) (hp : InF1 p) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false :=
  hni_of_f1frD (Equiv.Corr.lower_F1 p hp)

/-- **F1: several functions, direct calls, recursion.**
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0 (`fvm-v0.6.0`). -/
theorem equiv_F1 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF1 p) (hc : CorrP p m) (hf : FileOk file) : E1 ι p m file := by
  have hd := Equiv.Corr.lower_F1 p hp
  obtain ⟨df, f, fn, hg, hdc, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, -,
    ⟨b0, hb0⟩, hcase⟩ := Equiv.Whole.EntryF1.entry_of_F1 p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : Equiv.Corr.InF1L m :=
    ⟨Equiv.Corr.bodyF1L_of_corr ⟨ws, hcw⟩ hd, Equiv.Corr.sigF1L_of_protoRel hp hc.2⟩
  have hni := hni_of_F1 p hp
  have hnd' : ((Equiv.Corr.lower p).m_definitions.map fun d => dc_name (df_prototype d)).Nodup := hnd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF1.e1_main0_F1 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hgl hk
      (RelF1.lock_main0_F1 ι _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF1.e1_main_argc_F1 ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hlen hb0 f fn hf hmi hfn hty hlpa hnr hsp hmem hgl hk
      (RelF1.lock_main_argc_F1 ι _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty)

/-- **F0 with `freeze`, at `Orc.zero`** (E2).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0 (`fvm-v0.6.0`). -/
theorem equiv_F0fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF0fr p) (hc : CorrP p m) (hf : FileOk file) : E2 ι p m file :=
  F0fr.equiv_F0fr' ι p m file hp hc hf

/-- **F1 with `freeze`, at `Orc.zero`** (E2).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0 (`fvm-v0.6.0`). -/
theorem equiv_F1fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF1fr p) (hc : CorrP p m) (hf : FileOk file) : E2 ι p m file :=
  F1fr.equiv_F1fr' ι p m file hp hc hf

/-- F0 is a sub-fragment of F1 (`f0fr?_f1fr?`), so `equiv_F1` implies `equiv_F0`. -/
theorem inF1_of_inF0 {p : Equiv.Fragment.Prog} (h : InF0 p) : InF1 p :=
  Equiv.Fragment.f0fr?_f1fr? h

end Equiv.Whole
