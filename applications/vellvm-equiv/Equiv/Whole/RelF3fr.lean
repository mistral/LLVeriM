import Equiv.Whole.RelF3
import Equiv.Whole.GlueF3fr
import Equiv.Whole.F3
import Equiv.Whole.EntryF3fr
import Equiv.Whole.RelF3frLock

/-!
# `R_F3` closed under `StepF3Fr`, the F3fr locks and `equiv_F3fr` (statements)

`blockLockF3fr_of_sim` is `RelF3frLock.blockLockF3fr_of_sim'`, proved;
`lock_main_argc_F3fr` is proved; `lock_main0_F3fr` and `equiv_F3fr` are
assembled from them, as `RelF3`'s and `F3.lean`'s, and use only the 3 standard axioms.
`entry_of_F3fr` (`EntryF3fr.entry_of_F3fr_ba` and `mcfg_ba_F3fr`) is proved;
`R_F3_callee_entry_fr` has no `sorry` of its own and depends on
`RelF3.R_F3_callee_entry`'s. This file mirrors `RelF2fr` over `RelF3`/`GlueF3`:

* **No new relation.** The relation is `RelF3.R_F3` at `o = Orc.zero`, unchanged.
  `blockLockF3fr_of_sim` closes it under `GlueF3fr.StepF3Fr` (Vellvm steps over `F1fr.Good`
  runners); the code prefix adds `freeze` at `Orc.zero` (`Ops.Freeze.freeze_agree_zero`, and
  `CodeCallFr`'s pattern) to `blockLockF3_of_sim`'s memory steps.
* **Entries.** `@main`'s entry is `RelF3.R_F3_main_entry0`, which has no fragment premise.
  `R_F3_callee_entry_fr` is `RelF3.R_F3_callee_entry` with `InF3frD`/`InF3frL`.
* **The F3fr side conditions** `Corr.lower_F3fr` and `Corr.inF3frL_of_corrP` are FragmentF3's
  (proved). `entry_of_F3fr` is `F3.entry_of_F3`'s F3fr form (`Whole/EntryF3fr.lean`).
* **Positions.** As `RelF3`/`GlueF3`: the relation carries the position
  `x` of Vellvm's run machine, `@main`'s entry is at `GlueF3.mainPos0` (with LLVM2Lean's memory at
  `s1.mem.pushFrame`) or `GlueF3.mainPosArgc`, and `equiv_F3fr` takes `ArgcFileOk` (H13).

```
equiv_F3fr : InF3fr p → scalarParamsD p → CorrP p m → FileOk file → ArgcFileOk m file →
  RunHypF3fr p → E2 ι p m file
```

The notion is E2 (LLVM2Lean at `Orc.zero`), as for F0fr/F1fr/F2fr: `freeze` of poison or of an
uninitialised load draws, and only `Orc.zero` answers as Vellvm's `handle_draw`. The premises are
`equiv_F3`'s with `InF3fr` for `InF3`, and the run hypotheses are `RunHypF3fr.RunHypF3fr`:
`RunHypF3`'s clauses over F3fr's run machine (Vellvm's steps over `Good` runners). F3's machine
cannot step over a `freeze` of poison (its `Draw` is answered arbitrarily by a runner that only
fixes the call handler), so on `uninit_load.ll` it reaches no position after the `freeze`; F3fr's
does. `RunHypF3fr p → RunHypF3 p`, and the two coincide on freeze-free runs.

**Parameter types (`scalarParamsD`).** As for F2 (`equiv_F2`'s `intParamsD`), `InF3fr`
and `CorrP` admit a non-main definition with an aggregate or vector parameter (`InF2 ⊆ InF3`, and
`ProtoRel` relates such types through `TyRelList`), while LLVM2Lean's call step (`argOK`/`ArgOK`)
accepts only integer and pointer arguments, so `InF3frL` (through `sigL3?`) must reject it. The
premise `scalarParamsD p` (every non-main parameter is `iN` or `ptr`) closes that gap;
`F3frExamples.aggParamF3` is in F3fr and fails it. `equiv_F3` takes the same premise, and it is
`Corr.scalarParamsD` (FragmentF3), shared with F3 and F4.
-/

namespace Equiv.Whole.RelF3fr

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrP CorrWith FnWit VDef VBlock InF3frD InF3frL lower defNamesD scalarParamsD
  lower_F3fr inF3frL_of_corrP)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF3fr (StepF3Fr)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF3 (R_F3 R_F3_main_entry0 LogMatch ArgsLive)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc)
open Equiv.Whole.RunHypF3 (VPos)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The F3fr side conditions -/

/-- **The entry of `equiv_F3fr`**: `F3.entry_of_F3`'s conclusion, for a program of F3fr. -/
theorem entry_of_F3fr (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF3fr p) (hc : CorrP p m) (hd : InF3frD (lower p)) :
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
  EntryF3fr.entry_of_F3fr_ba p m hp hc (EntryF3fr.mcfg_ba_F3fr hd)

/-! ## Entries -/

/-- **The callee's entries are related, F3fr**: `RelF3.R_F3_callee_entry` takes no fragment premise;
`hD`/`hL` are kept so the statement is unchanged apart from `SizeBound`, `PtrFragCanon` and
`hfa`/`hAF` (`hfa` is `inertAttrsL`), and `hLM`/`hAL`, and `hSL`/`hAO`/`hPG` (`LiveF3`), and `hAI`
(`AlignInv`). -/
theorem R_F3_callee_entry_fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : LogMatch μ x s1.mem) (hAL : ArgsLive μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem)
    (hAO : RelF3.ArgvOnly μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : RelF3.PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) :
    ∃ n, R_F3 q ws m F genv o μ x (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) :=
  RelF3.R_F3_callee_entry q ws m F genv o μ hC hT hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF
    hfa hAF x hx hxs hLM hAL hSL hAO hPG hAI

/-- An F3fr function carries only inert attributes (`funcL3`'s `inertAttrsL`, as
`RelF3.inF3L_attrs`). -/
theorem inF3frL_attrs {m : Module} (hL : InF3frL m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3frL, Equiv.Corr.bodyL3?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

/-! ## The block lock -/

/-- **`R_F3` is closed under `StepF3Fr` at `Orc.zero`**, for `q` and `m` related by `CorrWith` and
in F3fr on both sides: `RelF3.blockLockF3_of_sim` with `freeze` at `Orc.zero` in the code prefix
(`RelF2fr.blockLockF2fr_of_sim`'s pattern). The case split is `RelF3frLock`: its leaves
`walk_step3_fr` (with the `freeze` case), `atTerm_step3_fr` and `blk_call3_fr` are proved. -/
theorem blockLockF3fr_of_sim_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m) :
    ∀ μ x cv cl, R_F3 q ws m F genv Orc.zero μ x cv cl →
      StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl :=
  RelF3frLock.blockLockF3fr_of_sim'_a q ws m F genv hC hD hL

/-- `blockLockF3fr_of_sim_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem blockLockF3fr_of_sim (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m) :
    ∀ μ x cv cl, R_F3 q ws m F genv Orc.zero μ x cv cl →
      StepF3Fr q F m Orc.zero (R_F3 q ws m F genv Orc.zero) μ x cv cl :=
  blockLockF3fr_of_sim_a q ws m F genv hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL)

/-! ## The locks -/

/-- **The lock for `i32 main()` in F3fr**: the `hlock` premise of `GlueF3fr.e2_main0_F3fr`. -/
theorem lock_main0_F3fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → RelF3.PadG μ0 s1.mem →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (entryL m Orc.zero f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3Fr q F m Orc.zero R μ x cv cl := by
  intro F s0 σ2 va f' s1 μ0 hT _ _ _ hact hσ hMF hAF hNS hPG
  exact ⟨R_F3 q ws m F s0.2.2 Orc.zero,
    R_F3_main_entry0 q ws m hC df b0 f fn hdf hf hb0 hargs hty Orc.zero F s0 σ2 va f' s1 μ0 hT hact
      hσ hMF (RelF3frLock.inF3afrL_attrs' hL hf) hAF hNS hPG,
    blockLockF3fr_of_sim_a q ws m F s0.2.2 hC hD hL⟩

/-- `lock_main0_F3fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem lock_main0_F3fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → RelF3.PadG μ0 s1.mem →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
          (entryL m Orc.zero f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3Fr q F m Orc.zero R μ x cv cl :=
  lock_main0_F3fr_a q ws m hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) df b0 f fn hdf hf hb0 hargs hty

open Equiv.Whole.RelF3 (GlobalAid dvPtrs dvAids ArgvOnly R_F3_callee_entry) in
/-- **The lock for `i32 main(i32, ptr)` in F3fr**: the `hlock` premise of
`GlueF3fr.e2_main_argc_F3fr` (`RelF3.lock_main_argc_F3` at `Orc.zero` under `StepF3Fr`). Its proof is
F3's: `R_F3_callee_entry` at `mainPosArgc` (`ArgsLive` from argv's `GlobalAid`, so `hkind`:
argv's block is global; `ArgvOnly` from `hn`, since `argvOf df` is `argv`) with
`blockLockF3fr_of_sim` for the steps. `hkind` and `hn` are F3's premises too, fed by the glue
(`mainSetupL_argc1_af`) and `equiv_F3fr`; mutation `RelF3Examples.stack_argv_not_argsLive`. -/
theorem lock_main_argc_F3fr_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : Equiv.Corr.InF3afrL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → RelF3.PadG μ0 s1.mem →
      PtrRel μ0.ι pv (.val pl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3Fr q F m Orc.zero R μ x cv cl := by
  intro F s0 pv pl s1 μ0 hT _ _ _ hact hmeta hkind ⟨a, aid, hpv⟩ _ hM hAF hNS hPG hpr
  have hret : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by rw [hty]; exact TyRel.int 32
  refine ⟨R_F3 q ws m F s0.2.2 Orc.zero, ?_, blockLockF3fr_of_sim_a q ws m F s0.2.2 hC hD hL⟩
  have hA : ArgsRel μ0.ι (mainArgs pv) fn.ty.params [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨rfl, by rw [hty]; rfl, ?_⟩
    intro j x v t hx hv ht
    rw [hty] at hv
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.int 32, Equiv.Whole.RelInit.valRel_argc μ0.ι⟩
    | 1, hx, hv, ht =>
      simp [mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨TyRel.ptr, .ptr _ _ hpr⟩
    | n+2, _, hv, _ => simp at hv
  have hgl : GlobalAid μ0 s1.mem aid := by
    subst hpv
    cases hpr with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hmeta
      exact ⟨b, base, k, hb, hk, hkind k hk⟩
  have hAL : ArgsLive μ0 (mainPosArgc df b0 s0 pv) s1.mem (mainArgs pv)
      [.int 32 (.val 1), .ptr (.val pl)] := by
    refine ⟨fun x hx p hp => ?_, fun w hw => ?_, fun x hx aid' ha => ?_⟩
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [dvPtrs] at hp
      · simp only [dvPtrs, List.mem_singleton] at hp; subst hp hpv; exact Or.inl ⟨aid, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> rfl
    · simp only [mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp [dvAids] at ha
      · subst hpv
        simp [dvAids, Equiv.Bridge.VPtr.aid?] at ha
        subst ha; exact Or.inl hgl
  -- `ArgvOnly`: the locals are `argc` (no allocation) and `argv`, which is `argvOf df`
  obtain ⟨x0, x1, hxs⟩ : ∃ x0 x1, df_args df = [x0, x1] := by
    match h : df_args df, hlen with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  have hex : Equiv.Corr.argvOf df = some x1 := by
    simp [Equiv.Corr.argvOf, hxs, hn, Equiv.Fragment.isMain]; decide +kernel
  have hAO : ArgvOnly μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) s1.mem := by
    intro i v hv hne aid' ha
    simp only [mainPosArgc, locals, callSt, argFrame, hxs, mainArgs, List.zip_cons_cons,
      List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hv
    rw [Equiv.Sim.RMLaw.lookup_add] at hv
    split at hv
    · cases hv; simp [dvAids] at ha
    · rw [Equiv.Sim.RMLaw.lookup_add] at hv
      split at hv
      · rename_i h; exact absurd (by rw [hex]; exact congrArg some h) hne
      · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
          unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
        rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
  exact R_F3_callee_entry q ws m F s0.2.2 Orc.zero μ0 hC hT hf hdf hb0 _ hret _ _ hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (RelF3frLock.inF3afrL_attrs' hL hf) hAF _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [mainPosArgc] at h,
      fun _ _ h => by simp [mainPosArgc] at h⟩

/-- `lock_main_argc_F3fr_a` at `InF3frL` (`Corr.inF3afrL_of_inF3frL`): the statement is unchanged. -/
theorem lock_main_argc_F3fr (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF3frD q) (hL : InF3frL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∀ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → RelF3.PadG μ0 s1.mem →
      PtrRel μ0.ι pv (.val pl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m Orc.zero f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3Fr q F m Orc.zero R μ x cv cl :=
  lock_main_argc_F3fr_a q ws m hC hD (Equiv.Corr.inF3afrL_of_inF3frL hL) df b0 f fn hdf hf hb0 hlen hty hn

/-! ## The theorem -/

open Equiv.Fragment (InF3fr) in
/-- **F3fr: F3 with `freeze`** (E2 at `Orc.zero`, under `RunHypF3fr`): `equiv_F3`'s premises with
F3fr for F3. The assembly is `F3.equiv_F3`'s with F3fr's lowering, entry, `hni` and locks, and
`GlueF3fr`'s E2 glue.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F3fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : InF3fr p) (hi : scalarParamsD p = true) (hc : CorrP p m) (hf : FileOk file)
    (hav : GlueF3.ArgcFileOk m file) (hrun : RunHypF3fr.RunHypF3fr p) :
    E2 ι p m file := by
  have hd := lower_F3fr p hp
  obtain ⟨df, f, fn, hg, hdc, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hfn, hgl, hk, -,
    ⟨b0, hb0⟩, hcase⟩ := entry_of_F3fr p m hp hc hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hL : InF3frL m := inF3frL_of_corrP hd hp hi hc
  have hni := HniFX.hni_of_F3fr p hp
  have hnd' : ((lower p).m_definitions.map fun d => dc_name (df_prototype d)).Nodup := hnd
  rcases hcase with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact GlueF3fr.e2_main0_F3fr ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa hfa
      hargs hb0 f fn hmi hfn hty hok hgl hk hrun
      (lock_main0_F3fr _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty)
  · exact GlueF3fr.e2_main_argc_F3fr ι p m file _ df b0 rfl hg hdc hmain hn hba hni hnd' hcc hra hpa
      hfa hlen hb0 f fn hf (hav f fn hmi hfn hty) hmi hfn hty hlpa hnr hsp hmem hgl hk hrun
      (lock_main_argc_F3fr _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hlen hty hn)

end Equiv.Whole.RelF3fr
