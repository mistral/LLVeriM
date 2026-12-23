import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.RelF4Lock
import Equiv.Whole.ExamplesRunF4
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.LibEndsF4Putchar
import Equiv.Whole.LibIOF4Examples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.GlueF1 (entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.GlueF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# `EndsF4.lib` at a reached position

Rule 6 for `GlueF4.EndsF4.lib` at a position that a corpus program's run reaches. The program is
`data/p3d-programs/F4/putchar.ll`:

```
define i32 @main() {
  %a = call i32 @putchar(i32 79)
  %b = call i32 @putchar(i32 75)
  %c = call i32 @putchar(i32 10)
  ret i32 3
}
```

Structure:

1. **`R_F4_main0_real`**: `R_F4` at `@main()`'s real entry `mainPos0`, generic over F4 programs,
   from Vellvm's `entry_main0_F4` and LLVM2Lean's `initModule`. It factors
   `GlueF4E1ok.e1ok_main0_F4_key`'s entry block (`va_ok`, `memInLogG_entry_main0L`,
   `blockSane4_entry_main0`, `noHeap_initModule_run`, `noFrag_of_initModule`) through
   `RelF4.R_F4_main_entry0`, and returns Vellvm's `TauTo` from `runV p` with it.
2. **The three library steps** (`LibEndsF4Putchar.putchar_ll_libStep`): at
   each `putchar` position, at `LibOk`, a `LibStepBs` with bytes `[repr 8 k]` and the code advanced
   by one instruction. `ExcusedV4` does not arise from `call_step4_putchar`.
3. **The `ret` tail**: at the position after the third call, `x.top.code = []`, the block's
   `ret i32 3` gives `StepF4`'s alternative 1, whose data is `EndsF4.ret`'s premises one to one
   (`endsF4_ret_of_step`). Generic form: `endsF4_ret_at` gives `EndsF4.ret` with Vellvm's value at
   any `R_F4` position with no callers, no code left and a `ret` with a defined operand.
4. **The chain**: `EndsF4.lib` three times over the `ret` tail (`putchar_endsF4_block`), at the
   real entry: `putchar_endsF4_main0` (every `LibOk` oracle) and `putchar_endsF4_main0_zero`
   (closed at `Orc.zero`) give an `EndsF4` derivation from `mainPos0`/`entryMainV`/`entryL4` to
   `.ret` with value `3` and output `[79, 75, 10]`.
5. **Mutation** at `orcW 1` (not `LibOk`), on the same entry pair after the real `initModule`:
   the first write fails with the empty prefix (`exec_orcW`, kernel), so no `EndsF4` derivation
   returns with output `OK\n` (`not_putchar_endsF4_orcW`, closed: `not_putchar_endsF4_orcW_closed`).

All standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Equiv.Whole.LibEndsF4Reached

open Equiv.Whole.ExamplesRunF4

/-- **`R_F4` at `@main()`'s real entry**, generic over F4 programs: `e1ok_main0_F4_key`'s entry
block, as a lemma. Vellvm's run of `p` reaches `@main`'s body (`TauTo`), and the entry pair is in
`R_F4` at `mainPos0`. -/
theorem R_F4_main0_real (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF4 p) (hsc : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m) (ws : List FnWit) (hcw : CorrWith ws (Equiv.Corr.lower p) m)
    (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func)
    (hdf : (Equiv.Corr.lower p).m_definitions[f]? = some df)
    (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hnd : (((Equiv.Corr.lower p).m_declarations ++ (Equiv.Corr.lower p).m_definitions.map df_prototype).map dc_name ++
        (Equiv.Corr.lower p).m_globals.map (·.g_ident)).Nodup)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hmi : mainIdx m = some f) (hfn : m.funcs[f]? = some fn) (hk : m.kernels = [])
    (b0 : block dtyp) (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ1 σ2 : state) (va : ptr) (s1 : St) (μ0 : MemMap) (n : Nat),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
          Ret (σ2, ()) ∧
      (haveI : Who := Who.main;
        (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      RelF4.R_F4 (Equiv.Corr.lower p) ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va)
        (entryMainV df b0 s0 σ2 va) (entryL4 m o f fn [] s1 n) := by
  letI : Who := Who.main
  have hd := Equiv.Corr.lower_F4 p hp
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hd hp hsc hc
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨F, fv, pa, s0, h1, hfv, -, hVP, -, -, hFT, hLT, -, -, -, s1, hi, -, ha1, hac1, hAF, hNS, hmem⟩ :=
    entry_main0_F4 p m _ df rfl hd hc.1 hp hc hmain hn hba hni hnd f fn hmi hfn hty hk o
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨μ0, hM3, hPG, hGI, hGL, hpadF, hLogI, hCG⟩ := hmem σ1 σ2 va hal hst
  have hMLG := Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM hba hVP
    (Equiv.Ops.MemF3InitF4Live.globalsLow_of_inF4D hM hba hVP hd) o s1 hi mainVaT 1 none
    (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df b0 va
  obtain ⟨n, hR⟩ := RelF4.R_F4_main_entry0 _ ws m hcw hd hL df b0 f fn hdf hfn hb0 hargs hty o F s0
    σ2 va f' s1 μ0 hFT ha1 hf' hM3 (RelF4.inF4L_attrs hL hfn) hAF hNS
    (Equiv.Ops.noHeap_initModule_run m hi).2 hPG hLT hGI hGL hLogI hMLG hCG
    (fun b o' q' j as hfr _ _ _ _ => Equiv.Whole.NoFrag4Call.noFrag_of_initModule hM hi b o' q' j as hfr)
    (Equiv.Whole.BlockSane4Entry.blockSane4_entry_main0 hp hc hi μ0) hpadF hac1
    (by rw [FVM.Fixes.run (keepsOs_initModule (w := Who.main) m) hi]; rfl)
  exact ⟨F, fv, pa, s0, σ1, σ2, va, s1, μ0, n, h1, hfv, hal, hst, hi, hR⟩

/-- **The `ret` tail**: `StepF4`'s alternative 1 (`StepF3G`'s return, over F4's machine with
`CalleeKeep4Os` and `HeapRetLog4`) is an `EndsF4.ret` end, field for field (as `noEndF4_step` reads
it). `RelF4.atTerm_ret4` produces exactly this alternative at a block's `ret`. -/
theorem endsF4_ret_of_step {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {m : Module} {o : Orc}
    {μ : MemMap} {x : Equiv.Whole.RunHypF3.VPos} {cv : Equiv.Whole.GlueF1.SegV}
    {cl : Equiv.Whole.GlueF1.SegL}
    (h : ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
      Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
      Equiv.Whole.GlueF1.FrameBack cl.s0 s' ∧ μ.Le μ' ∧ Equiv.Bridge.ValRel μ'.ι cv.dt v w ∧
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        Equiv.Ops.MemF3 μ' (Equiv.Whole.GlueF3.memAfter cv.s0 st' fm) s'.mem) ∧
      Equiv.Whole.GlueF3.StackKept cl.s0.mem s'.mem ∧ Equiv.Whole.GlueF3.FixedKept cl.s0.mem s'.mem ∧
      GlueF4.CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
      ∃ y : Equiv.Whole.RunHypF3.VPos, VSteps4 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
        Equiv.Whole.RunHypF3.RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
        Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ Equiv.Whole.GlueF3.LogMatch μ' y s'.mem ∧
        Equiv.Whole.GlueF3.StackLogged μ' y s'.mem ∧
        Equiv.Whole.GlueF3.AlignInv μ' y s'.mem ∧ HeapRetLog4 q F μ' y s'.mem) :
    ∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : Equiv.Whole.RunHypF3.VPos),
      EndsF4 q F m o μ x cv cl (.ret v w st' s' μ' y {}) := by
  obtain ⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc,
    hyt, hrt, hLE, hLM, hSL, hAI, hHR⟩ := h
  exact ⟨v, w, st', s', μ', y,
    EndsF4.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL ⟨hAI, hHR⟩⟩

/-! ## The `ret` tail at a reached position -/

section RetTail
open Equiv.Whole.RunHypF3 (VPos FTab SegAt)
open Equiv.Whole.GlueF1 (SegV SegL)

/-- From a position whose block has no code left and ends in `ret dt op` with a defined operand,
the segment's run under `VRun` returns that value, with the continuation `Ret`. -/
theorem seg_ret {F : FTab} {cv : SegV} {x : VPos} (hS : SegAt F cv x) (hc : x.top.code = [])
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht : x.top.term = ((iid, TERM_Ret (dt, op)), md)) {v0 : dvalue}
    (hv : atomVal (locals x.st) (some dt) op = some v0) :
    TauTo ((VRunner (mcfg_ctx F) (block_id ⊕ dvalue)).run (ITree.bind cv.seg (fun y => Ret y)) cv.st)
      (Ret (x.st, .inr v0)) := by
  refine (hS.2.2 (VRunner (mcfg_ctx F) (block_id ⊕ dvalue)) rfl (fun y => Ret y)).trans ?_
  rw [hc, ht]
  simp only [denote_code_nil, bind_ret_l]
  exact (VRun_term_ret (VRunner (mcfg_ctx F) (block_id ⊕ dvalue)) iid dt op md _ x.st v0 hv).trans
    (.of_eq (VRun_ret (mcfg_ctx F) _ _))

/-- From a `ret` with an empty code and no callers, F4's machine does not move. -/
theorem vsteps4_ret_nil {q : mcfg dtyp} {F : FTab} {x y : VPos} (hcs : x.callers = [])
    (hc : x.top.code = []) {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht : x.top.term = ((iid, TERM_Ret (dt, op)), md)) (h : VSteps4 q F x y) : y = x := by
  cases h with
  | refl => rfl
  | step h1 _ =>
    exfalso
    obtain ⟨fr, cs, s, log⟩ := x
    simp only at hcs hc ht; subst hcs
    rcases h1 with ⟨⟨h, -⟩ | ⟨hl, -⟩, -⟩
    · cases h with
      | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | jump _ _ _ _ _ _ _ _ _ hj => rw [ht] at hj; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ hj
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- **The `ret` tail of `@main`** (step 3): at an `R_F4` position of `@main` with no callers, no
code left and a `ret dt op` whose operand evaluates to `v0`, the pair ends by `EndsF4.ret` with
Vellvm's value `v0`, at every `LibOk` oracle. `RelF4.blockLockF4_of_sim` gives `StepF4`; every
alternative but the return is refuted: UB, `CallUb4` and `LibStep` because Vellvm's segment returns
(`seg_ret`) and cannot also reach `raiseUB` or an output event (`TauTo_ret_vis`); a jump because it
returns `.inr`; a call and the excused segments because F4's machine does not move from a `ret`
with no callers (`vsteps4_ret_nil`) and there is no instruction at the head; `ExcusedL4` by
`LibOk`. -/
theorem endsF4_ret_at (q : mcfg dtyp) (ws : List FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : Orc) (file : String)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m) (hok : LibOk m file o)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (hR : RelF4.R_F4 q ws m F genv o μ x cv cl)
    (hcs : x.callers = []) (hc : x.top.code = [])
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht : x.top.term = ((iid, TERM_Ret (dt, op)), md)) {v0 : dvalue}
    (hv : atomVal (locals x.st) (some dt) op = some v0) :
    ∃ (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos),
      EndsF4 q F m o μ x cv cl (.ret v0 w st' s' μ' y {}) := by
  have hseg := seg_ret hR.1 hc ht hv
  let r := VRunner (mcfg_ctx F) (block_id ⊕ dvalue)
  have hctx : @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) := rfl
  have hub : ∀ msg : string, ¬ TauTo (r.run (ITree.bind cv.seg (fun y => Ret y)) cv.st) (raiseUB msg) := by
    intro msg h
    obtain ⟨X, e, k, hk⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × (block_id ⊕ dvalue)) msg
    rw [hk] at h
    exact Equiv.Whole.GlueExamples.TauTo_ret_vis hseg h
  have hnb : ∀ y, VSteps4 q F x y → y = x := fun y h => vsteps4_ret_nil hcs hc ht h
  have hbad : ¬ Bad4 q F x := by
    rintro (hb | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ |
      ⟨_, _, _, _, h, _⟩)
    · exact Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (x := withLogG q x)
        (fun i c h => by simp [withLogG, hc] at h) hb
    · simp [headStore, hc] at h
    · simp [headMalloc, hc] at h
    · rw [hc] at h; cases h
    · simp [headMemIntr, hc] at h
    · simp [headFree, hc] at h
  rcases RelF4.blockLockF4_of_sim q ws m F genv o hC hD hL hok.1 μ x cv cl hR with
    h1 | hEx | hLib | hEL | hCU
  · rcases h1 with hret | ⟨msg, -, -, hV, -⟩ | ⟨tgt, -, st', -, -, -, -, hV, -⟩ |
      ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        x1, hxx, hlen, -⟩ | ⟨y, hxy, -, hb⟩
    · obtain ⟨v1, w1, st1, s1, μ1, hV1, hrest⟩ := hret
      have e := Equiv.Whole.GlueExamples.TauTo_ret_det hseg
        ((hV1 r hctx (fun y => Ret y)).trans (.of_eq (VRun_ret (mcfg_ctx F) _ _)))
      have hv1 : v1 = v0 := by
        have := congrArg Prod.snd e
        simp only at this
        exact (Sum.inr.inj this).symm
      subst hv1
      obtain ⟨hRF, hgl, hL', hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc,
        hyt, hrt, hLE, hLM, hSL, hAI, hHR⟩ := hrest
      exact ⟨w1, st1, s1, μ1, y, EndsF4.ret hV1 hRF hgl hL' hFB hle hval hMI hSK hFK hKG hAF hxy hyc
        hyt hrt hLE hLM hSL ⟨hAI, hHR⟩⟩
    · exact absurd (hV r hctx (memUbLaw_VRunner _ _) (intrUbLaw_VRunner _ _) (fun y => Ret y)) (hub msg)
    · have e := Equiv.Whole.GlueExamples.TauTo_ret_det hseg
        ((hV r hctx (fun y => Ret y)).trans (.of_eq (VRun_ret (mcfg_ctx F) _ _)))
      simp at e
    · have := hnb _ hxx; subst this; simp at hlen
    · have := hnb _ hxy; subst this
      exact (Equiv.Whole.RunHypF3NoMem.not_bad_of_noMem (fun i c h => by rw [hc] at h; cases h) hb).elim
  · obtain ⟨y, hxy, -, hb⟩ := hEx
    have := hnb _ hxy; subst this; exact (hbad hb).elim
  · unfold LibStep at hLib
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, _⟩ := hLib
    obtain ⟨h1, k', h2, -⟩ := hV r hctx (libCallLaw_VRunner _ _) (fun y => Ret y)
    exact (Equiv.Whole.GlueExamples.TauTo_ret_vis hseg (h1.trans h2)).elim
  · exact absurd hEL (libOk_not_excusedL4 hok cl)
  · obtain ⟨msg, -, -, hV, -⟩ := hCU
    exact (hub msg (hV r hctx (memUbLaw_VRunner _ _) (intrUbLaw_VRunner _ _) (callUbLaw_VRunner _ _) (fun y => Ret y))).elim

/-- **One library step, then an end** (step 4's link): a `LibStep` whose resumed pair (under `R`)
always ends (given `LibStep`'s own `x'.callers = x.callers`) gives an `EndsF4.lib` end from the step's position, writing the call's bytes first. -/
theorem endsF4_lib_of_libStep {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : LibStep q F m o R μ x cv cl)
    (hE : ∀ μ' x' cv' cl', x'.callers = x.callers → R μ' x' cv' cl' →
      ∃ res, EndsF4 q F m o μ' x' cv' cl' res) :
    ∃ (bs : List Vellvm.Semantics.VellvmIntegers.int8) (res : ResF4),
      EndsF4 q F m o μ x cv cl (res.pre { out := Equiv.V.bytes bs }) := by
  obtain ⟨_, _, _, _, _, _, _, _, bs, _, _, _, _, _, _, _, _, _, _, hV, -, -, -, -, hrun, hcall,
    μ', x', hle, hxx, hcs, hlog, n, -, hR⟩ := h
  obtain ⟨res, hres⟩ := hE _ _ _ _ hcs hR
  exact ⟨bs, res, EndsF4.lib hV hrun hcall hle hxx hcs hlog hres⟩

/-- `putchar.ll`'s `ret i32 3`, the terminator of `@main`'s only block. -/
abbrev putcharRet : exp dtyp :=
  EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D3 Decimal.uint.Nil)))

theorem atomVal_putcharRet (x : VPos) :
    atomVal (locals x.st) (some (.DTYPE_Base (.DTYPE_I 32))) putcharRet =
      some (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 3)) := by
  rfl

/-- **The `ret` tail of `putchar.ll`** (step 3, instantiated): at any `R_F4` position of
`putchar.ll` with no callers, no code left and `@main`'s `ret i32 3`, the
pair ends by `EndsF4.ret` with Vellvm's value `3`, at every `LibOk` oracle. -/
theorem putchar_endsF4_ret (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws F4_putcharV F4_putcharM) (hD : InF4D F4_putcharV) (hL : InF4L F4_putcharM)
    (hok : LibOk F4_putcharM "putchar.ll" o)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : RelF4.R_F4 F4_putcharV ws F4_putcharM F genv o μ x cv cl)
    (hcs : x.callers = []) (hc : x.top.code = []) {md : List (metadata dtyp)}
    (ht : x.top.term = ((.IVoid 0, TERM_Ret (.DTYPE_Base (.DTYPE_I 32), putcharRet)), md)) :
    ∃ (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos),
      EndsF4 F4_putcharV F F4_putcharM o μ x cv cl
        (.ret (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 3)) w st' s' μ' y {}) :=
  endsF4_ret_at F4_putcharV ws F4_putcharM F genv o "putchar.ll" hC hD hL hok hR hcs hc ht
    (atomVal_putcharRet _)

end RetTail

/-! ## The chain at `putchar.ll`'s real entry -/

section Chain
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF4 (R_F4 LibStepBs)
open Equiv.Whole.LibEndsF4Putchar

/-- **A library step with known bytes, then a `ret` end**: `EndsF4.lib` over the resumed pair's
`EndsF4.ret`, keeping the value and prepending the call's bytes to the output. -/
theorem endsF4_ret_of_libStepBs {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    {bs : List Vellvm.Semantics.VellvmIntegers.int8} (h : LibStepBs q F m o R μ x cv cl bs)
    {v : dvalue} {wo : Equiv.Out}
    (hE : ∀ μ' x' cv' cl', x'.callers = x.callers → R μ' x' cv' cl' →
      ∃ (w : Val) (st' : FusedS) (s' : St) (μ'' : MemMap) (y : VPos),
        EndsF4 q F m o μ' x' cv' cl' (.ret v w st' s' μ'' y wo)) :
    ∃ (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos),
      EndsF4 q F m o μ x cv cl (.ret v w st' s' μ' y ({ out := Equiv.V.bytes bs } ++ wo)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hV, -, -, -, -, hrun, hcall,
    μ', x', hle, hxx, hcs, hlog, n, -, hR⟩ := h
  obtain ⟨w, st', s', μ'', y, hres⟩ := hE _ _ _ _ hcs hR
  exact ⟨w, st', s', μ'', y,
    EndsF4.lib (res := .ret v w st' s' μ'' y wo) hV hrun hcall hle hxx hcs hlog hres⟩

set_option maxRecDepth 10000 in
/-- `@main`'s entry block ends with `ret i32 3`. -/
theorem b0_term : ∃ md, b0.blk_term =
    ((.IVoid 0, TERM_Ret (.DTYPE_Base (.DTYPE_I 32), putcharRet)), md) :=
  ⟨_, rfl⟩

/-- The three bytes, as `Out`. -/
theorem out_OK_nl :
    ({ out := Equiv.V.bytes [Vellvm.Numeric.Integers.repr 8 79] } ++
      ({ out := Equiv.V.bytes [Vellvm.Numeric.Integers.repr 8 75] } ++
        ({ out := Equiv.V.bytes [Vellvm.Numeric.Integers.repr 8 10] } ++ {})) : Equiv.Out) =
      { out := [79, 75, 10] } := by
  decide +kernel

/-- **The chain over `@main`'s block** (step 4): at any `R_F4` position of `putchar.ll` with no
callers whose frame is `@main`'s entry block (its three `putchar` calls, then `ret i32 3`), at a
`LibOk` oracle, the pair ends by three `EndsF4.lib` steps (`putchar_ll_libStep`) over the `EndsF4.ret`
tail (`putchar_endsF4_ret`), writing `OK\n` and returning `3`. -/
theorem putchar_endsF4_block {ws : List FnWit} (hC : CorrWith ws F4_putcharV F4_putcharM)
    {F : FTab} {genv : rmap dvalue} {o : Orc} (hok : LibOk F4_putcharM "putchar.ll" o)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F4 F4_putcharV ws F4_putcharM F genv o μ x cv cl)
    (hcs : x.callers = []) (hc : x.top.code = b0.blk_code) (ht : x.top.term = b0.blk_term) :
    ∃ (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos),
      EndsF4 F4_putcharV F F4_putcharM o μ x cv cl
        (.ret (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 3)) w st' s' μ' y { out := [79, 75, 10] }) := by
  obtain ⟨i1, i2, i3, md1, md2, md3, hb⟩ := b0_code
  obtain ⟨mdT, hT⟩ := b0_term
  rw [← out_OK_nl]
  refine endsF4_ret_of_libStepBs
    (putchar_ll_libStep hC hok hR (Or.inl rfl) (by rw [hc, hb])) ?_
  rintro μ1 x1 cv1 cl1 hcs1 ⟨hR1, hx1⟩
  refine endsF4_ret_of_libStepBs
    (putchar_ll_libStep hC hok hR1 (Or.inr (Or.inl rfl)) (by rw [hx1])) ?_
  rintro μ2 x2 cv2 cl2 hcs2 ⟨hR2, hx2⟩
  refine endsF4_ret_of_libStepBs
    (putchar_ll_libStep hC hok hR2 (Or.inr (Or.inr rfl)) (by rw [hx2])) ?_
  rintro μ3 x3 cv3 cl3 hcs3 ⟨hR3, hx3⟩
  exact putchar_endsF4_ret ws F genv o hC inF4D_putchar inF4L_putchar hok hR3
    (by rw [hcs3, hcs2, hcs1, hcs]) (by rw [hx3]) (by rw [hx3, hx2, hx1, ← hT, ← ht])

/-- The checker's witnesses for `putchar.ll`. -/
def putcharW : List FnWit :=
  match Equiv.Corr.inferWits F4_putcharV F4_putcharM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_putchar : CorrWith putcharW F4_putcharV F4_putcharM :=
  Equiv.Corr.corrWith?_sound (by
    have h : (Equiv.Corr.corrWith? putcharW F4_putcharV F4_putcharM).toBool = true := by
      decide +kernel
    revert h; cases Equiv.Corr.corrWith? putcharW F4_putcharV F4_putcharM <;> simp [Except.toBool])

set_option maxRecDepth 10000 in
/-- **`R_F4` at `putchar.ll`'s real entry** (`R_F4_main0_real` at `putchar.ll`): Vellvm's run of
`putchar.ll` reaches `@main`'s body, and the entry pair (`mainPos0`, `entryMainV`, `entryL4` after
`initModule`) is in `R_F4`, at every oracle. -/
theorem putchar_main0 (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (_σ1 σ2 : state) (va : ptr) (s1 : St) (μ0 : MemMap) (n : Nat),
      TauTo (Equiv.Whole.runV F4_putcharP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      (haveI : Who := Who.main;
        (initModule F4_putcharM : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      R_F4 F4_putcharV putcharW F4_putcharM F s0.2.2 o μ0 (mainPos0 mainDef b0 s0 σ2 va)
        (entryMainV mainDef b0 s0 σ2 va) (entryL4 F4_putcharM o 0 F4_putcharM.funcs[0] [] s1 n) := by
  obtain ⟨F, fv, pa, s0, σ1, σ2, va, s1, μ0, n, h1, -, -, -, hi, hR⟩ :=
    R_F4_main0_real F4_putcharP F4_putcharM inF4_F4_putchar scalarParams_F4_putchar
      corrP_F4_putchar putcharW (lower_F4_putchar ▸ corrWith_putchar) mainDef 0 F4_putcharM.funcs[0]
      (by rw [lower_F4_putchar]; rfl)
      (by rw [lower_F4_putchar]; exact List.mem_of_getElem? (i := 0) (a := mainDef) rfl)
      (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel)
      (by rw [lower_F4_putchar]; decide +kernel) (by decide +kernel) (by rfl) (by rfl) b0 hb0
      (by decide +kernel) (by decide +kernel) o
  rw [lower_F4_putchar] at hR
  exact ⟨F, fv, pa, s0, σ1, σ2, va, s1, μ0, n, h1, hi, hR⟩

/-- **Rule 6 for `EndsF4.lib` at a reached position**: `putchar.ll`'s real
entry pair, which Vellvm's run of the program reaches, ends by `EndsF4.lib` (three times, the
segment being `@main`'s real entry block) over `EndsF4.ret`, writing `OK\n` (`[79, 75, 10]`) and
returning `3`, at every `LibOk` oracle. -/
theorem putchar_endsF4_main0 (o : Orc) (hok : LibOk F4_putcharM "putchar.ll" o) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ2 : state) (va : ptr) (s1 : St) (μ0 : MemMap) (n : Nat),
      TauTo (Equiv.Whole.runV F4_putcharP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      (haveI : Who := Who.main;
        (initModule F4_putcharM : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      ∃ (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos),
        EndsF4 F4_putcharV F F4_putcharM o μ0 (mainPos0 mainDef b0 s0 σ2 va)
          (entryMainV mainDef b0 s0 σ2 va) (entryL4 F4_putcharM o 0 F4_putcharM.funcs[0] [] s1 n)
          (.ret (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 3)) w st' s' μ' y { out := [79, 75, 10] }) := by
  obtain ⟨F, fv, pa, s0, _, σ2, va, s1, μ0, n, h1, hi, hR⟩ := putchar_main0 o
  exact ⟨F, fv, pa, s0, σ2, va, s1, μ0, n, h1, hi,
    putchar_endsF4_block corrWith_putchar hok hR rfl rfl rfl⟩

/-- The instance closed at the zero oracle. -/
theorem putchar_endsF4_main0_zero :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS)
      (σ2 : state) (va : ptr) (s1 : St) (μ0 : MemMap) (n : Nat),
      TauTo (Equiv.Whole.runV F4_putcharP)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      (haveI : Who := Who.main;
        (initModule F4_putcharM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      ∃ (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos),
        EndsF4 F4_putcharV F F4_putcharM Orc.zero μ0 (mainPos0 mainDef b0 s0 σ2 va)
          (entryMainV mainDef b0 s0 σ2 va)
          (entryL4 F4_putcharM Orc.zero 0 F4_putcharM.funcs[0] [] s1 n)
          (.ret (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 3)) w st' s' μ' y { out := [79, 75, 10] }) :=
  putchar_endsF4_main0 Orc.zero (libOk_zero _ _)

/-! ## Mutation: a failed first write (`orcW 1`) -/

/-- LLVM2Lean's whole run of `putchar.ll` at `orcW 1` (not `LibOk`): the first `putchar`'s write
fails with the empty prefix, the next two write `K` and `\n` (kernel evaluation of the driver). -/
theorem exec_orcW :
    ∃ y o', Exec.run {} F4_putcharM (Exec.callSetup F4_putcharM 0 []) (LibIOF4Examples.orcW 1)
      (fun _ _ _ => ()) 1000 () = (.done #[Event.out 1 [], Event.out 1 [75], Event.out 1 [10]] y, o') := by
  have h : (match Exec.run {} F4_putcharM (Exec.callSetup F4_putcharM 0 []) (LibIOF4Examples.orcW 1)
      (fun _ _ _ => ()) 1000 () with
    | (.done out _, _) => decide (out = #[Event.out 1 [], Event.out 1 [75], Event.out 1 [10]])
    | _ => false) = true := by decide +kernel
  split at h
  · rename_i out y o' heq
    simp only [decide_eq_true_eq] at h
    subst h
    exact ⟨y, o', heq⟩
  · cases h

/-- At `orcW 1`, every finished call of `@main` after `initModule` emits a prefix of
`[out 1 [], out 1 [75], out 1 [10]]` (`exec_orcW`, through `runAt_of_done`). -/
theorem call_orcW_prefix {s1 : St}
    (hi : (haveI : Who := Who.main;
      (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } =
        .ret [] (.ok (), s1)))
    {l : List Event} {r : Except Outcome Ret × St}
    (hc : (haveI : Who := Who.main; (Module.call {} F4_putcharM ⟨.fn 0, [], [], {}⟩ : M Ret)).run
      (LibIOF4Examples.orcW 1) s1 = .ret l r) :
    ∃ l', l ++ l' = [Event.out 1 [], Event.out 1 [75], Event.out 1 [10]] := by
  letI : Who := Who.main
  obtain ⟨y, o', he⟩ := exec_orcW
  have h1 := Exec.runAt_of_done {} F4_putcharM 0 [] _ _ _ _ _ _ _ he
  rw [← Equiv.Whole.Glue.runL_nil] at h1
  unfold Equiv.Whole.runL runSetup Equiv.Whole.mainSetupG at h1
  rw [bind_assoc, SemM.run_bind, show St.init = ({ mem := Mem.empty } : St) from rfl, hi] at h1
  simp only [T.ret_bind, T.prepend_nil, pure_bind] at h1
  rw [runM_call_rootStack, SemM.run_bind, hc] at h1
  obtain ⟨r1, s'⟩ := r
  cases r1 with
  | error e =>
    simp only [T.ret_bind, Functor.map, T.bind, T.prepend] at h1
    injection h1 with h1
    exact ⟨[], by simpa using h1⟩
  | ok a =>
    simp only [T.ret_bind] at h1
    revert h1
    cases (SemM.run (runM (sem {} F4_putcharM) (MState.ret a rootStack)) (LibIOF4Examples.orcW 1) s') with
    | ret l2 _ =>
      intro h1
      simp only [T.prepend, Functor.map, T.bind] at h1
      injection h1 with h1
      exact ⟨l2, by simpa using h1⟩
    | div _ =>
      intro h1
      simp only [T.prepend, Functor.map, T.bind] at h1
      cases h1

/-- **Mutation** (rule 6): at `orcW 1`, which is not `LibOk` (`LibIOF4Examples.not_libOk_orcW`),
the same segment (`@main`'s entry pair after `initModule`, any Vellvm side) has no `EndsF4` end
returning with output `OK\n`, whatever the value: by `EndsF4.sem` LLVM2Lean's rest would emit
events whose output is `[79, 75, 10]`, but every finished call emits a prefix of
`out 1 [], out 1 [75], out 1 [10]` (`call_orcW_prefix`), whose output is at most `K\n`. -/
theorem not_putchar_endsF4_orcW {s1 : St}
    (hi : (haveI : Who := Who.main;
      (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } =
        .ret [] (.ok (), s1)))
    (n : Nat) (F : FTab) (μ : MemMap) (x : VPos) (cv : SegV) (v : dvalue) (w : Val) (st' : FusedS)
    (s' : St) (μ' : MemMap) (y : VPos) :
    ¬ EndsF4 F4_putcharV F F4_putcharM (LibIOF4Examples.orcW 1) μ x cv
        (entryL4 F4_putcharM (LibIOF4Examples.orcW 1) 0 F4_putcharM.funcs[0] [] s1 n)
        (.ret v w st' s' μ' y { out := [79, 75, 10] }) := by
  intro h
  obtain ⟨-, -, -, ⟨l, hl, hev⟩, -⟩ := h.sem
  have hnr : NorecOK F4_putcharM 0 s1 := NorecOK.of_not_mem (by
    have h0 : (match (haveI : Who := Who.main; (initModule F4_putcharM : M Unit)).run
        (LibIOF4Examples.orcW 1) { mem := Mem.empty } with
        | .ret _ (_, s) => decide (s.active = []) | _ => false) = true := by decide +kernel
    rw [hi] at h0
    simp only [decide_eq_true_eq] at h0
    simp [h0])
  rw [restL_entryL4] at hl
  have hc := (Equiv.Whole.GlueF1.callL_eq F4_putcharM (LibIOF4Examples.orcW 1) (g := 0)
    (fng := F4_putcharM.funcs[0]) (vs := []) (tys := []) n rfl (by decide +kernel) hnr).trans hl
  obtain ⟨l', hl'⟩ := call_orcW_prefix hi hc
  have hlen : l.length ≤ 3 := by have := congrArg List.length hl'; simp at this; omega
  have hpre : l = [] ∨ l = [Event.out 1 []] ∨ l = [Event.out 1 [], Event.out 1 [75]] ∨
      l = [Event.out 1 [], Event.out 1 [75], Event.out 1 [10]] := by
    match l, hl' with
    | [], _ => exact .inl rfl
    | [a], h => simp at h; exact .inr (.inl (by rw [h.1]))
    | [a, b], h => simp at h; exact .inr (.inr (.inl (by rw [h.1, h.2.1])))
    | [a, b, c], h => simp at h; exact .inr (.inr (.inr (by rw [h.1, h.2.1, h.2.2.1])))
    | _ :: _ :: _ :: _ :: _, h => simp at h
  rcases hpre with rfl | rfl | rfl | rfl <;> revert hev <;> decide +kernel

/-- `hi` of `not_putchar_endsF4_orcW` holds: `initModule` finishes at `orcW 1` (kernel). So the
mutation is about a real post-`initModule` state, closed form `not_putchar_endsF4_orcW_closed`. -/
theorem init_orcW : ∃ s1 : St, (haveI : Who := Who.main;
    (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } =
      .ret [] (.ok (), s1)) := by
  letI : Who := Who.main
  have h : (match (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } with
      | .ret [] (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i s1 heq; exact ⟨s1, heq⟩
  · cases h

/-- Closed mutation: there is a real post-`initModule` state at `orcW 1` from which `@main`'s entry
pair has no `EndsF4` end returning with output `OK\n`. -/
theorem not_putchar_endsF4_orcW_closed : ∃ s1 : St, (haveI : Who := Who.main;
    (initModule F4_putcharM : M Unit).run (LibIOF4Examples.orcW 1) { mem := Mem.empty } =
      .ret [] (.ok (), s1)) ∧
    ∀ n F μ x cv v w st' s' μ' y, ¬ EndsF4 F4_putcharV F F4_putcharM (LibIOF4Examples.orcW 1) μ x cv
        (entryL4 F4_putcharM (LibIOF4Examples.orcW 1) 0 F4_putcharM.funcs[0] [] s1 n)
        (.ret v w st' s' μ' y { out := [79, 75, 10] }) := by
  obtain ⟨s1, hi⟩ := init_orcW
  exact ⟨s1, hi, fun n F μ x cv v w st' s' μ' y => not_putchar_endsF4_orcW hi n F μ x cv v w st' s' μ' y⟩

end Chain

end Equiv.Whole.LibEndsF4Reached
