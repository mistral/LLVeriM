import Equiv.Whole.GlueF5Step
import Equiv.Whole.LibEndsF4Examples

/-!
# F5's ending and non-ending pairs (statements)

The F5 twins of `GlueF4`'s `EndsF4`/`SemF4`/`EndsF4.sem`/`NoEndF4`/`noEndF4_step`/`noEndF4_div`, over
F5's step `GlueF5Step.StepF5`. The changes from F4:

* F5's run machine: `S5s q F`/`S5 q F` (`GlueF5Step`, `RelF5Det`) for `VSteps4 q F`/`VStep4 q F`;
* the return hook: `GlueF5Step.RetK5 q F Rq o μ' y s'` (F4's `HeapRetLog4` at `s'.mem` and the
  oracle invariant `OracleFrom (S5 q F) Rq o y` at the returning state's counter) for
  `HeapRetLog4 q F μ' y s'.mem`, as in `StepF5`'s alternatives 1 and 4. So `EndsF5`/`SemF5` take
  the request map `Rq`;
* the excused Vellvm segment: `GlueF5Step.ExcusedV5` (F4's `Bad4` along `S5s`) for `ExcusedV4`.

Everything else is F4's: `ResF4`, jumps under `declFix m` (`jumpL4`, which is `StepF5`'s `κ`), calls
entering at `entryL4`, library calls with output, LLVM2Lean's `OutL` steps and `GlueF4.G3`'s orbit
lemmas, and the oracle side condition `hLo : ∀ cl, ¬ ExcusedL4 o cl` (from `LibOk`,
`GlueF4.libOk_not_excusedL4`; F5's witness is `LibOk` by `GlueF5Step.oracleF5_spec`).
`EndsF5.toF4` forgets the counter: an F5 end is an F4 end, so F4's facts about ends apply.

**Status:** statements.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv MemF3)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt RunsTo)
open Equiv.Whole.RelF5 (S5 OracleFrom)
open Equiv.Whole.GlueF5Step (S5s RetK5 ExcusedV5 StepF5)
open Equiv.Ops.FOracle (Req)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.EndsF5

section Ends
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_ret rK_jump rK_call rK_resume restL restL_blockL callee_enter)
open Equiv.Whole.GlueF3 (LogMatch StackLogged AlignInv StackKept FixedKept callL_eqR ArgsOKrP)
open Equiv.Whole.GlueF4 (ResF4 jumpL4 entryL4 restL_jumpL4 restL_entryL4 HeapRetLog4 libCallLaw_rK
  callUbLaw_rK restL_thenL events_prepend events_out1 OutTo declFix)

/-- **A related pair that ends**, F5: `GlueF4.EndsF4` over F5's machine (`S5s`/`S5` for `VSteps4`/`VStep4`),
with `RetK5` (F4's `HeapRetLog4` and the oracle invariant `OracleFrom` at the returning state's
counter) for `HeapRetLog4` at a return. Jumps and calls run under `declFix m` (`jumpL4`/`entryL4`),
which is `StepF5`'s `κ`. -/
inductive EndsF5 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc) (Rq : VPos → List Req) :
    MemMap → VPos → SegV → SegL → ResF4 → Prop
  | ret {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS}
      {s' : St} {μ' : MemMap} {y : VPos} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → μ.Le μ' → ValRel μ'.ι cv.dt v w →
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) →
      StackKept cl.s0.mem s'.mem → FixedKept cl.s0.mem s'.mem → GlueF4.CalleeKeep4Os cl.s0 s' →
      s'.accessFree = true →
      S5s q F x y → y.callers = x.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      Equiv.Whole.RunHypF3.LogExt x.log y.log → LogMatch μ' y s'.mem → StackLogged μ' y s'.mem →
      (AlignInv μ' y s'.mem ∧ RetK5 q F Rq o μ' y s') → EndsF5 q F m o Rq μ x cv cl (.ret v w st' s' μ' y {})
  | ub {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        CallUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) →
      EndsF5 q F m o Rq μ x cv cl (.ub msg msg' s' {})
  | jump {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp}
      {st' : FusedS} {j' : Label × Env} {s' : St} {n : Nat} {res : ResF4} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) → μ.Le μ' →
      S5s q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF5 q F m o Rq μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res →
      EndsF5 q F m o Rq μ x cv cl res
  | callRet {μ μ1 μ' : MemMap} {x x1 y x2 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n n' : Nat} {v : dvalue} {w : Val} {st2 : FusedS} {s2 : St}
      {fm : Vellvm.Semantics.Implementations.Memory.Frame} {wc : Out} {res : ResF4} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).1 = [] →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → S5s q F x x1 → x1.callers.length = x.callers.length + 1 →
      Equiv.Whole.RunHypF3.LogExt x.log x1.log →
      EndsF5 q F m o Rq μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ret v w st2 s2 μ' y wc) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      S5 q F y x2 → x2.callers = x.callers → Equiv.Whole.RunHypF3.LogExt y.log x2.log →
      EndsF5 q F m o Rq μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res →
      EndsF5 q F m o Rq μ x cv cl (res.pre wc)
  | callUB {μ μ1 : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {msg : string} {msg' : String} {s2 : St} {wc : Out} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → S5s q F x x1 →
      EndsF5 q F m o Rq μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ub msg msg' s2 wc) →
      EndsF5 q F m o Rq μ x cv cl (.ub msg msg' s2 wc)
  | lib {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv} {fv : dvalue}
      {args : List (dtyp × dvalue)} {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 st2 : FusedS}
      {bs : List Vellvm.Semantics.VellvmIntegers.int8} {v : dvalue}
      {d : DeclId} {vs : List Val} {tys : List Ty} {site : FnAttrs} {w : Val} {s1 s2 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {res : ResF4} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1) ∧
        ∃ k' : Unit → MCFGbot O,
          TauTo (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)
            (Vis (.inl1 (IO_stdout bs)) k') ∧
          TauTo (k' ()) (r.run (ITree.bind (kV (.inr v)) k) st2)) →
      (∀ X, cl.run X = thenL ((haveI : Who := Who.main; Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1) (kL X)) →
      (haveI : Who := Who.main;
        (Module.call {} m ⟨.decl d, vs, tys, site⟩).run o s1 =
          .ret [Event.out 1 (Equiv.V.bytes bs)] (.ok (.ret w), s2)) →
      μ.Le μ' → S5s q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF5 q F m o Rq μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res →
      EndsF5 q F m o Rq μ x cv cl (res.pre { out := Equiv.V.bytes bs })

/-- What an ending pair means on both sides, F5: `GlueF4.SemF4` over F5's machine, with `RetK5` at the
returning position. -/
def SemF5 (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp) (Rq : VPos → List Req) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) : ResF4 → Prop
  | .ret v w st' s' μ' y wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∃ l, restL m o cl = .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none)) ∧ FrameBack cl.s0 s' ∧
    μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧ StackKept cl.s0.mem s'.mem ∧
    FixedKept cl.s0.mem s'.mem ∧ GlueF4.CalleeKeep4Os cl.s0 s' ∧ s'.accessFree = true ∧
    S5s q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
    (AlignInv μ' y s'.mem ∧ RetK5 q F Rq o μ' y s')
  | .ub msg msg' s' wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (raiseUB msg)) ∧
    ∃ l, restL m o cl = .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none)


/-- **Soundness of `EndsF5`** (`GlueF4.EndsF4.sem` over F5's machine). -/
theorem EndsF5.sem {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF4}
    (h : EndsF5 q F m o Rq μ x cv cl res) : SemF5 F m o q Rq μ x cv cl res := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI =>
    refine ⟨fun K => ?_, hRF, hgl, ⟨[], ?_, rfl⟩, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI⟩
    · rw [tv_eq]; refine OutTo.of_TauTo ((hV (rK F K) rfl _).trans (.of_eq ?_)); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, [], ?_, rfl⟩
    · rw [tv_eq]
      exact OutTo.of_TauTo (hV (rK F K) rfl (Equiv.Whole.GlueF3.memUbLaw_rK F K)
        (Equiv.Whole.GlueF3.intrUbLaw_rK F K) (callUbLaw_rK F K) _)
    · unfold restL; rw [hL]; rfl
  | @jump μ μ' x x' cv cl tgt b st' j' s' n res hb hV hL hle hxx hxc hxl _ ih =>
    have hrest : restL m o cl = restL m o (jumpL4 m o cl j' s' n) := by
      rw [restL_jumpL4, restL_blockL]; unfold restL; rw [hL]; simp only [T.ret_bind, T.prepend_nil]; rfl
    have hVj : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)) (w : Out),
        OutTo (tv F (jumpV cv tgt b st') K) w t → OutTo (tv F cv K) w t := by
      intro T K t w ht
      rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau ht
    cases res with
    | ret v w st2 s2 μ2 y wo =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hRF, hgl, hrest ▸ hL', hFB, hle.trans hle', hval, hMI, hSK,
        hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s2 wo =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hrest ▸ hL'⟩
  | @callRet μ μ1 μ' x x1 y x2 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2
      fm wc res hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    obtain ⟨hVc, ⟨⟨fm', hfm'⟩, hls⟩, -, ⟨lc, hLc, hEc⟩, -, hlec, -, -, -, -, -, -, hx1y, -, -, -, hl1y, -, -, -⟩ := ihc
    have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.ok (.ret w), s2) := by
      rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
    have hrest := restL_thenL m o (cl := cl) hL hcall n'
    have hVc' : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
        OutTo (tv F cv K) wc (ITree.Tau (tv F { cv with seg := kV (.inr v), st := retSt st1 st2 fm } K)) := by
      intro T K
      rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_call]
      refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
        (OutTo.post (hVc _) ?_))
      refine (Run_retK (VRunner (mcfg_ctx F) T) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans (.of_eq ?_)
      exact rK_resume F K cv kV (.inr v) _
    have hxx2 : S5s q F x x2 := hxx1.trans (hx1y.trans (Equiv.Whole.GlueF5Step.S5s.single hyx2))
    cases res with
    | ret v' w' st' s' μ2 y' wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hRF, hgl,
        hrest ▸ events_prepend hEc hL' hE', hFB,
        hle1.trans (hlec.trans hle'), hval, hMI, hSK, hFK, hKG, hAF, hxx2.trans hxy, hyc.trans hx2c, hyt, hrt,
        (hxl1.trans (hl1y.trans hyl2)).trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hrest ▸ events_prepend hEc hL' hE'⟩
  | @callUB μ μ1 x x1 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2 wc
      hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL _ _ _ ihc =>
    obtain ⟨hVc, lc, hLc, hEc⟩ := ihc
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_call]
      exact .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _) (hVc _))
    · have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.error (.ub msg'), s2) := by
        rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
      refine ⟨lc, ?_, hEc⟩
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_ret, List.append_nil]
      show T.prepend lc (T.ret [] _) = _
      rw [T.prepend_ret, List.append_nil]
  | @lib μ μ' x x' cv cl dt' cc fv args kV st1 st2 bs v d vs tys site w s1 s2 kL n res hV hL hcall hle hxx
      hxc hxl _ ih =>
    have hrest := restL_thenL m o (cl := cl) hL hcall n
    have hVl : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)) (wo : Out),
        OutTo (tv F { cv with seg := kV (.inr v), st := st2 } K) wo t →
        OutTo (tv F cv K) ({ out := Equiv.V.bytes bs } ++ wo) t := by
      intro T K t wo ht
      obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
      rw [tv_eq]
      refine OutTo.pre (h1.trans h2) (.out (OutTo.pre h3 ?_))
      rw [tv_eq] at ht; exact ht
    cases res with
    | ret v' w' st' s' μ2 y wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hRF, hgl, hrest ▸ events_prepend (events_out1 _) hL' hE', hFB,
        hle.trans hle', hval, hMI, hSK, hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE,
        hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hrest ▸ events_prepend (events_out1 _) hL' hE'⟩

/-- **An F5 end is an F4 end** (the counter forgotten: `S5s.vsteps4`, `S5.vstep4`, `RetK5`'s first
conjunct), so F4's facts about ends (`GlueF4.EndsF4.sem`, …) apply. -/
theorem EndsF5.toF4 {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF4}
    (h : EndsF5 q F m o Rq μ x cv cl res) : Equiv.Whole.GlueF4.EndsF4 q F m o μ x cv cl res := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI =>
    exact .ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy.vsteps4 hyc hyt hrt hLE hLM hSL
      ⟨hAI.1, hAI.2.1⟩
  | ub hV hL => exact .ub hV hL
  | jump hb hV hL hle hxx hxc hxl _ ih => exact .jump hb hV hL hle hxx.vsteps4 hxc hxl ih
  | callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hx1c hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    exact .callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1.vsteps4 hx1c hxl1 ihc
      hfm (Equiv.Whole.RelF5.S5.vstep4 hyx2) hx2c hyl2 ih
  | callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ ihc =>
    exact .callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1.vsteps4 ihc
  | lib hV hL hcall hle hxx hxc hxl _ ih => exact .lib hV hL hcall hle hxx.vsteps4 hxc hxl ih

/-- **The oracle invariant at an ending return**: a pair that ends by returning at `y` with
LLVM2Lean's state `s'` leaves the oracle answering Vellvm's run from `y` at `s'`'s counter (the
caller's resume reads it). -/
theorem EndsF5.ret_oracle {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS} {s' : St}
    {μ' : MemMap} {y : VPos} {wo : Out}
    (h : EndsF5 q F m o Rq μ x cv cl (.ret v w st' s' μ' y wo)) :
    OracleFrom (S5 q F) Rq o y (FVM.HasTicks.tick s' .int) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK⟩ := h.sem
  exact hK.2

/-- **A related pair that does not end**, F5 (`GlueF4.NoEndF4` over `EndsF5`), at a position
satisfying `P` (F5's reachability in the glue). -/
def NoEndF5 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc) (Rq : VPos → List Req)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  R μ x cv cl ∧ P x ∧ ¬ ∃ res, EndsF5 q F m o Rq μ x cv cl res

/-- F3's excused alternative along F5's machine (`StepF5G`'s alternative 5 inside `StepF5`) is F5's
(`Bad4`'s first disjunct; `GlueF4.excusedVG_excusedV4` over `S5s`). -/
theorem excusedVG_excusedV5 {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : Equiv.Whole.RunHypF3.ExcusedVG (S5s q F) F x cv) : ExcusedV5 q F x cv := by
  let ⟨y, hxy, hs, hb⟩ := h
  exact ⟨y, hxy, hs, .inl (Equiv.Whole.GlueF4.bad_withLogG hb)⟩

end Ends

namespace G3
open Equiv.Whole.GlueF1 (tv restL)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.GlueF4.G3 (OutToP OutL)

/-- **A pair that never ends steps** to another that never ends, F5 (`GlueF4.G3.noEndF4_step` over
`StepF5`): on both sides with the same output, Vellvm's tree crossing at least one node. The excused
alternatives are refuted by `hPx` (`ExcusedV5`, and F3's `ExcusedVG` along `S5s` through
`excusedVG_excusedV5`) and by `hLo` (`ExcusedL4`). -/
theorem noEndF5_step {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q Rq R μ x cv cl)
    (hPs : ∀ {a b}, P a → S5s q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV5 q F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF5 q F m o Rq R P μ x cv cl) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF5 q F m o Rq R P μ' x' cv' cl' ∧ OutL m o cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') := by
  open Equiv.Whole.GlueF1 (tv_eq rK rK_jump rK_call rK_resume callee_enter) in
  open Equiv.Whole.GlueF3 (callL_eqR) in
  open Equiv.Whole.GlueF4 (entryL4 jumpL4 restL_entryL4 libCallLaw_rK events_out1 declFix) in
  open Lean.Order in
  (
    obtain ⟨hRc, hPx0, hne⟩ := h
    rcases hR μ x cv cl hRc with
      ((⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
        hLE, hLM, hSL, hAI⟩ |
      ⟨msg, msg', s', hV, hL⟩ |
      ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
        hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
      hex) | hex4 | hlib | hexl | ⟨msg, msg', s', hVu, hLu⟩)
    · exact absurd ⟨_, EndsF5.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI⟩
        hne
    · exact absurd ⟨_, EndsF5.ub (fun r hr h1 h2 _ => hV r hr h1 h2) hL⟩ hne
    · have hne' : ¬ ∃ res, EndsF5 q F m o Rq μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res :=
        fun ⟨res, he⟩ => hne ⟨res, EndsF5.jump hb hV hL hle hxx hxc hxl he⟩
      refine ⟨_, _, _, _, [], {}, ⟨hRt, hPs hPx0 hxx, hne'⟩, .inl ⟨j', s', n, hL, rfl, rfl⟩, rfl,
        fun K => ⟨K, ?_⟩⟩
      rw [tv_eq]
      refine OutToP.pre (hV (rK F K) rfl _) ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau (.refl _)
    · have hPx1 : P x1 := hPs hPx0 hxx1
      by_cases hE : ∃ res, EndsF5 q F m o Rq μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n0) res
      · obtain ⟨res, hE⟩ := hE
        cases res with
        | ub msg msg' s2 wc =>
          exact absurd ⟨_, EndsF5.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
        | ret v w st2 s2 μ' y wc =>
          obtain ⟨hVc, ⟨⟨fm, hfm⟩, hls⟩, hgl, ⟨lc, hLc, hEc⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hx1y,
            hyc, hyt, hrt, hLE, hLM, hSL, hAI⟩ := hE.sem
          obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
            hres μ' v w st2 fm s2 y hle' hval hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
              hLE hLM hSL hAI.1 hAI.2
          have hne' : ¬ ∃ res, EndsF5 q F m o Rq μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
              { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
            fun ⟨res, he⟩ => hne ⟨_, EndsF5.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
              hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
          have hcall : (haveI : Who := Who.main; Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 =
              .ret lc (.ok (.ret w), s2) := by
            show Equiv.Whole.GlueF1.callL m o g vs tys s1 = _
            rw [callL_eqR m o n0 hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
          refine ⟨_, _, _, _, lc, wc, ⟨hR', hPs hPx1 (hx1y.trans (Equiv.Whole.GlueF5Step.S5s.single hyx2)), hne'⟩,
            .inr (.inr ⟨fun X => (X ⟨.fn g, vs, tys, {}⟩).run o s1, kL, w, s2, n', hL,
              fun X hX => SemM.run_le (hX _) o s1, hcall, hn', rfl⟩), hEc, fun K => ⟨K, ?_⟩⟩
          refine OutToP.of_tau ?_
          rw [tv_eq]
          refine OutTo.pre (hV (rK F K) rfl _) ?_
          rw [rK_call]
          refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
            (OutTo.post (hVc _) ?_))
          refine (Run_retK (VRunner (mcfg_ctx F) _) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans
            (.of_eq ?_)
          exact rK_resume F K cv kV (.inr v) _
      · refine ⟨_, _, _, _, [], {}, ⟨hent, hPx1, hE⟩,
          .inr (.inl ⟨g, fng, vs, tys, s1, n0, kL, hg, hok, hrn, hA, hnr, hL, rfl, rfl⟩), rfl,
          fun K => ?_⟩
        have h1 := hV (rK F K) rfl (fun x => ITree.bind (Equiv.Whole.GlueF1.ocfgK cv.bmap cv.va cv.cur x)
          Equiv.Whole.GlueF1.cfgK)
        rw [rK_call, ← tv_eq] at h1
        exact ⟨_, OutToP.pre h1 (.tau (OutTo.of_TauTo
          (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)))⟩
    · exact absurd (excusedVG_excusedV5 hex) (hPx cv hPx0)
    · exact absurd hex4 (hPx cv hPx0)
    · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, hfv,
        hld, hdc, hbi, hL, hcall, μ', x', hle, hxx, hxc, hxl, n, hn, hR'⟩ := hlib
      have hne' : ¬ ∃ res, EndsF5 q F m o Rq μ' x' { cv with seg := kV (.inr v), st := st2 }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n } res :=
        fun ⟨res, he⟩ => hne ⟨_, EndsF5.lib hV hL hcall hle hxx hxc hxl he⟩
      refine ⟨_, _, _, _, _, _, ⟨hR', hPs hPx0 hxx, hne'⟩,
        .inr (.inr ⟨fun _ => _, kL, w, s2, n, hL, fun _ _ => PartialOrder.rel_refl, hcall, hn, rfl⟩),
        events_out1 _, fun K => ⟨K, ?_⟩⟩
      obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
      rw [tv_eq]
      have := OutToP.pre (h1.trans h2) (.out (w := {}) (OutTo.pre h3 (.refl _)))
      rw [Equiv.Whole.GlueF4.Out.append_empty'] at this
      rw [tv_eq]; exact this
    · exact absurd hexl (hLo cl)
    · exact absurd ⟨_, EndsF5.ub hVu hLu⟩ hne)

/-- **A pair that never ends diverges on both sides with the same output**, F5
(`GlueF4.noEndF4_div` over `StepF5`): LLVM2Lean's rest of the segment diverges with some stream `s`
in scope, and Vellvm's tree, under any continuation, diverges with an output chain of the same
limit. -/
theorem noEndF5_div {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF5 F m o q Rq R μ x cv cl)
    (hPs : ∀ {a b}, P a → S5s q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV5 q F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF5 q F m o Rq R P μ x cv cl) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  open Equiv.Whole.GlueF4.G3 (restL_eq_div streamOut_Lim_ok orb orb_succ' ObsV_div_of_chain sameLimit_Lim) in
  open Equiv.Whole.GlueF4 (callInduct_declFix declFix_call) in
  (
    let β : Type _ := {t : MemMap × VPos × SegV × SegL // NoEndF5 q F m o Rq R P t.1 t.2.1 t.2.2.1 t.2.2.2}
    have hst : ∀ a : β, ∃ (a' : β) (l : List Event) (w : Out),
        OutL m o a.1.2.2.2 l a'.1.2.2.2 ∧ L.events l = (w, none) ∧
        ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
          OutToP (tv F a.1.2.2.1 K) w (tv F a'.1.2.2.1 K') := fun a => by
      obtain ⟨μ', x', cv', cl', l, w, hN, hO, he, hV⟩ := noEndF5_step hR hPs hPx hLo a.2
      exact ⟨⟨(μ', x', cv', cl'), hN⟩, l, w, hO, he, hV⟩
    let nx : β → β := fun a => Classical.choose (hst a)
    let l : β → List Event := fun a => Classical.choose (Classical.choose_spec (hst a))
    let W : β → Out := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hst a)))
    have hsp := fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hst a)))
    have hO : ∀ a, OutL m o a.1.2.2.2 (l a) (nx a).1.2.2.2 := fun a => (hsp a).1
    have hev : ∀ a, L.events (l a) = (W a, none) := fun a => (hsp a).2.1
    have hV : ∀ a {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F a.1.2.2.1 K) (W a) (tv F (nx a).1.2.2.1 K') := fun a => (hsp a).2.2
    let a0 : β := ⟨(μ, x, cv, cl), h⟩
    obtain ⟨s, hs, rfl⟩ := restL_eq_div (fun a : β => a.1.2.2.2) nx l (callInduct_declFix m) (declFix_call m) hO a0
    refine ⟨_, hs, streamOut_Lim_ok nx l W hev a0, fun {T} K k => ?_⟩
    let Ks : Nat → (exc ⊕ dvalue → CFGtop T) := fun i =>
      Nat.rec K (fun j Kj => Classical.choose (hV (orb nx a0 j) Kj)) i
    have hT : ∀ i, OutToP (ITree.bind (tv F (orb nx a0 i).1.2.2.1 (Ks i)) k) (W (orb nx a0 i))
        (ITree.bind (tv F (orb nx a0 (i + 1)).1.2.2.1 (Ks (i + 1))) k) := fun i => by
      rw [orb_succ']
      exact (Classical.choose_spec (hV (orb nx a0 i) (Ks i))).bind_left k
    obtain ⟨ws, hObs, h1, h2⟩ := ObsV_div_of_chain _ _ hT
    exact ⟨_, hObs, sameLimit_Lim nx l W hev a0 ws h1 h2⟩)

end G3
/-! ## Rule 6: instances and mutations

The table and the segment are `LibEndsF4Examples`' (`entry_f4.ll`, declaration 0 is `putchar`):
Vellvm's `putchar(i32 65)` then UB, against LLVM2Lean's call of declaration 0 then UB. -/

namespace Examples
open Equiv.Whole.GlueF4 (ResF4)
open Equiv.Whole.LibEndsF4Examples (callA kVub kLub tgtA bsA vA bytes_A)
open Equiv.Ops.MemInvInitF4Examples (mP qP)

local instance : Who := Who.main

/-- **Instance**: at a `LibOk` oracle, for every request map `Rq`, the segment ends through
`EndsF5.lib` (at `S5s.refl`) writing `A`, with an `EndsF5.ub` tail (`LibEndsF4Examples.lib_A` over
F5's machine). -/
theorem lib_A5 (F : FTab) (fv : dvalue)
    (hl : lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int
      Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (o : Orc) (hok : Equiv.Whole.LibOk mP "entry_f4.ll" o) (s1 : St) (hK : s1.acts.all (·.kindsFree) = true)
    (hos : s1.os.started = false)
    (Rq : VPos → List Req) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (msg : string) (msg' : String)
    (hseg : cv.seg = Vis (.inl1 (callA fv)) (kVub msg)) :
    ∃ s2, EndsF5 qP F mP o Rq μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run o s1) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  open Vellvm.Numeric in
  (
    obtain ⟨_w, s2, hc, -⟩ := Equiv.Whole.LibIOF4.V.putchar_call_bytes mP "entry_f4.ll" 0 (mP.decls[0]!) (Integers.repr 32 65)
      [.int 32] {} o s1 hok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hK (by decide +kernel) hos
    refine ⟨s2, ?_⟩
    rw [← bytes_A]
    refine EndsF5.lib (dt' := DTYPE_Base (DTYPE_I 32)) (cc := CC_Ccc) (fv := fv)
      (args := [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 65)))])
      (kV := kVub msg) (st1 := cv.st) (st2 := cv.st) (v := vA) (kL := kLub msg') (n := cl.fuel)
      (μ' := μ) (x' := x) ?_ (fun _ => rfl) hc (Equiv.Bridge.MemMap.Le.refl μ) ((S5s.refl x)) rfl
      (Equiv.Whole.RunHypF3.LogExt.refl _) ?_
    · intro T O r hctx hlaw k
      refine ⟨by rw [hseg, bind_vis]; exact .refl _, ?_⟩
      have hspec : CallOutSpec r.ctx (callA fv) cv.st bsA (.inr vA) cv.st := by
        rw [hctx]
        exact Equiv.Whole.RelF4.putchar_spec F fv hl hnull (DTYPE_Base (DTYPE_I 32))
          (DTYPE_Base (DTYPE_I 32)) CC_Ccc (Integers.repr 32 65) cv.st
      exact hlaw _ _ _ _ _ _ hspec
    · refine EndsF5.ub (fun r _ _ _ _ k => ?_) (fun _ => rfl)
      exact .of_eq (TauTo_raiseUB_bind r msg k _))

/-- **Closed instance**: `lib_A5` at the zero oracle, from LLVM2Lean's state after `initModule mP`
and Vellvm's function table at `@main`'s entry (`LibEndsF4Examples.lib_A_zero`'s data). -/
theorem lib_A5_zero : ∃ (F : FTab) (fv : dvalue) (s1 : St),
    (LLVM2Lean.IR.initModule mP : M Unit).run Orc.zero St.init = .ret [] (.ok (), s1) ∧
    ∀ (Rq : VPos → List Req) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (msg : string)
      (msg' : String),
    cv.seg = Vis (.inl1 (callA fv)) (kVub msg) → ∃ s2,
    EndsF5 qP F mP Orc.zero Rq μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run Orc.zero s1) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  obtain ⟨F, fv, hl, hnull⟩ := Equiv.Whole.LibEndsF4Examples.entry_putchar
  obtain ⟨s1, hi⟩ := Equiv.Ops.MemInvInitF4Examples.initModule_P_o0
  have hK : s1.acts.all (·.kindsFree) = true := by
    have h : (match (LLVM2Lean.IR.initModule mP : M Unit).run Orc.zero St.init with
        | .ret _ (_, s) => s.acts.all (·.kindsFree) | _ => false) = true := by decide +kernel
    rw [show Equiv.Ops.MemInvInitF4Examples.o0 = Orc.zero from rfl] at hi
    rw [hi] at h; exact h
  -- `initModule` makes no system call: the OS stays `St.init`'s `.init {}` (llvm2lean
  -- `IR/Sem/State.lean:481`), whose `started` is `false` (fvm `Libraries/OS/State.lean:267`)
  have hos : s1.os.started = false := by
    have h : (match (LLVM2Lean.IR.initModule mP : M Unit).run Orc.zero St.init with
        | .ret _ (_, s) => !s.os.started | _ => false) = true := by decide +kernel
    rw [show Equiv.Ops.MemInvInitF4Examples.o0 = Orc.zero from rfl] at hi
    rw [hi] at h; simpa using h
  exact ⟨F, fv, s1, hi, fun Rq μ x cv cl msg msg' hseg =>
    lib_A5 F fv hl hnull Orc.zero (Equiv.Whole.libOk_zero _ _) s1 hK hos Rq μ x cv cl msg msg' hseg⟩

/-- **Mutation (the oracle)**: at `orcW 1` (not `LibOk`) LLVM2Lean's `putchar` writes nothing, and no
`EndsF5` derivation ends the segment with `lib_A5`'s result shape (`EndsF5.toF4` and
`LibEndsF4Examples.not_lib_A_fail`). -/
theorem not_lib_A5_fail (F : FTab) (Rq : VPos → List Req) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) (msg : string) (msg' : String) (s2 : St) :
    ¬ EndsF5 qP F mP (Equiv.Whole.LibIOF4Examples.orcW 1) Rq μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run (Equiv.Whole.LibIOF4Examples.orcW 1)
        Equiv.Whole.LibEndsF4Examples.s1W) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  intro h
  exact Equiv.Whole.LibEndsF4Examples.not_lib_A_fail F μ x cv cl msg msg' s2 h.toF4

/-- **Mutation (the counter)**: `EndsF5.ret` reads the oracle invariant. If the oracle answers
Vellvm's run from `y` at no counter, no F5 end returns at `y`, whatever F4 says. -/
theorem not_endsF5_ret {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS} {s' : St}
    {μ' : MemMap} {y : VPos} {wo : Out} (hno : ∀ k, ¬ OracleFrom (S5 q F) Rq o y k) :
    ¬ EndsF5 q F m o Rq μ x cv cl (.ret v w st' s' μ' y wo) := by
  intro h
  exact hno _ h.ret_oracle

/-- **Mutation (the relation)**: no pair is `NoEndF5` at the empty relation, so `noEndF5_step` and
`noEndF5_div` read `R`. -/
theorem not_noEndF5_false {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {Rq : VPos → List Req}
    {P : VPos → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} :
    ¬ NoEndF5 q F m o Rq (fun _ _ _ _ => False) P μ x cv cl := by
  intro h
  exact h.1

/-- **Instance**: `RetK5`'s oracle conjunct is satisfiable. On an `InF5D` program,
F4's return premises at `S5s.refl y` (`HeapRetLog4` for `RetK5`'s first conjunct) give an
`EndsF5.ret` end at the oracle that splices `oracleRun (S5 q F) Rq y` (`RelF5.oracleFrom_S5`) after
the returning state's counter (`GlueF5Step.oracleSplice`). -/
theorem endsF5_ret_oracleRun {q : mcfg dtyp} {F : FTab} {m : Module} {Rq : VPos → List Req}
    (hq : Equiv.Corr.InF5D q) {μ : MemMap} {y : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val}
    {st' : FusedS} {s' : St} {μ' : MemMap}
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st'))
    (hRF : Glue.RetFrame cv.s0 st') (hgl : st'.2.2 = cv.s0.2.2)
    (hL : ∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s'))
    (hFB : Equiv.Whole.GlueF1.FrameBack cl.s0 s') (hle : μ.Le μ') (hval : ValRel μ'.ι cv.dt v w)
    (hMI : ∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem)
    (hSK : Equiv.Whole.GlueF3.StackKept cl.s0.mem s'.mem) (hFK : Equiv.Whole.GlueF3.FixedKept cl.s0.mem s'.mem)
    (hKG : Equiv.Whole.GlueF4.CalleeKeep4Os cl.s0 s') (hAF : s'.accessFree = true)
    (hyt : y.top.code = []) (hrt : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st')
    (hLM : Equiv.Whole.GlueF3.LogMatch μ' y s'.mem) (hSL : Equiv.Whole.GlueF3.StackLogged μ' y s'.mem)
    (hAI : Equiv.Whole.GlueF3.AlignInv μ' y s'.mem) (hHR : Equiv.Whole.GlueF4.HeapRetLog4 q F μ' y s'.mem) :
    EndsF5 q F m (Equiv.Whole.GlueF5Step.oracleSplice Orc.zero (FVM.HasTicks.tick s' .int)
        (Equiv.Whole.RelF5.oracleRun (S5 q F) Rq y)) Rq μ y cv cl (.ret v w st' s' μ' y {}) := by
  refine EndsF5.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF (S5s.refl y) rfl hyt hrt
    (Equiv.Whole.RunHypF3.LogExt.refl _) hLM hSL ⟨hAI, hHR, ?_⟩
  intro rs z hrs j hj
  have h0 := Equiv.Whole.RelF5.oracleFrom_S5 (F := F) hq Rq y rs z hrs j hj
  simp only [Equiv.Whole.GlueF5Step.oracleSplice, Nat.zero_add] at h0 ⊢
  simp only [Nat.not_lt.2 (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left]
  exact h0

end Examples

end Equiv.Whole.EndsF5
