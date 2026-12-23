import Equiv.Whole.GlueF6Step
import Equiv.Whole.LibEndsF4Examples

/-!
# F6's ending and non-ending pairs

The F6 twins of `EndsF5`'s `EndsF5`/`SemF5`/`EndsF5.sem`/`NoEndF5`/`noEndF5_step`/`noEndF5_div`
(main's `Equiv/Whole/EndsF5.lean`, proved), over F6's step `GlueF6Step.StepF6`, copied with these
changes and no other edit:

* F6's run machine `F6.VSteps6 q F`/`F6.VStep6 q F` for `S5s q F`/`S5 q F`;
* the memory invariant `RelF6.MemF6` for `Ops.MemF3` at a return, and `RelF6.CalleeKeep6Os` for
  `GlueF4.CalleeKeep4Os` (`StepF6`'s alternatives 1 and 4);
* the return hook `GlueF6Step.RetK6 q F o` (F6's oracle invariant `OracleFrom6 … Rq6`, which has no
  request-map parameter) for `RetK5 q F Rq o`;
* the excused segment `GlueF6Step.ExcusedV6` (`Bad6` along `VSteps6`) for `ExcusedV5`;
* **one new premise**: `EndsF6.ret` takes `GlueF6Step.RetValOk6 w` (the returned LLVM2Lean value is
  not a provenance-free pointer, the caller's (L4)), and `SemF6`'s `.ret` case has the matching
  conjunct after `ValRel`. It is `StepF6`'s `wOk`, which `TermStepF6`'s `RetProd6` supplies.
* **the index `wild : Bool`**: `EndsF6`/`NoEndF6` take `StepF6`'s
  `wild` explicitly; the `ret` arm reads `RetValOk6 w wild`,
  `MemF6 … wild` and `RetK6 … wild`; the `callRet`/`callUB` arms read the callee entry's
  `GlueF6ArgsW.ArgsOKrP6 … wild` (StepF6G's `argsOk`). F6a's instances are at `false`.
* **the address agreement `Ad`**: `EndsF6`/`NoEndF6` take
  `MemF6`'s `Ad` explicitly after `wild` (an inductive's header cannot default it), and so does
  `SemF6`; only the `ret` arm reads it (`MemF6 … wild Ad`). `noEndF6_step`/`noEndF6_div` hold at
  any `Ad` (`StepF6 … wild (Rq := Rq) (Ad := Ad)`); the glue (`GlueF6`) uses `AddrAgreeNoArgv`,
  and the examples below are at it.
* **the request map `Rq`**: `EndsF6`
  takes it as a trailing defaulted index (`… res (Rq := Rq)`, every constructor binds `{Rq}`),
  read only by the `ret` arm's `RetK6 … wild (Rq := Rq)`; `SemF6`/`NoEndF6` take
  `(Rq := Rq6)` last. `SemF6`'s defaulted `Rq` precedes its `ResF4` argument, so a positional
  `res` needs `Rq` named (`SemF6 … wild Ad (Rq := Rq6) res`).

Proofs follow these changes: `EndsF6.ret_oracle` reads `RetK6`'s second conjunct (`hK.2.2.1`), and
`excusedVG_excusedV6` lands in `Bad6`'s first disjunct (`.inl (.inl …)`).

`EndsF6.toF4` forgets F6's machine and memory relation: an F6 end is an F4 end when the returning
memory is related by `MemF3` too, which F6 does not have (it drops `nofrag`), so it is not stated;
`EndsF6.sem` is what the glue uses.

**Rule 6** (section Examples): `EndsF5`'s examples over F6. `lib_A6`/`lib_A6_zero` are instances of
the `lib` and `ub` arms; `not_lib_A6_fail` (the oracle), `not_endsF6_ret` (the counter) and
`not_noEndF6_false` (the relation) are `EndsF5`'s mutations; `not_endsF6_retValOk` shows `EndsF6.ret`
reads the new `RetValOk6`. `endsF6_ret_oracleRun` is the oracle-closed instance of the `ret` arm
(`EndsF5.endsF5_ret_oracleRun` over F6): `RetK6`'s five conjuncts at a
returning position, its oracle conjunct from `F6Oracle.oracleFrom6_runAns6` with `readsDet6_VStep6`
(F5's instance had two conjuncts). `RetValOk6` has its own instance, `GlueF6Step.retValOk6_unit`.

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
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL)
open Equiv.Whole.GlueF3 (memAfter)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt RunsTo)
open Equiv.Whole.F6 (VStep6 VSteps6 OracleFrom6 Rq6 Req6)
open Equiv.Whole.RelF6 (MemF6 CalleeKeep6 CalleeKeep6Os AddrAgreeNoArgv)
open Equiv.Whole.GlueF6Step (RetK6 RetValOk6 RetValOk6V ExcusedV6 StepF6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6

theorem VSteps6.trans {q : mcfg dtyp} {F : FTab} {x y z : VPos} (h1 : VSteps6 q F x y)
    (h2 : VSteps6 q F y z) : VSteps6 q F x z := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact .step h (ih h2)

theorem VSteps6.single {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep6 q F x y) :
    VSteps6 q F x y :=
  .step h (.refl _)

end Equiv.Whole.F6

namespace Equiv.Whole.EndsF6

section Ends
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_ret rK_jump rK_call rK_resume restL restL_blockL callee_enter)
open Equiv.Whole.GlueF3 (LogMatch StackLogged AlignInv StackKept FixedKept)
open Equiv.Whole.GlueF4 (ResF4 jumpL4 entryL4 restL_jumpL4 restL_entryL4 HeapRetLog4 libCallLaw_rK
  callUbLaw_rK restL_thenL events_prepend events_out1 OutTo declFix)

/-- **A related pair that ends**, F6: `EndsF6.EndsF6` over F6's machine (`VSteps6`/`VStep6`), with
`MemF6` for `MemF3`, `CalleeKeep6Os` for `CalleeKeep4Os` and `RetK6` (`HeapRetLog4` and `OracleFrom6` at
the returning state's counter) for `RetK5`. Jumps and calls run under `declFix m`, `StepF6`'s `κ`. -/
inductive EndsF6 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc) (wild : Bool)
    (Ad : PtrMap → Mem → Prop) :
    MemMap → VPos → SegV → SegL → ResF4 → (Rq : VPos → List Req6 := Rq6) → Prop
  | ret {Rq : VPos → List Req6} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS}
      {s' : St} {μ' : MemMap} {y : VPos} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → μ.Le μ' → ValRel μ'.ι cv.dt v w → RetValOk6V v w wild →
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF6 μ' (memAfter cv.s0 st' fm) s'.mem wild Ad) →
      StackKept cl.s0.mem s'.mem → FixedKept cl.s0.mem s'.mem → CalleeKeep6Os cl.s0 s' →
      s'.accessFree = true →
      VSteps6 q F x y → y.callers = x.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      Equiv.Whole.RunHypF3.LogExt x.log y.log → LogMatch μ' y s'.mem → StackLogged μ' y s'.mem →
      (AlignInv μ' y s'.mem ∧ RetK6 q F o μ' y s' wild (Rq := Rq)) → EndsF6 q F m o wild Ad μ x cv cl (.ret v w st' s' μ' y {}) (Rq := Rq)
  | ub {Rq : VPos → List Req6} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        CallUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) →
      EndsF6 q F m o wild Ad μ x cv cl (.ub msg msg' s' {}) (Rq := Rq)
  | jump {Rq : VPos → List Req6} {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp}
      {st' : FusedS} {j' : Label × Env} {s' : St} {n : Nat} {res : ResF4} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) → μ.Le μ' →
      VSteps6 q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF6 q F m o wild Ad μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res (Rq := Rq) →
      EndsF6 q F m o wild Ad μ x cv cl res (Rq := Rq)
  | callRet {Rq : VPos → List Req6} {μ μ1 μ' : MemMap} {x x1 y x2 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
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
      rootsNeeded {} fng {} vs = false →
      Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → VSteps6 q F x x1 → x1.callers.length = x.callers.length + 1 →
      Equiv.Whole.RunHypF3.LogExt x.log x1.log →
      EndsF6 q F m o wild Ad μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ret v w st2 s2 μ' y wc) (Rq := Rq) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      VStep6 q F y x2 → x2.callers = x.callers → Equiv.Whole.RunHypF3.LogExt y.log x2.log →
      EndsF6 q F m o wild Ad μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res (Rq := Rq) →
      EndsF6 q F m o wild Ad μ x cv cl (res.pre wc) (Rq := Rq)
  | callUB {Rq : VPos → List Req6} {μ μ1 : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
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
      rootsNeeded {} fng {} vs = false →
      Equiv.Whole.GlueF6ArgsW.ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → VSteps6 q F x x1 →
      EndsF6 q F m o wild Ad μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n)
        (.ub msg msg' s2 wc) (Rq := Rq) →
      EndsF6 q F m o wild Ad μ x cv cl (.ub msg msg' s2 wc) (Rq := Rq)
  | lib {Rq : VPos → List Req6} {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv} {fv : dvalue}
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
      μ.Le μ' → VSteps6 q F x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF6 q F m o wild Ad μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res (Rq := Rq) →
      EndsF6 q F m o wild Ad μ x cv cl (res.pre { out := Equiv.V.bytes bs }) (Rq := Rq)

/-- What an ending pair means on both sides, F6: `GlueF4.SemF4` over F6's machine, with `RetK5` at the
returning position. -/
def SemF6 (F : FTab) (m : Module) (o : Orc) (q : mcfg dtyp) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) (wild : Bool) (Ad : PtrMap → Mem → Prop) (Rq : VPos → List Req6 := Rq6) : ResF4 → Prop
  | .ret v w st' s' μ' y wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∃ l, restL m o cl = .ret l (.ok (.ret w), s') ∧ L.events l = (wo, none)) ∧ FrameBack cl.s0 s' ∧
    μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧ RetValOk6V v w wild ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF6 μ' (memAfter cv.s0 st' fm) s'.mem wild Ad) ∧ StackKept cl.s0.mem s'.mem ∧
    FixedKept cl.s0.mem s'.mem ∧ CalleeKeep6Os cl.s0 s' ∧ s'.accessFree = true ∧
    VSteps6 q F x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
    (AlignInv μ' y s'.mem ∧ RetK6 q F o μ' y s' wild (Rq := Rq))
  | .ub msg msg' s' wo =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), OutTo (tv F cv K) wo (raiseUB msg)) ∧
    ∃ l, restL m o cl = .ret l (.error (.ub msg'), s') ∧ L.events l = (wo, none)


/-- **Soundness of `EndsF6`** (`GlueF4.EndsF4.sem` over F6's machine). -/
theorem EndsF6.sem {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF4}
    (h : EndsF6 q F m o wild Ad μ x cv cl res (Rq := Rq)) : SemF6 F m o q μ x cv cl wild Ad res (Rq := Rq) := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hwk hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI =>
    refine ⟨fun K => ?_, hRF, hgl, ⟨[], ?_, rfl⟩, hFB, hle, hval, hwk, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI⟩
    · rw [tv_eq]; refine OutTo.of_TauTo ((hV (rK F K) rfl _).trans (.of_eq ?_)); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, [], ?_, rfl⟩
    · rw [tv_eq]
      exact OutTo.of_TauTo (hV (rK F K) rfl (Equiv.Whole.GlueF3.memUbLaw_rK F K)
        (Equiv.Whole.GlueF3.intrUbLaw_rK F K) (callUbLaw_rK F K) _)
    · unfold restL; rw [hL]; rfl
  | @jump _ μ μ' x x' cv cl tgt b st' j' s' n res hb hV hL hle hxx hxc hxl _ ih =>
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
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hwk, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hRF, hgl, hrest ▸ hL', hFB, hle.trans hle', hval, hwk, hMI, hSK,
        hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s2 wo =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => hVj K _ _ (hV' K), hrest ▸ hL'⟩
  | @callRet _ μ μ1 μ' x x1 y x2 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2
      fm wc res hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    obtain ⟨hVc, ⟨⟨fm', hfm'⟩, hls⟩, -, ⟨lc, hLc, hEc⟩, -, hlec, -, -, -, -, -, -, -, hx1y, -, -, -, hl1y, -, -, -⟩ := ihc
    have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.ok (.ret w), s2) := by
      rw [Equiv.Whole.GlueF6ArgsW.callL_eqR6 m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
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
    have hxx2 : VSteps6 q F x x2 := hxx1.trans (hx1y.trans (VSteps6.single hyx2))
    cases res with
    | ret v' w' st' s' μ2 y' wo =>
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hwk, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hRF, hgl,
        hrest ▸ events_prepend hEc hL' hE', hFB,
        hle1.trans (hlec.trans hle'), hval, hwk, hMI, hSK, hFK, hKG, hAF, hxx2.trans hxy, hyc.trans hx2c, hyt, hrt,
        (hxl1.trans (hl1y.trans hyl2)).trans hLE, hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => by simpa using (hVc' K).trans (.tau (hV' K)), hrest ▸ events_prepend hEc hL' hE'⟩
  | @callUB _ μ μ1 x x1 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2 wc
      hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL _ _ _ ihc =>
    obtain ⟨hVc, lc, hLc, hEc⟩ := ihc
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine OutTo.pre (hV (rK F K) rfl _) ?_
      rw [rK_call]
      exact .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _) (hVc _))
    · have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret lc (.error (.ub msg'), s2) := by
        rw [Equiv.Whole.GlueF6ArgsW.callL_eqR6 m o n hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
      refine ⟨lc, ?_, hEc⟩
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_ret, List.append_nil]
      show T.prepend lc (T.ret [] _) = _
      rw [T.prepend_ret, List.append_nil]
  | @lib _ μ μ' x x' cv cl dt' cc fv args kV st1 st2 bs v d vs tys site w s1 s2 kL n res hV hL hcall hle hxx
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
      obtain ⟨hV', hRF, hgl, ⟨l', hL', hE'⟩, hFB, hle', hval, hwk, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hRF, hgl, hrest ▸ events_prepend (events_out1 _) hL' hE', hFB,
        hle.trans hle', hval, hwk, hMI, hSK, hFK, hKG, hAF, hxx.trans hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE,
        hLM, hSL, hAI⟩
    | ub msg msg' s' wo =>
      obtain ⟨hV', l', hL', hE'⟩ := ih
      exact ⟨fun K => hVl K _ _ (hV' K), hrest ▸ events_prepend (events_out1 _) hL' hE'⟩

/-- **The oracle invariant at an ending return**: a pair that ends by returning at `y` with
LLVM2Lean's state `s'` leaves the oracle answering Vellvm's run from `y` at `s'`'s counter (the
caller's resume reads it). -/
theorem EndsF6.ret_oracle {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS} {s' : St}
    {μ' : MemMap} {y : VPos} {wo : Out}
    (h : EndsF6 q F m o wild Ad μ x cv cl (.ret v w st' s' μ' y wo) (Rq := Rq)) :
    OracleFrom6 (VStep6 q F) Rq o y (FVM.HasTicks.tick s' .int) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK⟩ := h.sem
  exact hK.2.2.1

/-- **A related pair that does not end**, F6 (`GlueF4.NoEndF4` over `EndsF6`), at a position
satisfying `P` (F6's reachability in the glue). -/
def NoEndF6 (q : mcfg dtyp) (F : FTab) (m : Module) (o : Orc) (wild : Bool) (Ad : PtrMap → Mem → Prop)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (Rq : VPos → List Req6 := Rq6) : Prop :=
  R μ x cv cl ∧ P x ∧ ¬ ∃ res, EndsF6 q F m o wild Ad μ x cv cl res (Rq := Rq)

/-- F3's excused alternative along F6's machine (`StepF6G`'s alternative 5 inside `StepF6`) is F6's
(`Bad4`'s first disjunct; `GlueF4.excusedVG_excusedV4` over `S5s`). -/
theorem excusedVG_excusedV6 {q : mcfg dtyp} {F : FTab} {x : VPos} {cv : SegV}
    (h : Equiv.Whole.RunHypF3.ExcusedVG (VSteps6 q F) F x cv) : ExcusedV6 q F x cv := by
  let ⟨y, hxy, hs, hb⟩ := h
  exact ⟨y, hxy, hs, .inl (.inl (Equiv.Whole.GlueF4.bad_withLogG hb))⟩

end Ends

namespace G3
open Equiv.Whole.GlueF1 (tv restL)
open Equiv.Whole.GlueF4 (OutTo)
open Equiv.Whole.GlueF4.G3 (OutToP OutLW)

/-- **A pair that never ends steps** to another that never ends, F6 (`GlueF4.G3.noEndF4_step` over
`StepF6`): on both sides with the same output, Vellvm's tree crossing at least one node. The excused
alternatives are refuted by `hPx` (`ExcusedV6`, and F3's `ExcusedVG` along `S5s` through
`excusedVG_excusedV6`) and by `hLo` (`ExcusedL4`). -/
theorem noEndF6_step {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad))
    (hPs : ∀ {a b}, P a → VSteps6 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV6 q F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF6 q F m o wild Ad R P μ x cv cl (Rq := Rq)) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF6 q F m o wild Ad R P μ' x' cv' cl' (Rq := Rq) ∧ OutLW m o wild cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') := by
  open Equiv.Whole.GlueF1 (tv_eq rK rK_jump rK_call rK_resume callee_enter) in
  open Equiv.Whole.GlueF4 (entryL4 jumpL4 restL_entryL4 libCallLaw_rK events_out1 declFix) in
  open Lean.Order in
  (
    obtain ⟨hRc, hPx0, hne⟩ := h
    rcases hR μ x cv cl hRc with
      ((⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hwk, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
        hLE, hLM, hSL, hAI⟩ |
      ⟨msg, msg', s', hV, hL⟩ |
      ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
      ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
        hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
      hex) | hex4 | hlib | hexl | ⟨msg, msg', s', hVu, hLu⟩)
    · exact absurd ⟨_, EndsF6.ret hV hRF hgl hL hFB hle hval hwk hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI⟩
        hne
    · exact absurd ⟨_, EndsF6.ub (fun r hr h1 h2 _ => hV r hr h1 h2) hL⟩ hne
    · have hne' : ¬ ∃ res, EndsF6 q F m o wild Ad μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res (Rq := Rq) :=
        fun ⟨res, he⟩ => hne ⟨res, EndsF6.jump hb hV hL hle hxx hxc hxl he⟩
      refine ⟨_, _, _, _, [], {}, ⟨hRt, hPs hPx0 hxx, hne'⟩, .inl ⟨j', s', n, hL, rfl, rfl⟩, rfl,
        fun K => ⟨K, ?_⟩⟩
      rw [tv_eq]
      refine OutToP.pre (hV (rK F K) rfl _) ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau (.refl _)
    · have hPx1 : P x1 := hPs hPx0 hxx1
      by_cases hE : ∃ res, EndsF6 q F m o wild Ad μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n0) res (Rq := Rq)
      · obtain ⟨res, hE⟩ := hE
        cases res with
        | ub msg msg' s2 wc =>
          exact absurd ⟨_, EndsF6.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
        | ret v w st2 s2 μ' y wc =>
          obtain ⟨hVc, ⟨⟨fm, hfm⟩, hls⟩, hgl, ⟨lc, hLc, hEc⟩, hFB, hle', hval, hwk, hMI, hSK, hFK, hKG, hAF, hx1y,
            hyc, hyt, hrt, hLE, hLM, hSL, hAI⟩ := hE.sem
          obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
            hres μ' v w st2 fm s2 y hle' hval hwk hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
              hLE hLM hSL hAI.1 hAI.2
          have hne' : ¬ ∃ res, EndsF6 q F m o wild Ad μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
              { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res (Rq := Rq) :=
            fun ⟨res, he⟩ => hne ⟨_, EndsF6.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
              hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
          have hcall : (haveI : Who := Who.main; Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 =
              .ret lc (.ok (.ret w), s2) := by
            show Equiv.Whole.GlueF1.callL m o g vs tys s1 = _
            rw [Equiv.Whole.GlueF6ArgsW.callL_eqR6 m o n0 hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
          refine ⟨_, _, _, _, lc, wc, ⟨hR', hPs hPx1 (hx1y.trans (VSteps6.single hyx2)), hne'⟩,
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
    · exact absurd (excusedVG_excusedV6 hex) (hPx cv hPx0)
    · exact absurd hex4 (hPx cv hPx0)
    · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, hfv,
        hld, hdc, hbi, hL, hcall, μ', x', hle, hxx, hxc, hxl, n, hn, hR'⟩ := hlib
      have hne' : ¬ ∃ res, EndsF6 q F m o wild Ad μ' x' { cv with seg := kV (.inr v), st := st2 }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n } res (Rq := Rq) :=
        fun ⟨res, he⟩ => hne ⟨_, EndsF6.lib hV hL hcall hle hxx hxc hxl he⟩
      refine ⟨_, _, _, _, _, _, ⟨hR', hPs hPx0 hxx, hne'⟩,
        .inr (.inr ⟨fun _ => _, kL, w, s2, n, hL, fun _ _ => PartialOrder.rel_refl, hcall, hn, rfl⟩),
        events_out1 _, fun K => ⟨K, ?_⟩⟩
      obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
      rw [tv_eq]
      have := OutToP.pre (h1.trans h2) (.out (w := {}) (OutTo.pre h3 (.refl _)))
      rw [Equiv.Whole.GlueF4.Out.append_empty'] at this
      rw [tv_eq]; exact this
    · exact absurd hexl (hLo cl)
    · exact absurd ⟨_, EndsF6.ub hVu hLu⟩ hne)

/-- **A pair that never ends diverges on both sides with the same output**, F6
(`GlueF4.noEndF4_div` over `StepF6`): LLVM2Lean's rest of the segment diverges with some stream `s`
in scope, and Vellvm's tree, under any continuation, diverges with an output chain of the same
limit. -/
theorem noEndF6_div {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop} {Rq : VPos → List Req6}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad))
    (hPs : ∀ {a b}, P a → VSteps6 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV6 q F a cv)
    (hLo : ∀ cl, ¬ Equiv.Whole.GlueF4.ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF6 q F m o wild Ad R P μ x cv cl (Rq := Rq)) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  open Equiv.Whole.GlueF4.G3 (restL_eq_div streamOut_Lim_ok orb orb_succ' ObsV_div_of_chain sameLimit_Lim) in
  open Equiv.Whole.GlueF4 (callInduct_declFix declFix_call) in
  (
    let β : Type _ := {t : MemMap × VPos × SegV × SegL // NoEndF6 q F m o wild Ad R P t.1 t.2.1 t.2.2.1 t.2.2.2 (Rq := Rq)}
    have hst : ∀ a : β, ∃ (a' : β) (l : List Event) (w : Out),
        OutLW m o wild a.1.2.2.2 l a'.1.2.2.2 ∧ L.events l = (w, none) ∧
        ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
          OutToP (tv F a.1.2.2.1 K) w (tv F a'.1.2.2.1 K') := fun a => by
      obtain ⟨μ', x', cv', cl', l, w, hN, hO, he, hV⟩ := noEndF6_step hR hPs hPx hLo a.2
      exact ⟨⟨(μ', x', cv', cl'), hN⟩, l, w, hO, he, hV⟩
    let nx : β → β := fun a => Classical.choose (hst a)
    let l : β → List Event := fun a => Classical.choose (Classical.choose_spec (hst a))
    let W : β → Out := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hst a)))
    have hsp := fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hst a)))
    have hO : ∀ a, OutLW m o wild a.1.2.2.2 (l a) (nx a).1.2.2.2 := fun a => (hsp a).1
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

`EndsF5`'s (EndsF5.lean, section Examples) over F6's machine. The table and the segment are
`LibEndsF4Examples`' (`entry_f4.ll`, declaration 0 is `putchar`): Vellvm's `putchar(i32 65)` then UB,
against LLVM2Lean's call of declaration 0 then UB. `not_endsF6_retValOk` is new: it shows that
`EndsF6.ret` reads its F6 premise `RetValOk6`. -/

namespace Examples
open Equiv.Whole.GlueF4 (ResF4)
open Equiv.Whole.LibEndsF4Examples (callA kVub kLub tgtA bsA vA bytes_A)
open Equiv.Ops.MemInvInitF4Examples (mP qP)

local instance : Who := Who.main

/-- **Instance**: at a `LibOk` oracle, the segment ends through `EndsF6.lib` (at `VSteps6.refl`)
writing `A`, with an `EndsF6.ub` tail (`EndsF5.Examples.lib_A5` over F6's machine). -/
theorem lib_A6 (F : FTab) (fv : dvalue)
    (hl : lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int
      Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (o : Orc) (hok : Equiv.Whole.LibOk mP "entry_f4.ll" o) (s1 : St) (hK : s1.acts.all (·.kindsFree) = true)
    (hos : s1.os.started = false)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (msg : string) (msg' : String)
    (hseg : cv.seg = Vis (.inl1 (callA fv)) (kVub msg)) :
    ∃ s2, EndsF6 qP F mP o false AddrAgreeNoArgv μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run o s1) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  open Vellvm.Numeric in
  (
    obtain ⟨_w, s2, hc, -⟩ := Equiv.Whole.LibIOF4.V.putchar_call_bytes mP "entry_f4.ll" 0 (mP.decls[0]!) (Integers.repr 32 65)
      [.int 32] {} o s1 hok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) hK (by decide +kernel) hos
    refine ⟨s2, ?_⟩
    rw [← bytes_A]
    refine EndsF6.lib (dt' := DTYPE_Base (DTYPE_I 32)) (cc := CC_Ccc) (fv := fv)
      (args := [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 65)))])
      (kV := kVub msg) (st1 := cv.st) (st2 := cv.st) (v := vA) (kL := kLub msg') (n := cl.fuel)
      (μ' := μ) (x' := x) ?_ (fun _ => rfl) hc (Equiv.Bridge.MemMap.Le.refl μ) (VSteps6.refl x) rfl
      (Equiv.Whole.RunHypF3.LogExt.refl _) ?_
    · intro T O r hctx hlaw k
      refine ⟨by rw [hseg, bind_vis]; exact .refl _, ?_⟩
      have hspec : CallOutSpec r.ctx (callA fv) cv.st bsA (.inr vA) cv.st := by
        rw [hctx]
        exact Equiv.Whole.RelF4.putchar_spec F fv hl hnull (DTYPE_Base (DTYPE_I 32))
          (DTYPE_Base (DTYPE_I 32)) CC_Ccc (Integers.repr 32 65) cv.st
      exact hlaw _ _ _ _ _ _ hspec
    · refine EndsF6.ub (fun r _ _ _ _ k => ?_) (fun _ => rfl)
      exact .of_eq (TauTo_raiseUB_bind r msg k _))

/-- **Closed instance**: `lib_A6` at the zero oracle, from LLVM2Lean's state after `initModule mP`
and Vellvm's function table at `@main`'s entry (`LibEndsF4Examples.lib_A_zero`'s data). -/
theorem lib_A6_zero : ∃ (F : FTab) (fv : dvalue) (s1 : St),
    (LLVM2Lean.IR.initModule mP : M Unit).run Orc.zero St.init = .ret [] (.ok (), s1) ∧
    ∀ (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (msg : string) (msg' : String),
    cv.seg = Vis (.inl1 (callA fv)) (kVub msg) → ∃ s2,
    EndsF6 qP F mP Orc.zero false AddrAgreeNoArgv μ x cv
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
  exact ⟨F, fv, s1, hi, fun μ x cv cl msg msg' hseg =>
    lib_A6 F fv hl hnull Orc.zero (Equiv.Whole.libOk_zero _ _) s1 hK hos μ x cv cl msg msg' hseg⟩

/-- **Mutation (the oracle)**: at `orcW 1` (not `LibOk`) LLVM2Lean's `putchar` writes nothing, and no
`EndsF6` derivation ends the segment with `lib_A6`'s result shape (`EndsF6.sem`, then
`LibEndsF4Examples.not_lib_A_fail`'s argument). -/
theorem not_lib_A6_fail (F : FTab) (μ : MemMap) (x : VPos) (cv : SegV)
    (cl : SegL) (msg : string) (msg' : String) (s2 : St) :
    ¬ EndsF6 qP F mP (Equiv.Whole.LibIOF4Examples.orcW 1) false AddrAgreeNoArgv μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run (Equiv.Whole.LibIOF4Examples.orcW 1)
        Equiv.Whole.LibEndsF4Examples.s1W) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  intro h
  obtain ⟨-, l, hl, hev⟩ := h.sem
  obtain ⟨w, s2', hc⟩ := Equiv.Whole.LibEndsF4Examples.call_A_fail
  simp only [Equiv.Whole.GlueF1.restL, hc, thenL, kLub, FVM.T.ret_bind] at hl
  simp only [FVM.T.prepend, FVM.T.ret_bind, Equiv.Whole.GlueF1.contL] at hl
  obtain ⟨rfl, -⟩ := hl
  revert hev; decide +kernel

/-- **Mutation (the counter)**: `EndsF6.ret` reads the oracle invariant. If the oracle answers
Vellvm's run from `y` at no counter, no F6 end returns at `y`. -/
theorem not_endsF6_ret {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS} {s' : St}
    {μ' : MemMap} {y : VPos} {wo : Out} (hno : ∀ k, ¬ OracleFrom6 (VStep6 q F) Rq6 o y k) :
    ¬ EndsF6 q F m o wild Ad μ x cv cl (.ret v w st' s' μ' y wo) := by
  intro h
  exact hno _ h.ret_oracle

/-- **Mutation (the returned value, new at F6)**: `EndsF6.ret` reads `RetValOk6`. No F6 end returns a
provenance-free LLVM2Lean pointer (`GlueF6Step.not_retValOk6_noprov`). -/
theorem not_endsF6_retValOk {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {st' : FusedS} {s' : St}
    {μ' : MemMap} {y : VPos} {wo : Out} :
    ¬ EndsF6 q F m o false AddrAgreeNoArgv μ x cv cl (.ret v (.ptr (.noprov 0)) st' s' μ' y wo) := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, hwk, -⟩ := h.sem
  exact Equiv.Whole.GlueF6Step.not_retValOk6_noprov hwk

/-- **Mutation (the relation)**: no pair is `NoEndF6` at the empty relation, so `noEndF6_step` and
`noEndF6_div` read `R`. -/
theorem not_noEndF6_false {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc} {wild : Bool} {Ad : PtrMap → Mem → Prop}
    {P : VPos → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} :
    ¬ NoEndF6 q F m o wild Ad (fun _ _ _ _ => False) P μ x cv cl := by
  intro h
  exact h.1

/-- **Instance**: `RetK6`'s oracle conjunct is discharged at a returning
position, so `EndsF6.ret` has an oracle-closed instance (`EndsF5.endsF5_ret_oracleRun` over F6's
machine); its other premises, `RetK6`'s other four conjuncts included, stay hypotheses as in F5.
On an `InF6` program, F4's return premises at `VSteps6.refl y` (`HeapRetLog4` for `RetK6`'s first
conjunct), with `RetLive6`/`RetUnnamed6`/`RetMemPtrs6` at the popped memory, give an `EndsF6.ret` end
at the oracle that splices `runAns6 (VStep6 q F) Rq6 y` after the returning state's counter
(`GlueF5Step.oracleSplice`). `RetK6`'s oracle conjunct is `F6Oracle.oracleFrom6_runAns6`, with
`ReadsDet6` from `F6Oracle.readsDet6_VStep6` (Vellvm's determinism on `InF6`). -/
theorem endsF6_ret_oracleRun {p : Equiv.Fragment.Prog} {F : FTab} {m : Module}
    (hp : Equiv.Fragment.InF6 p) {μ : MemMap} {y : VPos} {cv : SegV} {cl : SegL} {v : dvalue}
    {w : Val} {st' : FusedS} {s' : St} {μ' : MemMap}
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st'))
    (hRF : Glue.RetFrame cv.s0 st') (hgl : st'.2.2 = cv.s0.2.2)
    (hL : ∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s'))
    (hFB : Equiv.Whole.GlueF1.FrameBack cl.s0 s') (hle : μ.Le μ') (hval : ValRel μ'.ι cv.dt v w)
    (hwk : RetValOk6 w)
    (hMI : ∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF6 μ' (memAfter cv.s0 st' fm) s'.mem)
    (hSK : Equiv.Whole.GlueF3.StackKept cl.s0.mem s'.mem) (hFK : Equiv.Whole.GlueF3.FixedKept cl.s0.mem s'.mem)
    (hKG : CalleeKeep6Os cl.s0 s') (hAF : s'.accessFree = true)
    (hyt : y.top.code = []) (hrt : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st')
    (hLM : Equiv.Whole.GlueF3.LogMatch μ' y s'.mem) (hSL : Equiv.Whole.GlueF3.StackLogged μ' y s'.mem)
    (hAI : Equiv.Whole.GlueF3.AlignInv μ' y s'.mem)
    (hHR : Equiv.Whole.GlueF4.HeapRetLog4 (Equiv.Corr.lower p) F μ' y s'.mem)
    (hRL : Equiv.Whole.GlueF6Step.RetLive6 (Equiv.Corr.lower p) F μ' y s'.mem)
    (hRU : Equiv.Whole.GlueF6Step.RetUnnamed6 (Equiv.Corr.lower p) F μ' y s'.mem)
    (hRM : Equiv.Whole.GlueF6Step.RetMemPtrs6 (Equiv.Corr.lower p) F μ' y s'.mem) :
    EndsF6 (Equiv.Corr.lower p) F m (Equiv.Whole.GlueF5Step.oracleSplice Orc.zero
        (FVM.HasTicks.tick s' .int)
        { int := Equiv.Whole.F6.runAns6 (VStep6 (Equiv.Corr.lower p) F) Rq6 y, env := fun _ => 0 })
      false AddrAgreeNoArgv μ y cv cl (.ret v w st' s' μ' y {}) := by
  refine EndsF6.ret hV hRF hgl hL hFB hle hval hwk hMI hSK hFK hKG hAF (VSteps6.refl y) rfl hyt hrt
    (Equiv.Whole.RunHypF3.LogExt.refl _) hLM hSL ⟨hAI, hHR, ?_, hRL, hRU, hRM⟩
  refine Equiv.Whole.F6.oracleFrom6_runAns6 (Equiv.Whole.F6.readsDet6_VStep6 hp Rq6 y) ?_
  intro j
  simp only [Equiv.Whole.GlueF5Step.oracleSplice, Nat.not_lt.2 (Nat.le_add_right _ _), ite_false,
    Nat.add_sub_cancel_left]

end Examples

end Equiv.Whole.EndsF6
