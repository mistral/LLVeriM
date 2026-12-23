import Equiv.Whole.RunHypPcoF6Inv

/-!
# `RunHypF6` for `ptr_callee_out.ll`: `@main`'s two calls keep `PcoInv`

`pco_callStep`: a step from a caller-free
position of ptr_callee_out at `@main`'s `call void @put(ptr %slot, ptr %x)` (`drop 3`) or
`%v = call i32 @get(ptr %slot)` (`drop 4`) keeps `PcoInv` (`RunHypPcoF6Inv.lean`). As
`RunHypG8csF6State.call_step`:
* the step is a `VStep` with the call pin (`call_vstep`): `@put` and `@get` are not Vellvm intrinsics
  (`call_hint_put`, `call_hint_get`) and the module has no declarations (`libIO?_nil`);
* the pin names the called definition (`@put` or `@get`, by name), its entry block, the arguments
  (`%slot`'s and `%x`'s pointers, read from `MainBlks`) and the caller's continuation
  `callPost` with no range metadata (`call_main_code`);
* the callee's locals are its argument frame (`call_lookup_put`, `call_lookup_get`: `%out`/`%x` are
  `%slot`'s/`%x`'s pointers, `%slot` is `%slot`'s), its memory is the caller's (`callSt_mem`, so
  `MainBlks` and, at `@get`, `%slot`'s pointer bytes carry over) over an empty frame (`callSt_frames`).
The caller resumes at `drop 4` after `@put` and at `drop 5` after `@get`, as `PcoInv`'s one-caller arm
records.
-/

namespace Equiv.Whole.RunHypPcoF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 pId)
open Equiv.Whole.F6RunHypInst (vId)
open Equiv.Whole.F6PtrMixRun (locE)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Code facts -/

theorem call_hint_put : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "put") = none := by
  decide +kernel

theorem call_hint_get : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "get") = none := by
  decide +kernel

theorem call_put_ne_get : putName ≠ getName := by decide +kernel

theorem call_out_ne_x : outId ≠ xId := by decide

set_option maxRecDepth 10000 in
/-- `@main`'s two calls, at `drop 3` and `drop 4`, with no range metadata. -/
theorem call_main_code : ∃ mdP mdG, mainB0.blk_code.drop 3 = [callPut mdP, callGet mdG] ∧
    metadata_range mdP = none ∧ metadata_range mdG = none := by
  refine ⟨_, _, by unfold mainB0 mainDf pcoV; rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem call_main_drop4 {mdP mdG : List (metadata dtyp)}
    (h : mainB0.blk_code.drop 3 = [callPut mdP, callGet mdG]) : mainB0.blk_code.drop 4 = [callGet mdG] := by
  rw [← List.tail_drop, h]; rfl

theorem call_main_drop5 {mdP mdG : List (metadata dtyp)}
    (h : mainB0.blk_code.drop 3 = [callPut mdP, callGet mdG]) : mainB0.blk_code.drop 5 = [] := by
  rw [← List.tail_drop, call_main_drop4 h]; rfl

/-- **A step at `@main`'s calls is a `VStep` with the call pin**: neither `@put` nor `@get` is an
intrinsic, and ptr_callee_out has no declarations. -/
theorem call_vstep {F : FTab} {x y : VPos} {mdP mdG : List (metadata dtyp)}
    (hk : x.top.code = [callPut mdP, callGet mdG] ∨ x.top.code = [callGet mdG])
    (h : VStep6 (lower pcoP) F x y) : VStep (lower pcoP) F x y ∧ CallPin (lower pcoP) F x y := by
  have hdecl : (lower pcoP).m_declarations = [] := by rw [lower_pco]; exact pco_facts.2.2.1
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, hp⟩ | ⟨hl, hok⟩
  · exact ⟨hv, hp⟩
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      have hc' : fr.code = i :: c := hc
      have hk' : fr.code = [callPut mdP, callGet mdG] ∨ fr.code = [callGet mdG] := hk
      rcases hk' with hk' | hk' <;> rw [hk', List.cons.injEq] at hc' <;> obtain ⟨rfl, -⟩ := hc' <;>
        simp [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, call_hint_put,
          call_hint_get] at hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

/-- A local bound to a value evaluates to it. -/
theorem call_evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

/-- `@put`'s argument frame: `%out` and `%x` are the two arguments. -/
theorem call_lookup_put (s : FusedS) (t1 t2 : dtyp) (v1 v2 : dvalue) :
    Maps.lookup outId (locals (callSt s putDf [(t1, v1), (t2, v2)])) = some v1 ∧
    Maps.lookup xId (locals (callSt s putDf [(t1, v1), (t2, v2)])) = some v2 := by
  obtain ⟨-, -, -, -, -, -, hargs, -⟩ := pco_facts
  show Maps.lookup outId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args putDf) _))) = _ ∧
    Maps.lookup xId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args putDf) _))) = _
  rw [hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  refine ⟨Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_⟩
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ call_out_ne_x, Equiv.Sim.RMLaw.lookup_add_eq]

/-- `@get`'s argument frame: `%slot` is the argument. -/
theorem call_lookup_get (s : FusedS) (t1 : dtyp) (v1 : dvalue) :
    Maps.lookup slotId (locals (callSt s getDf [(t1, v1)])) = some v1 := by
  obtain ⟨-, -, -, -, -, -, -, hargs, -⟩ := pco_facts
  show Maps.lookup slotId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args getDf) _))) = _
  rw [hargs]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-! ## The two calls -/

set_option maxRecDepth 10000 in
/-- **`@main`'s calls keep `PcoInv`**: the call of `@put` at `drop 3` enters `PcoInv`'s `@put` arm, the
call of `@get` at `drop 4` its `@get` arm. -/
theorem pco_callStep {F : FTab} {x y : VPos} (_hx : Reach6 pcoP F x) (hI : PcoInv x)
    (h : VStep6 (lower pcoP) F x y) (hcs : x.callers = [])
    (hk : x.top.code = mainB0.blk_code.drop 3 ∨ x.top.code = mainB0.blk_code.drop 4) : PcoInv y := by
  obtain ⟨mdP, mdG, hd3, hmP, hmG⟩ := call_main_code
  have hd4 := call_main_drop4 hd3
  have hd5 := call_main_drop5 hd3
  obtain ⟨-, hp⟩ := call_vstep (by rw [← hd3, ← hd4]; exact hk) h
  obtain ⟨-, -, -, -, h4⟩ := hI.1 hcs
  obtain ⟨ax, aidx, as, aids, hMB, hBy⟩ := h4 (by rcases hk with hk | hk <;> simp [hk])
  obtain ⟨hdefs, -, -, hfput, hfget, -, -, -, -, hnput, hnget, hnmain, -⟩ := pco_facts
  have hMB' := hMB
  obtain ⟨-, -, hlx, hls, -, -⟩ := hMB'
  rcases hk with hk | hk
  · -- `call void @put(ptr %slot, ptr %x)`
    rw [hd3] at hk
    obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hieq, hdm, hb0, hF, rfl⟩ := hp _ _ hk rfl
    simp only [callPut, Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hieq
    obtain ⟨⟨rfl, ⟨rfl, hname⟩, rfl, rfl, rfl⟩, rfl⟩ := hieq
    rw [lower_pco, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl | rfl
    rotate_left
    · exact absurd (hname.trans hnget) call_put_ne_get
    · exact absurd (hname.trans hnmain) putName_ne_main
    rw [hfput] at hb0; cases hb0
    cases hF with
    | cons h1 hF =>
      cases hF with
      | cons h2 hF =>
        cases hF
        have e1 := RunHypF3Reach.EvalTo.det h1 (call_evalTo_local (x := x) hls)
        have e2 := RunHypF3Reach.EvalTo.det h2 (call_evalTo_local (x := x) hlx)
        subst e1 e2
        obtain ⟨lo, lx⟩ := call_lookup_put x.st ptrT ptrT _ _
        refine ⟨fun h => absurd h (List.cons_ne_nil _ _), fun cl hcl => ?_⟩
        simp only [hcs, List.cons.injEq, and_true] at hcl
        subst hcl
        refine ⟨ax, aidx, as, aids, hMB, rfl, .inl ⟨hd4.symm, ⟨mdP, hmP, rfl⟩, rfl, ⟨0, rfl⟩,
          fun _ => ⟨lo, lx⟩, fun h => ?_⟩⟩
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨mdS, hpc⟩, -⟩ := pco_facts
        have h' : putB0.blk_code = [] := h
        rw [hpc] at h'; cases h'
  · -- `%v = call i32 @get(ptr %slot)`
    have hB := hBy (by rw [hk])
    rw [hd4] at hk
    obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hieq, hdm, hb0, hF, rfl⟩ := hp _ _ hk rfl
    simp only [callGet, Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hieq
    obtain ⟨⟨rfl, ⟨rfl, hname⟩, rfl, rfl, rfl⟩, rfl⟩ := hieq
    rw [lower_pco, hdefs] at hdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
    rcases hdm with rfl | rfl | rfl
    · exact absurd (hname.trans hnput).symm call_put_ne_get
    rotate_left
    · exact absurd (hname.trans hnmain) getName_ne_main
    rw [hfget] at hb0; cases hb0
    cases hF with
    | cons h1 hF =>
      cases hF
      have e1 := RunHypF3Reach.EvalTo.det h1 (call_evalTo_local (x := x) hls)
      subst e1
      have ls := call_lookup_get x.st ptrT (DVALUE_Base (DVALUE_Pointer (as, some [aids])))
      refine ⟨fun h => absurd h (List.cons_ne_nil _ _), fun cl hcl => ?_⟩
      simp only [hcs, List.cons.injEq, and_true] at hcl
      subst hcl
      refine ⟨ax, aidx, as, aids, hMB, rfl, .inr ⟨hd5.symm, ⟨mdG, hmG, rfl⟩, rfl, ⟨0, rfl⟩, hB,
        fun _ => ls, fun h => ?_⟩⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨m1, m2, hgc⟩, -⟩ := pco_facts
      have h' : getB0.blk_code = getB0.blk_code.drop 1 := h
      rw [hgc] at h'; simp at h'

end Equiv.Whole.RunHypPcoF6
