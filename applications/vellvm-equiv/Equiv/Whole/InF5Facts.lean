import Equiv.Whole.WalkLibF4
import Equiv.Corr.FragmentF5
import Equiv.Corr.FragmentF5Examples

/-!
# `InF5D`/`InF5L` projections for F5's walk (statements)

F5's walk twins (`Whole/WalkLibF5.lean`, `Whole/WalkCallF5.lean`) restate F4's walk lemmas at
`f5frD? fr q = true` (`InF5D`) and
`bodyL5? fr m = true ∧ sigL5? m = true` (`InF5L`). F4's lemmas use `InF4D`/`InF4L` only through
a fixed set of static facts: `f4frD?`'s clauses, `defOkD4`/`blockOkD4`/`callOkD4` at a block of a
definition, the heap and memory-intrinsic call shapes (`heapShapesD`, `heapCallsOkD`,
`memIntrCallsOkD`), the declaration facts (`declOkD`, `DeclRel`, `mayRunThreads`), D-0019's dead
locals, `argvUnusedD`, `ptrConstOkD`, the global operands, and, on LLVM2Lean's side, `funcL4`'s
attributes and `sigL4?`'s parameter and result types. This file states each of them once at F5,
so that the twins are copy-and-rename.

`f5frD?` (`Corr/FragmentF5.lean`) has `f4frD?`'s clauses in the same order; only the globals
(`globalOkD5`) and the definitions (`defOkD5`) differ, and `defOkD5` has `defOkD4`'s shape with
F5's blocks (`blockOkD5`: `phiOkD5`, `instrOkD5`, `termOkD5`). `callOkD5` has `callOkD4`'s ten
conjuncts in the same order; only the argument check (`tatomD5`) and the result type (`tyD5`)
are F5's. The library-call facts (`malloc`, `free`, `puts`, `putchar`, the memory intrinsics) read
none of those two conjuncts: their argument shapes come from `libArgsOkD`, `heapShapeD` and
`memIntrShapeD`, which are F4's. So those facts hold at F5 with F4's conclusions
(`MallocSim4.mallocCallOk`, `FreeSim4.freeCallOk`, `memIntrCallOk`, `heapShapesD`,
`heapCallsOkD`, `memIntrCallsOkD`), and F4's site lemmas apply unchanged.

The facts that do change at F5 are stated with F5's predicates: `instrOk_walk5` gives
`instrOkD5`, `inF5L_ret` gives `retTyL5`, `inF5L_params` gives `scalarTyL5`, and
`callOkD5_parts` gives `tatomD5`/`tyD5` arguments and result.

**Status:** statements. Rule 6 is in section `Examples`.
-/

namespace Equiv.Whole.InF5Facts

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Whole.GlueF1 (SegV SegL)
open LLVM2Lean.IR (Module Label FnId Func)

/-! ## `f5frD?`'s clauses by name -/

section Clauses
variable {fr : Bool} {q : VProg}

theorem f5frD?_globalsSmall (h : f5frD? fr q = true) : globalsSmallD q = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

theorem f5frD?_globalOk (h : f5frD? fr q = true) :
    q.m_globals.all (globalOkD5 (globNamesD q)) = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

theorem f5frD?_declOk (h : f5frD? fr q = true) : q.m_declarations.all declOkD = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

theorem f5frD?_main (h : f5frD? fr q = true) :
    (defNamesD q).contains (Name (string% "main")) = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.2

theorem f5frD?_nodup (h : f5frD? fr q = true) :
    (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup := by
  unfold f5frD? at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2

theorem f5frD?_defOk (h : f5frD? fr q = true) :
    q.m_definitions.all (defOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q))
      = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- No definition is a Vellvm intrinsic. -/
theorem f5frD?_notIntr (h : f5frD? fr q = true) :
    (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

theorem f5frD?_argvUnused (h : f5frD? fr q = true) : q.m_definitions.all argvUnusedD = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

theorem f5frD?_ptrConstOk (h : f5frD? fr q = true) : q.m_definitions.all ptrConstOkD = true := by
  unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

end Clauses

/-! ## Definitions, blocks and calls -/

section Defs
variable {fr : Bool} {q : VProg}

theorem defOkD5_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions) :
    defOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) d = true := by
  exact List.all_eq_true.1 (f5frD?_defOk h) d hd

/-- An instruction of a block of an F5 definition passes `instrOkD5` (and positional metadata). -/
theorem instrOkD5_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) {i : instr_id × instr dtyp} {md : VMd}
    (hi : (i, md) ∈ vb.blk_code) :
    instrOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) i
      = true ∧ mdPosOnly md = true := by
  have hok := defOkD5_of_f5frD h hd
  simp only [defOkD5, Bool.and_eq_true, List.all_eq_true] at hok
  have hb := hok.1.1.2 vb hvb
  simp only [blockOkD5, Bool.and_eq_true, List.all_eq_true] at hb
  exact hb.1.2 _ hi

/-- **The `call` of a block of an F5 definition passes `callOkD5`** (`callOkD4_of_f4frD`). -/
theorem callOkD5_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md : VMd}
    (hi : ((id, i), md) ∈ vb.blk_code) (hc : ∃ fn args anns obs, i = .INSTR_Call fn args anns obs) :
    callOkD5 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) id i
      = true := by
  have h1 := (instrOkD5_of_f5frD h hd hvb hi).1
  obtain ⟨fn, args, anns, obs, rfl⟩ := hc
  exact h1

theorem argvUnusedD_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions) :
    argvUnusedD d = true := by
  exact List.all_eq_true.1 (f5frD?_argvUnused h) d hd

theorem ptrConstOkD_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions) :
    ptrConstOkD d = true := by
  exact List.all_eq_true.1 (f5frD?_ptrConstOk h) d hd

/-- `freeOkD` of an F5 definition (`defOkD5`'s last conjunct, as `defOkD4`'s). -/
theorem freeOkD_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions) :
    freeOkD (declNamesD q) d = true := by
  have hok := defOkD5_of_f5frD h hd
  simp only [defOkD5, Bool.and_eq_true] at hok
  exact hok.2

/-- **D-0019 at F5**: no block of an F5 definition mentions one of its dead locals
(`noDead_of_f4frD`). -/
theorem noDead_of_f5frD (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {x : local_id} (hx : x ∈ deadF4 q d) {b : block dtyp} (hb : b ∈ d.df_instrs.blks) :
    blockMentionsD x b = false := by
  have hok := defOkD5_of_f5frD h hd
  simp only [defOkD5, Bool.and_eq_true] at hok
  have hu := hok.1.2
  rw [outputUnusedD_eq, List.all_eq_true] at hu
  have := hu x hx
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  simpa using this b hb

/-- `RelF4.noDead_term_phis` at F5. -/
theorem noDead_term_phis5 (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    (∀ x ∈ deadF4 q d, termMentionsD x vb.blk_term.1.2 = false) ∧
    (∀ x ∈ deadF4 q d, ∀ b ∈ d.df_instrs.blks, Equiv.Whole.RelF4.phisMentionsD x b.blk_phis = false) := by
  refine ⟨fun x hx => ?_, fun x hx b hb => ?_⟩
  · have h' := noDead_of_f5frD h hd hx hvb
    simp only [blockMentionsD, Bool.or_eq_false_iff] at h'
    exact h'.2
  · have h' := noDead_of_f5frD h hd hx hb
    simp only [blockMentionsD, Bool.or_eq_false_iff] at h'
    exact h'.1.1

/-- `RelF4.inF4D_hA` at F5: no parameter attributes, inert function attributes. -/
theorem inF5D_hA (h : f5frD? fr q = true) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have h' := defOkD5_of_f5frD h hd
  simp only [defOkD5, Bool.and_eq_true, List.isEmpty_iff] at h'
  exact ⟨h'.1.1.1.1.1.1, h'.1.1.1.1.1.2, h'.1.1.1.1.2⟩

end Defs

/-! ## `callOkD5` by name -/

/-- `callOkD5`'s conjuncts on a direct call, by name (`CallOkD4Parts` at F5's argument and result
types). -/
structure CallOkD5Parts (names libs : List function_id) (gl : List global_id) (ha : Bool)
    (id : instr_id) (t : dtyp) (f : function_id) (args : List (texp dtyp × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) : Prop where
  name : names.contains f = true
  libArgs : libArgsOkD libs gl f (args.map fun ((_, e), _) => e) = true
  obsEmpty : obs.isEmpty = true
  argsOk : args.all (fun (a, attrs) => tatomD5 gl a && attrs.all immargD) = true
  annsOk : anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false) = true
  ty : (match t, id with
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | .DTYPE_Base .DTYPE_Void, IId _ => false
          | t, IId _ => tyD5 t
          | _, _ => false) = true
  memIntrShape : (!(libs.contains f && Equiv.FragX.memIntrinsic f) || memIntrShapeD t id args) = true
  heapShape : heapShapeD libs f t id args = true
  memIntrNoTail : Equiv.FragX.memIntrNoTail libs f anns = true
  heapNoTail : Equiv.FragX.heapNoTail libs f anns = true

theorem callOkD5_parts {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {t : dtyp} {f : function_id} {args anns obs}
    (h : callOkD5 names libs gl ha id (INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs) = true) :
    CallOkD5Parts names libs gl ha id t f args anns obs := by
  simp only [callOkD5, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- A non-call instruction passes `callOkD5` nowhere, and a call through a non-global callee
neither: `callOkD5` only accepts direct calls. -/
theorem callOkD5_direct {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {i : instr dtyp} (h : callOkD5 names libs gl ha id i = true) :
    ∃ t f args anns obs, i = INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    cases e with
    | EXP_Ident x =>
      cases x with
      | ID_Global f => exact ⟨t, f, args, anns, obs, rfl⟩
      | _ => simp [callOkD5] at h
    | _ => simp [callOkD5] at h
  | _ => simp [callOkD5] at h

/-! ## Library calls: F4's shapes at F5

`malloc`, `free` and the memory intrinsics read none of `callOkD5`'s two F5 conjuncts, so their
facts are F4's (`HeapCallDecF4`, `MemIntrDec`, `MemIntrCallWalk`, `FreeRootF4`). -/

section Lib
variable {fr : Bool} {q : VProg}

/-- `HeapCallDecF4.intr_declared` at F5: a callee that is a Vellvm intrinsic is a declaration. -/
theorem intr_declared5 (h : f5frD? fr q = true) {s : string}
    (hs : Name s ∈ defNamesD q ++ declNamesD q)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s ≠ none) :
    (declNamesD q).contains (Name s) = true := by
  simp only [f5frD?, Bool.and_eq_true] at h
  have hni := List.all_eq_true.1 h.2.1
  rcases List.mem_append.1 hs with hs | hs
  · have := hni _ hs
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at this
    cases hl : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s
    · exact absurd hl hi
    · rw [hl] at this; cases this
  · exact List.contains_iff_mem.2 hs

/-- `memIntr_hdecl` at F5. -/
theorem memIntr_hdecl5 (h : f5frD? fr q = true) :
    ∀ s, Name s ∈ defNamesD q ++ declNamesD q → (memIntr? s).isSome = true →
      (declNamesD q).contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true := by
  simp only [f5frD?, Bool.and_eq_true] at h
  exact memIntr_hdecl_of h.1.1.1.1.2 h.2.1

theorem mallocCallOk_of_callOkD5 {names libs : List function_id} {gl ha id} {ins : instr dtyp}
    (hc : callOkD5 names libs gl ha id ins = true)
    (hl : libs.contains (Equiv.FragX.nm "malloc") = true)
    (hi : Equiv.Sim.HeapCallDec.callIntr? ins = some (string.ofString "malloc"))
    (hs : Equiv.Sim.HeapCallDecF4.mallocShapeD (id, ins) = true) :
    Equiv.Sim.MallocSim4.mallocCallOk (id, ins) = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hi
  cases id with
  | IVoid _ => simp [mallocShapeD] at hs
  | IId x =>
  simp only [mallocShapeD, plainCallD, Bool.and_eq_true] at hs
  obtain ⟨⟨hpa, hnt⟩, hlit⟩ := hs
  have hp := callOkD5_parts hc
  have hlib := hp.libArgs
  have hobs := hp.obsEmpty
  have hanns := hp.annsOk
  have hlib' := hlib
  unfold libArgsOkD at hlib'
  simp only [show (Name (string.ofString "malloc")) = Equiv.FragX.nm "malloc" from rfl, hl,
    Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at hlib'
  match args, hlib', hpa, hlit with
  | [((t1, EXP_Integer n), pa)], _, hpa, hlit =>
    simp only [mallocLitD, decide_eq_true_eq] at hlit
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hpa
    simp only [Equiv.Sim.MallocSim4.mallocCallOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlit, hpa⟩, hobs⟩, anns_notail hanns hnt⟩

theorem freeCallOk_of_callOkD5 {names libs : List function_id} {gl ha id roots} {ins : instr dtyp}
    (hc : callOkD5 names libs gl ha id ins = true)
    (hl : libs.contains (Equiv.FragX.nm "free") = true)
    (hfa : Equiv.Sim.HeapCallDecF4.freeArgOkD libs roots (id, ins) = true)
    (hi : Equiv.Sim.HeapCallDec.callIntr? ins = some (string.ofString "free"))
    (hs : Equiv.Sim.HeapCallDecF4.freeShapeD (id, ins) = true) :
    Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hi
  simp only [freeArgOkD, hl, Bool.not_true, Bool.false_or,
    show (Name (string.ofString "free")) = Equiv.FragX.nm "free" from rfl, bne_self_eq_false] at hfa
  have hp := callOkD5_parts hc
  have hobs := hp.obsEmpty
  have hanns := hp.annsOk
  match id, t, args, hfa, hs with
  | IVoid n, .DTYPE_Base .DTYPE_Void, [((.DTYPE_Base .DTYPE_Pointer, EXP_Ident (ID_Local x)), pa)], _, hs =>
    simp only [freeShapeD, plainCallD, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hs
    simp only [Equiv.Sim.FreeSim4.freeCallOk, Bool.and_eq_true]
    exact ⟨⟨hs.1, hobs⟩, anns_notail hanns hs.2⟩

theorem heapShapeOk_of_callOkD5 {names libs : List function_id} {gl ha id} {ins : instr dtyp}
    (hc : callOkD5 names libs gl ha id ins = true)
    (hl : ∀ s, Equiv.Sim.HeapCallDec.callIntr? ins = some s → libs.contains (Name s) = true) :
    Equiv.Sim.HeapCallDecF4.heapShapeOk (id, ins) = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  unfold heapShapeOk
  cases hci : callIntr? ins with
  | none => rfl
  | some s =>
  have hls := hl s hci
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hci
  have hp := callOkD5_parts hc
  have hlib := hp.libArgs
  have hargs := hp.argsOk
  have hhs := hp.heapShape
  have hht := hp.heapNoTail
  have hpl : Equiv.FragX.heapFn (Name s) = true →
      plainCallD (INSTR_Call (t, EXP_Ident (ID_Global (Name s))) args anns obs) = true := by
    intro hf
    simp only [plainCallD, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true] at hargs ⊢
      intro a ha'
      have := hargs a ha'
      simp only [Bool.and_eq_true] at this
      exact this.2
    · have hls' : Name s ∈ libs := List.contains_iff_mem.1 hls
      have hh := hht
      simp only [Equiv.FragX.heapNoTail, List.contains_iff_mem.2 hls', hf, Bool.and_true,
        Bool.not_true, Bool.false_or] at hh
      rw [List.all_eq_true] at hh ⊢
      intro a ha'
      have := hh a ha'
      revert this
      rcases a with _ | _ | _ | _ | _ | _ | _ <;> (try rename_i tc; cases tc) <;> simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  refine ⟨?_, ?_⟩
  · by_cases he : s = string.ofString "malloc"
    · subst he
      refine .inr ?_
      have hm : (Name (string.ofString "malloc")) = Equiv.FragX.nm "malloc" := rfl
      have hpl' := hpl (by simp [Equiv.FragX.heapFn, hm])
      rw [hm] at hls hlib
      obtain ⟨x, hx, hpos⟩ := libArgsOkD_malloc hls hlib
      simp only [heapShapeD, hls, hm, beq_self_eq_true, Bool.and_true, Bool.not_true,
        Bool.false_or, Bool.true_and] at hhs
      cases id with
      | IVoid _ => simp at hhs
      | IId _ =>
      match args, hx with
      | [((t1, EXP_Integer n), pa)], hx =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        cases hx
        simp only [mallocShapeD, mallocLitD, hpl', Bool.true_and, decide_eq_true_eq]
        exact hpos
    · exact .inl he
  · by_cases he : s = string.ofString "free"
    · subst he
      refine .inr ?_
      have hm : (Name (string.ofString "free")) = Equiv.FragX.nm "free" := rfl
      have hpl' := hpl (by simp [Equiv.FragX.heapFn, hm])
      rw [hm] at hls
      simp only [heapShapeD, hls, hm, beq_self_eq_true, Bool.and_true, Bool.not_true,
        Bool.false_or, Bool.true_and] at hhs
      have hnm : (Equiv.FragX.nm "free" == Equiv.FragX.nm "malloc") = false := by decide +kernel
      simp only [hnm, Bool.not_false] at hhs
      match t, id, args, hhs, hpl' with
      | .DTYPE_Base .DTYPE_Void, IVoid _, [((.DTYPE_Base .DTYPE_Pointer, _), _)], _, hpl' =>
        simpa [freeShapeD] using hpl'
    · exact .inl he

theorem memIntrCall_of_callOkD5 {names libs : List function_id} {gl ha id i}
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (h : callOkD5 names libs gl ha id i = true) (hm : isMemIntrCall i = true) :
    memIntrCallOk (id, i) = true := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    cases e <;> try (simp [isMemIntrCall] at hm; done)
    rename_i x; cases x <;> try (simp [isMemIntrCall] at hm; done)
    rename_i f; cases f <;> try (simp [isMemIntrCall] at hm; done)
    rename_i s
    simp only [isMemIntrCall] at hm
    have hp := callOkD5_parts h
    have hn := hp.name
    have hlib := hp.libArgs
    have hobs := hp.obsEmpty
    have hargs := hp.argsOk
    have hanns := hp.annsOk
    have hshape := hp.memIntrShape
    have hnt := hp.memIntrNoTail
    obtain ⟨hl, hmi⟩ := hdecl s (List.contains_iff_mem.1 hn) hm
    simp only [Equiv.FragX.memIntrNoTail, hl, hmi, Bool.and_self, Bool.not_true,
      Bool.false_or] at hnt
    rw [hl, hmi] at hshape
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hshape
    have hfl : ∀ y, args.getLast? = some y → falseLitD y.1.2 = true := by
      unfold libArgsOkD at hlib
      rw [nm_ne_of_memIntr hm "malloc" (by decide +kernel),
        nm_ne_of_memIntr hm "puts" (by decide +kernel), hl, hmi] at hlib
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.getLast?_map] at hlib
      intro y hy; rw [hy] at hlib; exact hlib
    simp only [List.all_eq_true, Bool.and_eq_true] at hargs
    cases id with
    | IId _ => cases t <;> simp [memIntrShapeD] at hshape
    | IVoid _ =>
    simp only [memIntrShapeD, Bool.and_eq_true, beq_iff_eq] at hshape
    obtain ⟨⟨hv, hlen⟩, hlast⟩ := hshape
    match t, hv with
    | .DTYPE_Base .DTYPE_Void, _ =>
    simp only [memIntrCallOk, hm, hobs, hlen, Bool.and_eq_true, beq_self_eq_true, and_true,
      true_and, List.all_eq_true]
    refine ⟨⟨?_, fun x hx => by rw [memIntrAttrOk_eq_immargD]; exact (hargs x hx).2⟩, ?_⟩
    · cases hy : args.getLast? with
      | none => rw [hy] at hlast; cases hlast
      | some y =>
        rw [hy] at hlast
        rcases y with ⟨⟨yt, ye⟩, ya⟩
        have hya := (hargs _ (List.mem_of_getLast? hy)).2
        have hf := hfl _ hy
        match yt, hlast with
        | .DTYPE_Base (.DTYPE_I .xH), _ =>
        simp only [Option.map_some, Option.getD_some, volFalseArg, Bool.and_eq_true,
          memIntrFalseLit_eq_falseLitD, memIntrAttrOk_eq_immargD]
        exact ⟨hf, List.all_eq_true.2 hya⟩
    · intro a ha
      have := List.all_eq_true.1 hanns a ha
      have hnt' := List.all_eq_true.1 hnt a ha
      cases a <;> try (simp at this; done)
      rename_i tc; cases tc
      · simp at hnt'
      · simp at this
      · rfl
  | _ => simp [isMemIntrCall] at hm

/-- `HeapCallDecF4.heapShapes_of_f4frD` at F5. -/
theorem heapShapes_of_f5frD (h : f5frD? fr q = true) :
    Equiv.Sim.HeapCallDecF4.heapShapesD q = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  simp only [heapShapesD, List.all_eq_true]
  intro d hd b hb x hx
  rcases x with ⟨⟨id, ins⟩, md⟩
  have hc := (instrOkD5_of_f5frD h hd hb hx).1
  show heapShapeOk (id, ins) = true
  cases hci : callIntr? ins with
  | none => unfold heapShapeOk; rw [hci]
  | some s =>
    obtain ⟨t, args, anns, obs, rfl, hli⟩ := callIntr?_some hci
    have hc' : callOkD5 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) id
        (INSTR_Call (t, EXP_Ident (ID_Global (Name s))) args anns obs) = true := by
      cases id <;> exact hc
    have hmem : Name s ∈ defNamesD q ++ declNamesD q :=
      List.contains_iff_mem.1 (callOkD5_parts hc').name
    have hdecl := intr_declared5 h hmem hli
    refine heapShapeOk_of_callOkD5 hc' ?_
    intro s' hs'
    rw [hci] at hs'; cases hs'; exact hdecl

/-- `HeapCallDecF4.heapCallsOk_of_f4frD` at F5, without the shapes premise. -/
theorem heapCallsOk_of_f5frD (h : f5frD? fr q = true) :
    Equiv.Sim.HeapCallDec.heapCallsOkD q = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  have hs := heapShapes_of_f5frD h
  simp only [heapCallsOkD, heapShapesD, List.all_eq_true] at hs ⊢
  intro d hd b hb x hx
  rcases x with ⟨⟨id, ins⟩, md⟩
  have hc := (instrOkD5_of_f5frD h hd hb hx).1
  have hfa := freeArgOkD_of_freeOkD (freeOkD_of_f5frD h hd) hb hx
  have hsx := hs d hd b hb _ hx
  show heapCallOk (id, ins) = true
  unfold heapCallOk
  cases hci : callIntr? ins with
  | none => rfl
  | some s =>
    obtain ⟨t, args, anns, obs, rfl, hli⟩ := callIntr?_some hci
    have hc' : callOkD5 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) id
        (INSTR_Call (t, EXP_Ident (ID_Global (Name s))) args anns obs) = true := by
      cases id <;> exact hc
    have hmem : Name s ∈ defNamesD q ++ declNamesD q :=
      List.contains_iff_mem.1 (callOkD5_parts hc').name
    have hdecl := intr_declared5 h hmem hli
    simp only at hsx
    unfold heapShapeOk at hsx
    rw [hci] at hsx
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] at hsx ⊢
    obtain ⟨hm, hf⟩ := hsx
    refine ⟨?_, ?_⟩
    · rcases hm with hm | hm
      · exact .inl hm
      · by_cases he : s = string.ofString "malloc"
        · subst he
          exact .inr (mallocCallOk_of_callOkD5 hc' hdecl hci hm)
        · exact .inl he
    · rcases hf with hf | hf
      · exact .inl hf
      · by_cases he : s = string.ofString "free"
        · subst he
          exact .inr (freeCallOk_of_callOkD5 hc' hdecl hfa hci hf)
        · exact .inl he

/-- `MemIntrDec.memIntrCallsOk_of_f4frD` at F5. -/
theorem memIntrCallsOk_of_f5frD (h : f5frD? fr q = true) : memIntrCallsOkD q = true := by
  have hdecl := memIntr_hdecl5 h
  simp only [memIntrCallsOkD, List.all_eq_true]
  intro d hd b hb x hx
  rcases x with ⟨⟨id, ins⟩, md⟩
  have hc := (instrOkD5_of_f5frD h hd hb hx).1
  cases hm : isMemIntrCall ins
  · simp
  · simp only [Bool.not_true, Bool.false_or]
    cases ins <;> try (simp [isMemIntrCall] at hm; done)
    exact memIntrCall_of_callOkD5 hdecl (by cases id <;> exact hc) hm

/-- **`WalkLibF4.heapCallOk_walk4` at F5.** -/
theorem heapCallOk_walk5 (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp} {md : VMd}
    (him : ((id, ins), md) ∈ vb.blk_code) :
    (Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc") →
      Equiv.Sim.MallocSim4.mallocCallOk (id, ins) = true) ∧
    (Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") →
      Equiv.Sim.FreeSim4.freeCallOk (id, ins) = true) := by
  have h' := Equiv.Sim.HeapCallDec.heapCallOk_of_mem (heapCallsOk_of_f5frD h) hd hvb him
  exact ⟨Equiv.Sim.HeapCallDec.heapCallOk_malloc h', Equiv.Sim.HeapCallDec.heapCallOk_free h'⟩

/-- `MemIntrCallWalk.memIntr_of_inF4D` at F5. -/
theorem memIntr_of_inF5D (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp} {md : VMd}
    (him : ((id, ins), md) ∈ vb.blk_code) {n : string}
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    isMemIntrCall ins = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  rw [libIntr?_eq] at hli
  obtain ⟨t, args, anns, obs, rfl, hi⟩ := callIntr?_some hli
  have hc := (instrOkD5_of_f5frD h hd hvb him).1
  have hc' : callOkD5 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) id
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    cases id <;> exact hc
  have hmem : Name n ∈ defNamesD q ++ declNamesD q :=
    List.contains_iff_mem.1 (callOkD5_parts hc').name
  have hdecl := List.contains_iff_mem.1 (intr_declared5 h hmem hi)
  obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
  have hok : declOkD vd = true := List.all_eq_true.1 (f5frD?_declOk h) vd hvd
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
    simp only [declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
  simpa [isMemIntrCall] using Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hl hi hn

/-- **`WalkLibF4.memIntrCallOk_walk4` at F5.** -/
theorem memIntrCallOk_walk5 (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp} {md : VMd}
    (him : ((id, ins), md) ∈ vb.blk_code) (n : string)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    memIntrCallOk (id, ins) = true := by
  have hm := memIntr_of_inF5D h hd hvb him hli hn
  have hM := memIntrCallsOk_of_f5frD h
  have h1 := List.all_eq_true.1 hM d hd
  have h' := List.all_eq_true.1 (List.all_eq_true.1 h1 vb hvb) _ him
  simpa [hm] using h'

/-- `FreeRootF4.freeArg_root_of_inF4D` at F5: a declared `free` frees a `malloc` root. -/
theorem freeArg_root_of_inF5D (h : f5frD? fr q = true) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp} {md : VMd}
    (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free")) :
    ∃ y, Equiv.Sim.FreeSim4.freeArg? ins = some y ∧ y ∈ mallocRootsD d := by
  have hfa := Equiv.Sim.HeapCallDecF4.freeArgOkD_of_freeOkD (freeOkD_of_f5frD h hd) hvb him
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨t, args, anns, obs, rfl, hlk⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  have hc := (instrOkD5_of_f5frD h hd hvb him).1
  have hmem : Name (string.ofString "free") ∈ defNamesD q ++ declNamesD q := by
    cases id <;> exact List.contains_iff_mem.1 (callOkD5_parts hc).name
  have hdecl := intr_declared5 h hmem hlk
  have hdecl' : (declNamesD q).contains (Equiv.FragX.nm "free") = true := hdecl
  simp only [Equiv.Sim.HeapCallDecF4.freeArgOkD, hdecl', Bool.not_true, Bool.false_or,
    show (Name (string.ofString "free")) = Equiv.FragX.nm "free" from rfl, bne_self_eq_false]
    at hfa
  split at hfa
  · exact ⟨_, rfl, List.contains_iff_mem.1 hfa⟩
  · cases hfa

/-- `RelF4.libName_of_decl` at F5: a declared callee that is not an intrinsic is `puts` or
`putchar`. -/
theorem libName_of_decl5 (h : f5frD? fr q = true) {f : function_id} (hf : f ∈ declNamesD q)
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp (.EXP_Ident (.ID_Global f) : exp dtyp) = none) :
    f = Equiv.FragX.nm "puts" ∨ f = Equiv.FragX.nm "putchar" := by
  obtain ⟨dcl, hdm, rfl⟩ := List.mem_map.1 hf
  have hok := List.all_eq_true.1 (f5frD?_declOk h) dcl hdm
  simp only [declOkD, Bool.and_eq_true, List.contains_iff_mem] at hok
  have hl := hok.1.1.1.1
  simp only [Equiv.FragX.libDecls, List.map, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hni ⊢
  all_goals first | exact .inl rfl | exact .inr rfl | (exfalso; exact absurd hni (by decide +kernel))

end Lib

/-! ## Declarations, against LLVM2Lean's module -/

section Decls
variable {ws : List FnWit} {q : VProg} {m : Module} {fr : Bool}

/-- `HeapDeclF4.declOkD_of_inF4D` at F5. -/
theorem declOkD_of_inF5D (h : f5frD? fr q = true) : ∀ d ∈ q.m_declarations, declOkD d = true := by
  exact List.all_eq_true.1 (f5frD?_declOk h)

/-- `HeapDeclF4.heapDecl_walk4_of` at F5 (`WalkLibF4.heapDecl_walk4`'s conclusion). -/
theorem heapDecl_walk5 (hC : CorrWith ws q m) (h : f5frD? fr q = true) :
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      Equiv.Corr.heapDeclOk dc = true) ∧
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) ∧
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧
        ∀ a ∈ dc.paramAttrs, a = {}) := by
  have declRel : ∀ {d : LLVM2Lean.IR.DeclId} {dc : LLVM2Lean.IR.Decl}, m.decls[d]? = some dc →
      ∃ vd ∈ q.m_declarations, DeclRel vd dc ∧ declOkD vd = true := by
    intro d dc hd
    have hm : dc ∈ m.decls.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
    obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
    have hvd' : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
    exact ⟨vd, hvd', hr, declOkD_of_inF5D h vd hvd'⟩
  have inert : ∀ vd, declOkD vd = true → vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
    intro vd h; simp only [declOkD, Bool.and_eq_true] at h; exact h.1.1.2
  refine ⟨?_, ?_, ?_⟩
  · intro d dc hd
    obtain ⟨vd, -, hr, -⟩ := declRel hd
    exact hr.2.2.2.2.2.2
  · intro d dc hd _
    obtain ⟨vd, -, hr, hok⟩ := declRel hd
    exact ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr (inert vd hok),
      Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩
  · intro d dc hd hb
    obtain ⟨vd, hvd, hr, hok⟩ := declRel hd
    refine ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr (inert vd hok), ?_,
      Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩
    apply Equiv.Sim.HeapDeclF4.declRel_not_nofree hr (inert vd hok)
    simp only [declOkD, Bool.and_eq_true] at hok
    have hn : vd.dc_name = Equiv.FragX.nm "free" := by
      rw [hr.1, Equiv.Sim.HeapDeclF4.name_free hb]; rfl
    simpa [hn] using hok.2

/-- `HeapEnvF4.heapEnv_of_corr` at F5. -/
theorem heapEnv_of_corr5 (hC : CorrWith ws q m) (h : f5frD? fr q = true) :
    m.replaces? .malloc = none ∧ m.replaces? .free = none ∧ m.mayRunThreads = false := by
  refine ⟨Equiv.Sim.HeapEnvF4.replaces_malloc m, Equiv.Sim.HeapEnvF4.replaces_free m, ?_⟩
  unfold LLVM2Lean.IR.Module.mayRunThreads
  rw [hC.target]
  have h1 : (LLVM2Lean.IR.Target.x86 == .nvptx) = false := by decide
  rw [h1, Bool.false_or, List.any_eq_false]
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hk : Equiv.Sim.HeapEnvF4.keptName vd.dc_name = true := (List.mem_filter.1 hvd).2
  have hq : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hok : declOkD vd = true := declOkD_of_inF5D h vd hq
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    simp only [declOkD, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [hr.1] at hk hl
  obtain ⟨f, hf⟩ := Equiv.Sim.HeapEnvF4.keptLib_pinned hl hk
  have hh := hr.2.2.2.2.2.2
  simp only [Equiv.Corr.heapDeclOk, hf, decide_eq_true_eq] at hh
  have hname : LLVM2Lean.IR.Libc.Fn.ofName? dc.name = some f := by
    unfold LLVM2Lean.IR.Decl.builtin? at hh
    exact (Option.filter_eq_some_iff.1 hh).1
  have hpt : LLVM2Lean.IR.Libc.Fn.ofName? "pthread_create" = none := by decide +kernel
  have hne : (dc.name == "pthread_create") = false := by
    cases h : (dc.name == "pthread_create")
    · rfl
    · rw [beq_iff_eq] at h; rw [h, hpt] at hname; cases hname
  have hef : dc.isEnvFrame = false := by simp [LLVM2Lean.IR.Decl.isEnvFrame, hh]
  rw [hne, hef]; decide

/-- `RelF4.mayRunThreads_F4` at F5. -/
theorem mayRunThreads_F5 (hC : CorrWith ws q m) (h : f5frD? fr q = true) :
    m.mayRunThreads = false := by
  exact (heapEnv_of_corr5 hC h).2.2

/-- `RelF4.hnd_of_defName` at F5: a defined function is not a declaration's callee. -/
theorem hnd_of_defName5 (hC : CorrWith ws q m) (h : f5frD? fr q = true) {f : function_id}
    (hf : f ∈ defNamesD q) :
    ∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      (.EXP_Ident (.ID_Global f) : exp dtyp) ≠ .EXP_Ident (.ID_Global (.Name (string.ofString dc.name))) := by
  intro d dc hd heq
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hd
  have hfe : f = vd.dc_name := by
    rw [hrel.1]; injection heq with h; injection h
  have hvm : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hN := f5frD?_nodup h
  have hl : f ∈ declNamesD q := by
    rw [hfe]; exact List.mem_map.2 ⟨vd, hvm, rfl⟩
  have h2 := (List.nodup_append.1 hN).1
  exact (List.nodup_append.1 h2).2.2 f hl f hf rfl

end Decls

/-! ## The head instruction at a walk position -/

section Walk
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.ParamsV
  Vellvm.Semantics.Implementations.IPtrInfinite Vellvm.Semantics.InterpretationStack
  Vellvm.Semantics.Denotation Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
variable {q : mcfg dtyp} {ws : List FnWit} {m : Module}
  {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
  {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {fr : Bool}

/-- **`WalkSideF4.instrOk_walk4` at F5**: the head instruction passes `instrOkD5`. -/
theorem instrOk_walk5 (hD : f5frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label}
    {vb : VBlock} (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id}
    {ins : instr dtyp} {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    instrOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) (id, ins)
      = true := by
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  exact (instrOkD5_of_f5frD hD hdm hbm him).1

/-- `WalkSideF4.argvFree_walk4` at F5. -/
theorem argvFree_walk5 (hD : f5frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label}
    {vb : VBlock} (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id}
    {ins : instr dtyp} {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y, argvOf d = some y → instrMentionsD y ins = false := by
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  intro y hy
  exact Equiv.Corr.instr_not_mentions_argv (argvUnusedD_of_f5frD hD hdm) hy hbm him

/-- `WalkSideF4.opdPtrOk_walk4` at F5. -/
theorem opdPtrOk_walk5 (hD : f5frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label}
    {vb : VBlock} (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id}
    {ins : instr dtyp} {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y ∈ instrOpdsD ins, opdPtrOkD y = true := by
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hp := ptrConstOkD_of_f5frD hD hdm
  simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
  exact fun y hy => (hp vb hbm).1.2 _ him y hy

/-- An operand `@g` of an `instrOkD5` instruction names a global (`opd_glob_of_instrOkD4` at F5).
F5's floating-point literals are not identifiers, so they add no case. -/
theorem opd_glob_of_instrOkD5 {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {ins : instr dtyp} (hok : instrOkD5 fr names libs gl ha (id, ins) = true)
    {y : dtyp × exp dtyp} (hy : y ∈ instrOpdsD ins) {g : global_id}
    (hg : y.2 = EXP_Ident (ID_Global g)) : g ∈ gl := by
  have atomD5_glob : ∀ {g : global_id}, atomD5 gl (EXP_Ident (ID_Global g)) = true → g ∈ gl :=
    fun h => by simpa [atomD5] using h
  obtain ⟨t, e⟩ := y
  simp only at hg; subst hg
  cases id <;> cases ins <;> simp only [instrOkD5, instrOpdsD, callOkD5] at hok hy
  case IId.INSTR_Op op =>
    unfold opOkD5 at hok
    cases op <;> simp only [opOpdsD, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hy <;>
      (try simp at hy)
    case OP_Conversion conv _ _ _ =>
      obtain ⟨rfl, rfl⟩ := hy
      rcases Bool.or_eq_true_iff.1 hok with hok | hok
      · cases conv with
        | CONV_Pure c => cases c <;> simp_all [opOkD, atomD]
        | _ => simp_all [opOkD]
      · revert hok; split <;> intro hok <;> (try (simp at hok; done)) <;>
          (rename_i heq
           first | obtain ⟨-, -, rfl, -⟩ := heq | (injection heq with _ _ h3; subst h3)
           all_goals simp only [Bool.and_eq_true] at hok
           all_goals first | exact atomD5_glob hok.2 | exact atomD5_glob hok.1 | simp_all [atomD5])
    case OP_GetElementPtr _ _ p idxs =>
      rcases Bool.or_eq_true_iff.1 hok with hok | hok
      · simp [opOkD] at hok
      · simp only [Bool.and_eq_true, List.all_eq_true] at hok
        rcases hy with rfl | hy
        · exact atomD5_glob hok.1.1.1.2
        · exact atomD5_glob (hok.1.2 _ hy).2
    all_goals
      first
      | (obtain rfl | rfl | rfl := hy <;> simp_all [opOkD, atomD, atomD5, tatomD5, intAtomD])
      | (obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := hy <;> simp_all [opOkD, atomD, atomD5])
      | (obtain rfl | rfl := hy <;> simp_all [opOkD, atomD, atomD5, tatomD5, intAtomD])
      | (obtain rfl := hy; simp_all [opOkD, atomD, atomD5, tatomD5, intAtomD])
      | skip
  all_goals first
    | (simp at hok; done)
    | (simp at hy; done)
    | skip
  all_goals simp at hy
  · obtain ⟨pa, hmem⟩ := hy
    rename_i fn _ _ _
    obtain ⟨ft, fe⟩ := fn
    revert hok; split
    · simp only [Bool.and_eq_true, List.all_eq_true]
      intro hok
      rename_i heq
      injection heq with _ h2; subst h2
      have := (hok.1.1.1.1.1.2 _ hmem).1
      simp only [tatomD5, Bool.and_eq_true] at this
      exact atomD5_glob this.2
    · simp
  · subst hy; simp only [Bool.and_eq_true] at hok; exact atomD5_glob hok.1.2
  · obtain ⟨pa, hmem⟩ := hy
    rename_i fn _ _ _
    obtain ⟨ft, fe⟩ := fn
    revert hok; split
    · simp only [Bool.and_eq_true, List.all_eq_true]
      intro hok
      rename_i heq
      injection heq with _ h2; subst h2
      have := (hok.1.1.1.1.1.2 _ hmem).1
      simp only [tatomD5, Bool.and_eq_true] at this
      exact atomD5_glob this.2
    · simp
  · simp only [Bool.and_eq_true] at hok
    rcases hy with rfl | rfl
    · exact atomD5_glob hok.1.1.1.2
    · exact atomD5_glob hok.1.2

/-- **`RelF4.globalOpd_walk4` at F5**: every operand of the head instruction is a `GlobalOpd`. -/
theorem globalOpd_walk5 (hC : CorrWith ws q m) (hD : f5frD? fr q = true)
    (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label}
    {vb : VBlock} (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id}
    {ins : instr dtyp} {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y ∈ instrOpdsD ins, Equiv.Sim.InstrF4Mem.GlobalOpd m y.2 := by
  intro y hy
  obtain ⟨t, e⟩ := y
  cases e
  case EXP_Ident i =>
    cases i
    case ID_Global g =>
      exact Equiv.Whole.RelF4.globalOpd_of_mem hC
        (opd_glob_of_instrOkD5 (instrOk_walk5 hD hH hvb hcodeV) hy rfl)
    all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h

end Walk

/-! ## LLVM2Lean's side: `InF5L` -/

section L
variable {m : Module} {fr : Bool}

theorem inF5L_func (hL : bodyL5? fr m = true ∧ sigL5? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : funcL5 fr fn = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [bodyL5?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rwa [(Array.getElem?_eq_some_iff.mp hg).2] at this

theorem inF5L_attrs (hL : bodyL5? fr m = true ∧ sigL5? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : inertAttrsL fn.attrs = true := by
  have := inF5L_func hL hg
  simp only [funcL5, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

/-- `RelF4.hM_of_InF4L` at F5: no parameter or return attributes. -/
theorem hM_of_InF5L (hL : bodyL5? fr m = true ∧ sigL5? m = true) : ∀ (g : FnId) (fn : Func),
    m.funcs[g]? = some fn → fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  have := inF5L_func hL hg
  simp only [funcL5, Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.1.1.1.2⟩
  simpa using this.1.1.2

/-- `RelF4.hcb_of_InF4L` at F5: no `byval` parameter. -/
theorem hcb_of_InF5L (hL : bodyL5? fr m = true ∧ sigL5? m = true) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF5L hL f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

/-- `RelF4.inF4L_ret` at F5: a function returns an F5 result type (`retTyL5`) or `void`. -/
theorem inF5L_ret (hL : bodyL5? fr m = true ∧ sigL5? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : retTyL5 fn.ty.ret = true ∨ fn.ty.ret = .void := by
  obtain ⟨-, hs⟩ := hL
  simp only [sigL5?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · left
    simp only [mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- `RelF4.inF4L_params` at F5: a function's parameters are F5 scalars (`scalarTyL5`). -/
theorem inF5L_params (hL : bodyL5? fr m = true ∧ sigL5? m = true) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : fn.ty.params.all scalarTyL5 = true := by
  obtain ⟨-, hs⟩ := hL
  simp only [sigL5?, Bool.and_eq_true] at hs
  have := Array.all_eq_true.mp hs.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  split at this
  · simp only [mainSigL, decide_eq_true_eq] at this
    rcases this with h | h <;> rw [h] <;> rfl
  · simp only [Bool.and_eq_true] at this
    exact this.1.2

/-- `RelF4.inF4L_norec` at F5. -/
theorem inF5L_norec (hL : bodyL5? fr m = true ∧ sigL5? m = true) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
  rw [List.all_eq_true]
  intro fn hfn
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  rw [Array.getElem?_toList] at hg
  simp [inertAttrsL.norecurse (inF5L_attrs hL hg)]

end L

/-! ## Examples (rule 6)

Instance: `data/f5-corr/double_mem_call.ll` (`dblMemV`/`dblMemM`): `@main` calls
`double @f(double)` with the literal `2.0`. Its call passes `callOkD5`, and `callOkD4` rejects it
(the `double` argument is not a `tatomD4`), so the F5 projections are not F4's in disguise. Also
the heap and memory-intrinsic facts on F5's corpus pairs. Mutations: `not_callOkD4_dblMem`
(the same call at F4's `callOkD4`), `not_inF5D_vecMem` (a vector-of-`double` call is outside
F5) and `not_inF5D_fp80` (an `x86_fp80` `fadd` is outside F5), so no projection applies to
them. -/

namespace Examples

open Equiv.Corr.FragmentF5Examples

/-- `@main`, the second definition of `dblMemV` (after `@f`). -/
def dblMemMain : VDef := dblMemV.m_definitions[1]'(by decide +kernel)

/-- `@main`'s (only) block. -/
def dblMemBlk : VBlock := dblMemMain.df_instrs.blks[0]'(by decide +kernel)

/-- `@main`'s first instruction `%a = call double @f(double 2.0)`, with its metadata. -/
def dblMemCallMd : (instr_id × instr dtyp) × VMd := dblMemBlk.blk_code[0]'(by decide +kernel)

def dblMemCall : instr_id × instr dtyp := dblMemCallMd.1

theorem dblMemMain_name : dblMemMain.df_prototype.dc_name = Name (string% "main") := by
  decide +kernel

/-- **Instance**: the call is in `callOkD5` at `dblMemV`'s names. -/
theorem callOkD5_dblMem :
    callOkD5 (defNamesD dblMemV ++ declNamesD dblMemV) (declNamesD dblMemV) (globNamesD dblMemV)
      (hasAllocaD dblMemMain) dblMemCall.1 dblMemCall.2 = true := by
  decide +kernel

/-- **Mutation (F4)**: `callOkD4` rejects the same call (its argument is a `double` literal). -/
theorem not_callOkD4_dblMem :
    callOkD4 (defNamesD dblMemV ++ declNamesD dblMemV) (declNamesD dblMemV) (globNamesD dblMemV)
      (hasAllocaD dblMemMain) dblMemCall.1 dblMemCall.2 = false := by
  decide +kernel

theorem dblMemCall_isCall :
    ∃ fn args anns obs, dblMemCall.2 = .INSTR_Call fn args anns obs := by
  unfold dblMemCall dblMemCallMd dblMemBlk dblMemMain
  exact ⟨_, _, _, _, rfl⟩

/-- `callOkD5_of_f5frD` gives the instance from `inF5D_dblMem`, at `@main`'s first call. -/
example : callOkD5 (defNamesD dblMemV ++ declNamesD dblMemV) (declNamesD dblMemV)
    (globNamesD dblMemV) (hasAllocaD dblMemMain) dblMemCall.1 dblMemCall.2 = true :=
  callOkD5_of_f5frD (fr := false) inF5D_dblMem (List.getElem_mem _) (List.getElem_mem _)
    (md := dblMemCallMd.2) (List.getElem_mem _) dblMemCall_isCall

example : Equiv.Sim.HeapCallDecF4.heapShapesD dblMemV = true := heapShapes_of_f5frD (fr := false) inF5D_dblMem
example : memIntrCallsOkD Equiv.Whole.ExamplesRunF5F6.F5_fpext_fptruncV = true := memIntrCallsOk_of_f5frD (fr := false) inF5D_fpext_fptrunc
example : Equiv.Sim.HeapCallDec.heapCallsOkD Equiv.Whole.ExamplesRunF5F6.F5_qnan_unoV = true :=
  heapCallsOk_of_f5frD (fr := false) inF5D_qnan_uno

/-- The result type of `@f` in `dblMemM` is `double`: `inF5L_ret`'s `retTyL5` admits it, F4's
`tyL2` does not. -/
theorem dblMem_ret_f5 : dblMemM.funcs.toList.all (fun fn =>
    fn.name == "main" || retTyL5 fn.ty.ret) = true := by
  decide +kernel

theorem dblMem_ret_not_f4 : dblMemM.funcs.toList.all (fun fn =>
    fn.name == "main" || tyL2 fn.ty.ret) = false := by
  decide +kernel

/-- **Instance** for `inF5L_params`: `@f(double)`'s parameter is
`scalarTyL5`, the check `sigL5?` makes per function. -/
theorem dblMem_params_f5 : dblMemM.funcs.toList.all (fun fn =>
    fn.ty.params.all scalarTyL5) = true := by
  decide +kernel

/-- **Mutation**: F4's parameter check `scalarTyL` rejects the `double` parameter, so
`inF5L_params` concludes an F5-only fact. -/
theorem dblMem_params_not_f4 : dblMemM.funcs.toList.all (fun fn =>
    fn.ty.params.all Equiv.Corr.scalarTyL) = false := by
  decide +kernel

/-- **Mutation**: the vector-of-`double` call pair is outside `InF5D`, so no projection applies. -/
example : ¬ InF5D vecMemV := not_inF5D_vecMem

/-- **Mutation**: the `x86_fp80` program is outside `InF5D`. -/
example : ¬ InF5D fp80V := not_inF5D_fp80

end Examples

end Equiv.Whole.InF5Facts
