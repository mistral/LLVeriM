import Equiv.Sim.HeapCallDec
import Equiv.Corr.FragmentF4
import Equiv.Corr.FragmentF4DecExamples

/-!
# F4's decider and the `malloc`/`free` call shape

`heapCallsOk_of_inF4D' : InF4D q → heapCallsOkD q = true`, and its per-call
form `heapCallOk_walk4_of`, which is `WalkLibF4.heapCallOk_walk4`'s conclusion.

**What `InF4D` gives** (`callOkD4`, `freeOkD`, `f4frD?`'s `is_intrinsic` clause):
* a callee that names a Vellvm intrinsic is a declaration (`intr_declared`; definitions are not
  intrinsics, D-0046), so `libArgsOkD`'s `malloc` clause applies: one literal `0 < n < 2^64`;
* a `free` of the declared `free` passes one local (`freeOkD`, `freeArgOkD_of_freeOkD`);
* no operand bundle; annotations are `tail`/`notail` markers only.

**The shapes `heapShapesD` checks follow from `InF4D`** (`heapShapes_of_inF4D`), so
`heapCallsOk_of_inF4D'` needs no premise:
* `tail`: `FragX.heapNoTail` in `callOkD4`;
* argument attributes: `callOkD4` admits only `immarg`, which `plainCallD` admits;
* the call's type/id shape: `heapShapeD` in `callOkD4` (as `memIntrShapeD`);
* `malloc`'s literal: `libArgsOkD`'s wrapped `litInt n % 2^64 > 0`, which `mallocCallOk` uses.

`lib_double_free.ll` is in F4 with the shapes (`inF4D_dfree`, `heapShapes_dfree`); its
`tail` variant `dfreeTailV` is outside F4 (`not_inF4D_dfreeTail`) and fails `heapCallsOkD`
(`not_heapCallsOk_dfreeTail`); the `-O1` build of `ub_use_after_free` fails the shapes
(`not_heapShapes_uafO1`).
-/

namespace Equiv.Sim.HeapCallDecF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr
open Equiv.Sim.HeapCallDec

/-- A call with no `tail` annotation and no argument attribute other than `immarg` (which lowering
merges in from a declaration `declare ptr @malloc(i64 immarg)` that F4's `declOk` admits, and which
neither side gives a meaning). -/
def plainCallD : instr dtyp → Bool
  | INSTR_Call _ args anns _ =>
      args.all (fun (_, pa) => pa.all memIntrAttrOk) && anns.all (fun | ANN_tail Tail => false | _ => true)
  | _ => false

/-- `malloc`'s literal wraps to a positive `i64`: `MallocSim4.mallocCallOk`'s range, the same as
`libArgsOkD`'s malloc arm (`litInt n % 2^64 > 0`). -/
def mallocLitD : instr dtyp → Bool
  | INSTR_Call _ [((_, EXP_Integer n), _)] _ _ =>
      decide (0 < Equiv.Corr.litInt n % 2 ^ 64)
  | _ => true

def mallocShapeD : instr_id × instr dtyp → Bool
  | (IId _, i) => plainCallD i && mallocLitD i
  | _ => false

def freeShapeD : instr_id × instr dtyp → Bool
  | (IVoid _, i@(INSTR_Call (.DTYPE_Base .DTYPE_Void, _) [((.DTYPE_Base .DTYPE_Pointer, _), _)] _ _)) =>
      plainCallD i
  | _ => false

def heapShapeOk (i : instr_id × instr dtyp) : Bool :=
  match callIntr? i.2 with
  | some s =>
      (!(s == string.ofString "malloc") || mallocShapeD i) &&
      (!(s == string.ofString "free") || freeShapeD i)
  | none => true

theorem callIntr?_some {ins : instr dtyp} {s : string} (h : callIntr? ins = some s) :
    ∃ t args anns obs, ins = INSTR_Call (t, EXP_Ident (ID_Global (Name s))) args anns obs ∧
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s ≠ none := by
  cases ins <;> simp only [callIntr?, reduceCtorEq] at h
  rename_i fn args anns obs
  rcases fn with ⟨t, e⟩
  simp only [Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at h
  split at h
  · rename_i s' 
    split at h
    · cases h; rename_i hh; exact ⟨t, args, anns, obs, rfl, by simp_all⟩
    · cases h
  · cases h

theorem anns_notail {anns : List (annotation dtyp)} {ha : Bool}
    (h1 : anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false) = true)
    (h2 : anns.all (fun | ANN_tail Tail => false | _ => true) = true) :
    anns.all Equiv.Corr.memIntrAnnOk = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro a ha'
  have x1 := h1 a ha'; have x2 := h2 a ha'
  cases a with
  | ANN_tail tc => cases tc <;> simp_all [memIntrAnnOk]
  | _ => simp at x1

theorem mallocCallOk_of_callOkD4 {names libs : List function_id} {gl ha id} {ins : instr dtyp}
    (hc : callOkD4 names libs gl ha id ins = true)
    (hl : libs.contains (Equiv.FragX.nm "malloc") = true)
    (hi : callIntr? ins = some (string.ofString "malloc")) (hs : mallocShapeD (id, ins) = true) :
    MallocSim4.mallocCallOk (id, ins) = true := by
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hi
  cases id with
  | IVoid _ => simp [mallocShapeD] at hs
  | IId x =>
  simp only [mallocShapeD, plainCallD, Bool.and_eq_true] at hs
  obtain ⟨⟨hpa, hnt⟩, hlit⟩ := hs
  have hp := callOkD4_parts hc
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
    simp only [MallocSim4.mallocCallOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hlit, hpa⟩, hobs⟩, anns_notail hanns hnt⟩

/-- `freeOkD`'s condition on one instruction: a call of `free` (when declared) passes one local. -/
def freeArgOkD (libs : List function_id) (roots : List local_id) : instr_id × instr dtyp → Bool
  | (_, INSTR_Call (_, EXP_Ident (ID_Global f)) args _ _) =>
      !libs.contains (Equiv.FragX.nm "free") ||
      (f != Equiv.FragX.nm "free" || (match args with
        | [((_, EXP_Ident (ID_Local x)), _)] => roots.contains x
        | _ => false))
  | _ => true

theorem freeCallOk_of_callOkD4 {names libs : List function_id} {gl ha id roots} {ins : instr dtyp}
    (hc : callOkD4 names libs gl ha id ins = true)
    (hl : libs.contains (Equiv.FragX.nm "free") = true)
    (hfa : freeArgOkD libs roots (id, ins) = true)
    (hi : callIntr? ins = some (string.ofString "free")) (hs : freeShapeD (id, ins) = true) :
    FreeSim4.freeCallOk (id, ins) = true := by
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hi
  simp only [freeArgOkD, hl, Bool.not_true, Bool.false_or,
    show (Name (string.ofString "free")) = Equiv.FragX.nm "free" from rfl, bne_self_eq_false] at hfa
  have hp := callOkD4_parts hc
  have hobs := hp.obsEmpty
  have hanns := hp.annsOk
  match id, t, args, hfa, hs with
  | IVoid n, .DTYPE_Base .DTYPE_Void, [((.DTYPE_Base .DTYPE_Pointer, EXP_Ident (ID_Local x)), pa)], _, hs =>
    simp only [freeShapeD, plainCallD, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hs
    simp only [FreeSim4.freeCallOk, Bool.and_eq_true]
    exact ⟨⟨hs.1, hobs⟩, anns_notail hanns hs.2⟩

theorem freeArgOkD_of_freeOkD {libs : List function_id} {d : VDef} (h : freeOkD libs d = true)
    {b} (hb : b ∈ d.df_instrs.blks) {i : instr_id × instr dtyp} {md} (hi : (i, md) ∈ b.blk_code) :
    freeArgOkD libs (mallocRootsD d) i = true := by
  rcases i with ⟨id, ins⟩
  cases hl : libs.contains (Equiv.FragX.nm "free")
  · unfold freeArgOkD; split <;> simp_all
  · unfold freeOkD at h
    rw [hl] at h
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at h
    have := h b hb ((id, ins), md) hi
    cases ins with
    | INSTR_Call fn args anns obs =>
      rcases fn with ⟨t, e⟩
      cases e with
      | EXP_Ident x =>
        cases x with
        | ID_Global f =>
          simp only [freeArgOkD, hl, Bool.not_true, Bool.false_or]
          exact this
        | _ => rfl
      | _ => rfl
    | _ => rfl

/-- A callee name of `f4frD?` that is a Vellvm intrinsic is a declaration (definitions are not
intrinsics, D-0046). -/
theorem intr_declared {fr : Bool} {q : VProg} (h : f4frD? fr q = true) {s : string}
    (hs : Name s ∈ defNamesD q ++ declNamesD q)
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s ≠ none) :
    (declNamesD q).contains (Name s) = true := by
  simp only [f4frD?, Bool.and_eq_true] at h
  have hni := List.all_eq_true.1 h.2.1
  rcases List.mem_append.1 hs with hs | hs
  · have := hni _ hs
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at this
    cases hl : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s
    · exact absurd hl hi
    · rw [hl] at this; cases this
  · exact List.contains_iff_mem.2 hs

/-- **Every `malloc`/`free` call has the shape `heapShapeOk`** (no `tail`, no argument attribute,
`free`'s `void (ptr)` shape, `malloc`'s named result): the part of the sites' call condition that
`f4frD?` does not check on `mcfg dtyp`. -/
def heapShapesD (q : VProg) : Bool :=
  q.m_definitions.all fun d => d.df_instrs.blks.all fun b =>
    b.blk_code.all fun (i, _) => heapShapeOk i

/-- **`callOkD4` gives `heapShapeOk`** when the callee, if a Vellvm intrinsic, is a declaration:
`heapShapeD` gives the id/type shape, `heapNoTail` the absence of `tail`, the
argument check the `immarg`-only attributes, and `libArgsOkD`'s malloc arm the wrapped literal. -/
theorem heapShapeOk_of_callOkD4 {names libs : List function_id} {gl ha id} {ins : instr dtyp}
    (hc : callOkD4 names libs gl ha id ins = true)
    (hl : ∀ s, callIntr? ins = some s → libs.contains (Name s) = true) :
    heapShapeOk (id, ins) = true := by
  unfold heapShapeOk
  cases hci : callIntr? ins with
  | none => rfl
  | some s =>
  have hls := hl s hci
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hci
  have hp := callOkD4_parts hc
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

theorem heapCallOk_of_instrOkD4 {fr : Bool} {q : VProg} (hq : f4frD? fr q = true) {ha}
    {i : instr_id × instr dtyp} (roots)
    (hc : instrOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) ha i = true)
    (hfa : freeArgOkD (declNamesD q) roots i = true) (hs : heapShapeOk i = true) :
    heapCallOk i = true := by
  rcases i with ⟨id, ins⟩
  unfold heapCallOk
  cases hci : callIntr? ins with
  | none => rfl
  | some s =>
    obtain ⟨t, args, anns, obs, rfl, hli⟩ := callIntr?_some hci
    have hc' : callOkD4 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) ha id
        (INSTR_Call (t, EXP_Ident (ID_Global (Name s))) args anns obs) = true := by
      cases id <;> exact hc
    have hmem : Name s ∈ defNamesD q ++ declNamesD q := by
      exact List.contains_iff_mem.1 (callOkD4_parts hc').name
    have hdecl := intr_declared hq hmem hli
    unfold heapShapeOk at hs
    rw [hci] at hs
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] at hs ⊢
    obtain ⟨hm, hf⟩ := hs
    refine ⟨?_, ?_⟩
    · rcases hm with hm | hm
      · exact .inl hm
      · by_cases he : s = string.ofString "malloc"
        · subst he
          exact .inr (mallocCallOk_of_callOkD4 hc' hdecl hci hm)
        · exact .inl he
    · rcases hf with hf | hf
      · exact .inl hf
      · by_cases he : s = string.ofString "free"
        · subst he
          exact .inr (freeCallOk_of_callOkD4 hc' hdecl hfa hci hf)
        · exact .inl he

/-- **`f4frD?` and the heap-call shapes give `heapCallsOkD`**. -/
theorem heapCallsOk_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true)
    (hs : heapShapesD q = true) : heapCallsOkD q = true := by
  have hq := h
  simp only [f4frD?, Bool.and_eq_true] at h
  have hdefs := h.1.2
  simp only [heapCallsOkD, heapShapesD, List.all_eq_true] at hs ⊢
  intro d hd b hb x hx
  have h1 := List.all_eq_true.1 hdefs d hd
  simp only [defOkD4, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1.1.2 b hb
  simp only [blockOkD4, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.1.2 x hx
  simp only [Bool.and_eq_true] at h3
  exact heapCallOk_of_instrOkD4 hq _ h3.1 (freeArgOkD_of_freeOkD h1.2 hb hx) (hs d hd b hb x hx)

/-- **`f4frD?` gives the heap-call shapes**: with `heapNoTail`, `heapShapeD` and `mallocCallOk`'s
wrapped literal, `heapShapesD` is not a premise. -/
theorem heapShapes_of_f4frD {fr : Bool} {q : VProg} (h : f4frD? fr q = true) :
    heapShapesD q = true := by
  have hq := h
  simp only [f4frD?, Bool.and_eq_true] at h
  have hdefs := h.1.2
  simp only [heapShapesD, List.all_eq_true]
  intro d hd b hb x hx
  have h1 := List.all_eq_true.1 hdefs d hd
  simp only [defOkD4, Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.1 h1.1.1.2 b hb
  simp only [blockOkD4, Bool.and_eq_true] at h2
  have h3 := List.all_eq_true.1 h2.1.2 x hx
  simp only [Bool.and_eq_true] at h3
  have hc := h3.1
  rcases x with ⟨⟨id, ins⟩, md⟩
  show heapShapeOk (id, ins) = true
  cases hci : callIntr? ins with
  | none => unfold heapShapeOk; rw [hci]
  | some s =>
    obtain ⟨t, args, anns, obs, rfl, hli⟩ := callIntr?_some hci
    have hc' : callOkD4 (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) (hasAllocaD d) id
        (INSTR_Call (t, EXP_Ident (ID_Global (Name s))) args anns obs) = true := by
      cases id <;> exact hc
    have hmem : Name s ∈ defNamesD q ++ declNamesD q := by
      exact List.contains_iff_mem.1 (callOkD4_parts hc').name
    have hdecl := intr_declared hq hmem hli
    refine heapShapeOk_of_callOkD4 hc' ?_
    intro s' hs'
    rw [hci] at hs'; cases hs'; exact hdecl

theorem heapShapes_of_inF4D {q : VProg} (h : InF4D q) : heapShapesD q = true :=
  heapShapes_of_f4frD h

/-- `heapCallsOk_of_inF4D` without the `heapShapesD` premise. -/
theorem heapCallsOk_of_inF4D' {q : VProg} (h : InF4D q) : heapCallsOkD q = true :=
  heapCallsOk_of_f4frD h (heapShapes_of_inF4D h)

/-- Deprecated: its `heapShapesD` premise follows from `InF4D` (`heapShapes_of_inF4D`); use
`heapCallsOk_of_inF4D'`. -/
@[deprecated heapCallsOk_of_inF4D' (since := "2026-12-02")]
theorem heapCallsOk_of_inF4D {q : VProg} (h : InF4D q) (_hs : heapShapesD q = true) :
    heapCallsOkD q = true := heapCallsOk_of_inF4D' h

/-- **`WalkLibF4.heapCallOk_walk4`'s conclusion** from `InF4D` and `heapShapesD`. -/
theorem heapCallOk_walk4_of {q : VProg} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hs : heapShapesD q = true)
    {d : VDef} (hd : d ∈ q.m_definitions)
    {vb} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code) :
    (Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc") →
      MallocSim4.mallocCallOk (id, ins) = true) ∧
    (Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") →
      FreeSim4.freeCallOk (id, ins) = true) := by
  have h := heapCallOk_of_mem (heapCallsOk_of_f4frD hD hs) hd hvb him
  exact ⟨heapCallOk_malloc h, heapCallOk_free h⟩

/-! ## Rule 6 -/

/-- **Instance**: `lib_double_free.ll` (`malloc(i64 4)`, two `free(ptr %ptr)`) is in F4 and has
the heap-call shapes (as `heapShapes_of_inF4D` says). -/
theorem inF4D_dfree : InF4D Equiv.Corr.ExamplesHeap.dfreeV := by
  unfold InF4D; decide +kernel
theorem heapShapes_dfree : heapShapesD Equiv.Corr.ExamplesHeap.dfreeV = true := by decide +kernel
theorem heapCallsOk_dfree' : heapCallsOkD Equiv.Corr.ExamplesHeap.dfreeV = true :=
  heapCallsOk_of_inF4D' inF4D_dfree

/-- **Mutation**: the `-O1` build (`tail call`, `noundef`) fails `heapShapesD`. -/
theorem not_heapShapes_uafO1 : heapShapesD HeapCallDec.uafO1V = false := by decide +kernel

/-- `lib_double_free.ll` with `tail` added to each `malloc`/`free` call: still in F4 (`@main` has
no `alloca`, so `callOkD4` admits `tail`, D-0021), but not of the sites' notail shape. -/
def tailCall : instr dtyp → instr dtyp
  | INSTR_Call f args anns obs => INSTR_Call f args (ANN_tail Tail :: anns) obs
  | i => i

def dfreeTailV : VProg :=
  let q := Equiv.Corr.ExamplesHeap.dfreeV
  { q with m_definitions := q.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, tailCall i), md) } } } }

/-- **Mutation**: the `tail` variant fails `heapCallsOkD` (and `heapShapesD`); it is also outside F4
(`FragX.heapNoTail`), which is what lets `heapShapes_of_inF4D` drop the `heapShapesD` premise. -/
theorem not_inF4D_dfreeTail : ¬ InF4D dfreeTailV := by unfold InF4D; decide +kernel
theorem not_heapCallsOk_dfreeTail : heapCallsOkD dfreeTailV = false := by decide +kernel
theorem not_heapShapes_dfreeTail : heapShapesD dfreeTailV = false := by decide +kernel

/-- **Instance**: `mallocsmall.ll` with the literal `2^64+16` (`i64` value `16`) is in F4
(`FragmentF4DecExamples.inF4D_malloc64p16`) and has the heap-call shapes: the counterexample to the
old `0 < n < 2^64` range of `mallocLitD`/`mallocCallOk`. -/
theorem heapShapes_malloc64p16 : heapShapesD (Equiv.Corr.FragmentF4DecExamples.setMallocArg
    Equiv.Corr.FragmentF4DecExamples.two64p16 Equiv.Corr.FragmentF4DecExamples.mallocSmall) = true := by
  decide +kernel

/-! ### `immarg` on the declarations

`immarg_heap.ll` declares `malloc(i64 immarg)` and `free(ptr immarg)`; F4's `declOk` admits
`immarg` on a declaration's parameters, and lowering (`merge_callee_attrs`) copies it to each
call's argument. It is in F4 and of the sites' shape: `plainCallD` admits `immarg`-only lists, which
Corr relates to no LLVM2Lean attribute (`PAttrRel.immarg_eq`). Vellvm runs it to exit 0. -/

def immargV : VProg := vellvm_prog% "fixtures/immarg/immarg_heap.v.ast"

/-- **Instance**: lowered, the calls carry the declarations' `immarg`. -/
theorem immarg_calls : immargV.m_definitions.any (fun d => d.df_instrs.blks.any fun b =>
    b.blk_code.any fun ((_, i), _) => match i with
      | INSTR_Call _ args _ _ => args.any fun (_, pa) => !pa.isEmpty && pa.all memIntrAttrOk
      | _ => false) = true := by decide +kernel
theorem inF4D_immarg : InF4D immargV := by unfold InF4D; decide +kernel
theorem heapShapes_immarg : heapShapesD immargV = true := by decide +kernel
theorem heapCallsOk_immarg : heapCallsOkD immargV = true :=
  heapCallsOk_of_inF4D' inF4D_immarg

/-- `noundef` added to every call argument. -/
def noundefArgs : instr dtyp → instr dtyp
  | INSTR_Call f args anns obs => INSTR_Call f (args.map fun (a, pa) => (a, PARAMATTR_Noundef :: pa)) anns obs
  | i => i

def immargNoundefV : VProg :=
  { immargV with m_definitions := immargV.m_definitions.map fun d =>
      { d with df_instrs := { d.df_instrs with blks := d.df_instrs.blks.map fun b =>
          { b with blk_code := b.blk_code.map fun ((id, i), md) => ((id, noundefArgs i), md) } } } }

/-- **Mutation**: a `noundef` argument attribute still fails the shapes. -/
theorem not_heapShapes_immargNoundef : heapShapesD immargNoundefV = false := by decide +kernel

end Equiv.Sim.HeapCallDecF4
