import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.RunHypF3Loop
import Equiv.Whole.F6Mutations

/-!
# `RunHypF6` of a multi-block `@main` without user calls, from a table

`sir_store_ok`'s
`RunHypF6` proof (`F6RunHypInst`, `F6RunHypInstClauses`, `F6RunHypInstF4`) is one block long: its
invariant `Inv` is a suffix `drop k` of the entry block's code with per-index facts `InvM k`. The
g7*/g8* probes have an entry block that ends in a `br` (unconditional, or conditional on a known
value) to blocks that only `ret`. This file factors the reach part of that proof over any finite
list of blocks of a call-free `@main`:

* `Layout p`: `@main` is `lower p`'s only definition, `b0` its entry block, `bs` a list of its
  blocks containing `b0`, and no instruction of a block of `bs` is a *user* call: each is not a call,
  or a call of one of Vellvm's intrinsics (`GlueF4.libIntr?`, i.e. `lookup_intrinsic`: e.g. `malloc`,
  `free`, `llvm.mem*`, also `llvm.fabs`, `llvm.smax`, `llvm.va_*`, `*.with.overflow`), which
  Vellvm runs as one library step in the same frame (`LibCallStep.intr`).
* `TInv L I x`: no caller, `@main`'s block map, and `x`'s code is a suffix `b.blk_code.drop k` of a
  block `b ∈ bs` with `x`'s terminator `b`'s, plus the caller's table `I b k x` (the per-position
  facts: bound locals, slots, bytes).
* `reach6_tpl`: every `Reach6` position satisfies `TInv L I`, given three obligations on `I`:
  the entry (`TplEntry`), one non-call instruction (`TplInstr`), one intrinsic call (`TplLib`) and
  one jump from a block's end to its target's start, after the target's `φ`s (`TplJump`). A `ret`
  needs a caller, so with `callers = []` it never steps. On a call-free layout `TplLib` is vacuous
  (`tplLib_of_callFree`).
* `runHypF6_of_tpl`: from `TInv L I` at every reached position and the per-head clause facts
  `HeadOk` (one field per run clause, clause 7 `NoInboundsWild` included), `RunHypF6 p`. The call
  clauses (`BadBoundMalloc`, `BadPutsByte`, `BadIntrAccess`, `BadFree`) are fields too; at a non-call
  head they hold outright (`HeadOk.ofNoCall` builds them from the other ten). `BadPlace`'s `malloc` arm is in `place`.

The table `I` is the caller's: `sir_store_ok`'s `InvM` at `b0` is one, and the g7 probes'
`G7Facts` is another.
-/

namespace Equiv.Whole.RunHypTplF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The layout and the invariant -/

/-- **A single-function layout without user calls** of `p`: `@main` (`df`) is the only definition,
`b0` its entry block, and `bs` a list of its blocks with `b0 ∈ bs`, each of whose instructions is
not a call or is a call of one of Vellvm's intrinsics (`libIntr? i = some _`, i.e. `lookup_intrinsic`:
e.g. `malloc`, `free`, `llvm.mem*`; `TplLib` must then hold at every one of them). Calls of defined
functions and of `@puts`/`@putchar` are excluded. -/
structure Layout (p : Equiv.Fragment.Prog) where
  df : definition dtyp (cfg dtyp)
  b0 : block dtyp
  bs : List (block dtyp)
  defs : (lower p).m_definitions = [df]
  find0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0
  mem0 : b0 ∈ bs
  nouser : ∀ b ∈ bs, ∀ i ∈ b.blk_code, isCall i = false ∨ (GlueF4.libIntr? i).isSome = true

variable {p : Equiv.Fragment.Prog}

/-- **The template invariant** at `x`: no caller, `@main`'s block map, and `x`'s code is the suffix
`b.blk_code.drop k` of a listed block `b`, whose terminator `x` carries, with the table's facts
`I b k x`. -/
def TInv (L : Layout p) (I : block dtyp → Nat → VPos → Prop) (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.bmap = ocfg_map (blks (df_instrs L.df)) ∧
    ∃ b ∈ L.bs, ∃ k, x.top.term = b.blk_term ∧ x.top.code = b.blk_code.drop k ∧ I b k x

/-! ## The obligations on the table -/

/-- **Entry**: the table holds at `@main`'s entry block, index 0. Of `Reach6`'s entry conjuncts it
receives `VMainEntry`, `ArgsPin` and `PinF4` (which contains `VPre`), not `TauTo (runV p) …`,
`EntryPinF4` or `GenvPin`: the probes it serves have no globals, so
`GenvPin` says nothing there, and their entry facts follow from `VMainEntry` and `PinF4`. A table that
needs the others is a premise to add here. The table `I` does not depend on `F`, and `TplInstr` and
`TplJump` are asked for every `F`: sound for call-free code, but a table cannot carry `FunTable`
facts. -/
def TplEntry (L : Layout p) (I : block dtyp → Nat → VPos → Prop) : Prop :=
  ∀ F fv a s0 x0, VMainEntry (lower p) F fv a s0 x0 → RunHypF3.ArgsPin a →
    GlueF4.PinF4 (lower p) F s0 a → I L.b0 0 x0

/-- **Instruction**: a non-call instruction `i` at index `k` of `b` keeps the table, at `k + 1`. -/
def TplInstr (L : Layout p) (I : block dtyp → Nat → VPos → Prop) : Prop :=
  ∀ (F : FTab) (b : block dtyp) (k : Nat) (x : VPos) (i : VInstrT) (c : code dtyp) (s' : FusedS)
      (log' : N → Option LogE),
    b ∈ L.bs → x.callers = [] → x.top.code = i :: c → b.blk_code.drop k = i :: c → I b k x →
    RunsTo F (denote_instr i x.top.va) x.st () s' → logAfter F i x.st s' x.log log' →
    s'.2.2 = x.st.2.2 → I b (k + 1) ⟨{ x.top with code := c }, [], s', log'⟩

/-- **Library step**: an intrinsic call `i` (`libIntr? i = some n`) at index `k` of `b`, run by
Vellvm's memory handler (`LibCallStep.intr`: `RunsTo` and `logAfterLib`, so a `malloc` logs its
block), keeps the table, at `k + 1`. Vacuous on a call-free layout (`tplLib_of_callFree`). -/
def TplLib (L : Layout p) (I : block dtyp → Nat → VPos → Prop) : Prop :=
  ∀ (F : FTab) (b : block dtyp) (k : Nat) (x : VPos) (i : VInstrT) (c : code dtyp) (n : string)
      (s' : FusedS) (log' : N → Option LogE),
    b ∈ L.bs → x.callers = [] → x.top.code = i :: c → b.blk_code.drop k = i :: c → I b k x →
    GlueF4.libIntr? i = some n → RunsTo F (denote_instr i x.top.va) x.st () s' →
    GlueF4.logAfterLib F i x.st s' x.log log' →
    s'.2.2 = x.st.2.2 → I b (k + 1) ⟨{ x.top with code := c }, [], s', log'⟩

/-- **Jump**: from the end of `b` (code `[]`), the terminator jumps to a listed block `b'` and the
table holds at `b'`'s index 0, after `b'`'s `φ`s. -/
def TplJump (L : Layout p) (I : block dtyp → Nat → VPos → Prop) : Prop :=
  ∀ (F : FTab) (b : block dtyp) (k : Nat) (x : VPos) (tgt : block_id) (b' : block dtyp)
      (s' s'' : FusedS),
    b ∈ L.bs → x.callers = [] → x.top.code = [] → b.blk_code.drop k = [] →
    x.top.term = b.blk_term → x.top.bmap = ocfg_map (blks (df_instrs L.df)) → I b k x →
    RunsTo F (denote_terminator b.blk_term) x.st (.inl tgt) s' →
    RM.find tgt (ocfg_map (blks (df_instrs L.df))) = some b' →
    RunsTo F (denote_phis x.top.cur b'.blk_phis) s' () s'' → s''.2.2 = x.st.2.2 →
    b' ∈ L.bs ∧ I b' 0 ⟨⟨ocfg_map (blks (df_instrs L.df)), x.top.va, tgt, b'.blk_code, b'.blk_term⟩,
      [], s'', x.log⟩

/-! ## The reach part -/

/-- A non-call is not an intrinsic call. -/
theorem libIntr_none_of_noCall {i : VInstrT} (h : isCall i = false) : GlueF4.libIntr? i = none := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases ins <;> simp_all [isCall, GlueF4.libIntr?]

/-- A non-call is not a `@puts`/`@putchar` call. -/
theorem libIO_false_of_noCall {q : mcfg dtyp} {i : VInstrT} (h : isCall i = false) :
    GlueF4.libIO? q i = false := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases ins <;> simp_all [isCall, GlueF4.libIO?]

/-- **The call-free case**: if no instruction of `bs` is a call, `TplLib` holds for every table. -/
theorem tplLib_of_callFree (L : Layout p) (h : ∀ b ∈ L.bs, ∀ i ∈ b.blk_code, isCall i = false)
    (I : block dtyp → Nat → VPos → Prop) : TplLib L I := by
  intro F b k x i c n s' log' hb _ _ hd _ hn
  have hi : i ∈ b.blk_code := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self)
  rw [libIntr_none_of_noCall (h b hb i hi)] at hn
  cases hn

theorem tinv_step {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (hI : TplInstr L I)
    (hL : TplLib L I) (hJ : TplJump L I) {F : FTab} {x y : VPos} (hx : TInv L I x) (h : VStep6 (lower p) F x y) :
    TInv L I y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hcs, hbm, b, hb, k, hterm, hcode, hIk⟩ := hx
  simp only at hcs hbm hterm hcode hIk
  subst hcs
  obtain ⟨h, hg⟩ := h
  cases hc : fr.code with
  | cons i c =>
    have hi : i ∈ b.blk_code := List.mem_of_mem_drop (by rw [← hcode, hc]; exact List.mem_cons_self)
    have hd : b.blk_code.drop k = i :: c := by rw [← hcode, hc]
    have hc' : c = b.blk_code.drop (k + 1) := by
      rw [← List.tail_drop, hd]; rfl
    rcases L.nouser b hb i hi with hnc | hsome
    · have hni := libIntr_none_of_noCall hnc
      have hnio : GlueF4.libIO? (lower p) i = false := libIO_false_of_noCall hnc
      rcases h with ⟨hs, -, -⟩ | ⟨hl, hok⟩
      · obtain ⟨s', log', rfl, hr, hla⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hnc hs
        exact ⟨rfl, hbm, b, hb, k + 1, hterm, hc',
          hI F b k ⟨fr, [], s, log⟩ i c s' log' hb rfl hc hd hIk hr hla hg⟩
      · exfalso
        cases hl with
        | intr _ _ _ _ _ _ _ _ _ hc' hn =>
          rw [hc] at hc'; cases hc'; rw [hni] at hn; cases hn
        | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' =>
          rw [hc] at hc'; cases hc'
          have := hok _ _ hc hni
          rw [hnio] at this; cases this
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsome
      rcases h with ⟨-, hnl, -⟩ | ⟨hl, -⟩
      · exfalso
        have := (hnl i c hc).1
        rw [hn] at this; cases this
      · cases hl with
        | intr _ _ _ _ _ s' _ log' _ hc'' _ hr hla =>
          rw [hc] at hc''; cases hc''
          exact ⟨rfl, hbm, b, hb, k + 1, hterm, hc',
            hL F b k ⟨fr, [], s, log⟩ i c n s' log' hb rfl hc hd hIk hn hr hla hg⟩
        | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc'' _ hni =>
          rw [hc] at hc''; cases hc''
          rw [hn] at hni; cases hni
  | nil =>
    rcases h with ⟨hs, -, -⟩ | ⟨hl, -⟩
    · obtain ⟨s', s'', tgt, b', ht, hfind, hp, rfl⟩ := Equiv.Whole.RunHypF3Loop.vstep_jump_inv hc hs
      have hd : b.blk_code.drop k = [] := by rw [← hcode, hc]
      rw [hterm] at ht
      rw [hbm] at hfind
      obtain ⟨hb', hI'⟩ := hJ F b k ⟨fr, [], s, log⟩ tgt b' s' s'' hb rfl hc hd hterm hbm hIk ht hfind hp hg
      refine ⟨rfl, hbm, b', hb', 0, rfl, rfl, ?_⟩
      simp only [hbm]
      exact hI'
    · exfalso
      cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem tinv_steps {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (hI : TplInstr L I)
    (hL : TplLib L I) (hJ : TplJump L I) {F : FTab} {x y : VPos} (hx : TInv L I x) (h : VSteps6 (lower p) F x y) :
    TInv L I y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (tinv_step hI hL hJ hx h1)

/-- **Every `Reach6` position of a layout without user calls satisfies the template invariant.** -/
theorem reach6_tpl (L : Layout p) (I : block dtyp → Nat → VPos → Prop) (hE : TplEntry L I)
    (hI : TplInstr L I) (hL : TplLib L I) (hJ : TplJump L I) : ∀ F x, Reach6 p F x → TInv L I x := by
  intro F x hR
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, ha, hP⟩ := hR
  refine tinv_steps hI hL hJ ?_ hs
  have hI0 := hE F fv a s0 x0 he ha hP
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, -, -, -, rfl⟩ := he
  rw [L.defs] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [L.find0] at hb; cases hb
  exact ⟨rfl, rfl, L.b0, L.mem0, 0, rfl, rfl, hI0⟩

/-! ## The clauses -/

/-- **The run clauses at a head** `x`: F4's `Bad` (over `withLogG`) and `BadConstWrite`, F6's
`BadPlace` (with its `malloc` arm), `BadStoreRange`, `BadPtrIntRange`, `BadWild`, `BadUnnamedObs`,
`BadDangling`, `BadPtrMix`, clause 7's `BadInboundsWild` (`NoInboundsWild`, the last conjunct of
`RunHypF6`; field `inbWild`), and F4's call clauses `BadBoundMalloc`, `BadPutsByte`,
`BadIntrAccess` (`llvm.mem*`) and `BadFree`. At a non-call head the call clauses hold outright (`HeadOk.ofNoCall`). -/
structure HeadOk (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop where
  bad : ¬ RunHypF3.Bad F (GlueF4.withLogG q x)
  constWrite : ¬ GlueF4.BadConstWrite q F x
  place : ¬ BadPlace F x
  storeRange : ¬ BadStoreRange F x
  ptrIntRange : ¬ BadPtrIntRange F x
  wild : ¬ BadWild F x
  unnamed : ¬ BadUnnamedObs q F x
  dangling : ¬ BadDangling F x
  ptrMix : ¬ BadPtrMix F x
  inbWild : ¬ BadInboundsWild F x
  boundMalloc : ¬ GlueF4.BadBoundMalloc F x
  putsByte : ¬ GlueF4.BadPutsByte F x
  intrAccess : ¬ GlueF4.BadIntrAccess q F x
  free : ¬ GlueF4.BadFree F x

/-- A head whose code is empty or starts with a non-call is not a call. -/
theorem head_noCall {x : VPos} (h : ∀ i c, x.top.code = i :: c → isCall i = false) (iid : instr_id)
    (dt : dtyp) (f : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
    (c : code dtyp) : x.top.code ≠ ((iid, INSTR_Call (dt, f) args anns obs), md) :: c := by
  intro hc
  have := h _ _ hc
  simp [isCall] at this

/-- **`HeadOk` at a non-call head** from its ten non-call clauses: `BadBoundMalloc`, `BadPutsByte`,
`BadIntrAccess` and `BadFree` need a call at the head. -/
theorem HeadOk.ofNoCall {q : mcfg dtyp} {F : FTab} {x : VPos}
    (h : ∀ i c, x.top.code = i :: c → isCall i = false)
    (bad : ¬ RunHypF3.Bad F (GlueF4.withLogG q x)) (constWrite : ¬ GlueF4.BadConstWrite q F x)
    (place : ¬ BadPlace F x) (storeRange : ¬ BadStoreRange F x) (ptrIntRange : ¬ BadPtrIntRange F x)
    (wild : ¬ BadWild F x) (unnamed : ¬ BadUnnamedObs q F x) (dangling : ¬ BadDangling F x)
    (ptrMix : ¬ BadPtrMix F x) (inbWild : ¬ BadInboundsWild F x) : HeadOk q F x := by
  refine ⟨bad, constWrite, place, storeRange, ptrIntRange, wild, unnamed, dangling, ptrMix, inbWild,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, e, v, vb, hm, -⟩
    unfold GlueF4.headMalloc at hm
    split at hm
    · rename_i heq; exact head_noCall h _ _ _ _ _ _ _ _ heq
    · cases hm
  · rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, j, d, hc, -⟩
    exact head_noCall h _ _ _ _ _ _ _ _ hc
  · rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
    unfold GlueF4.headMemIntr at hm
    split at hm
    · rename_i heq; exact head_noCall h _ _ _ _ _ _ _ _ heq
    · cases hm
  · rintro ⟨t, e, v, addr, hm, -⟩
    unfold GlueF4.headFree at hm
    split at hm
    · rename_i heq; exact head_noCall h _ _ _ _ _ _ _ _ heq
    · cases hm

/-- **`RunHypF6` from per-position head facts**, with no layout: `HeadOk` at every reached position
and `AddrAdmissible`'s module-initialisation half. This is the template's packing step on its own, for
callers that prove `HeadOk` at reached positions some other way (for example a two-frame reach). -/
theorem runHypF6_of_headOk
    (hok : ∀ F x, Reach6 p F x → HeadOk (lower p) F x)
    (hInit : ∀ F fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
      VMainEntry (lower p) F fv a s0 x0 → GlueF4.PinF4 (lower p) F s0 a →
      ¬ BadPlaceInit (lower p) s0) :
    RunHypF6 p :=
  ⟨⟨fun F x h => (hok F x h).bad, fun F x h => (hok F x h).constWrite,
      fun F x h => (hok F x h).boundMalloc, fun F x h => (hok F x h).putsByte,
      fun F x h => (hok F x h).intrAccess, fun F x h => (hok F x h).free⟩,
    ⟨hInit, fun F x h => (hok F x h).place⟩, fun F x h => ⟨(hok F x h).storeRange, (hok F x h).ptrIntRange⟩,
    fun F x h => (hok F x h).wild, fun F x h => (hok F x h).unnamed, fun F x h => (hok F x h).dangling,
    fun F x h => (hok F x h).ptrMix, fun F x h => (hok F x h).inbWild⟩

/-- **`RunHypF6` from the template**: the invariant at every reached position, the clause facts at
each table position, and `AddrAdmissible`'s module-initialisation half. -/
theorem runHypF6_of_tpl (L : Layout p) (I : block dtyp → Nat → VPos → Prop)
    (hR : ∀ F x, Reach6 p F x → TInv L I x)
    (hH : ∀ F x (b : block dtyp) (k : Nat), Reach6 p F x → b ∈ L.bs → x.callers = [] →
      x.top.code = b.blk_code.drop k → I b k x → HeadOk (lower p) F x)
    (hInit : ∀ F fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
      VMainEntry (lower p) F fv a s0 x0 → GlueF4.PinF4 (lower p) F s0 a →
      ¬ BadPlaceInit (lower p) s0) :
    RunHypF6 p :=
  runHypF6_of_headOk (fun F x hx =>
    let ⟨hc, _, b, hb, k, _, hcode, hIk⟩ := hR F x hx
    hH F x b k hx hb hc hcode hIk) hInit

end Equiv.Whole.RunHypTplF6
