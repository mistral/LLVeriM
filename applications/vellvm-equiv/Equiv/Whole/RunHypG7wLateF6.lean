import Equiv.Whole.RunHypG7wReachF6
import Equiv.Whole.FnF4AggI64RunHypInv
import Equiv.Whole.RunHypG7wEntryTopF6

/-!
# `G7wLate` along the run of `g7w_memcpy.ll`: the key bound after the first `memcpy` and `%h`'s slot

`RunHypG7wReachF6.runHypF6_g7w_of_late` needs `G7wLate x`
at every `Reach6 g7wP` position. This file proves two of its four clauses by a run-invariant table,
and leaves the other two as one smaller named premise, `G7wLateRest`:

* `LateJ`: `RunHypG7wReachF6.g7wJ` (`InvW k` for `k ≤ 5`), and in the entry block:
  - at `k = 6` (the `malloc`), Vellvm's keys are below `lowBound + 37`. The first `llvm.memcpy` keeps
    the owner of every byte (`FnF4AggI64RunHypInv.memcpy_intr_keepsOP`), hence the key set, so `InvW 5`'s
    bound carries over (`keysBelow_ownEq`);
  - at `k = 7, 8`, `%h` is a `Slot8` allocation pointer (`HSlot`). The `malloc(i64 8)` runs to
    `F6Mutations.malloc8St` (`malloc8_step`, `RunsTo.det`): 8 fresh bytes at `nk8` owned by `np8`,
    and `logAfterLib` logs `⟨nk8, 8, mallocAlign = 8⟩` for `np8`. `nk8 ≤ lowBound + 45` comes from
    the `k = 6` bound (`F6RunHypInst.nk_bound`). The second `llvm.memcpy` keeps the owners, `%h`'s local
    (`IVoid` result), the globals and the log.
* The table needs `TplInstr` only at non-call instructions: at the `malloc`, `TplInstr` (which the
  template asks for every instruction) would only give `logAfter`, which does not log a `malloc`. So
  this file restates the template's reach part with that guard (`TplInstrN`, `tinvN_step`,
  `reach6_tplN`; the proof is `RunHypTplF6.tinv_step`'s). Every `TplInstr` is a `TplInstrN`, so
  `g7w_instrJ` is reused unchanged.
* **Open (named premise `G7wLateRest`, not a sorry):** `@gd`'s `Slot8` at `k = 5, 7`, and `%h`'s 8
  pointer bytes at `k = 8`.
* `g7wLate_of_rest`, and `runHypF6_g7w_of_rest : RunHypF6 g7wP` from `G7wLateRest` and
  `AddrAdmissible`.
* With `addrAdmissible_g7w_of` and the premise-free `mallocAligned16`: `runHypF6_g7w_late`
  (from `G7wLate` only) and `runHypF6_g7w_rest` (from `G7wLateRest`
  only).
* Rule 6: `G7wLateRest` has no reached instance here, and nor does `LateJ` at `k = 6..8`.
  `RunHypG7wReachF6.g7w_reached_k5` reaches `k = 5`, and the next two steps (`memcpy`, `malloc`) are
  open.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7wLateF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6 Equiv.Whole.RunHypF6G7wStatic Equiv.Whole.RunHypG7wFactsF6
open Equiv.Whole.RunHypTplF6 Equiv.Whole.RunHypG7wReachF6
open Equiv.Whole.RunHypTplF6G7w (g7wLayout le_of_drop_cons)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8 nk8 np8 malloc8St bytes8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId)
open Equiv.Whole.LdstReachedF6 (aId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The template's reach part, with `TplInstr` asked at non-calls only -/

section tplN
variable {p : Equiv.Fragment.Prog}

/-- `TplInstr` at a non-call instruction (`isCall i = false`), which is the only instruction a
`VStep.instr` runs. -/
def TplInstrN (L : Layout p) (I : block dtyp → Nat → VPos → Prop) : Prop :=
  ∀ (F : FTab) (b : block dtyp) (k : Nat) (x : VPos) (i : VInstrT) (c : code dtyp) (s' : FusedS)
      (log' : N → Option LogE),
    b ∈ L.bs → x.callers = [] → x.top.code = i :: c → b.blk_code.drop k = i :: c → isCall i = false →
    I b k x → RunsTo F (denote_instr i x.top.va) x.st () s' → logAfter F i x.st s' x.log log' →
    s'.2.2 = x.st.2.2 → I b (k + 1) ⟨{ x.top with code := c }, [], s', log'⟩

theorem tinvN_step {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (hI : TplInstrN L I)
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
          hI F b k ⟨fr, [], s, log⟩ i c s' log' hb rfl hc hd hnc hIk hr hla hg⟩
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

theorem tinvN_steps {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (hI : TplInstrN L I)
    (hL : TplLib L I) (hJ : TplJump L I) {F : FTab} {x y : VPos} (hx : TInv L I x) (h : VSteps6 (lower p) F x y) :
    TInv L I y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (tinvN_step hI hL hJ hx h1)

/-- **`RunHypTplF6.reach6_tpl` with `TplInstrN`.** -/
theorem reach6_tplN (L : Layout p) (I : block dtyp → Nat → VPos → Prop) (hE : TplEntry L I)
    (hI : TplInstrN L I) (hL : TplLib L I) (hJ : TplJump L I) : ∀ F x, Reach6 p F x → TInv L I x := by
  intro F x hR
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, ha, hP⟩ := hR
  refine tinvN_steps hI hL hJ ?_ hs
  have hI0 := hE F fv a s0 x0 he ha hP
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, -, -, -, rfl⟩ := he
  rw [L.defs] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [L.find0] at hb; cases hb
  exact ⟨rfl, rfl, L.b0, L.mem0, 0, rfl, rfl, hI0⟩

/-- A `TplInstr` is a `TplInstrN`. -/
theorem TplInstr.n {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (h : TplInstr L I) : TplInstrN L I :=
  fun F b k x i c s' log' hb hcs hc hd _ hI hr hla hg => h F b k x i c s' log' hb hcs hc hd hI hr hla hg

end tplN

/-! ## The table -/

/-- `%h` is a `Slot8` allocation pointer (`G7wLate`'s `k = 7, 8` clause). -/
def HSlot (x : VPos) : Prop :=
  ∃ a aid, Maps.lookup hId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid

/-- **The table**: `g7wJ`, and in the entry block the key bound at `k = 6` and `%h`'s slot at
`k = 7, 8`. -/
def LateJ (b : block dtyp) (k : Nat) (x : VPos) : Prop :=
  g7wJ b k x ∧ (b = g7wB0 → (k = 6 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBw + 37)) ∧
    (7 ≤ k → k ≤ 8 → HSlot x))

/-! ## The steps -/

set_option maxRecDepth 10000 in
/-- No instruction of the entry block carries `!range` metadata. -/
theorem g7w_md : ∀ i ∈ g7wB0.blk_code, metadata_range i.2 = none := by decide +kernel

/-- **An `llvm.memcpy` call** keeps the owner of every byte and writes no local of an `IVoid`. -/
theorem memcpy_ownEq {F : FTab} {gl : List global_id} {id : instr_id}
    {args : List ((dtyp × exp dtyp) × List param_attr)}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS}
    (ha : (args.all fun p => Equiv.Corr.tatomD4 gl p.fst && p.snd.all Equiv.Corr.immargD) = true)
    (hmd : metadata_range md = none)
    (hrun : RunsTo F (denote_instr ((id, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS)))
      args [] []), md) va) s () s') :
    ∃ σ' v, Equiv.Ops.OwnEq s.1 σ' ∧ s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  obtain ⟨dvs, σ', v, hh, rfl⟩ := Equiv.Whole.FnF4AggI64RunHypInv.intrCall_runsTo_inv F gl id _ _ _ md va
    .Intr_memcpy Equiv.Ops.heap_names_intrinsic.2.2.1 (.inl rfl) ha hmd s s' hrun
  exact ⟨σ', v, (Equiv.Whole.FnF4AggI64RunHypInv.memcpy_intr_keepsOP _ _ _ _ _ _ hh).1, rfl⟩

/-- `HSlot` carries over a step that keeps the owners, the locals and globals, and the log. -/
theorem hslot_keep {x y : VPos} (hO : Equiv.Ops.OwnEq x.st.1 y.st.1) (h2 : y.st.2 = x.st.2)
    (hl : y.log = x.log) (h : HSlot x) : HSlot y := by
  obtain ⟨a, aid, hlk, h0, h8, ⟨z, mb, hz⟩, le, hle, hrest⟩ := h
  refine ⟨a, aid, ?_, h0, h8, ?_, le, ?_, hrest⟩
  · show Maps.lookup hId y.st.2.1.1.stack_vars = _
    rw [h2]; exact hlk
  · have := hO.2 z
    change (read_byte_raw_mem (vmem y.st.1) z).map Prod.snd = (read_byte_raw_mem (vmem x.st.1) z).map Prod.snd at this
    rw [hz] at this
    cases hy : read_byte_raw_mem (vmem y.st.1) z with
    | none => rw [hy] at this; cases this
    | some q =>
      rw [hy] at this
      obtain ⟨q1, q2⟩ := q
      simp only [Option.map_some, Option.some.injEq] at this
      subst this
      exact ⟨z, q1, hy⟩
  · have e : GlueF4.logG (lower g7wP) y aid = GlueF4.logG (lower g7wP) x aid := by
      unfold GlueF4.logG GlueF4.globalLogE
      rw [hl]
      simp only [Equiv.Sim.VInstr.globals, h2]
    rw [e]; exact hle

set_option maxRecDepth 10000 in
theorem size8 : (Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
    (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))).toNat = 8 := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- **The `malloc` step**: from keys below `lowBound + 37`, `%h` is a `Slot8` pointer after
`%h = call ptr @malloc(i64 8)`. -/
theorem malloc_hslot {F : FTab} {m : List (metadata dtyp)} {x : VPos} {s' : FusedS} {log' : N → Option LogE}
    (hmd : metadata_range m = none)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBw + 37))
    (hr : RunsTo F (denote_instr (mallocI, m) x.top.va) x.st () s')
    (hla : GlueF4.logAfterLib F (mallocI, m) x.st s' x.log log') (c : code dtyp) :
    HSlot ⟨{ x.top with code := c }, [], s', log'⟩ := by
  have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr
    (Equiv.Whole.F6Mutations.malloc8_step F hId m hmd x.top.va x.st)).2
  subst hs
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib at hla
  simp only at hla
  simp only [hM, ↓reduceIte] at hla
  obtain ⟨v, vb, w, base, aid, hev, hvb, hw, hpo, hlog⟩ := hla
  have hv := Equiv.Whole.RunHypF3Reach.EvalTo.det hev
    (fun r _ k => VRun_atom r _ _ k _ _ (Equiv.Whole.F6Mutations.atom_c8 _))
  subst hv
  cases hvb
  have hlk : Maps.lookup hId (locals (malloc8St x.st hId)) =
      some (DVALUE_Base (DVALUE_Pointer (nk8 x.st, some [np8 x.st]))) :=
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hlk] at hw; cases hw
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hlb := lowBound_g7w_lt
  have hnk := Equiv.Whole.F6RunHypInst.nk_bound (s := x.st) (by omega) hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hnk : 0 < (nk8 x.st).toInt ∧ (nk8 x.st).toInt ≤ LBw + 37 + 8 := hnk
  refine ⟨nk8 x.st, np8 x.st, hlk, by omega, by omega, ?_, ⟨nk8 x.st, Z.to_N (dvalue_base_int_unsigned
    (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr (Vellvm.Semantics.Attributes.denote_int_syntax
      (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))))), GlueF4.mallocAlign⟩, ?_, rfl, ?_, ?_⟩
  · exact ⟨Z.ofInt ((nk8 x.st).toInt + (0 : Nat)), _, Equiv.Bridge.read_allocHeap_in { x.st.1 with state_provenance := np8 x.st } (np8 x.st) (nk8 x.st) bytes8 0
      (by rw [Equiv.Whole.F6Mutations.bytes8_len]; omega)⟩
  · show (log' (np8 x.st)).or _ = _
    rw [hlog]; simp
  · exact Nat.le_of_eq size8.symm
  · exact Nat.dvd_refl _

/-! ## The template's obligations -/

theorem late_entry : TplEntry g7wLayout LateJ := fun F fv a s0 x0 he ha hP =>
  ⟨g7w_entryJ F fv a s0 x0 he ha hP, fun _ => ⟨fun h => absurd h (by omega), fun h1 h2 => (by omega : False).elim⟩⟩

set_option maxRecDepth 10000 in
theorem late_instr : TplInstrN g7wLayout LateJ := by
  intro F b k x i c s' log' hb hcs hc hd hnc hI hr hla hg
  refine ⟨g7w_instrJ F b k x i c s' log' hb hcs hc hd hI.1 hr hla hg, fun hb0 => ?_⟩
  subst hb0
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hd
  have hk : k + 1 ≠ 6 ∧ k + 1 ≠ 7 ∧ k + 1 ≠ 8 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first
      | exact ⟨by omega, by omega, by omega⟩
      | (simp only [List.drop, List.cons.injEq] at hd
         obtain ⟨rfl, -⟩ := hd
         simp [isCall] at hnc)
  exact ⟨fun h => absurd h hk.1, fun h1 h2 => (by omega : False).elim⟩

set_option maxRecDepth 10000 in
theorem late_lib : TplLib g7wLayout LateJ := by
  intro F b k x i c n s' log' hb hcs hc hd hI hn hr hla hg
  refine ⟨g7w_libJ F b k x i c n s' log' hb hcs hc hd hI.1 hn hr hla hg, fun hb0 => ?_⟩
  subst hb0
  have hmd : metadata_range i.2 = none := g7w_md i (List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self))
  obtain ⟨hJ, hE⟩ := hI
  have hE := hE rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals first
    | exact ⟨fun h => absurd h (by omega), fun h1 h2 => (by omega : False).elim⟩
    | skip
  · -- k = 5: the first `memcpy`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨σ', v, hO, hs⟩ := memcpy_ownEq (gl := [gdId]) (by decide +kernel) hmd hr
    have hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBw + 37) :=
      (hJ.2 rfl (Nat.le_refl _)).1
    refine ⟨fun _ => ?_, fun h1 h2 => (by omega : False).elim⟩
    subst hs
    exact Equiv.Whole.FnF4AggI64RunHypInv.keysBelow_ownEq hO hK
  · -- k = 6: the `malloc`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact ⟨fun h => absurd h (by omega), fun _ _ => malloc_hslot hmd (hE.1 rfl) hr hla c⟩
  · -- k = 7: the second `memcpy`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨σ', v, hO, hs⟩ := memcpy_ownEq (gl := [gdId]) (by decide +kernel) hmd hr
    have hl : log' = x.log := hla
    refine ⟨fun h => absurd h (by omega), fun _ _ => ?_⟩
    subst hs
    exact hslot_keep (x := x) hO rfl hl (hE.2 (by omega) (by omega))

theorem late_jump : TplJump g7wLayout LateJ := by
  intro F b k x tgt b' s' s'' hb hcs hc hd hterm hbm hI ht hfind hp hg
  obtain ⟨hb', hJ⟩ := g7w_jumpJ F b k x tgt b' s' s'' hb hcs hc hd hterm hbm hI.1 ht hfind hp hg
  exact ⟨hb', hJ, fun _ => ⟨fun h => absurd h (by omega), fun h1 h2 => (by omega : False).elim⟩⟩

/-- **Every reached position of `g7w_memcpy.ll` satisfies the table.** -/
theorem reach_g7w_late : ∀ F x, Reach6 g7wP F x → TInv g7wLayout LateJ x :=
  reach6_tplN g7wLayout LateJ late_entry late_instr late_lib late_jump

/-! ## The open clauses and the assembly -/

/-- **The clauses of `G7wLate` this file does not prove** (its open steps): at the entry
block's suffix `drop k`,
* `k = 5, 7`: `@gd` is a `Slot8` allocation pointer (its entry slot from `build_global_environment`,
  kept by the `alloca`s, the `store` into `%s` and the `memcpy`s; `logG`'s `globalLogE` entry has
  size 8 and align 8, so the log needs `x.log gdAid = none`);
* `k = 8`: `%h`'s 8 bytes are one pointer's bytes in order (the second `memcpy` copies `@gd`'s bytes,
  which the first `memcpy` copied from `%s`). -/
def G7wLateRest (x : VPos) : Prop :=
  ∀ k, x.top.code = g7wB0.blk_code.drop k →
    (k = 5 ∨ k = 7 → ∃ a aid, Maps.lookup gdId (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) ∧
    (k = 8 → ∃ a aid pp ow, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

theorem g7w_len : g7wB0.blk_code.length = 11 := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk]; rfl

set_option maxRecDepth 10000 in
/-- **`G7wLate` from the table and the open clauses.** -/
theorem g7wLate_of_tinv {x : VPos} (hx : TInv g7wLayout LateJ x) (hR : G7wLateRest x) : G7wLate x := by
  obtain ⟨-, -, b, hb, k', -, hcode', hI⟩ := hx
  intro k hk
  obtain ⟨hG, hB⟩ := hR k hk
  have hl := g7w_len
  have hlen : (g7wB0.blk_code.drop k).length = 11 - k := by rw [List.length_drop, hl]
  have hb : b ∈ [g7wB0, g7wB1, g7wB2] := hb
  obtain ⟨-, hc1, hc2⟩ := g7w_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hlb := lowBound_g7w_lt
  rcases hb with rfl | rfl | rfl
  · have hlen' : (g7wB0.blk_code.drop k').length = 11 - k' := by rw [List.length_drop, hl]
    have hkk : k ≤ 8 → k' = k := by
      intro h8
      have e : (g7wB0.blk_code.drop k).length = (g7wB0.blk_code.drop k').length := by rw [← hk, ← hcode']
      rw [hlen, hlen'] at e
      omega
    obtain ⟨-, hE⟩ := hI
    have hE := hE rfl
    refine ⟨fun h6 => ?_, hG, fun h78 => ?_, hB⟩
    · have := hkk (by omega); subst this
      exact ⟨LBw + 37, by omega, by omega, hE.1 h6⟩
    · have := hkk (by omega); subst this
      exact hE.2 (by omega) (by omega)
  · rw [hcode', List.drop_eq_nil_of_le (by rw [hc1]; exact Nat.zero_le _)] at hk
    have := congrArg List.length hk
    rw [hlen] at this; simp at this
    refine ⟨fun h => absurd h (by omega), hG, fun h => (by omega : False).elim, hB⟩
  · rw [hcode', List.drop_eq_nil_of_le (by rw [hc2]; exact Nat.zero_le _)] at hk
    have := congrArg List.length hk
    rw [hlen] at this; simp at this
    refine ⟨fun h => absurd h (by omega), hG, fun h => (by omega : False).elim, hB⟩

/-- **`G7wLate` at every reached position, given the open clauses.** -/
theorem g7wLate_of_rest (hR : ∀ F x, Reach6 g7wP F x → G7wLateRest x) :
    ∀ F x, Reach6 g7wP F x → G7wLate x :=
  fun F x h => g7wLate_of_tinv (reach_g7w_late F x h) (hR F x h)

/-- **`RunHypF6 g7wP` from the open clauses and `AddrAdmissible`.** -/
theorem runHypF6_g7w_of_rest (hR : ∀ F x, Reach6 g7wP F x → G7wLateRest x) (hA : AddrAdmissible g7wP) :
    RunHypF6 g7wP :=
  runHypF6_g7w_of_late (g7wLate_of_rest hR) hA

/-! ## Composition with `AddrAdmissible`

`RunHypG7wAddrF6.addrAdmissible_g7w_of` gives `AddrAdmissible g7wP` from `G7wFacts` at every reached
position and `MallocAligned16`, which `RunHypG7wEntryTopF6.mallocAligned16` proves with no premise. So
`RunHypF6 g7wP` is conditional on `G7wLate` only, and with this file's table on `G7wLateRest` only. -/

/-- **`RunHypF6 g7wP` from `G7wLate` alone.** -/
theorem runHypF6_g7w_late (hL : ∀ F x, Reach6 g7wP F x → G7wLate x) : RunHypF6 g7wP :=
  runHypF6_g7w_of_late hL
    (RunHypG7wAddrF6.addrAdmissible_g7w_of (g7wFacts_of_reach_late hL)
      RunHypG7wEntryTopF6.mallocAligned16)

/-- **`RunHypF6 g7wP` from `G7wLateRest` alone** (the two clauses still open). -/
theorem runHypF6_g7w_rest (hR : ∀ F x, Reach6 g7wP F x → G7wLateRest x) : RunHypF6 g7wP :=
  runHypF6_g7w_late (g7wLate_of_rest hR)

end Equiv.Whole.RunHypG7wLateF6
