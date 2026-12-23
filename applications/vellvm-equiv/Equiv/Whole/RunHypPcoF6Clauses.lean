import Equiv.Whole.RunHypPcoF6Call
import Equiv.Whole.ExamplesRunF5Call

/-!
# `RunHypF6` for `ptr_callee_out.ll` from the state facts

`runHypF6_pco_of_state (hS : ∀ F x, Reach6 pcoP F x → PcoState x) : RunHypF6 pcoP` reduces every
clause of `RunHypF6 pcoP` (F4's six clauses, F6's six clauses and clause 7, `NoInboundsWild`) to
`PcoState` (`RunHypPcoF6Inv.lean`), whose proof from the run invariant is
(`pcoState_of_inv`). As `RunHypG8csF6.runHypF6_g8cs_of_state`:
* the code shape is `pco_shape` (`twoFrame_reach`), and `pco_heads` lists the nine head shapes: a
  terminator, `@main`'s two `alloca`s, its `store i32 %argc, ptr %x`, its calls of `@put` and `@get`,
  `@put`'s `store ptr %x, ptr %out` and `@get`'s two `load`s;
* the four accesses read `PcoState`'s `LocBlk` of the accessed local (`pco_accessOps`): the pointer is
  an allocation pointer (`NoWildAccess`), its block's first byte is owned by it (`NoDanglingObs`), and
  the log entry, the range and the alignment give F4's `BadAccess`/`BadAlign` (`access_ok_so`);
* the stored values are `%argc`, an `i32` with no pointer leaf, and `%x`, the pointer of a block in
  `[0, 2^64)` (`StoreInRange`); there is no `ptrtoint` and no `getelementptr`;
* `@get`'s first `load` reads `%slot`'s eight bytes, one pointer's in order (`NoPtrMix`); its second
  `load` is `i32`, with no `ptr` leaf;
* the two `alloca`s are within the key bound (`AddrAdmissible`, F4's `BadBound`);
* neither call is `malloc`, `free` or a memory intrinsic (`@put` and `@get` are not Vellvm intrinsics),
  and `BadPutsByte` cannot hold, since both calls name definitions
  (`ExamplesRunF5Call.putsDefined_of_defCalls`);
* there is no global (`logG_pco`, `not_badConstWrite_pco`, `notBadPlaceInit_pco`).

Scope: Vellvm side only (`RunHypF6` is a Vellvm-side hypothesis); `PcoState` is the premise.
Standard axioms only.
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
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)
open Equiv.Whole.RunHypG8csF6 (evalTo_local allocOk_cs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section clauses

/-- **What the clauses read at a reached position of ptr_callee_out**: the shape and the state. -/
def PcoFacts (x : VPos) : Prop := PcoShape x ∧ PcoState x

set_option maxRecDepth 10000 in
/-- **The nine head shapes of a `PcoShape` position.** -/
theorem pco_heads {x : VPos} (h : PcoShape x) :
    x.top.code = [] ∨
    (∃ m c, x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), m) :: c ∧ x.top.code = mainB0.blk_code) ∨
    (∃ m c, x.top.code = ((IId slotId, INSTR_Alloca ptrT [al8]), m) :: c ∧
      x.top.code = mainB0.blk_code.drop 1) ∨
    (∃ m c, x.top.code = ((IVoid 0, INSTR_Store (i32, locE argcId) (ptrT, locE xId) [al4]), m) :: c ∧
      x.top.code = mainB0.blk_code.drop 2) ∨
    (∃ md c, x.top.code = callPut md :: c) ∨
    (∃ md c, x.top.code = callGet md :: c) ∨
    (∃ m c, x.top.code = ((IVoid 0, INSTR_Store (ptrT, locE xId) (ptrT, locE outId) [al8]), m) :: c ∧
      x.top.code = putB0.blk_code) ∨
    (∃ m c, x.top.code = ((IId pId, INSTR_Load ptrT (ptrT, locE slotId) [al8]), m) :: c ∧
      x.top.code = getB0.blk_code) ∨
    (∃ m c, x.top.code = ((IId vId, INSTR_Load i32 (ptrT, locE pId) [al4]), m) :: c ∧
      x.top.code = getB0.blk_code.drop 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨mdS, hp⟩, ⟨g1, g2, hg⟩, m1, m2, m3, mdP, mdG, hm⟩ :=
    pco_facts
  rcases h with h0 | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl h0
  · have hk' := hk
    rw [hm] at hk
    rcases k with _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inl ⟨_, _, hk, by simpa using hk'⟩)
    · exact .inr (.inr (.inl ⟨_, _, hk, hk'⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, _, hk, hk'⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk⟩)))))
    · exact .inl (by rw [hk]; simp)
  · have hk' := hk
    rw [hp] at hk
    rcases k with _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk, by simpa using hk'⟩))))))
    · exact .inl (by rw [hk]; simp)
  · have hk' := hk
    rw [hg] at hk
    rcases k with _ | _ | k <;> simp only [List.drop] at hk
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, hk, by simpa using hk'⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, hk, hk'⟩)))))))
    · exact .inl (by rw [hk]; simp)

/-- The two calls name no Vellvm intrinsic: not `malloc`. -/
theorem headMalloc_calls {x : VPos} {i : VInstrT} {c : code dtyp}
    (h : x.top.code = i :: c) (hi : (∃ md, i = callPut md) ∨ ∃ md, i = callGet md) :
    GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc; rw [h]
  rcases hi with ⟨md, rfl⟩ | ⟨md, rfl⟩
  · rfl
  · simp [GlueF4.isMallocExp, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, call_hint_get]

/-- The two calls name no Vellvm intrinsic: not `free`. -/
theorem headFree_calls {x : VPos} {i : VInstrT} {c : code dtyp}
    (h : x.top.code = i :: c) (hi : (∃ md, i = callPut md) ∨ ∃ md, i = callGet md) :
    GlueF4.headFree x = none := by
  unfold GlueF4.headFree; rw [h]
  rcases hi with ⟨md, rfl⟩ | ⟨md, rfl⟩
  · rfl
  · simp [GlueF4.isFreeExp, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, call_hint_get]

/-- The two calls name no Vellvm intrinsic: not a memory intrinsic. -/
theorem headMemIntr_calls {x : VPos} {i : VInstrT} {c : code dtyp}
    (h : x.top.code = i :: c) (hi : (∃ md, i = callPut md) ∨ ∃ md, i = callGet md) :
    GlueF4.headMemIntr x = none := by
  unfold GlueF4.headMemIntr; rw [h]
  rcases hi with ⟨md, rfl⟩ | ⟨md, rfl⟩
  · simp [Equiv.Corr.memIntr?, call_hint_put]
  · simp [Equiv.Corr.memIntr?, call_hint_get]

/-- No head is a `malloc`. -/
theorem headMalloc_pco {x : VPos} (h : PcoShape x) : GlueF4.headMalloc x = none := by
  rcases pco_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩
  all_goals first
    | exact headMalloc_calls h (.inl ⟨_, rfl⟩)
    | exact headMalloc_calls h (.inr ⟨_, rfl⟩)
    | (unfold GlueF4.headMalloc; rw [h])

/-- No head is a `free`. -/
theorem headFree_pco {x : VPos} (h : PcoShape x) : GlueF4.headFree x = none := by
  rcases pco_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩
  all_goals first
    | exact headFree_calls h (.inl ⟨_, rfl⟩)
    | exact headFree_calls h (.inr ⟨_, rfl⟩)
    | (unfold GlueF4.headFree; rw [h])

/-- No head is a memory intrinsic. -/
theorem headMemIntr_pco {x : VPos} (h : PcoShape x) : GlueF4.headMemIntr x = none := by
  rcases pco_heads h with h | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩ | ⟨m, c, h, -⟩
  all_goals first
    | exact headMemIntr_calls h (.inl ⟨_, rfl⟩)
    | exact headMemIntr_calls h (.inr ⟨_, rfl⟩)
    | (unfold GlueF4.headMemIntr; rw [h])

set_option maxRecDepth 10000 in
/-- **The access table of ptr_callee_out**: every accessed operand is a local holding the pointer
of a `LocBlk` block (`%x` at `@main`'s `store`, `%out` at `@put`'s, `%slot` and `%p` at `@get`'s
`load`s). -/
theorem pco_accessOps {x : VPos} (hx : PcoFacts x) :
    headAccessOps x = [] ∨
      ∃ id n t al a aid, 0 < n ∧ headAccessOps x = [(ptrT, locE id)] ∧ LocBlk x.st x.log id n t al a aid := by
  have hi := headMemIntr_pco hx.1
  rcases pco_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩
  · exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · obtain ⟨-, a, aid, hB⟩ := hx.2.2.1 hk
    exact .inr ⟨_, 4, _, _, a, aid, by decide, by unfold headAccessOps headAccess; rw [hi, h]; rfl, hB⟩
  · exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · exact .inl (by unfold headAccessOps headAccess; rw [hi, h]; rfl)
  · obtain ⟨⟨a, aid, hB⟩, -⟩ := hx.2.2.2.1 hk
    exact .inr ⟨_, 8, _, _, a, aid, by decide, by unfold headAccessOps headAccess; rw [hi, h]; rfl, hB⟩
  · obtain ⟨a, aid, -, -, hB, -⟩ := hx.2.2.2.2.1 hk
    exact .inr ⟨_, 8, _, _, a, aid, by decide, by unfold headAccessOps headAccess; rw [hi, h]; rfl, hB⟩
  · obtain ⟨a, aid, hB⟩ := hx.2.2.2.2.2 hk
    exact .inr ⟨_, 4, _, _, a, aid, by decide, by unfold headAccessOps headAccess; rw [hi, h]; rfl, hB⟩

/-- **NoWildAccess, per position**: every accessed local holds an allocation pointer. -/
theorem not_badWild_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ BadWild F x := by
  rintro ⟨o, a, ho, hev, hw⟩
  rcases pco_accessOps hx with h0 | ⟨id, n, t, al, a', aid, -, he, hl, -⟩
  · rw [h0] at ho; exact List.not_mem_nil ho
  rw [he, List.mem_singleton] at ho
  subst ho
  have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
  simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
  subst this; cases hw

/-- **NoDanglingObs, per position**: the accessed block's first byte is owned by its id. -/
theorem not_badDangling_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ BadDangling F x := by
  rintro ⟨o, v, c, aid', ho, hev, hp, hnl⟩
  rcases pco_accessOps hx with h0 | ⟨id, n, t, al, a, aid, hn, he, hl, hB⟩
  · rw [h0] at ho; exact List.not_mem_nil ho
  rw [he, List.mem_singleton] at ho
  subst ho
  rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hp
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  obtain ⟨mb, hmb⟩ := hB.2.2.2.1 0 hn
  exact hnl ⟨_, mb, hmb⟩

set_option maxRecDepth 10000 in
/-- **StoreInRange, per position**: `@main` stores the `i32` `%argc` (no pointer leaf), `@put` the
pointer `%x` of a block in `[0, 2^64)`; there is no `ptrtoint`. -/
theorem storeInRange_pco {F : FTab} {x : VPos} (hx : PcoFacts x) :
    ¬ BadStoreRange F x ∧ ¬ BadPtrIntRange F x := by
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, hc, hev, hav, hnr⟩
    rcases pco_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
        ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    · rw [h] at hc
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hc
      obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
      obtain ⟨⟨i, hl⟩, -⟩ := hx.2.2.1 hk
      rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hav
      simp [ptrLeaves] at hav
    · rw [h] at hc
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hc
      obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
      obtain ⟨-, A, aid, hl, h0, h1, -⟩ := hx.2.2.2.1 hk
      rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)] at hav
      simp only [ptrLeaves, List.mem_singleton] at hav
      subst hav
      exact hnr ⟨h0, by simp only at h1 ⊢; omega⟩
  · rintro ⟨id, t, e, sz, md, c', a, hc, -⟩
    rcases pco_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
        ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ <;> (rw [h] at hc; simp at hc)

set_option maxRecDepth 10000 in
/-- **NoPtrMix, per position**: `@get`'s first `load` reads `%slot`'s eight bytes, one pointer's in
order; its second `load` is `i32`. -/
theorem not_badPtrMix_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ BadPtrMix F x := by
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, hev, ho, hbs⟩
  rcases pco_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩
  all_goals try (rw [h] at hc; simp at hc; done)
  · rw [h] at hc
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hc
    obtain ⟨⟨⟨-, rfl, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
    obtain ⟨as, aid, pp, ow, ⟨hl, -⟩, h8⟩ := hx.2.2.2.2.1 hk
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this
    simp only [ptrOffs, List.mem_singleton] at ho
    subst ho
    unfold PtrBytes Equiv.Ops.memV at h8
    unfold vmem at hbs
    have e8 : ∀ j : Nat, j < 8 → read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
        (Z.ofInt (as.toInt + ((j : Nat) : Int))) = some (BYTE_Pointer pp (N.ofNat j), ow) := h8
    have b0 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 0)) =
        some (BYTE_Pointer pp (N.ofNat 0), ow) := e8 0 (by decide)
    have b1 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 1)) =
        some (BYTE_Pointer pp (N.ofNat 1), ow) := e8 1 (by decide)
    have b2 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 2)) =
        some (BYTE_Pointer pp (N.ofNat 2), ow) := e8 2 (by decide)
    have b3 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 3)) =
        some (BYTE_Pointer pp (N.ofNat 3), ow) := e8 3 (by decide)
    have b4 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 4)) =
        some (BYTE_Pointer pp (N.ofNat 4), ow) := e8 4 (by decide)
    have b5 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 5)) =
        some (BYTE_Pointer pp (N.ofNat 5), ow) := e8 5 (by decide)
    have b6 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 6)) =
        some (BYTE_Pointer pp (N.ofNat 6), ow) := e8 6 (by decide)
    have b7 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 7)) =
        some (BYTE_Pointer pp (N.ofNat 7), ow) := e8 7 (by decide)
    simp [List.range, List.range.loop] at hbs
    change List.mapM _ ([0, 1, 2, 3, 4, 5, 6, 7] : List Int) = some bs at hbs
    simp only [List.mapM_cons, List.mapM_nil, b0, b1, b2, b3, b4, b5, b6, b7, Option.map_some] at hbs
    simp at hbs
    subst hbs
    exact ⟨pp, rfl⟩
  · rw [h] at hc
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hc
    obtain ⟨⟨⟨-, rfl, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hc
    simp [ptrOffs] at ho

set_option maxRecDepth 10000 in
/-- **NoInboundsWild (clause 7), per position**: no `getelementptr`. -/
theorem not_badInboundsWild_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hc, -⟩
  rcases pco_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ <;> (rw [h] at hc; simp at hc)

/-- `pcoP`'s `lowBound` is small. -/
theorem lowBound_pco : Equiv.Ops.MemInvInitF4.lowBound (lower pcoP) < 100 := by
  rw [lower_pco]; decide +kernel

/-- The keys-below fact at `@main`'s two `alloca`s, in the `< 2^40` form of AddrAdmissible. -/
theorem keys_pco {x : VPos} (hx : PcoFacts x)
    (hk : x.top.code = mainB0.blk_code ∨ x.top.code = mainB0.blk_code.drop 1) :
    ∃ B, 1 ≤ B ∧ B < 2 ^ 40 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B :=
  let ⟨B, h1, h2, h3⟩ := hx.2.1 hk; ⟨B, h1, by omega, h3⟩

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca` arm, per position**: at `@main`'s two `alloca`s, keys below `B`
give LLVM2Lean's acceptance of Vellvm's next address; no head is a `malloc`. -/
theorem notBadPlace_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c', n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rcases pco_heads hx.1 with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
        ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩
    all_goals try (rw [h] at hc; simp at hc; done)
    · obtain ⟨B, hB1, hB2, hKB⟩ := keys_pco hx (.inl hk)
      rw [h] at hc
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hc
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hc
      have hn1 : n = 1 := hn
      subst hn1
      have e1 : allocaAlignL i32 [al4] = some 4 := by decide +kernel
      rw [e1] at hal; cases hal
      have e2 : Equiv.Bridge.toTy? i32 = some (.int 32) := rfl
      rw [e2] at htl; cases htl
      have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
      rw [e3] at hbad
      rcases hbad with h | h
      · exact h (by decide +kernel)
      · exact h (F6RunHypInstClauses.placeOk_next 4 (.inl rfl) hB1 hB2 hKB _ (by decide))
    · obtain ⟨B, hB1, hB2, hKB⟩ := keys_pco hx (.inr hk)
      rw [h] at hc
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hc
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hc
      have hn1 : n = 1 := hn
      subst hn1
      have e1 : allocaAlignL ptrT [al8] = some 8 := by decide +kernel
      rw [e1] at hal; cases hal
      have e2 : Equiv.Bridge.toTy? ptrT = some (.ptr 0) := rfl
      rw [e2] at htl; cases htl
      have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
      rw [e3] at hbad
      rcases hbad with h | h
      · exact h (by decide +kernel)
      · exact h (F6RunHypInstClauses.placeOk_next 8 (.inr rfl) hB1 hB2 hKB _ (by decide))
  · rw [headMalloc_pco hx.1] at hm; cases hm

set_option maxRecDepth 100000 in
/-- **NoUnnamedAddrObs for `ptr_callee_out.ll`**: no `unnamed_addr` global or definition. -/
theorem noUnnamedAddrObs_pco : NoUnnamedAddrObs pcoP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_pco]; decide +kernel)
    (by rw [lower_pco]; decide +kernel)

set_option maxRecDepth 100000 in
theorem modF4_pco : Equiv.Ops.MemInvInitF4.ModF4 (lower pcoP) pcoM where
  globals := by rw [lower_pco]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_pco]; decide +kernel
  nodup := by rw [lower_pco]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `ptr_callee_out.ll`** (no run invariant needed): no
global, and the addresses of `@put`, `@get` and `@main` are below `lowBound`. As
`RunHypG8csF6.notBadPlaceInit_cs`, over three definitions. -/
theorem notBadPlaceInit_pco (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower pcoP) F s0 a) : ¬ BadPlaceInit (lower pcoP) s0 := by
  obtain ⟨hdf, hgl, -, -, -, -, -, -, -, -, -, hnM, -⟩ := pco_facts
  have hba : mcfg_block_addresses (lower pcoP) = [] := by rw [lower_pco]; decide +kernel
  have hni : ∀ d ∈ (lower pcoP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_pco]; decide +kernel
  have hdecl : (lower pcoP).m_declarations = [] := by rw [lower_pco]; decide +kernel
  have hglob : (lower pcoP).m_globals = [] := by rw [lower_pco, hgl]
  have hdefs : (lower pcoP).m_definitions = [putDf, getDf, mainDf] := by rw [lower_pco, hdf]
  have hE :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [pcoP] []) (lower pcoP)
      mainDf rfl hba modF4_pco.nodup hni (by rw [hglob]; decide) (by rw [hglob]; decide)
      Equiv.Ops.GInitF4.iniOf (Equiv.Ops.GInitF4.ginit_iniOf modF4_pco.globals modF4_pco.ok)
      (by rw [hdefs]; simp) hnM
  obtain ⟨F1, fv1, s1, -, -, -, -, -, hV, -, -, -, -, -, -, hA, -⟩ := hE
  obtain rfl := GlueF4.vpre_det hV hP.1
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_pco hba hV
  have hlb := lowBound_pco
  rintro (⟨pre, g, post, -, -, -, -, hg, -⟩ | ⟨f, fv, c, aid, hf, hl, hp, hbad⟩)
  · rw [hglob] at hg; simp at hg
  · rw [hdecl] at hf
    simp only [List.map_nil, List.not_mem_nil, or_false, List.mem_map] at hf
    obtain ⟨d, hd, rfl⟩ := hf
    have hm : (dc_name (df_prototype d), DTYPE_Base DTYPE_Pointer) ∈
        Equiv.Ops.MainEntryF4.declTab ((lower pcoP).m_declarations ++
          (lower pcoP).m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab (lower pcoP).m_globals := by
      have hi := hni d hd
      rw [hdecl, hglob]
      simp only [Equiv.Ops.MainEntryF4.declTab, Equiv.Ops.MainEntryF4.globTab, List.nil_append,
        List.map_nil, List.append_nil]
      exact List.mem_map.2 ⟨df_prototype d, List.mem_filter.2 ⟨List.mem_map_of_mem hd, by simp [hi]⟩, rfl⟩
    obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
    rw [hl'] at hl
    cases hl
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨mb, hmb⟩ := how 0 (by
      show 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat
      decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Z.toInt_ofInt] at hlt
    have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
    rcases hbad with h | h
    · unfold argvLow at h; omega
    · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩

/-! ## F4's clauses (`RunHypF4At`), per position -/

/-- `ptr_callee_out.ll` has no global, so the global overlay of the log adds nothing. -/
theorem logG_pco (x : VPos) (aid : N) : GlueF4.logG (lower pcoP) x aid = x.log aid := by
  unfold GlueF4.logG GlueF4.globalLogE
  rw [lower_pco, pco_facts.2.1]
  simp

/-- An `i32` access through a `LocBlk` local of 4 bytes, `align 4`, is in range and aligned. -/
theorem access_i32_ok {F : FTab} {y : VPos} {id : raw_id} {a : Z} {aid : N}
    (hA : headAccess y = some (i32, accAlign i32 [al4], ptrT, locE id))
    (hl : LocPtr y.st id a aid)
    (hB : BlkAt y.st y.log a aid 4 i32 al4) :
    ¬ BadAccess F y ∧ ¬ BadAlign F y := by
  have hss : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat : Int) = 4 := by
    decide +kernel
  exact F6RunHypInstF4.access_ok_so (F := F) (al := al4) hA (evalTo_local hl) hB.2.2.2.2 hB.1
    (by rw [hss]; exact hB.2.1) (by decide +kernel)

/-- A `ptr` access through a `LocBlk` local of 8 bytes, `align 8`, is in range and aligned. -/
theorem access_ptr_ok {F : FTab} {y : VPos} {id : raw_id} {a : Z} {aid : N}
    (hA : headAccess y = some (ptrT, accAlign ptrT [al8], ptrT, locE id))
    (hl : LocPtr y.st id a aid)
    (hB : BlkAt y.st y.log a aid 8 ptrT al8) :
    ¬ BadAccess F y ∧ ¬ BadAlign F y := by
  have hss : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat : Int) = 8 := by
    decide +kernel
  exact F6RunHypInstF4.access_ok_so (F := F) (al := al8) hA (evalTo_local hl) hB.2.2.2.2 hB.1
    (by rw [hss]; exact hB.2.1) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- **F4's clause 1 (`RunHypF3.Bad` over `withLogG`), per position**: the two `alloca`s are within
the budget; the two `store`s and the two `load`s are in range and aligned; no `getelementptr`. -/
theorem not_bad_pco {F : FTab} {x : VPos} (hx : PcoFacts x) :
    ¬ Bad F (GlueF4.withLogG (lower pcoP) x) := by
  have hyl : (GlueF4.withLogG (lower pcoP) x).log = x.log := funext (logG_pco x)
  have hy : (GlueF4.withLogG (lower pcoP) x).top = x.top := rfl
  have hys : (GlueF4.withLogG (lower pcoP) x).st = x.st := rfl
  obtain ⟨hS, hK, hM, hP, hG1, hG2⟩ := hx
  generalize GlueF4.withLogG (lower pcoP) x = y at hyl hy hys ⊢
  have hyc : y.top.code = x.top.code := by rw [hy]
  have hop : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → headAccess y = none →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hA hg hal => F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hc hg) (not_badAlign_of_none hA) (not_badBound_of_head hc hal)
  have hacc : ∀ {i : VInstrT} {c : code dtyp}, y.top.code = i :: c → ¬ BadAccess F y ∧ ¬ BadAlign F y →
      (∀ id fl t du e idxs, i.1 ≠ (IId id, INSTR_Op (OP_GetElementPtr fl t (du, e) idxs))) →
      (∀ id t anns, i.1 ≠ (IId id, INSTR_Alloca t anns)) → ¬ Bad F y :=
    fun hc hAL hg hal => F6RunHypInstF4.not_bad_of hAL.1 (not_badInbounds_of_head hc hg) hAL.2
      (not_badBound_of_head hc hal)
  rcases pco_heads hS with h | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h⟩ | ⟨m, c, h⟩ |
      ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ | ⟨m, c, h, hk⟩ <;> rw [← hyc] at h
  · exact F6RunHypInstF4.not_bad_nil h
  · -- `%x = alloca i32, align 4`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inl hk)
    have hA := headAccess_none_of_alloca h
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head h (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c', n, h', hn, hno⟩
    rw [h] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (allocOk_cs hB1 hB2 hKB 4 4 (.inl rfl) (by decide))
  · -- `%slot = alloca ptr, align 8`
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inr hk)
    have hA := headAccess_none_of_alloca h
    refine F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head h (by intro _ _ _ _ _ _ h; cases h)) (not_badAlign_of_none hA) ?_
    rintro ⟨id, t, anns, md, c', n, h', hn, hno⟩
    rw [h] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := hn
    subst hn1
    have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
    have e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
      decide +kernel
    rw [e3, e4, hys] at hno
    exact hno (allocOk_cs hB1 hB2 hKB 8 8 (.inr rfl) (by decide))
  · -- `store i32 %argc, ptr %x, align 4`
    obtain ⟨-, a, aid, hl, hB⟩ := hM hk
    exact hacc h (access_i32_ok (by unfold headAccess; rw [h]) (by rw [hys]; exact hl)
      (by rw [hys, hyl]; exact hB)) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · exact hop h (by unfold headAccess; rw [h]) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `store ptr %x, ptr %out, align 8` in `@put`
    obtain ⟨⟨a, aid, hl, hB⟩, -⟩ := hP hk
    exact hacc h (access_ptr_ok (by unfold headAccess; rw [h]) (by rw [hys]; exact hl)
      (by rw [hys, hyl]; exact hB)) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `%p = load ptr, ptr %slot, align 8` in `@get`
    obtain ⟨a, aid, -, -, ⟨hl, hB⟩, -⟩ := hG1 hk
    exact hacc h (access_ptr_ok (by unfold headAccess; rw [h]) (by rw [hys]; exact hl)
      (by rw [hys, hyl]; exact hB)) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)
  · -- `%v = load i32, ptr %p, align 4` in `@get`
    obtain ⟨a, aid, hl, hB⟩ := hG2 hk
    exact hacc h (access_i32_ok (by unfold headAccess; rw [h]) (by rw [hys]; exact hl)
      (by rw [hys, hyl]; exact hB)) (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ h; cases h)

/-- **F4's clause 2 (`BadConstWrite`)**: no global. -/
theorem not_badConstWrite_pco (F : FTab) (x : VPos) : ¬ GlueF4.BadConstWrite (lower pcoP) F x := by
  rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
  rw [lower_pco, pco_facts.2.1] at hg
  simp at hg

/-- **F4's clause 3 (`BadBoundMalloc`)**: no head is a `malloc`. -/
theorem not_badBoundMalloc_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ GlueF4.BadBoundMalloc F x := by
  rintro ⟨t, e, v, vb, hm, -⟩
  rw [headMalloc_pco hx.1] at hm; cases hm

set_option maxRecDepth 10000 in
/-- **F4's clause 4 (`BadPutsByte`)**: both calls name definitions of `pcoP`, so the callee's
binding is a definition's denotation, not `puts`' (`putsDefined_of_defCalls`). -/
theorem not_badPutsByte_pco {F : FTab} {x : VPos} (hR : Reach6 pcoP F x) : ¬ GlueF4.BadPutsByte F x :=
  ExamplesRunF5Call.putsDefined_of_defCalls (by rw [lower_pco]; decide +kernel) F x (reach4_of_reach6 hR)

/-- **F4's clause 5 (`BadIntrAccess`)**: no head is a memory intrinsic. -/
theorem not_badIntrAccess_pco {F : FTab} {x : VPos} (hx : PcoFacts x) :
    ¬ GlueF4.BadIntrAccess (lower pcoP) F x := by
  rintro ⟨i, args, a, w, tl, el, lv, lb, v, addr, aid, hm, -⟩
  rw [headMemIntr_pco hx.1] at hm; cases hm

/-- **F4's clause 6 (`BadFree`)**: no head is a `free`. -/
theorem not_badFree_pco {F : FTab} {x : VPos} (hx : PcoFacts x) : ¬ GlueF4.BadFree F x := by
  rintro ⟨t, e, v, addr, hm, -⟩
  rw [headFree_pco hx.1] at hm; cases hm

/-! ## Assembly -/

/-- **`RunHypF4At (Reach6 pcoP)` from `PcoFacts`** at every reached position: F4's six clauses. -/
theorem runHypF4At_pco_of (hI : ∀ F x, Reach6 pcoP F x → PcoFacts x) :
    FnF4.RunHypF4At (Equiv.Corr.lower pcoP) (Reach6 pcoP) :=
  ⟨fun F x hR => not_bad_pco (hI F x hR), fun F x _ => not_badConstWrite_pco F x,
    fun F x hR => not_badBoundMalloc_pco (hI F x hR), fun _ _ hR => not_badPutsByte_pco hR,
    fun F x hR => not_badIntrAccess_pco (hI F x hR), fun F x hR => not_badFree_pco (hI F x hR)⟩

/-- **`RunHypF6 pcoP` from the per-position facts**: all eight conjuncts (F4's part, F6's six
clauses and clause 7, `NoInboundsWild`). -/
theorem runHypF6_pco_of (hI : ∀ F x, Reach6 pcoP F x → PcoFacts x) : RunHypF6 pcoP :=
  ⟨runHypF4At_pco_of hI,
    ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_pco F s0 a hP,
      fun F x hR => notBadPlace_pco (hI F x hR)⟩,
    fun F x hR => storeInRange_pco (hI F x hR),
    fun F x hR => not_badWild_pco (hI F x hR),
    noUnnamedAddrObs_pco,
    fun F x hR => not_badDangling_pco (hI F x hR),
    fun F x hR => not_badPtrMix_pco (hI F x hR),
    fun F x hR => not_badInboundsWild_pco (hI F x hR)⟩

/-- **`RunHypF6 pcoP` from the state facts alone**: the shape is `pco_shape` (`twoFrame_reach`). -/
theorem runHypF6_pco_of_state (hS : ∀ F x, Reach6 pcoP F x → PcoState x) : RunHypF6 pcoP :=
  runHypF6_pco_of fun F x hR => ⟨pco_shape hR, hS F x hR⟩

end clauses

end Equiv.Whole.RunHypPcoF6
