import Equiv.Whole.RunHypG8csF6
import Equiv.Whole.F6TypingProof
import Equiv.Whole.RelF4Walk

/-!
# `RunHypF6` for g8_callee_store along the run (`G8csState` discharged)

`RunHypG8csF6.runHypF6_g8cs_of_state` reduces
`RunHypF6 csP` to `G8csState` at every `Reach6 csP` position. This file proves that premise
(`g8csState_of_reach`) and closes `runHypF6_g8cs : RunHypF6 csP` with no premise.

The invariant `G8csInv` (stronger than `G8csState`, projected by `g8csState_of_inv`) is proved
closed under `VStep6 (lower csP)` from a `Reach6 csP` position (`g8csInv_step`), case by case on
`frame_cases` (on top of `cs_twoFrame`, i.e. `twoFrame_reach cs_hyp`):
- `@main`'s non-call steps (`main_instr_step`): the two `alloca`s (`stepA`, `stepS`: keys
  below `B + 8`, `%s`'s slot `CsSlot`, logged), `%x = ptrtoint` (`ptrtoint_local_step`);
- the call of `@put` (`call_step`, through `CallPin`): `@put`'s `%s`/`%x` are the caller's by its
  argument frame (`put_args`), its memory is the caller's (`callSt_mem`) over an empty frame
  (`callSt_frames`), and the caller's continuation is `callPost (IVoid 0)` with no range metadata;
- `@put`'s steps (`put_step`): `inttoptr` (`%p` in `[0, 2^64)`), `store` (`stepStore`: the slot's
  bytes are `%p`'s), and `ret void` (`retv_term_st`, frame `[]` by `Snoc` injectivity,
  `callPost_void`), which gives back `@main` at `drop 4` with the slot and the pointer bytes;
- `@main`'s terminator (`nil_step`): its jump lands on `%yes`/`%no` (empty code), which `ret`.
No library step is possible (`vstep_of6`: no head is an intrinsic, and there are no declarations).
At `@main`'s entry (`reach_g8csInv`), Vellvm's keys are below `lowBound + 13`, and
`lowBound_cs < 100`, so `B + 8 ≤ 2^20`.

Section `common` holds program-independent step facts shared with the global-state proof.
-/

namespace Equiv.Whole.RunHypG8csF6State
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.ReachTwoFrameF6
open Equiv.Whole.RunHypG8csF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Common step facts (program-independent) -/

section common

/-- A `ret void` runs to `.inr NONE` and keeps the state. -/
theorem retv_term_st {F : FTab} {iid : instr_id} {md : List (metadata dtyp)} {s s2 : FusedS} {v : dvalue}
    (h : RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s (.inr v) s2) : s2 = s := by
  have h' : RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s (.inr Vellvm.Semantics.Denotation.NONE) s := by
    intro T O r _ k
    exact .of_eq (VRun_term_ret_void r iid md k s)
  exact (Equiv.Whole.RunHypF3Reach.RunsTo.det h h').2

/-- The memory after a callee's frame `[]` is freed is the callee's memory. -/
theorem retSt_mem_nil (s s2 : FusedS) :
    Equiv.Ops.memV (retSt s s2 []).1 = Equiv.Ops.memV s2.1 := rfl

/-- `callSt` keeps the memory map. -/
theorem callSt_mem (s : FusedS) (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) :
    Equiv.Ops.memV (callSt s df args).1 = Equiv.Ops.memV s.1 := rfl

/-- `callSt` pushes an empty memory frame over the caller's frame stack. -/
theorem callSt_frames (s : FusedS) (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) :
    (callSt s df args).1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc s.1.state_memory_stack.Memory_stack_frame_stack [] := rfl

/-- An `inttoptr` of an `i64` gives a wildcard address in `[0, 2^64)`. -/
theorem inttoptr_range (i : Vellvm.Numeric.Integers.bit_int 64) :
    0 ≤ (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt ∧
      (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt < 2 ^ 64 :=
  Equiv.Bridge.Int.unsigned_range 64 i

end common

/-! ## Code facts -/

section codefacts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)

set_option maxRecDepth 10000 in
theorem main_len : csMainB0.blk_code.length = 7 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdC, m5, m6, m7, hm⟩ := cs_facts
  rw [hm]; rfl

set_option maxRecDepth 10000 in
theorem put_len : csPutB0.blk_code.length = 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, -⟩ := cs_facts
  rw [hg]; rfl

set_option maxRecDepth 10000 in
/-- A non-empty suffix of `@main`'s block is not a suffix of `@put`'s. -/
theorem main_ne_put (j k : Nat) (hj : j < 7) : csMainB0.blk_code.drop j ≠ csPutB0.blk_code.drop k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, m1, m2, m3, mdC, m5, m6, m7, hm⟩ := cs_facts
  rw [hm, hg]
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | (rcases k with _ | _ | _ | k <;> simp [callPut] <;> decide)

theorem main_ne_put' (j k : Nat) (hk : k < 2) : csMainB0.blk_code.drop j ≠ csPutB0.blk_code.drop k := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, List.length_drop, main_len, put_len] at this
  exact main_ne_put j k (by omega) h

theorem put_ne_nil (k : Nat) (hk : k < 2) : csPutB0.blk_code.drop k ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, put_len] at this
  simp at this; omega

theorem main_ne_nil (k : Nat) (hk : k < 7) : csMainB0.blk_code.drop k ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [List.length_drop, main_len] at this
  simp at this; omega

/-- **The frame cases of g8_callee_store**: `@main` with no caller, or `@put` with one. -/
theorem frame_cases {F : FTab} {x : VPos} (h : Reach6 csP F x) :
    (x.callers = [] ∧ (x.top.code = [] ∨ ∃ k, x.top.code = csMainB0.blk_code.drop k)) ∨
      (∃ cl, x.callers = [cl] ∧ ∃ k, x.top.code = csPutB0.blk_code.drop k) := by
  obtain ⟨-, -, -, -, -, -, -, -, hgb, hbl, hy, hn, -⟩ := cs_facts
  rcases cs_twoFrame h with ⟨hcs, hM⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs, -, -, -, -, hG⟩
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hM
    rw [hbl] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact .inl ⟨hcs, .inr ⟨k, hk⟩⟩
    · exact .inl ⟨hcs, .inl (by rw [hk, hy, List.drop_nil])⟩
    · exact .inl ⟨hcs, .inl (by rw [hk, hn, List.drop_nil])⟩
  · obtain ⟨b, hb, k, hk⟩ := inDef_drop hG
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact .inr ⟨cl, hcs, k, hk⟩

end codefacts

/-! ## The invariant (statement) -/

section inv
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)

/-- `%s`'s slot in `st`: the pointer `(as, some [aid])` of `@main`'s `alloca ptr, align 8`, its
8 bytes owned by `aid`, logged as that `alloca`'s entry. -/
def CsSlot (st : FusedS) (log : N → Option LogE) (as : Z) (aid : N) : Prop :=
  Maps.lookup sId (locals st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
  0 ≤ as.toInt ∧ as.toInt + 8 ≤ 2 ^ 64 ∧ (8 : Int) ∣ as.toInt ∧
  (∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (as.toInt + i)) = some (mb, some aid)) ∧
  log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩

/-- **The state invariant of g8_callee_store** (closed under `VStep6`: `g8csInv_step`).
* With no caller (`@main`): keys below a bound at the two `alloca`s; `%a` a pointer from `drop 2`
  on; `%s`'s slot from `drop 2`; `%x` an `i64` at the call; the slot's bytes one pointer's at
  the `load`.
* With one caller (`@put`): the caller holds the slot in its state, `@put`'s `%s` is the same
  pointer, its bytes are owned in `@put`'s memory, `@put`'s memory frame is the empty frame over
  the caller's, `%x` an `i64`, `%p` in range at the `store`, and the slot's bytes one pointer's
  at the `ret`. -/
def G8csInv (x : VPos) : Prop :=
  (x.callers = [] →
    (x.top.code = csMainB0.blk_code →
      ∃ B, 1 ≤ B ∧ B + 8 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (x.top.code = csMainB0.blk_code.drop 1 →
      ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (x.top.code = csMainB0.blk_code.drop 1 ∨ x.top.code = csMainB0.blk_code.drop 2 →
      ∃ a, Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a))) ∧
    (x.top.code = csMainB0.blk_code.drop 2 ∨ x.top.code = csMainB0.blk_code.drop 3 ∨
        x.top.code = csMainB0.blk_code.drop 4 → ∃ as aid, CsSlot x.st x.log as aid) ∧
    (x.top.code = csMainB0.blk_code.drop 3 →
      ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i))) ∧
    (x.top.code = csMainB0.blk_code.drop 4 →
      ∃ as aid pp ow, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
        ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
          some (BYTE_Pointer pp (N.ofNat j), ow))) ∧
  (∀ cl, x.callers = [cl] →
    cl.frm.code = csMainB0.blk_code.drop 4 ∧
    (∃ md, metadata_range md = none ∧
      cl.kV = Equiv.Sim.Call.callPost (IVoid 0) (DTYPE_Base DTYPE_Void) [] md) ∧
    ∃ as aid, CsSlot cl.st x.log as aid ∧ CsSlot x.st x.log as aid ∧
      x.st.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cl.st.1.state_memory_stack.Memory_stack_frame_stack [] ∧
      (x.top.code = csPutB0.blk_code →
        ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i))) ∧
      (x.top.code = csPutB0.blk_code.drop 1 →
        ∃ A, Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
          0 ≤ A.toInt ∧ A.toInt < 2 ^ 64) ∧
      (x.top.code = [] →
        ∃ pp ow, ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
          some (BYTE_Pointer pp (N.ofNat j), ow)))

/-- **`G8csInv` gives `G8csState`** at a reached position. -/
theorem g8csState_of_inv {F : FTab} {x : VPos} (hR : Reach6 csP F x) (hI : G8csInv x) : G8csState x := by
  rcases frame_cases hR with ⟨hcs, hc⟩ | ⟨cl, hcs, k, hk⟩
  · obtain ⟨h0, h1, -, h3, -, h5⟩ := hI.1 hcs
    have hnp : x.top.code ≠ csPutB0.blk_code.drop 1 := by
      rcases hc with h | ⟨k, h⟩ <;> rw [h]
      · exact (put_ne_nil 1 (by omega)).symm
      · exact main_ne_put' k 1 (by omega)
    refine ⟨fun h => h.elim (fun h => let ⟨B, hB, hB', hK⟩ := h0 h; ⟨B, hB, by omega, hK⟩) h1,
      fun h => absurd h hnp, fun h => ?_, h5⟩
    rcases h with h | h
    · exact absurd h hnp
    obtain ⟨as, aid, hl, h0, h8, -, hown, hlog⟩ := h3 (.inr (.inr h))
    obtain ⟨mb, hmb⟩ := hown 0 (by omega)
    exact ⟨as, aid, hl, ⟨_, _, hmb⟩, hlog, h0, h8⟩
  · obtain ⟨-, -, as, aid, -, ⟨hl, h0, h8, -, hown, hlog⟩, -, -, hp, -⟩ := hI.2 cl hcs
    have hnm : ∀ j, j < 7 → x.top.code ≠ csMainB0.blk_code.drop j := by
      intro j hj h; rw [hk] at h
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · exact main_ne_put' j k hk2 h.symm
      · rw [List.drop_eq_nil_of_le (by rw [put_len]; omega)] at h
        exact main_ne_nil j hj h.symm
    have h0m : x.top.code ≠ csMainB0.blk_code := by
      have := hnm 0 (by omega); simpa using this
    refine ⟨fun h => h.elim (fun h' => absurd h' h0m) (fun h' => absurd h' (hnm 1 (by omega))),
      fun h => ?_, fun h => ?_, fun h => absurd h (hnm 4 (by omega))⟩
    · obtain ⟨A, hA, h0', h1'⟩ := hp h
      exact ⟨A, none, hA, h0', h1'⟩
    · rcases h with h | h
      · obtain ⟨mb, hmb⟩ := hown 0 (by omega)
        exact ⟨as, aid, hl, ⟨_, _, hmb⟩, hlog, h0, h8⟩
      · exact absurd h (hnm 4 (by omega))

end inv

/-! ## Instruction steps -/

section steps
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId hal8 ss_ptr)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE allocSt nkS npS szT read_allocSt_in read_setRange_in baseBytes_ptr_get
  baseBytes_ptr_len)
open Equiv.Whole.F6RunHypInst (alloca_res store_res keysBelow_allocSt nk_bound szT_i32 szT_ptr)

theorem ne_sa : sId ≠ aId := by decide
theorem ne_xs : xId ≠ sId := by decide
theorem ne_ps : pId ≠ sId := by decide

/-- `%a = alloca i32, align 4`: the key bound grows by 8 and `%a` is a pointer. -/
theorem stepA {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS} {B : Nat} (hB : 1 ≤ B) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1) B)
    (hr : RunsTo F (denote_instr ((IId aId, INSTR_Alloca i32 [al4]), md) va) s () s') :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s'.1) (B + 8) ∧
      ∃ a, Maps.lookup aId (locals s') = some (DVALUE_Base (DVALUE_Pointer a)) := by
  have hs := alloca_res (al := 4) rfl rfl rfl hr
  subst hs
  have := keysBelow_allocSt hB hK aId i32 4
  rw [show (4 : N).toNat = 4 from rfl, szT_i32] at this
  exact ⟨this, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩

set_option maxRecDepth 10000 in
/-- `%s = alloca ptr, align 8`: `%s`'s slot, logged. -/
theorem stepS {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS} {log log' : N → Option LogE} {B : Nat} (hB : 1 ≤ B) (hB' : B ≤ 2 ^ 20)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1) B)
    (hr : RunsTo F (denote_instr ((IId sId, INSTR_Alloca ptrT [al8]), md) va) s () s')
    (hl : logAfter F ((IId sId, INSTR_Alloca ptrT [al8]), md) s s' log log') :
    CsSlot s' log' (nkS s 8) (npS s) ∧ s' = allocSt s sId ptrT 8 := by
  have hs := alloca_res (al := 8) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al8] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup sId (locals (allocSt s sId ptrT 8)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hnk := nk_bound (s := s) hB hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  refine ⟨⟨by rw [hs]; exact e, by omega, by omega, Equiv.Whole.RunHypF3frExamples.nk_dvd8 _,
    fun i hi => by rw [hs]; exact read_allocSt_in s sId ptrT 8 i (by rw [szT_ptr]; exact hi),
    by rw [hlog]; simp⟩, hs⟩

/-- A slot carries over a step that only binds another local. -/
theorem csSlot_bind {s : FusedS} {log : N → Option LogE} {as : Z} {aid : N} (h : CsSlot s log as aid)
    {lid : raw_id} (hne : lid ≠ sId) (v : dvalue) :
    CsSlot (withLocals s (Maps.add lid v (locals s))) log as aid := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hne]; exact h1, h2⟩

set_option maxRecDepth 10000 in
/-- `@put`'s `store ptr %p, ptr %s`: the slot stays, and its bytes are `%p`'s. -/
theorem stepStore {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS} {log : N → Option LogE} {as : Z} {aid : N} {A : Z} (hS : CsSlot s log as aid)
    (hp : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (A, none))))
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), md) va) s () s') :
    CsSlot s' log as aid ∧
      s'.1.state_memory_stack.Memory_stack_frame_stack = s.1.state_memory_stack.Memory_stack_frame_stack ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV s'.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer (A, none) (N.ofNat j), some aid) := by
  obtain ⟨hl, h0, h8, hd, hown, hlog⟩ := hS
  have hs := store_res (dtb := DTYPE_Pointer) (ve := locE pId) hp hl (hal8 as aid hd)
    (fun i hi => hown i (by rw [ss_ptr] at hi; exact hi)) hr
  have hlen := baseBytes_ptr_len (A, none)
  subst hs
  refine ⟨⟨hl, h0, h8, hd, fun i hi => ⟨_, read_setRange_in s.1 aid as _ i (by omega)⟩, hlog⟩, rfl,
    fun j hj => ?_⟩
  show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid as.toInt
      (Equiv.Whole.F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer (A, none)))))) _ = _
  rw [read_setRange_in s.1 aid as _ j (by omega), baseBytes_ptr_get]

end steps

/-! ## Generic step shapes -/

section shapes

/-- A non-call head instruction steps by `VStep.instr`. -/
theorem step_instr {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y) {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) (hcall : isCall i = false) :
    y.top = { x.top with code := c } ∧ y.callers = x.callers ∧
      RunsTo F (denote_instr i x.top.va) x.st () y.st ∧ logAfter F i x.st y.st x.log y.log := by
  cases h with
  | instr fr i' c' cs s s' log log' hc' _ hr hl =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hc'.symm.trans hc)
    exact ⟨rfl, rfl, hr, hl⟩
  | call fr i' c' cs s s1 log dt cc fv args kV dfg b0 hc' hcall' =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hc'.symm.trans hc)
    rw [hcall] at hcall'; cases hcall'
  | jump fr cs s s' s'' log tgt b hc' => rw [hc'] at hc; cases hc
  | ret fr cl cs s s2 s3 log v fm hc' => rw [hc'] at hc; cases hc

/-- At empty code, a step is a jump or a return. -/
theorem step_nil {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : VStep q F x y) (hc : x.top.code = []) :
    (y.callers = x.callers ∧ ∃ tgt b s', RunsTo F (denote_terminator x.top.term) x.st (.inl tgt) s' ∧
      RM.find tgt x.top.bmap = some b ∧ y.top = ⟨x.top.bmap, x.top.va, tgt, b.blk_code, b.blk_term⟩) ∨
    (∃ cl cs, x.callers = cl :: cs ∧ y.callers = cs ∧ y.top = cl.frm ∧ y.log = x.log ∧
      ∃ v s2 fm, RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 ∧
        s2.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cl.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
        RunsTo F (cl.kV (.inr v)) (retSt cl.st s2 fm) () y.st) := by
  cases h with
  | instr fr i' c' cs s s' log log' hc' => rw [hc'] at hc; cases hc
  | call fr i' c' cs s s1 log dt cc fv args kV dfg b0 hc' => rw [hc'] at hc; cases hc
  | jump fr cs s s' s'' log tgt b _ ht hb _ => exact .inl ⟨rfl, tgt, b, s', ht, hb, rfl⟩
  | ret fr cl cs s s2 s3 log v fm _ ht hf hk => exact .inr ⟨cl, cs, rfl, rfl, rfl, rfl, v, s2, fm, ht, hf, hk⟩

end shapes

/-! ## The `@main` part by position -/

section mainAt
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)

/-- What `G8csInv`'s `@main` part asks at `drop n`. -/
def MainAt (n : Nat) (x : VPos) : Prop :=
  (n = 0 → ∃ B, 1 ≤ B ∧ B + 8 ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (n = 1 → ∃ B, 1 ≤ B ∧ B ≤ 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
  (n = 1 ∨ n = 2 → ∃ a, Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a))) ∧
  (n = 2 ∨ n = 3 ∨ n = 4 → ∃ as aid, CsSlot x.st x.log as aid) ∧
  (n = 3 → ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i))) ∧
  (n = 4 → ∃ as aid pp ow, Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

theorem main_drop_inj {j k : Nat} (hj : j ≤ 7) (hk : k ≤ 7)
    (h : csMainB0.blk_code.drop j = csMainB0.blk_code.drop k) : j = k := by
  have := congrArg List.length h
  rw [List.length_drop, List.length_drop, main_len] at this; omega

/-- `MainAt n` is vacuous from `drop 5` on. -/
theorem mainAt_ge5 {n : Nat} (hn : 5 ≤ n) (x : VPos) : MainAt n x :=
  ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega⟩

/-- `G8csInv` at a caller-free `@main` position `drop n` (`n ≤ 7`) is `MainAt n`. -/
theorem inv_of_mainAt {x : VPos} {n : Nat} (hn : n ≤ 7) (hcs : x.callers = [])
    (hc : x.top.code = csMainB0.blk_code.drop n) (h : MainAt n x) : G8csInv x := by
  have e : ∀ j, j ≤ 7 → x.top.code = csMainB0.blk_code.drop j → n = j := fun j hj h' =>
    main_drop_inj hn hj (hc.symm.trans h')
  have e0 : x.top.code = csMainB0.blk_code → n = 0 := fun h' => e 0 (by omega) (by simpa using h')
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun _ => ⟨fun h' => h0 (e0 h'), fun h' => h1 (e 1 (by omega) h'), fun h' => h2 ?_, fun h' => h3 ?_,
    fun h' => h4 (e 3 (by omega) h'), fun h' => h5 (e 4 (by omega) h')⟩,
    fun cl h' => by rw [hcs] at h'; cases h'⟩
  · rcases h' with h' | h'
    · exact .inl (e 1 (by omega) h')
    · exact .inr (e 2 (by omega) h')
  · rcases h' with h' | h' | h'
    · exact .inl (e 2 (by omega) h')
    · exact .inr (.inl (e 3 (by omega) h'))
    · exact .inr (.inr (e 4 (by omega) h'))

/-- `MainAt n` from `G8csInv` at a caller-free `@main` position `drop n`. -/
theorem mainAt_of_inv {x : VPos} {n : Nat} (hcs : x.callers = [])
    (hc : x.top.code = csMainB0.blk_code.drop n) (h : G8csInv x) : MainAt n x := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h.1 hcs
  refine ⟨fun h' => h0 ?_, fun h' => h1 ?_, fun h' => h2 ?_, fun h' => h3 ?_, fun h' => h4 ?_, fun h' => h5 ?_⟩
  · subst h'; simpa using hc
  · subst h'; exact hc
  · rcases h' with rfl | rfl <;> simp [hc]
  · rcases h' with rfl | rfl | rfl <;> simp [hc]
  · subst h'; exact hc
  · subst h'; exact hc

/-- `@main`'s empty code is its `drop 7`. -/
theorem main_drop7 : csMainB0.blk_code.drop 7 = [] := List.drop_eq_nil_of_le (by rw [main_len]; omega)

end mainAt

/-! ## No library step -/

section nolib
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

set_option maxRecDepth 10000 in
/-- No head of g8_callee_store is one of Vellvm's intrinsics. -/
theorem libIntr_none {x : VPos} (h : G8csShape x) {i : VInstrT} {c : code dtyp}
    (hc : x.top.code = i :: c) : GlueF4.libIntr? i = none := by
  rcases cs_heads h with h | ⟨m, c', h, -⟩ | ⟨m, c', h, -⟩ | ⟨m, c', h⟩ | ⟨m, c', h⟩ | ⟨m, c', h, -⟩ |
      ⟨m, c', h⟩ | ⟨m, c', h⟩ | ⟨m, c', h⟩ | ⟨m, c', h, -⟩ <;>
    rw [h] at hc <;> simp only [List.cons.injEq, reduceCtorEq] at hc
  all_goals obtain ⟨rfl, -⟩ := hc
  all_goals first | rfl | simp [GlueF4.libIntr?, hint_put]

/-- **A step of g8_callee_store is a `VStep` with the call pin.** -/
theorem vstep_of6 {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (h : VStep6 (lower csP) F x y) :
    VStep (lower csP) F x y ∧ CallPin (lower csP) F x y := by
  have hdecl : (lower csP).m_declarations = [] := by rw [lower_cs]; exact cs_facts.2.2.1
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, hp⟩ | ⟨hl, hok⟩
  · exact ⟨hv, hp⟩
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      rw [libIntr_none (cs_shape hx) hc] at hn; cases hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

end nolib

/-! ## `@main`'s non-call instruction steps -/

section mainSteps
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

set_option maxRecDepth 10000 in
/-- **A non-call step of `@main` keeps `G8csInv`.** -/
theorem main_instr_step {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (hI : G8csInv x)
    (h : VStep6 (lower csP) F x y) (hcs : x.callers = []) {k : Nat}
    (hk : x.top.code = csMainB0.blk_code.drop k) (hk7 : k < 7) (hk3 : k ≠ 3) : G8csInv y := by
  obtain ⟨hv, -⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdC, m5, m6, m7, hm⟩ := cs_facts
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := mainAt_of_inv hcs hk hI
  have hk' := hk
  rw [hm] at hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hk
  · obtain ⟨htop, hcl, hr, -⟩ := step_instr hv hk rfl
    have hyc : y.top.code = csMainB0.blk_code.drop 1 := by rw [htop, hm]; rfl
    obtain ⟨B, hB, hB', hK⟩ := h0 rfl
    obtain ⟨hK', a, ha⟩ := stepA hB hK hr
    refine inv_of_mainAt (by omega) (hcl.trans hcs) hyc ⟨fun h => by omega, fun _ => ⟨B + 8, by omega, hB', hK'⟩,
      fun _ => ⟨a, ha⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hyc : y.top.code = csMainB0.blk_code.drop 2 := by rw [htop, hm]; rfl
    obtain ⟨B, hB, hB', hK⟩ := h1 rfl
    obtain ⟨a, ha⟩ := h2 (.inl rfl)
    obtain ⟨hS, hs⟩ := stepS hB hB' hK hr hl
    refine inv_of_mainAt (by omega) (hcl.trans hcs) hyc ⟨fun h => by omega, fun h => by omega,
      fun _ => ⟨a, ?_⟩, fun _ => ⟨_, _, hS⟩, fun h => by omega, fun h => by omega⟩
    rw [hs]
    show Maps.lookup aId (Maps.add sId _ (locals x.st)) = _
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_sa]; exact ha
  · obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hyc : y.top.code = csMainB0.blk_code.drop 3 := by rw [htop, hm]; rfl
    obtain ⟨a, ha⟩ := h2 (.inr rfl)
    obtain ⟨as, aid, hS⟩ := h3 (.inl rfl)
    obtain ⟨n, hr'⟩ := Equiv.Whole.F6Mutations.ptrtoint_local_step F xId aId m3 x.top.va x.st a ha
    have hs := (RunHypF3Reach.RunsTo.det hr hr').2
    have hlog : y.log = x.log := hl
    refine inv_of_mainAt (by omega) (hcl.trans hcs) hyc ⟨fun h => by omega, fun h => by omega,
      fun h => by omega, fun _ => ⟨as, aid, ?_⟩, fun _ => ⟨n, ?_⟩, fun h => by omega⟩
    · rw [hs, hlog]; exact csSlot_bind hS ne_xs _
    · rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · exact absurd rfl hk3
  all_goals first
    | omega
    | (obtain ⟨htop, hcl, -, -⟩ := step_instr hv hk rfl
       have hyc := congrArg VFrm.code htop
       simp only at hyc
       first
        | exact inv_of_mainAt (n := 5) (by omega) (hcl.trans hcs) (by rw [hyc, hm]; rfl) (mainAt_ge5 (by omega) y)
        | exact inv_of_mainAt (n := 6) (by omega) (hcl.trans hcs) (by rw [hyc, hm]; rfl) (mainAt_ge5 (by omega) y)
        | exact inv_of_mainAt (n := 7) (by omega) (hcl.trans hcs) (by rw [hyc, hm]; rfl) (mainAt_ge5 (by omega) y))

end mainSteps

/-! ## Block facts -/

section blockfacts
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)

set_option maxRecDepth 10000 in
theorem callPut_md : ∃ md c, csMainB0.blk_code.drop 3 = callPut md :: c ∧ metadata_range md = none := by
  refine ⟨_, _, by unfold csMainB0 csMainDf csV; rfl, ?_⟩; with_unfolding_all rfl

set_option maxRecDepth 10000 in
theorem main_termOk : Equiv.Corr.termOkD5 [] csMainB0.blk_term.1.2 = true := by
  unfold csMainB0 csMainDf csV; decide +kernel

set_option maxRecDepth 10000 in
theorem main_term : ∃ iid dt e l1 l2 md, csMainB0.blk_term = ((iid, TERM_Br (dt, e) l1 l2), md) ∧
    RM.find l1 (ocfg_map (blks (df_instrs csMainDf))) = some csYesB ∧
    RM.find l2 (ocfg_map (blks (df_instrs csMainDf))) = some csNoB := by
  refine ⟨_, _, _, _, _, _, by unfold csMainB0 csMainDf csV; rfl, ?_, ?_⟩
  · unfold csYesB csMainDf csV; rfl
  · unfold csNoB csMainDf csV; rfl

set_option maxRecDepth 10000 in
theorem yes_term : ∃ iid dt e md, csYesB.blk_term = ((iid, TERM_Ret (dt, e)), md) :=
  ⟨_, _, _, _, by unfold csYesB csMainDf csV; rfl⟩

set_option maxRecDepth 10000 in
theorem no_term : ∃ iid dt e md, csNoB.blk_term = ((iid, TERM_Ret (dt, e)), md) :=
  ⟨_, _, _, _, by unfold csNoB csMainDf csV; rfl⟩

set_option maxRecDepth 10000 in
theorem put_term : ∃ iid md, csPutB0.blk_term = ((iid, TERM_Ret_void), md) :=
  ⟨_, _, by unfold csPutB0 csPutDf csV; rfl⟩

set_option maxRecDepth 10000 in
theorem put_args : df_args csPutDf = [sId, xId] := by
  unfold csPutDf csV; rfl

/-- `callPost` of a `void` call with no annotations and no range metadata keeps the state. -/
theorem callPost_void (F : FTab) (n : int_ast) (dt : dtyp) (md : List (metadata dtyp))
    (hmd : metadata_range md = none) (v : dvalue) (st : FusedS) :
    RunsTo F (Equiv.Sim.Call.callPost (IVoid n) dt [] md (.inr v)) st () st := by
  intro T O r _ k
  exact Equiv.Sim.Call.VRun_call_post r (IVoid n) dt [] md rfl rfl hmd k st v

end blockfacts

/-! ## The call of `@put` -/

section callStep
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

theorem lookup_callSt_put (s : FusedS) (t1 t2 : dtyp) (v1 v2 : dvalue) :
    Maps.lookup sId (locals (callSt s csPutDf [(t1, v1), (t2, v2)])) = some v1 ∧
    Maps.lookup xId (locals (callSt s csPutDf [(t1, v1), (t2, v2)])) = some v2 := by
  show Maps.lookup sId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args csPutDf) _))) = _ ∧
    Maps.lookup xId (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2) Maps.empty
      (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) (List.zip (df_args csPutDf) _))) = _
  rw [put_args]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  refine ⟨Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_⟩
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_xs.symm, Equiv.Sim.RMLaw.lookup_add_eq]

set_option maxRecDepth 10000 in
/-- **The call of `@put` keeps `G8csInv`.** -/
theorem call_step {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (hI : G8csInv x)
    (h : VStep6 (lower csP) F x y) (hcs : x.callers = []) (hk : x.top.code = csMainB0.blk_code.drop 3) :
    G8csInv y := by
  obtain ⟨-, hp⟩ := vstep_of6 hx h
  obtain ⟨md, c, hd, hmd⟩ := callPut_md
  have hc4 : csMainB0.blk_code.drop 4 = c := by rw [← List.tail_drop, hd]; rfl
  obtain ⟨-, -, -, h3, h4, -⟩ := mainAt_of_inv hcs hk hI
  obtain ⟨as, aid, hS⟩ := h3 (.inr (.inl rfl))
  obtain ⟨i, hi⟩ := h4 rfl
  obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hieq, hdm, hb0, hF, rfl⟩ := hp _ _ (hk.trans hd) rfl
  simp only [callPut, Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hieq
  obtain ⟨⟨rfl, ⟨rfl, hname⟩, rfl, rfl, rfl⟩, rfl⟩ := hieq
  obtain ⟨hdefs, -, -, hput, -, -, -, hmain, -⟩ := cs_facts
  rw [lower_cs, hdefs] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  rotate_left
  · exact absurd (hname.trans hmain) putName_ne_main
  rw [hput] at hb0; cases hb0
  cases hF with
  | cons h1 hF =>
    cases hF with
    | cons h2 hF =>
      cases hF
      have e1 := RunHypF3Reach.EvalTo.det h1 (evalTo_local (x := x) hS.1)
      have e2 := RunHypF3Reach.EvalTo.det h2 (evalTo_local (x := x) hi)
      subst e1 e2
      obtain ⟨ls, lx⟩ := lookup_callSt_put x.st ptrT i64 _ _
      obtain ⟨hls, h0, h8, hd8, hown, hlog⟩ := hS
      refine ⟨fun h => absurd h (List.cons_ne_nil _ _), fun cl hcl => ?_⟩
      simp only [hcs, List.cons.injEq, and_true] at hcl
      subst hcl
      refine ⟨hc4.symm, ⟨md, hmd, rfl⟩, as, aid, ⟨hls, h0, h8, hd8, hown, hlog⟩,
        ⟨ls, h0, h8, hd8, hown, hlog⟩, rfl, fun _ => ⟨i, lx⟩, fun h => ?_, fun h => ?_⟩
      · exact absurd h (by
          intro e; have := congrArg List.length e
          simp only [entryFrm, List.length_drop, put_len] at this; omega)
      · exact absurd h (put_ne_nil 0 (by omega))

end callStep

/-! ## `@put`'s steps and its return -/

section putSteps
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE yId)

/-- A `ret void` never jumps. -/
theorem retv_not_jump {F : FTab} {iid : instr_id} {md : List (metadata dtyp)} {s s' : FusedS} {tgt : block_id}
    (h : RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s (.inl tgt) s') : False := by
  have h' : RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s (.inr Vellvm.Semantics.Denotation.NONE) s := by
    intro T O r _ k
    exact .of_eq (VRun_term_ret_void r iid md k s)
  cases (Equiv.Whole.RunHypF3Reach.RunsTo.det h h').1

set_option maxRecDepth 10000 in
/-- **A step of `@put` keeps `G8csInv`**: the `inttoptr`, the `store`, and the `ret void`. -/
theorem put_step {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (hI : G8csInv x)
    (h : VStep6 (lower csP) F x y) {cl : VCaller} (hcs : x.callers = [cl]) {k : Nat}
    (hk : x.top.code = csPutB0.blk_code.drop k) : G8csInv y := by
  obtain ⟨hv, -⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨mdI, mdS, hg⟩, -⟩ := cs_facts
  obtain ⟨hclc, hkV, as, aid, hSc, hS, hfr, hX, hP, hBy⟩ := hI.2 cl hcs
  have hk' := hk
  rw [hg] at hk
  rcases k with _ | _ | k <;> simp only [List.drop] at hk
  · -- `%p = inttoptr i64 %x to ptr`
    obtain ⟨i, hi⟩ := hX (by simpa using hk')
    obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hs := (RunHypF3Reach.RunsTo.det hr (Equiv.Whole.F6Mutations.inttoptr_step F pId (locE xId) mdI x.top.va x.st i hi)).2
    have hlog : y.log = x.log := hl
    have hyc : y.top.code = csPutB0.blk_code.drop 1 := by rw [htop, hg]; rfl
    refine ⟨fun h => absurd (hcl.trans hcs ▸ h) (List.cons_ne_nil _ _), fun cl' hcl' => ?_⟩
    rw [hcl, hcs, List.cons.injEq] at hcl'
    obtain ⟨rfl, -⟩ := hcl'
    refine ⟨hclc, hkV, as, aid, hlog ▸ hSc, ?_, ?_, fun h => ?_, fun _ => ?_, fun h => ?_⟩
    · rw [hs, hlog]; exact csSlot_bind hS ne_ps _
    · rw [hs]; exact hfr
    · rw [hyc] at h; have := congrArg List.length h; rw [List.length_drop, put_len] at this; omega
    · obtain ⟨h0, h1⟩ := inttoptr_range i
      exact ⟨_, by rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _, h0, h1⟩
    · exact absurd (hyc ▸ h) (put_ne_nil 1 (by omega))
  · -- `store ptr %p, ptr %s`
    obtain ⟨A, hA, -, -⟩ := hP hk'
    obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
    have hlog : y.log = x.log := hl
    obtain ⟨hS', hfr', hb⟩ := stepStore hS hA hr
    have hyc : y.top.code = [] := by rw [htop]
    refine ⟨fun h => absurd (hcl.trans hcs ▸ h) (List.cons_ne_nil _ _), fun cl' hcl' => ?_⟩
    rw [hcl, hcs, List.cons.injEq] at hcl'
    obtain ⟨rfl, -⟩ := hcl'
    refine ⟨hclc, hkV, as, aid, hlog ▸ hSc, hlog ▸ hS', hfr'.trans hfr, fun h => ?_, fun h => ?_,
      fun _ => ⟨_, _, hb⟩⟩
    · exact absurd (hyc ▸ h).symm (put_ne_nil 0 (by omega))
    · exact absurd (hyc ▸ h).symm (put_ne_nil 1 (by omega))
  · -- `ret void`
    have hnil : x.top.code = [] := by rw [hk, List.drop_nil]
    obtain ⟨-, b', hb', -, hterm⟩ : InDef csPutDf x.top := by
      rcases cs_twoFrame hx with ⟨hcs', -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · rw [hcs] at hcs'; cases hcs'
      · exact hG
    have hbl : blks (df_instrs csPutDf) = [csPutB0] := cs_facts.2.2.2.2.2.2.2.2.1
    rw [hbl] at hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    subst hb'
    obtain ⟨iid, mdT, hT⟩ := put_term
    rw [hT] at hterm
    rcases step_nil hv hnil with ⟨-, tgt, b, s', ht, -⟩ | ⟨cl', cs, hcl', hycl, hytop, hylog, v, s2, fm, ht, hf, hkr⟩
    · rw [hterm] at ht; exact (retv_not_jump ht).elim
    · rw [hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, rfl⟩ := hcl'
      rw [hterm] at ht
      have hs2 := retv_term_st ht
      subst hs2
      have hfm : fm = [] := by
        rw [hfr] at hf; exact ((Framestack.Snoc.inj hf).2).symm
      subst hfm
      obtain ⟨md, hmd, hkV'⟩ := hkV
      rw [hkV'] at hkr
      have hys := (RunHypF3Reach.RunsTo.det hkr (callPost_void F 0 _ md hmd v _)).2
      obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdC, m5, m6, m7, hm⟩ := cs_facts
      obtain ⟨hls, h0, h8, hd8, -, hlogc⟩ := hSc
      obtain ⟨-, -, -, -, hown, -⟩ := hS
      obtain ⟨pp, ow, hbytes⟩ := hBy hnil
      refine inv_of_mainAt (n := 4) (by omega) hycl (by rw [hytop]; exact hclc) ⟨fun h => by omega,
        fun h => by omega, fun h => by omega, fun _ => ⟨as, aid, ?_⟩, fun h => by omega, fun _ => ?_⟩
      · rw [hys, hylog]
        exact ⟨hls, h0, h8, hd8, fun i hi => hown i hi, hlogc⟩
      · rw [hys]
        exact ⟨as, aid, pp, ow, hls, hbytes⟩

end putSteps

/-! ## `@main`'s terminators, and the induction -/

section closing
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)

/-- `G8csInv` holds at a caller-free position with empty code. -/
theorem inv_nil {x : VPos} (hcs : x.callers = []) (hc : x.top.code = []) : G8csInv x := by
  have hn : ∀ k, k < 7 → x.top.code ≠ csMainB0.blk_code.drop k := fun k hk h =>
    main_ne_nil k hk (h.symm.trans hc)
  have hn0 : x.top.code ≠ csMainB0.blk_code := by simpa using hn 0 (by omega)
  refine ⟨fun _ => ⟨fun h => absurd h hn0, fun h => absurd h (hn 1 (by omega)), ?_, ?_,
    fun h => absurd h (hn 3 (by omega)), fun h => absurd h (hn 4 (by omega))⟩,
    fun cl h => by rw [hcs] at h; cases h⟩
  · rintro (h | h)
    · exact absurd h (hn 1 (by omega))
    · exact absurd h (hn 2 (by omega))
  · rintro (h | h | h)
    · exact absurd h (hn 2 (by omega))
    · exact absurd h (hn 3 (by omega))
    · exact absurd h (hn 4 (by omega))

set_option maxRecDepth 10000 in
/-- **A step from `@main`'s empty code keeps `G8csInv`**: a jump lands on `%yes` or `%no` (empty
code), and `@main` has no caller to return to. -/
theorem nil_step {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (h : VStep6 (lower csP) F x y)
    (hcs : x.callers = []) (hc : x.top.code = []) : G8csInv y := by
  obtain ⟨hv, -⟩ := vstep_of6 hx h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbl, hyc, hnc, -⟩ := cs_facts
  rcases step_nil hv hc with ⟨hycl, tgt, b, s', ht, hb, hytop⟩ | ⟨cl, cs, hcl, -⟩
  · refine inv_nil (hycl.trans hcs) ?_
    rw [hytop]
    show b.blk_code = []
    obtain ⟨hmap, b', hb', -, hterm⟩ : InDef csMainDf x.top := by
      rcases cs_twoFrame hx with ⟨-, hM⟩ | ⟨cl, -, -, -, -, -, -, -, -, hcs', -⟩
      · exact hM
      · rw [hcs] at hcs'; cases hcs'
    rw [hbl] at hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl
    · obtain ⟨iid, dt, e, l1, l2, md, hT, h1, h2⟩ := main_term
      have hsucc := F6Typing.jump_succ (gl := []) (by rw [hterm]; exact main_termOk) ht
      rw [hmap] at hb
      rw [hterm, hT] at hsucc
      simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at hsucc
      rcases hsucc with rfl | rfl
      · rw [h1] at hb; cases hb; exact hyc
      · rw [h2] at hb; cases hb; exact hnc
    · obtain ⟨iid, dt, e, md, hT⟩ := yes_term
      rw [hterm, hT] at ht; exact (RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht).elim
    · obtain ⟨iid, dt, e, md, hT⟩ := no_term
      rw [hterm, hT] at ht; exact (RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht).elim
  · rw [hcs] at hcl; cases hcl

/-- **One F6 step keeps `G8csInv`.** -/
theorem g8csInv_step {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (hI : G8csInv x)
    (h : VStep6 (lower csP) F x y) : G8csInv y := by
  rcases frame_cases hx with ⟨hcs, hc | ⟨k, hk⟩⟩ | ⟨cl, hcs, k, hk⟩
  · exact nil_step hx h hcs hc
  · rcases Nat.lt_or_ge k 7 with hk7 | hk7
    · by_cases hk3 : k = 3
      · subst hk3; exact call_step hx hI h hcs hk
      · exact main_instr_step hx hI h hcs hk hk7 hk3
    · exact nil_step hx h hcs (by rw [hk]; exact List.drop_eq_nil_of_le (by rw [main_len]; omega))
  · exact put_step hx hI h hcs hk

theorem g8csInv_steps {F : FTab} {x y : VPos} (hx : Reach6 csP F x) (hI : G8csInv x)
    (h : VSteps6 (lower csP) F x y) : G8csInv y := by
  induction h with
  | refl => exact hI
  | step h1 _ ih => exact ih (Equiv.Whole.F6Mutations.Reach6.steps hx (.step h1 (.refl _))) (g8csInv_step hx hI h1)

end closing

/-! ## The entry, and the result -/

section result

set_option maxRecDepth 100000 in
/-- **Every reached position of g8_callee_store satisfies `G8csInv`.** At `@main`'s entry,
Vellvm's keys are below `lowBound + 13 < 2^20 - 8` (`keysBelow_of_vpre`, then `keysBelow_va`). -/
theorem reach_g8csInv {F : FTab} {x : VPos} (h : Reach6 csP F x) : G8csInv x := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := h
  have hR0 : Reach6 csP F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  refine g8csInv_steps hR0 ?_ hs
  obtain ⟨hdf, -, -, -, hfM, hargs, hnG, -⟩ := cs_facts
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, hn, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_cs, hdf] at hdm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
  rcases hdm with rfl | rfl
  · exact absurd (hnG ▸ hn) putName_ne_main
  rw [hfM] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args csMainDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hba : mcfg_block_addresses (lower csP) = [] := by rw [lower_cs]; decide +kernel
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_cs hba hV
  have hlb := lowBound_cs
  have hK' := Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS
  exact inv_of_mainAt (n := 0) (by omega) rfl (by simp [entryFrm])
    ⟨fun _ => ⟨_, by omega, by omega, hK'⟩, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega⟩

/-- **`G8csState` holds at every reached position of g8_callee_store.** -/
theorem g8csState_of_reach {F : FTab} {x : VPos} (h : Reach6 csP F x) : G8csState x :=
  g8csState_of_inv h (reach_g8csInv h)

/-- **`RunHypF6` for g8_callee_store**, with no premise. -/
theorem runHypF6_g8cs : RunHypF6 csP :=
  runHypF6_g8cs_of_state fun _ _ h => g8csState_of_reach h

end result

end Equiv.Whole.RunHypG8csF6State
