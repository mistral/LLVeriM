import Equiv.Whole.RunHypPcoF6Inv

/-!
# `RunHypF6` for `ptr_callee_out.ll`: the callee steps keep `PcoInv`

`pco_calleeStep : CalleeStep`: a step
from a position of ptr_callee_out with one caller keeps `PcoInv`
(`RunHypPcoF6Inv.lean`). The callee is `@put` or `@get` (`PcoInv`'s one-caller arm), and its steps are:
* `@put`'s `store ptr %x, ptr %out` (`callee_stepStore`): it writes `%x`'s pointer bytes into `%slot`'s
  eight bytes (`%out` is `%slot`'s pointer). `%x`'s four bytes lie below them (`ax + 4 ≤ as`), so they
  stay `aidx`'s, and the memory frame is unchanged;
* `@put`'s `ret void`: the state stays `@put`'s (`retv_term_st`), the freed frame is `[]` (`Snoc`
  injectivity against `PcoInv`'s frame stack), and `callPost (IVoid 1)` keeps it. So `@main` resumes at
  `drop 4` with its locals and `@put`'s memory, i.e. `MainBlks` and `%slot`'s pointer bytes;
* `@get`'s `%p = load ptr, ptr %slot` (`load_res`, `load_ptrAt`): `%p` is `%x`'s pointer, read from
  `%slot`'s bytes;
* `@get`'s `%v = load i32, ptr %p`: binds `%v` and keeps the memory;
* `@get`'s `ret i32 %v`: `@main` resumes at `drop 5`, which is empty code; no conjunct of
  `PcoInv`'s caller-free arm applies there (`callee_inv_main5`).
A `ret` never jumps (`retv_not_jump`, `ret_term_not_jump`). The callee has no library step: its heads
are a `store` and two `load`s, and the module has no declarations (`callee_vstep`).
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
open Equiv.Whole.RunHypG8csF6State (retv_term_st step_instr step_nil retv_not_jump callPost_void)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The callees' code -/

theorem callee_put_code : ∃ mdS, putB0.blk_code = [((IVoid 0, INSTR_Store (ptrT, locE xId) (ptrT, locE outId) [al8]), mdS)] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := pco_facts
  exact h

set_option maxRecDepth 10000 in
/-- `@get`'s two `load`s, with no load metadata. -/
theorem callee_get_code : ∃ m1 m2, getB0.blk_code =
      [((IId pId, INSTR_Load ptrT (ptrT, locE slotId) [al8]), m1),
       ((IId vId, INSTR_Load i32 (ptrT, locE pId) [al4]), m2)] ∧
    Equiv.Corr.loadMdNone m1 = true ∧ Equiv.Corr.loadMdNone m2 = true :=
  ⟨_, _, by unfold getB0 getDf pcoV; rfl, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- `@put`'s terminator is `ret void`. -/
theorem callee_put_term : ∃ iid md, putB0.blk_term = ((iid, TERM_Ret_void), md) :=
  ⟨_, _, by unfold putB0 putDf pcoV; rfl⟩

set_option maxRecDepth 10000 in
/-- `@get`'s terminator is a `ret` of a value. -/
theorem callee_get_term : ∃ iid dt op md, getB0.blk_term = ((iid, TERM_Ret (dt, op)), md) :=
  ⟨_, _, _, _, by unfold getB0 getDf pcoV; rfl⟩

theorem callee_main_len : mainB0.blk_code.length = 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdP, mdG, hm⟩ := pco_facts
  rw [hm]; rfl

/-- Two suffixes of `@main`'s block of different lengths differ. -/
theorem callee_main_ne {c : code dtyp} {k : Nat} (hc : c = mainB0.blk_code.drop k) (hk : k ≤ 5)
    {j : Nat} (hj : j < k) : c ≠ mainB0.blk_code.drop j := by
  intro h
  have := congrArg List.length (hc.symm.trans h)
  rw [List.length_drop, List.length_drop, callee_main_len] at this
  omega

/-- No head of `@put` or `@get` is one of Vellvm's intrinsics. -/
theorem callee_libIntr {i : VInstrT} (h : i ∈ putB0.blk_code ∨ i ∈ getB0.blk_code) :
    GlueF4.libIntr? i = none := by
  obtain ⟨mdS, hp⟩ := callee_put_code
  obtain ⟨m1, m2, hg, -⟩ := callee_get_code
  rcases h with h | h
  · rw [hp, List.mem_singleton] at h; subst h; rfl
  · rw [hg] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl

/-- **A callee step is a `VStep`**: no head of `@put` or `@get` is an intrinsic, and ptr_callee_out
has no declarations. -/
theorem callee_vstep {F : FTab} {x y : VPos}
    (hk : (∃ k, x.top.code = putB0.blk_code.drop k) ∨ ∃ k, x.top.code = getB0.blk_code.drop k)
    (h : VStep6 (lower pcoP) F x y) : VStep (lower pcoP) F x y := by
  have hdecl : (lower pcoP).m_declarations = [] := by rw [lower_pco]; exact pco_facts.2.2.1
  obtain ⟨hs, -⟩ := h
  rcases hs with ⟨hv, -, -⟩ | ⟨hl, hok⟩
  · exact hv
  · exfalso
    cases hl with
    | intr fr i c cs s s' log log' n hc hn _ _ =>
      have hi : i ∈ fr.code := by rw [hc]; exact List.mem_cons_self ..
      have hmem : i ∈ putB0.blk_code ∨ i ∈ getB0.blk_code := by
        rcases hk with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk' : fr.code = putB0.blk_code.drop k := hk
          exact .inl (List.mem_of_mem_drop (hk' ▸ hi))
        · have hk' : fr.code = getB0.blk_code.drop k := hk
          exact .inr (List.mem_of_mem_drop (hk' ▸ hi))
      rw [callee_libIntr hmem] at hn; cases hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hni _ _ =>
      have := hok i c hc hni
      rw [GlueF4.libIO?_nil hdecl] at this; cases this

/-! ## `@put`'s `store` -/

set_option maxRecDepth 10000 in
/-- `@put`'s `store ptr %x, ptr %out`: `MainBlks` stays (`%x`'s bytes lie below `%slot`'s), the memory
frame stays, and `%slot`'s bytes are `%x`'s pointer's. -/
theorem callee_stepStore {F : FTab} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {loc s s' : FusedS} {log : N → Option LogE} {ax as : Z} {aidx aids : N}
    (hMB : MainBlks loc s log ax aidx as aids) (hO : LocPtr s outId as aids) (hX : LocPtr s xId ax aidx)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (ptrT, locE xId) (ptrT, locE outId) [al8]), md) va) s () s') :
    MainBlks loc s' log ax aidx as aids ∧
      s'.1.state_memory_stack.Memory_stack_frame_stack = s.1.state_memory_stack.Memory_stack_frame_stack ∧
      PtrBytes s' as (ax, some [aidx]) (some aids) := by
  obtain ⟨hne, hle, hlx, hls, ⟨hx0, hx1, hx2, hxown, hxlog⟩, ⟨hs0, hs1, hs2, hsown, hslog⟩⟩ := hMB
  have hs := F6RunHypInst.store_res (dtb := DTYPE_Pointer) (ve := locE xId) hX hO
    (F6Mutations.hal8 as aids hs2) (fun i hi => hsown i (by rw [F6Mutations.ss_ptr] at hi; exact hi)) hr
  have hlen := F6PtrMixRun.baseBytes_ptr_len (ax, some [aidx])
  subst hs
  refine ⟨⟨hne, hle, hlx, hls, ⟨hx0, hx1, hx2, fun i hi => ?_, hxlog⟩,
    ⟨hs0, hs1, hs2, fun i hi => ⟨_, F6PtrMixRun.read_setRange_in s.1 aids as _ i (by omega)⟩, hslog⟩⟩,
    rfl, fun j hj => ?_⟩
  · obtain ⟨mb, hmb⟩ := hxown i hi
    exact ⟨mb, (F6PtrMixRun.read_setRange_out s.1 aids as
      (F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer (ax, some [aidx]))) _
      (.inl (by rw [Z.toInt_ofInt]; omega))).trans hmb⟩
  · show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aids as.toInt
      (F6Mutations.baseBytes DTYPE_Pointer (DVALUE_Pointer (ax, some [aidx])))))) _ = _
    rw [F6PtrMixRun.read_setRange_in s.1 aids as _ j (by omega), F6PtrMixRun.baseBytes_ptr_get]

/-! ## Back in `@main` -/

/-- `PcoInv` holds at a caller-free position at `@main`'s `drop 5` (empty code): none of the
caller-free arm's conjuncts applies. -/
theorem callee_inv_main5 {y : VPos} (hcs : y.callers = []) (hc : y.top.code = mainB0.blk_code.drop 5) :
    PcoInv y := by
  have hne : ∀ j, j < 5 → y.top.code ≠ mainB0.blk_code.drop j := fun j hj => callee_main_ne hc (Nat.le_refl _) hj
  have hne0 : y.top.code ≠ mainB0.blk_code := by simpa using hne 0 (by omega)
  refine ⟨fun _ => ⟨fun h => absurd h hne0, fun h => absurd h (hne 1 (by omega)), ?_,
    fun h => absurd h (hne 1 (by omega)), ?_⟩, fun cl h => by rw [hcs] at h; cases h⟩
  · rintro (h | h | h)
    · exact absurd h hne0
    · exact absurd h (hne 1 (by omega))
    · exact absurd h (hne 2 (by omega))
  · rintro (h | h | h)
    · exact absurd h (hne 2 (by omega))
    · exact absurd h (hne 3 (by omega))
    · exact absurd h (hne 4 (by omega))

set_option maxRecDepth 10000 in
/-- **A step of a callee keeps `PcoInv`** (`CalleeStep`): `@put`'s `store` and `ret void`, `@get`'s
two `load`s and `ret i32`, and the caller's `callPost`. -/
theorem pco_calleeStep : CalleeStep := by
  intro F x y cl _ hI hcs h
  obtain ⟨ax, aidx, as, aids, hMB, hfr, hput | hget⟩ := hI.2 cl hcs
  · -- `@put`
    obtain ⟨hclc, hkV, hterm, ⟨k, hk⟩, hX, hBy⟩ := hput
    have hv := callee_vstep (.inl ⟨k, hk⟩) h
    obtain ⟨mdS, hp⟩ := callee_put_code
    have hk' := hk
    rw [hp] at hk
    rcases k with _ | k <;> simp only [List.drop_succ_cons, List.drop_zero, List.drop_nil] at hk
    · -- `store ptr %x, ptr %out`
      obtain ⟨hO, hXl⟩ := hX (by rw [hk', List.drop_zero])
      obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
      have hlog : y.log = x.log := hl
      obtain ⟨hMB', hfr', hb⟩ := callee_stepStore hMB hO hXl hr
      have hyc : y.top.code = [] := by rw [htop]
      refine ⟨fun h => absurd (hcl.trans hcs ▸ h) (List.cons_ne_nil _ _), fun cl' hcl' => ?_⟩
      rw [hcl, hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, -⟩ := hcl'
      refine ⟨ax, aidx, as, aids, hlog ▸ hMB', hfr'.trans hfr,
        .inl ⟨hclc, hkV, by rw [htop]; exact hterm, ⟨1, by rw [hyc, hp]; rfl⟩, fun h => ?_, fun _ => hb⟩⟩
      rw [hyc, hp] at h; cases h
    · -- `ret void`, back to `@main` at `drop 4`
      obtain ⟨iid, mdT, hT⟩ := callee_put_term
      rcases step_nil hv hk with ⟨-, tgt, b, s', ht, -⟩ |
          ⟨cl', cs, hcl', hycl, hytop, hylog, v, s2, fm, ht, hf, hkr⟩
      · rw [hterm, hT] at ht; exact (retv_not_jump ht).elim
      · rw [hcs, List.cons.injEq] at hcl'
        obtain ⟨rfl, rfl⟩ := hcl'
        rw [hterm, hT] at ht
        have hs2 := retv_term_st ht
        subst hs2
        have hfm : fm = [] := by
          rw [hfr] at hf; exact ((Framestack.Snoc.inj hf).2).symm
        subst hfm
        obtain ⟨md, hmd, hkV'⟩ := hkV
        rw [hkV'] at hkr
        have hys := (RunHypF3Reach.RunsTo.det hkr (callPost_void F 1 _ md hmd v _)).2
        have hB := hBy hk
        have hyc : y.top.code = mainB0.blk_code.drop 4 := by rw [hytop]; exact hclc
        have hne : ∀ j, j < 4 → y.top.code ≠ mainB0.blk_code.drop j :=
          fun j hj => callee_main_ne hyc (by omega) hj
        have hne0 : y.top.code ≠ mainB0.blk_code := by simpa using hne 0 (by omega)
        refine ⟨fun _ => ⟨fun h => absurd h hne0, fun h => absurd h (hne 1 (by omega)), ?_,
          fun h => absurd h (hne 1 (by omega)), fun _ => ⟨ax, aidx, as, aids, ?_, fun _ => ?_⟩⟩,
          fun cl' h => by rw [hycl] at h; cases h⟩
        · rintro (h | h | h)
          · exact absurd h hne0
          · exact absurd h (hne 1 (by omega))
          · exact absurd h (hne 2 (by omega))
        · rw [hys, hylog]; exact hMB
        · rw [hys]; exact hB
  · -- `@get`
    obtain ⟨hclc, hkV, hterm, ⟨k, hk⟩, hB, hS, hP⟩ := hget
    have hv := callee_vstep (.inr ⟨k, hk⟩) h
    obtain ⟨m1, m2, hg, hm1, hm2⟩ := callee_get_code
    have hk' := hk
    rw [hg] at hk
    rcases k with _ | _ | k <;> simp only [List.drop_succ_cons, List.drop_zero, List.drop_nil] at hk
    · -- `%p = load ptr, ptr %slot`
      have hSl := hS (by rw [hk', List.drop_zero])
      obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
      have hlog : y.log = x.log := hl
      obtain ⟨w, hw, hys⟩ := F6RunHypInst.load_res hm1 hSl hr
      have hww := F6RunHypInst.load_ptrAt hB hw
      subst hww
      have hyc : y.top.code = getB0.blk_code.drop 1 := by rw [htop, hg]; rfl
      refine ⟨fun h => absurd (hcl.trans hcs ▸ h) (List.cons_ne_nil _ _), fun cl' hcl' => ?_⟩
      rw [hcl, hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, -⟩ := hcl'
      refine ⟨ax, aidx, as, aids, ?_, ?_,
        .inr ⟨hclc, hkV, by rw [htop]; exact hterm, ⟨1, hyc⟩, ?_, fun h => ?_, fun _ => ?_⟩⟩
      · rw [hys, hlog]; exact hMB
      · rw [hys]; exact hfr
      · rw [hys]; exact hB
      · rw [hyc, hg] at h; simp at h
      · rw [hys]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
    · -- `%v = load i32, ptr %p`
      obtain ⟨htop, hcl, hr, hl⟩ := step_instr hv hk rfl
      have hlog : y.log = x.log := hl
      obtain ⟨w, -, hys⟩ := F6RunHypInst.load_res hm2 (hP hk') hr
      have hyc : y.top.code = [] := by rw [htop]
      refine ⟨fun h => absurd (hcl.trans hcs ▸ h) (List.cons_ne_nil _ _), fun cl' hcl' => ?_⟩
      rw [hcl, hcs, List.cons.injEq] at hcl'
      obtain ⟨rfl, -⟩ := hcl'
      refine ⟨ax, aidx, as, aids, ?_, ?_,
        .inr ⟨hclc, hkV, by rw [htop]; exact hterm, ⟨2, by rw [hyc, hg]; rfl⟩, ?_, fun h => ?_, fun h => ?_⟩⟩
      · rw [hys, hlog]; exact hMB
      · rw [hys]; exact hfr
      · rw [hys]; exact hB
      · rw [hyc, hg] at h; simp at h
      · rw [hyc, hg] at h; simp at h
    · -- `ret i32 %v`, back to `@main` at `drop 5`
      obtain ⟨iid, dt, op, mdT, hT⟩ := callee_get_term
      rcases step_nil hv hk with ⟨-, tgt, b, s', ht, -⟩ | ⟨cl', cs, hcl', hycl, hytop, -⟩
      · rw [hterm, hT] at ht; exact (RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht).elim
      · rw [hcs, List.cons.injEq] at hcl'
        obtain ⟨rfl, rfl⟩ := hcl'
        exact callee_inv_main5 hycl (by rw [hytop]; exact hclc)

end Equiv.Whole.RunHypPcoF6
