import Equiv.Whole.F6Dangle
import Equiv.Whole.TermStepF6Ret
import Equiv.Whole.CallDefF6RetExamples

/-!
# Rule 6 for `GlueF6Step.RetLive6` at a reached `ret`, and a global `LiveValF6` instance

* **N1, the reached `ret`** (`retLive6_ds_reach`). `dangle_stack.ll`'s `@f` returns the address
  of its own `alloca`. The run `call @f`, `alloca`, `store` reaches `@f`'s `ret ptr %x` (`Reach6`).
  That `ret` runs and returns `(addr, some [aid])`, where `aid` is in the position's log. With
  `μ` mapping `aid` to an alive stack block `1` at `addr` (`dsμ`, `memS`), `RetLive6` holds there,
  through its stack disjunct and not through null. The same position with an empty log fails it
  (the module has no globals, so `logG` is empty as well). So `RetLive6` is not vacuous at a
  reached `ret`. The instance is at the post-`store` position, before the pop, and its
  LLVM2Lean side (`dsμ`, `memS`) is chosen by hand. `atTerm_ret6` reads `RetLive6` at the popped
  memory. That step is `TermStepF6Ret.liveValF6_pop` in the producer proof, not this example.
* **N2, one global aid** (`liveValF6_global`): a pointer to an alive global block with
  `logG q x 1` set satisfies `LiveValF6`, through the `GlobalConstAid` disjunct and its
  alive/visible/unpadded clause. **Mutation** `not_liveValF6_global_dead`: a dead global block
  fails that clause.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.RetLive6Reach
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.F6Dangle (ds_facts ds_entry dsF dsM dsFB0 dsMB0 vId hint_f hni_f store_base_eq)
open Equiv.Whole.RunHypF3Reach (xId ptrT c42 i32 al4 nk_dvd4 hal4 alloca_step store_step alloca_al)
open Equiv.Whole.GlueF6Step (LiveValF6 RetLive6)
open Equiv.Bridge (MemMap)
open Equiv.Ops.MemF3Examples (blk mem1 μAt)
open Equiv.Whole.CallArgsF6Examples (pV blockOf_1 dvAids_pV)
open LLVM2Lean.IR (Mem BlockMeta)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The map of allocation `aid` to block `1` at Vellvm address `addr`. -/
def dsμ (aid : N) (addr : Z) : MemMap := MemMap.ofList [(aid, 1, addr)] [(aid, 4)] []

/-- LLVM2Lean's memory: block `1` is an alive stack block. -/
def memS : Mem := mem1 (blk .stack)

theorem dsμ_blockOf (aid : N) (addr : Z) : (dsμ aid addr).ι.blockOf aid = some (1, addr) := by
  simp [dsμ, MemMap.ofList, Equiv.Bridge.PtrMap.ofList]

/-- A stack pointer to a logged allocation satisfies `LiveValF6` (the stack disjunct). -/
theorem liveValF6_stack (q : mcfg dtyp) (y : VPos) (aid : N) (addr : Z) (le : LogE)
    (hl : y.log aid = some le) (hb : le.base = addr) :
    LiveValF6 q (dsμ aid addr) y memS (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
    exact .inl ⟨aid, rfl⟩
  · intro a ha
    simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at ha; subst ha
    exact .inr (.inr ⟨le, 1, blk .stack, hl, by rw [dsμ_blockOf, hb], rfl, rfl, rfl, rfl, fun _ => rfl⟩)
  · intro a ha ⟨b, r, k, hb', hk, hkd⟩
    simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at ha; subst ha
    rw [dsμ_blockOf] at hb'; cases hb'
    simp only [memS, mem1, Mem.meta?] at hk; cases hk; rcases hkd with h | h <;> cases h
  · intro a ha
    simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at ha; subst ha
    simp [GlueF4.logG, hl]

/-- **Mutation**: without a log entry (and no globals), the stack pointer fails `LiveValF6`. -/
theorem not_liveValF6_stack_unlogged (q : mcfg dtyp) (y : VPos) (aid : N) (addr : Z)
    (hl : y.log aid = none) :
    ¬ LiveValF6 q (dsμ aid addr) y memS (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
  intro h
  rcases h.2.1 aid (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]) with
    ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, hb, hk, hkd, -, -⟩ | ⟨le, b, k, hl', -⟩
  · rw [dsμ_blockOf] at hb; cases hb
    simp only [memS, mem1, Mem.meta?] at hk; cases hk; rcases hkd with h | h <;> cases h
  · rw [dsμ_blockOf] at hb; cases hb
    simp only [memS, mem1, Mem.meta?] at hk; cases hk; cases hkd
  · rw [hl] at hl'; cases hl'

set_option maxRecDepth 100000 in
/-- **N1: `RetLive6` at a reached `ret` that returns a logged stack pointer**, and its mutation
(the same position with an empty log). -/
theorem retLive6_ds_reach : ∃ F y aid addr, Reach6 dangle_stackP F y ∧
    (∃ st', RunsTo F (denote_terminator y.top.term) y.st
      (.inr (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))) st') ∧
    RetLive6 (lower dangle_stackP) F (dsμ aid addr) y memS ∧
    ¬ RetLive6 (lower dangle_stackP) F (dsμ aid addr) { y with log := fun _ => none } memS := by
  obtain ⟨hdf, -, hdecl, hfF, -, -, hnF, -, ⟨mdA, mdS, mdT, hcF, htF⟩, ⟨mdC, mdL, hmdC, hcM⟩⟩ := ds_facts
  obtain ⟨F, x, fv, hR, hx, hfv, hlk, -⟩ := ds_entry
  have hfmem : dsF ∈ (lower dangle_stackP).m_definitions := by rw [lower_dangle_stack, hdf]; simp
  have hdecl' : (lower dangle_stackP).m_declarations = [] := by rw [lower_dangle_stack]; exact hdecl
  let cL : code dtyp := [((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local F6Dangle.pId)) [al4]), mdL)]
  have hcode : x.top.code = ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "f")))) [] [] []), mdC) :: cL := by
    rw [hx, hcM]
  -- the call of `@f`
  have hc := Equiv.Whole.RelF3.vstepN_real_call (lower dangle_stackP) F x (IId F6Dangle.pId) ptrT [] [] mdC cL dsF dsFB0
    (string% "f") fv [] hcode hnF hint_f rfl rfl rfl hfv hlk hfmem hfF
  have hni : GlueF4.libIntr? ((IId pId, INSTR_Call (ptrT, EXP_Ident (ID_Global (Name (string% "f")))) [] [] []), mdC) = none := by
    exact hni_f
  have st0 := (⟨.inl ⟨hc.1, fun i c h => by
      rw [hcode] at h; injection h with h1; subst h1; exact ⟨hni, GlueF4.libIO?_nil hdecl' _⟩, hc.2⟩, rfl⟩ :
    VStep6 (lower dangle_stackP) F x _)
  let caller : VCaller := ⟨{ x.top with code := cL }, Equiv.Sim.Call.callPost (IId F6Dangle.pId) ptrT [] mdC, x.st⟩
  let fr1 := entryFrm dsF dsFB0 (some (callVa x.st))
  let s := callSt x.st dsF (Equiv.Sim.Call.callArgs [] [])
  -- the alloca of `%x`
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) fr1.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA fr1.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  let cS : code dtyp := [((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS)]
  have st1 := vstep6_instr (q := lower dangle_stackP) fr1 _ cS (caller :: x.callers) s s1 x.log log1
    (by show dsFB0.blk_code = _; rw [hcF]) rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- the store of 42
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨bs, -, hst⟩ := F6Dangle.store_base_eq (DTYPE_I 32) dv42 σ1 addr aid hown
  let σ2 := Equiv.Ops.VState.setMem σ1 (Equiv.Ops.setRange (Equiv.Ops.memV σ1) aid addr.toInt bs)
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) fr1.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS fr1.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := vstep6_instr (q := lower dangle_stackP) { fr1 with code := cS } _ [] (caller :: x.callers) s1 (σ2, s1.2)
    log1 log1 rfl rfl hrunS rfl ⟨rfl, rfl⟩ rfl
  -- `@f`'s `ret ptr %x`, reached
  let s2 : FusedS := (σ2, s1.2)
  let y : VPos := ⟨{ { fr1 with code := cS } with code := [] }, caller :: x.callers, s2, log1⟩
  have hR2 : Reach6 dangle_stackP F y := Reach6.steps hR (.step st0 (.step st1 (.step st2 (.refl _))))
  have hret : RunsTo F (denote_terminator y.top.term) y.st (.inr pv) s2 := by
    intro T O r _ k
    show TauTo (r.run (ITree.bind (denote_terminator dsFB0.blk_term) k) s2) _
    rw [htF]
    exact VRun_term_ret r _ _ _ _ k s2 pv hlp
  have hlog : log1 aid = some le := by simp [log1]
  refine ⟨F, y, aid, addr, hR2, ⟨s2, hret⟩, ?_, ?_⟩
  · intro v st' h
    obtain ⟨e, -⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det h hret
    cases e
    exact liveValF6_stack _ y aid addr le hlog rfl
  · intro h
    exact not_liveValF6_stack_unlogged _ _ aid addr rfl (h pv s2 hret)

/-- **N2: one global aid.** A pointer to an alive global block whose allocation `logG` has
satisfies `LiveValF6`, through `GlobalConstAid` and the alive/visible/unpadded clause. -/
theorem liveValF6_global (q : mcfg dtyp) (x : VPos) (hg : (GlueF4.logG q x 1).isSome = true) :
    LiveValF6 q (μAt 4096) x (mem1 (blk .global)) (DVALUE_Pointer pV) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
    exact .inl ⟨1, rfl⟩
  · intro aid hai
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    exact .inl ⟨1, _, blk .global, blockOf_1, rfl, .inl rfl⟩
  · intro aid hai _
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    exact ⟨1, _, blk .global, blockOf_1, rfl, rfl, rfl, fun _ => rfl⟩
  · intro aid hai
    rw [dvAids_pV, List.mem_singleton] at hai; subst hai
    exact hg

/-- **Mutation**: a dead global block fails `LiveValF6`'s global/const clause. -/
theorem not_liveValF6_global_dead (q : mcfg dtyp) (x : VPos) :
    ¬ LiveValF6 q (μAt 4096) x (mem1 { blk .global with live := .dead }) (DVALUE_Pointer pV) := by
  intro h
  obtain ⟨b, r, k, hb, hk, hl, -⟩ := h.2.2.1 1 (by rw [dvAids_pV]; exact List.mem_singleton_self _)
    ⟨1, _, { blk .global with live := .dead }, blockOf_1, rfl, .inl rfl⟩
  rw [blockOf_1] at hb; cases hb
  simp only [mem1, Mem.meta?] at hk; cases hk; cases hl

end Equiv.Whole.RetLive6Reach
