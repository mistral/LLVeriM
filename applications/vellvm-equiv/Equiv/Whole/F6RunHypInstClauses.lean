import Equiv.Whole.F6RunHypInst
import Equiv.Whole.F6Examples
import Equiv.Whole.F6FullNoInbF6aEntry
import Equiv.Whole.NotBadPlaceInitGen

/-!
# N2 part (B): the F6 clauses of `RunHypF6` on `sir_store_ok.ll`

Each clause of
`RunHypF6` beyond `RunHypF4At` is proved at every `Reach6` position of `sir_store_okP`, from the run
invariant `F6RunHypInst.reach_inv` (part (A)). The program stores a pointer in memory
(`store ptr %x, ptr %s`) and reloads it (`%q = load ptr, ptr %s`), so the `NoPtrMix` and
`NoDanglingObs` clauses are exercised at a real pointer leaf, not vacuously.
-/

namespace Equiv.Whole.F6RunHypInstClauses
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6RunHypInst
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 c42)
open Equiv.Whole.F6Mutations (soDf soB0 sId qId so_facts modF4_so lowBound_so keysBelow_va)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 100000 in
theorem noUnnamedAddrObs_so : NoUnnamedAddrObs sir_store_okP :=
  F6Examples.noUnnamedAddrObs_of_none _ (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok]; decide +kernel)

/-- A local bound to a pointer evaluates to it. -/
theorem evalTo_local {F : FTab} {x : VPos} {t : Option dtyp} {id : raw_id} {v : dvalue}
    (h : Maps.lookup id (locals x.st) = some v) : EvalTo F t (EXP_Ident (ID_Local id)) x.st v :=
  fun r _ k => VRun_atom r _ _ k _ _ h

set_option maxRecDepth 10000 in
theorem storeInRange_so : StoreInRange sir_store_okP := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -, -, h1⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  constructor
  · rintro ⟨id, t, ev, pa, anns, md, c, v, a, hc, hev, hav, hnr⟩
    rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | omega
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | skip
    · simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
      obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
      obtain ⟨dv, hdv, hpl⟩ : ∃ dv, atomVal (locals x.st) (some i32) c42 = some dv ∧ ptrLeaves dv = [] :=
        ⟨_, rfl, rfl⟩
      have hev' : EvalTo F (some i32) c42 x.st dv := fun r _ k => VRun_atom r _ _ k _ dv hdv
      rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev', hpl] at hav
      cases hav
    · simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
      obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
      obtain ⟨ax, aidx, ⟨hlx, -, hpos, hle, -⟩, -⟩ := h1 (by omega)
      rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hlx)] at hav
      simp only [ptrLeaves, List.mem_singleton] at hav
      subst hav
      have := lowBound_so
      apply hnr
      show 0 ≤ ax.toInt ∧ ax.toInt < 2 ^ 64
      push_cast at hle
      omega
  · rintro ⟨id, t, e, sz, md, c, a, hc, -, -, -⟩
    rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | omega
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)

/-- The accessed operands at each position of the block (`headAccessOps`): the `load`/`store`
address; no call, so no intrinsic operand. -/
theorem so_accessOps {x : VPos} {k : Nat} (hcode : x.top.code = soB0.blk_code.drop k) :
    ∀ o ∈ headAccessOps x, (k = 1 ∧ o = (ptrT, EXP_Ident (ID_Local xId))) ∨
      ((k = 3 ∨ k = 4) ∧ o = (ptrT, EXP_Ident (ID_Local sId))) ∨
      (k = 5 ∧ o = (ptrT, EXP_Ident (ID_Local qId))) := by
  intro o ho
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  unfold headAccessOps headAccess GlueF4.headMemIntr at ho
  rw [hcode] at ho
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [List.drop] at ho
  all_goals (subst ho; simp)

set_option maxRecDepth 10000 in
theorem noWildAccess_so : NoWildAccess sir_store_okP := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -, -, h1⟩ := reach_inv hR
  rintro ⟨o, a, ho, hev, hw⟩
  rcases so_accessOps hcode o ho with ⟨rfl, rfl⟩ | ⟨hk34, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨ax, aidx, ⟨hl, -⟩, -⟩ := h1 (by omega)
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this; cases hw
  · obtain ⟨ax, aidx, -, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, ⟨hl, -⟩, -⟩ := h3 (by omega)
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hl)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this; cases hw
  · obtain ⟨ax, aidx, -, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, -, -, -, -, -, h5⟩ := h3 (by omega)
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local (h5 (by omega)))
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this; cases hw

/-- A slot's allocation is live: its first byte is in Vellvm's map. -/
theorem slot_live {x : VPos} {id : raw_id} {t : dtyp} {al : annotation dtyp} {n : Nat} {a : Z} {aid : N}
    (hn : 0 < n) (h : Slot x id t al n a aid) : VLiveAid x.st.1 aid := by
  obtain ⟨mb, hb⟩ := h.2.2.2.2.1 0 hn
  exact ⟨_, mb, hb⟩

set_option maxRecDepth 10000 in
theorem noDanglingObs_so : NoDanglingObs sir_store_okP := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -, -, h1⟩ := reach_inv hR
  rintro ⟨o, v, c, aid, ho, hev, hp, hnl⟩
  rcases so_accessOps hcode o ho with ⟨rfl, rfl⟩ | ⟨hk34, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨ax, aidx, hS, -⟩ := h1 (by omega)
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hS.1)] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hnl (slot_live (by decide) hS)
  · obtain ⟨ax, aidx, -, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, hS, -⟩ := h3 (by omega)
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hS.1)] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hnl (slot_live (by decide) hS)
  · obtain ⟨ax, aidx, hS, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, -, -, -, -, -, h5⟩ := h3 (by omega)
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local (h5 (by omega)))] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hnl (slot_live (by decide) hS)

set_option maxRecDepth 10000 in
theorem noPtrMix_so : NoPtrMix sir_store_okP := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, -, -, h1⟩ := reach_inv hR
  apply F6Examples.not_badPtrMix_of_onePtrBytes
  rintro bs ⟨id, t, du, e, anns, md, cc, b, o, hc, hev, ho, hbs⟩
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk, hc] at hcode
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
  all_goals first
    | omega
    | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
    | skip
  · -- `k = 4`: `%q = load ptr, ptr %s`
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hcode
    obtain ⟨⟨⟨-, rfl, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
    obtain ⟨ax, aidx, -, -, -, h3⟩ := h1 (by omega)
    obtain ⟨as, aids, hS, -, -, -, h4, -⟩ := h3 (by omega)
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local hS.1)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this
    simp only [ptrOffs, List.mem_singleton] at ho
    subst ho
    have h4' := h4 (by omega)
    unfold PtrAt Equiv.Ops.memV at h4'
    unfold vmem at hbs
    have e8 : ∀ j : Nat, j < 8 → read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory
        (Z.ofInt (as.toInt + ((j : Nat) : Int))) = some (BYTE_Pointer (ax, some [aidx]) (N.ofNat j), some aids) := h4'
    have b0 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 0)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 0), some aids) := e8 0 (by decide)
    have b1 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 1)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 1), some aids) := e8 1 (by decide)
    have b2 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 2)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 2), some aids) := e8 2 (by decide)
    have b3 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 3)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 3), some aids) := e8 3 (by decide)
    have b4 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 4)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 4), some aids) := e8 4 (by decide)
    have b5 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 5)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 5), some aids) := e8 5 (by decide)
    have b6 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 6)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 6), some aids) := e8 6 (by decide)
    have b7 : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory (Z.ofInt (as.toInt + 7)) =
        some (BYTE_Pointer (ax, some [aidx]) (N.ofNat 7), some aids) := e8 7 (by decide)
    simp [List.range, List.range.loop] at hbs
    change List.mapM _ ([0, 1, 2, 3, 4, 5, 6, 7] : List Int) = some bs at hbs
    simp only [List.mapM_cons, List.mapM_nil, b0, b1, b2, b3, b4, b5, b6, b7, Option.map_some] at hbs
    simp at hbs
    subst hbs
    exact ⟨(ax, some [aidx]), rfl⟩
  · -- `k = 5`: `%v = load i32, ptr %q`
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Load.injEq] at hcode
    obtain ⟨⟨⟨-, rfl, -⟩, -⟩, -⟩ := hcode
    simp [ptrOffs] at ho

/-- Vellvm's next address at alignment `4` or `8`, under keys below a small bound, is a place
LLVM2Lean accepts for a block of at most 8 bytes. -/
theorem placeOk_next {σ : state} {B : Nat} (al : Nat) (hal : al = 4 ∨ al = 8) (hB : 1 ≤ B)
    (hBl : B < 2 ^ 40) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (size : Nat)
    (hs : size ≤ 8) : PlaceOk σ size al (nextAddr σ al) := by
  have hdvd : (al : Int) ∣ nextAddr σ al := by
    rcases hal with rfl | rfl
    · exact Equiv.Whole.RunHypF3Reach.nk_dvd4 _
    · exact Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  obtain ⟨hpos, hle⟩ := hn
  refine ⟨by omega, ⟨by omega, ?_, by rw [htop]; omega⟩, ?_, by unfold argvLow; omega, ?_⟩
  · rcases hal with rfl | rfl <;> omega
  · intro j _ hl
    have hf := Equiv.Ops.AllocaAux.next_key_fresh (Equiv.Ops.memV σ) (N.ofNat al) j
    unfold VLiveAt vmem read_byte_raw_mem at hl
    unfold nextAddr at hl
    rw [hf] at hl
    exact absurd hl (by simp)
  · intro h; rw [h] at hdvd; rcases hal with rfl | rfl <;> omega

set_option maxRecDepth 10000 in
theorem notBadPlace_so : ∀ F x, Reach6 sir_store_okP F x → ¬ BadPlace F x := by
  intro F x hR
  obtain ⟨-, -, k, hk, hcode, hK, -⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  have hlb := lowBound_so
  have hkb := keyB_le k
  have hkb1 : 13 ≤ keyB k := by rcases k with _ | _ | _ | k <;> simp [keyB]
  have hpl := fun al hal size hs => placeOk_next (σ := x.st.1) al hal (by omega) (by omega) hK size hs
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | omega
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | skip
    · simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hcode
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hcode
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
      · exact h (hpl 4 (.inl rfl) _ (by decide))
    · simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hcode
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hcode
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
      · exact h (hpl 8 (.inr rfl) _ (by decide))
  · unfold GlueF4.headMalloc at hm
    rw [hcode] at hm
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at hm

set_option maxRecDepth 100000 in
theorem notBadPlaceInit_so (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower sir_store_okP) F s0 a) : ¬ BadPlaceInit (lower sir_store_okP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_so (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok]; decide +kernel) _ soDf rfl
    (by rw [lower_sir_store_ok, so_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold soDf sir_store_okV; rfl)
    (by have := lowBound_so; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_sir_store_ok, so_facts.2.1])) F s0 a hP

/-- **AddrAdmissible** on `sir_store_ok.ll`: no global, `@main`'s address is below `lowBound`, and
both `alloca`s take Vellvm's next address, which LLVM2Lean accepts. -/
theorem addrAdmissible_so : AddrAdmissible sir_store_okP :=
  ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_so F s0 a hP, notBadPlace_so⟩

/-- Clause 7 on `sir_store_ok.ll`: the program is in F6a (no `inttoptr`) and in correspondence, so
`F6FullNoInbF6a.noInboundsWild_of_F6a_proof` applies. -/
theorem noInboundsWild_so : NoInboundsWild sir_store_okP :=
  Equiv.Whole.F6FullNoInbF6a.noInboundsWild_of_F6a_proof sir_store_okP
    Equiv.Whole.F6Corpus.sir_store_okM
    ⟨Equiv.Whole.F6Corpus.inF6_sir_store_ok, by decide +kernel⟩ Equiv.Whole.F6Corpus.corrP_sir_store_ok

/-- **N2: every clause of `RunHypF6` on `sir_store_ok.ll`**, given F4's part
`RunHypF4At` over `Reach6` (part (A)). -/
theorem runHypF6_sir_store_ok_of
    (h4 : FnF4.RunHypF4At (Equiv.Corr.lower sir_store_okP) (Reach6 sir_store_okP)) :
    RunHypF6 sir_store_okP :=
  ⟨h4, addrAdmissible_so, storeInRange_so, noWildAccess_so, noUnnamedAddrObs_so, noDanglingObs_so,
    noPtrMix_so, noInboundsWild_so⟩

end Equiv.Whole.F6RunHypInstClauses
