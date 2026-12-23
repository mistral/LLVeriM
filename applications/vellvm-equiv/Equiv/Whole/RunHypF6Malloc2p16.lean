import Equiv.Whole.Malloc2p16NewLowInst
import Equiv.Whole.RunHypTplF6AA
import Equiv.Whole.F6FullAAConverse
import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Whole.GlueF6FullRet1
import Equiv.Whole.F6Examples
import Equiv.Whole.FnF4AggI64RunHypStore

/-!
# `malloc_2p16.ll` meets `RunHypF6`

Proves `RunHypF6 m2P` (`runHypF6_m2`) for `malloc_2p16.ll`
(`%p = call ptr @malloc(i64 65536)`, `%n = icmp eq ptr %p, null`, `%z = zext i1 %n to i32`,
`ret i32 %z`), and with it `Malloc2p16NewLowInst.m2_newLow` without premise (`m2_newLow'`).

The route is `RunHypTplF6.runHypF6_of_tpl` on the program's one block (`m2L`):

* **Table** `M2`: at index 0 (the `malloc`), Vellvm's keys are below `32` and its next key at
  alignment 8 is `32`. At the entry, `build_main_args`' varargs struct is empty, so the memory is
  `HeapGapEntryKey.S0`'s (`Malloc2p16NewLowInst.m2_entry_mem`, which `entry_m2` also reads), whose
  keys are below `32` (`S0_keys`) and whose next key at alignment 8 is `32` (`S0_nk8`). The table
  says nothing at later indices, so `TplInstr` and `TplLib` hold outright; `TplJump` is vacuous
  (`ret`).
* **Heads** (`m2_heads`): the `malloc(65536)` by `headOk_mallocM`. Vellvm's address is `32`, which
  is `0 mod 16`, so `BadPlace`'s `malloc` arm asks for `PlaceOk` at `32` with LLVM2Lean's alignment
  `16` (`placeOk_M`: `32 + 65536 < argvLow`, the bytes above the next key are free); the budget holds
  since fewer than `32` bytes are live and `65536 ≤ 2^21` (`allocOk_M`); `@malloc` is an unbound
  intrinsic at every reached position (`m2_unbound`). The `icmp` and the `zext` by
  `F6FullAAConverse.headOk_op`; the empty suffix by `GlueF6FullRet1.headOk_nil`.
* **Initialisation** (`notBadPlaceInit_m2`): `NotBadPlaceInitGen.notBadPlaceInit_tpl` (no global,
  `@malloc` an intrinsic).

`m2_intrUnbound`/`m2_unbound` follow `AAIcmpNullTplF6.inw_intrUnbound`/`inw_unbound`, and
`placeOk_M` follows `AAIcmpNullTplF6.placeOk_malloc8`, at this program. No `sorry`, no
`native_decide`. Standard axioms only.
-/

namespace Equiv.Whole.RunHypF6Malloc2p16
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.RunHypTplF6
open Equiv.Whole.Malloc2p16ProgF6 Equiv.Whole.Malloc2p16NewLowInst
open Equiv.Whole.F6Mutations (pId nk8)
open Equiv.Whole.AARelocSinkF6 (ptrT)
open Equiv.Whole.F6OracleAA (badPlaceAA_imp)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The program's block -/

abbrev nId : raw_id := Name (string% "n")
abbrev zId : raw_id := Name (string% "z")
/-- `%n = icmp eq ptr %p, null`. -/
abbrev icmpI (m : List (metadata dtyp)) : VInstrT :=
  ((IId nId, INSTR_Op (OP_ICmp false icmp.Eq ptrT (EXP_Ident (ID_Local pId)) EXP_Null)), m)
/-- `%z = zext i1 %n to i32`. -/
abbrev zextI (m : List (metadata dtyp)) : VInstrT :=
  ((IId zId, INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
    (EXP_Ident (ID_Local nId)) (DTYPE_Base (DTYPE_I 32)))), m)

set_option maxRecDepth 100000 in
theorem m2_code : ∃ m1 mN mZ, m2B0.blk_code = [mallocI m1, icmpI mN, zextI mZ] :=
  ⟨_, _, _, rfl⟩

set_option maxRecDepth 100000 in
theorem m2_term : ∃ iid t op md, m2B0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩

set_option maxRecDepth 100000 in
theorem m2_nouser : ∀ i ∈ m2B0.blk_code, isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

theorem m2_globals : (lower m2P).m_globals = [] := by
  rw [lower_m2]; exact m2_facts.2.1

theorem m2_defs : (lower m2P).m_definitions = [m2Df] := by
  rw [lower_m2]; exact m2_facts.1

set_option maxRecDepth 100000 in
theorem m2_hni : ∀ d ∈ (lower m2P).m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  rw [lower_m2]; decide +kernel

set_option maxRecDepth 100000 in
theorem m2_decls : ∀ d ∈ (lower m2P).m_declarations,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_m2]; decide +kernel

set_option maxRecDepth 100000 in
theorem m2_decl_names : (lower m2P).m_declarations.map dc_name = [Name (string% "malloc")] := by
  rw [lower_m2]; decide +kernel

set_option maxRecDepth 100000 in
theorem lowBound_m2 : Equiv.Ops.MemInvInitF4.lowBound (lower m2P) < 100 := by
  rw [lower_m2]; decide +kernel

set_option maxRecDepth 100000 in
/-- `malloc_2p16.ll`'s module facts for `MemInvInitF4` (no global, `@main` and `@malloc` distinct). -/
theorem modF4_m2 : Equiv.Ops.MemInvInitF4.ModF4 (lower m2P) ArgvStrLowNewMallocExamples.mallocM where
  globals := by rw [lower_m2]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_m2]; decide +kernel
  nodup := by rw [lower_m2]; decide +kernel
  noKernel := by decide +kernel

/-- `malloc_2p16.ll`'s layout: its one block. -/
def m2L : Layout m2P where
  df := m2Df
  b0 := m2B0
  bs := [m2B0]
  defs := m2_defs
  find0 := m2_facts.2.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact m2_nouser i hi

/-! ## `@malloc` stays unbound -/

set_option maxRecDepth 100000 in
/-- `IntrUnbound` at every `VPre` state of `malloc_2p16` (as `AAIcmpNullTplF6.inw_intrUnbound`). -/
theorem m2_intrUnbound {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower m2P) s0) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower m2P) s0.2.2 := by
  obtain ⟨F', fv', s0', -, -, -, -, -, hV', -, -, -, hIU, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [m2P] [])
      (lower m2P) m2Df rfl m2_ba modF4_m2.nodup m2_hni
      (by rw [m2_globals]; decide) (by rw [m2_globals]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf modF4_m2.globals modF4_m2.ok)
      (by rw [m2_defs]; exact List.mem_singleton_self _) m2D2_name
  rw [← GlueF4.vpre_det hV' hV]
  exact hIU

theorem m2_unbound {F : FTab} {x : VPos} (hR : Reach6 m2P F x) :
    Maps.lookup (Name (string% "malloc")) (globals x.st) = none := by
  have hn : Name (string% "malloc") ∈ (lower m2P).m_declarations.map dc_name := by
    rw [m2_decl_names]; exact List.mem_singleton_self _
  obtain ⟨d, hd, hdn⟩ := List.mem_map.1 hn
  rw [← hdn]
  exact RunHypTplF6AA.unbound_of_reach6 (fun _ hV => m2_intrUnbound hV) hR hd (m2_decls d hd)

/-! ## The table -/

/-- **The table**: at the `malloc` (index 0), Vellvm's keys are below `32` and its next key at
alignment 8 is `32`. -/
def M2 (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k = 0 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) 32 ∧ (nk8 x.st).toInt = 32

theorem m2_entry : TplEntry m2L M2 := by
  intro F fv a s0 x0 he _ hP _
  have hm := m2_entry_mem he hP
  refine ⟨?_, ?_⟩
  · show Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x0.st.1) 32
    rw [hm]; exact Equiv.Whole.HeapGapEntryKey.S0_keys
  · show (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV x0.st.1) 8).toInt = 32
    rw [hm]; exact S0_nk8

theorem m2_instr : TplInstr m2L M2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.succ_ne_zero _)

theorem m2_lib : TplLib m2L M2 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.succ_ne_zero _)

theorem m2_jump : TplJump m2L M2 := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [m2B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := m2_term
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **Every reached position of `malloc_2p16.ll` satisfies the table.** -/
theorem m2_reach : ∀ F x, Reach6 m2P F x → TInv m2L M2 x :=
  reach6_tpl m2L M2 m2_entry m2_instr m2_lib m2_jump

/-! ## The heads -/

/-- Vellvm's `malloc(65536)` address `32` passes `PlaceOk` at LLVM2Lean's alignment `16`. -/
theorem placeOk_M {st : FusedS} (hN : (nk8 st).toInt = 32) :
    PlaceOk st.1 65536 mallocAlignL (nextAddr st.1 GlueF4.mallocAlign.toNat) := by
  have e : nextAddr st.1 GlueF4.mallocAlign.toNat = (nk8 st).toInt := rfl
  have e2 : mallocAlignL = 16 := rfl
  rw [e, e2]
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  refine ⟨by omega, ⟨by omega, by omega, by rw [htop]; omega⟩, ?_, by unfold argvLow; omega, by omega⟩
  intro j _ hl
  have hf := Equiv.Ops.AllocaAux.next_key_fresh (Equiv.Ops.memV st.1) 8 j
  unfold VLiveAt vmem read_byte_raw_mem at hl
  change (Vellvm.Utils.IntMaps.IM.find (Z.ofInt ((nk8 st).toInt + j)) (Equiv.Ops.memV st.1)).isSome at hl
  rw [hf] at hl
  exact absurd hl (by simp)

/-- `malloc(65536)` at address `32` with fewer than `32` live bytes is within the budget. -/
theorem allocOk_M {σ : state} (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) 32)
    (hN : nextAddr σ 8 = 32) : AllocOk (vlive σ) 65536 8 (nextAddr σ 8) := by
  have hv : vlive σ < 32 := Equiv.Ops.MemInvInitF4.vlive_lt (by omega) hK
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  omega

theorem reqM : (Z.to_N (dvalue_base_int_unsigned
    (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 65536)))).toNat = 65536 := by decide +kernel

section Heads
variable {q : mcfg dtyp} {F : FTab} {x : VPos}

theorem hlM : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) c65536 x.st dvM := by
  intro T O r _ k
  exact VRun_atom r _ _ k _ _ (atom_cM _)

theorem headMalloc_M {m : List (metadata dtyp)} {c : code dtyp} (hc : x.top.code = mallocI m :: c) :
    GlueF4.headMalloc x = some (DTYPE_Base (DTYPE_I 64), c65536) := by
  simp only [GlueF4.headMalloc, hc, isMalloc_mallocE, ite_true]

set_option maxRecDepth 10000 in
/-- **`HeadOk` at `%p = malloc(i64 65536)`** when Vellvm's keys are below `32` and its next key at
alignment 8 is `32`. -/
theorem headOk_mallocM {m : List (metadata dtyp)} {c : code dtyp} (hc : x.top.code = mallocI m :: c)
    (hU : Maps.lookup (Name (string% "malloc")) (globals x.st) = none)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) 32) (hN : (nk8 x.st).toInt = 32) :
    HeadOk q F x := by
  have hM := headMalloc_M hc
  have hP : ¬ BadPlace F x := by
    rintro (⟨id, t, anns, md, c', n, tl, al, h, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hbad⟩)
    · rw [hc] at h; cases h
    · rw [hM] at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hlM
      simp only [dvalue_to_dvalue_base] at hvb
      cases hvb
      rw [reqM] at hbad
      exact hbad (placeOk_M hN)
  have hB : ¬ GlueF4.BadBoundMalloc F x := by
    rintro ⟨t, e, v, vb, hm, hev, hvb, hnot⟩
    rw [hM] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hlM
    simp only [dvalue_to_dvalue_base] at hvb
    cases hvb
    simp only [reqM, FnF4AggI64RunHypStore.mallocAlign8] at hnot
    exact hnot (allocOk_M hK hN)
  have h := RunHypTplF6AA.HeadOkAA.ofMalloc (q := q) hc hU (fun b => hP (badPlaceAA_imp b)) hB
  exact ⟨h.bad, h.constWrite, hP, h.storeRange, h.ptrIntRange, h.wild, h.unnamed, h.dangling,
    h.ptrMix, h.inbWild, h.boundMalloc, h.putsByte, h.intrAccess, h.free⟩

set_option maxRecDepth 100000 in
/-- No global of `malloc_2p16`, and not `@main`, is `unnamed_addr`. -/
theorem m2_unnamed : ¬ BadUnnamedObs (lower m2P) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [m2_globals]; decide)
    (by rw [lower_m2]; decide +kernel) F x

end Heads

set_option maxRecDepth 100000 in
/-- **`HeadOk` at every reached position of `malloc_2p16`**, from the table. -/
theorem m2_heads {F : FTab} {x : VPos} {k : Nat} (hR : Reach6 m2P F x)
    (hk : x.top.code = m2B0.blk_code.drop k) (hI : M2 m2B0 k x) : HeadOk (lower m2P) F x := by
  obtain ⟨m1, mN, mZ, hcode⟩ := m2_code
  rw [hcode] at hk
  have hun : ¬ BadUnnamedObs (lower m2P) F x := m2_unnamed
  match k, hk, hI with
  | 0, hk, hI =>
    obtain ⟨hK, hN⟩ := hI rfl
    exact headOk_mallocM hk (m2_unbound hR) hK hN
  | 1, hk, _ => exact F6FullAAConverse.headOk_op hk rfl (fun _ _ _ h => by cases h) hun
  | 2, hk, _ => exact F6FullAAConverse.headOk_op hk rfl (fun _ _ _ h => by cases h) hun
  | k + 3, hk, _ => exact GlueF6FullRet1.headOk_nil (by rw [hk]; simp)

/-! ## The initialisation arm and the theorem -/

/-- **`hInit` of `runHypF6_of_tpl` at `m2P`** (`NotBadPlaceInitGen.notBadPlaceInit_tpl`). -/
theorem notBadPlaceInit_m2 : ∀ (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS)
    (x0 : VPos),
    TauTo (Equiv.Whole.runV m2P)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
    VMainEntry (lower m2P) F fv a s0 x0 → GlueF4.PinF4 (lower m2P) F s0 a →
    ¬ BadPlaceInit (lower m2P) s0 :=
  NotBadPlaceInitGen.notBadPlaceInit_tpl modF4_m2 m2_ba m2_hni _ m2Df rfl
    (by rw [m2_defs]; exact List.mem_singleton_self _) m2D2_name
    (by have := lowBound_m2; unfold argvLow; omega) (NotBadPlaceInitGen.globalsSized_nil m2_globals)

/-- **`malloc_2p16.ll` satisfies `RunHypF6`.** -/
theorem runHypF6_m2 : RunHypF6 m2P :=
  runHypF6_of_tpl m2L M2 m2_reach
    (fun F x b k hR hb _ hc hI => by
      have hb : b ∈ [m2B0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact m2_heads hR hc hI)
    notBadPlaceInit_m2

section assembly
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrLowNewMallocExamples (mallocM)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (ReachL)

/-- **`Malloc2p16NewLowInst.m2_newLow` without premise**: the statement-level `NewLowMallocStmt`
instance on `malloc_2p16.ll` at `oracleOf6 m2P mallocM "todo"`. -/
theorem m2_newLow' :
    ∃ fn l s1, StrCtx m2P mallocM 0 fn l s1 ∧
    ∃ e st s dc x' l', ReachL mallocM 0 (argcArgsL "todo") (oracleOf6 m2P mallocM "todo")
        (.exec (.env e) st, s) ∧
      StrLockV mallocM (oracleOf6 m2P mallocM "todo") s1.mem.blocks.size (.exec (.env e) st, s) ∧
      e.exit = none ∧ mallocM.decls[e.decl]? = some dc ∧ dc.name = "malloc" ∧
      machineT {} mallocM (oracleOf6 m2P mallocM "todo") (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      (∃ k', x'.2.mem.meta? s.mem.blocks.size = some k' ∧ 0 < k'.size) ∧
      NewLow s.mem x'.2.mem :=
  m2_newLow runHypF6_m2

end assembly

end Equiv.Whole.RunHypF6Malloc2p16
