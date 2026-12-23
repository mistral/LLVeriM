import Equiv.Whole.Malloc2p16ProgF6
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.RelocTestAA

/-!
# `malloc_2p16.ll`'s statement-level `NewLowMallocStmt` instance at `oracleOf6`

`ArgvStrLowNewMallocExamples.malloc_newLow` instantiates `newLow_machineT_malloc` at a hand-made
oracle `oP`. This file instantiates `newLowMalloc : NewLowMallocStmt` itself on
`malloc_2p16.ll` (`m2P`/`mallocM`, `Malloc2p16ProgF6`), at the oracle the
statement fixes, `oracleOf6 m2P mallocM "todo"`, in a real `StrCtx`, with `StrLockV` proved at the
reached configuration.

* **The oracle's first seven answers** (`ticks_m2`): `oracleFrom6` reads them from Vellvm's run.
  `initModule`'s five are `[24, 0, 0, argvLow, argvLow + 2^33]` (`initAns6_m2`, `addrOf_m2`: `@main`'s
  slot is at `24`, `@malloc` is an intrinsic and has address `0`, no globals, then the `argv`
  region). Vellvm's first step is `malloc(65536)` (`entry_m2`, `vstep6_mallocM`), which gives tick 5
  (`.free`, answer `0`) and tick 6 (`.place`, answer `next_key (S0, 8) = 32`: `build_main_args`'
  varargs struct is empty, so the next key after `S0` is `32`, `S0_nk8`). The placed block is
  `[32, 65568)`, with block end `65,568`.
* **`instB_m2`**: `instB` holds at `oracleOf6` (`oracle_m2`: the oracle equals `oMix` of itself,
  whose first seven answers are the table `tbl`, so the kernel evaluates the `"todo"` set-up and
  three machine steps).
* **Instance** (`m2_newLow`): from `RunHypF6 m2P` (a named hypothesis),
  `StrCtx m2P mallocM 0 fn l s1` (`strCtx_m2`), and a reached
  acting `malloc` environment frame at which `StrLockV` holds (`acc.inst`, `place.alloca`: not a
  function frame; `acc.env`: the declaration is `malloc`, not `free`/`puts`; `place.malloc`: the
  answer `32` is admissible and `32 + 65536 < argvLow`, by `placeB`). `newLowMalloc` gives `NewLow`
  across the step, which adds a block of positive size, so the conclusion is not vacuous.
* **Mutation** (`m2_not_newLow_hi`): `oHi` is `oracleOf6 m2P mallocM "todo"` with its tick-6
  answer replaced by `argvLow + 2^34`. The same acting `malloc` environment frame is reached (the
  statement says so: `e.exit = none`, declaration `malloc`), and the step adds a `65536`-byte
  block that ends above `argvLow`, so `NewLow` fails: `StrLockV.place.malloc` is load-bearing.

The taps give **all_premises = 1** on `malloc_2p16.ll` (proves nothing).

Nothing is assumed: no `axiom`, no `sorry`. `RunHypF6 m2P` is a hypothesis of `strCtx_m2` and
`m2_newLow`.
-/

set_option autoImplicit false

namespace Equiv.Whole.Malloc2p16NewLowInst
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
open Vellvm.Semantics.InterpretationStack Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.Malloc2p16ProgF6
open Equiv.Ops.MainEntryF4 (allocBind)
open Equiv.Whole.F6Mutations (mallocE pId runsTo_intrCall intr_malloc_run nk8 np8)

open Equiv.Whole.ArgvStrLowNewMallocExamples (mallocM)

abbrev dvM : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 65536))
theorem atom_cM (l : Vellvm.Semantics.Handlers.Local.local_env) :
    atomVal l (some (DTYPE_Base (DTYPE_I 64))) c65536 = some dvM := by
  with_unfolding_all rfl

abbrev bytesM : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64 65536)))

abbrev mSt (st : FusedS) : FusedS :=
  Equiv.Sim.Call.callWrite (IId pId) (DVALUE_Base (DVALUE_Pointer (nk8 st, some [np8 st])))
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np8 st } (np8 st) (nk8 st) bytesM, st.2)

theorem mallocM_step (F : FTab) (m : List (metadata dtyp)) (hm : metadata_range m = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (st : FusedS) :
    RunsTo F (denote_instr (mallocI m) va) st () (mSt st) :=
  runsTo_intrCall F (IId pId) (DTYPE_Base DTYPE_Pointer) (string% "malloc") [((DTYPE_Base (DTYPE_I 64), c65536), [])] m va
    .Intr_malloc Equiv.Ops.heap_names_intrinsic.1 (.inr (.inr (.inr (.inl rfl)))) rfl hm st [dvM]
    (by simp only [List.mapM_cons, List.mapM_nil, atom_cM]; rfl) _ _ (intr_malloc_run _ _ _ _ _ _)

theorem logAfter_mallocM (F : FTab) (m : List (metadata dtyp)) (s s' : FusedS)
    (log : N → Option LogE) (base : Z) (aid : N)
    (hx : Maps.lookup pId (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid])))) :
    GlueF4.logAfterLib F (mallocI m) s s' log
      (fun a => if a = aid then some ⟨base, Z.to_N (dvalue_base_int_unsigned
        (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 65536))), GlueF4.mallocAlign⟩ else log a) := by
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib
  simp only
  rw [ite_eq_left hM]
  exact ⟨dvM, _, _, base, aid, fun r _ k => VRun_atom r _ _ k _ _ (atom_cM _), rfl, hx,
    by simp [ptrOf, Equiv.Bridge.VPtr.aid?], rfl⟩

abbrev logM (st : FusedS) (log : N → Option LogE) : N → Option LogE :=
  fun a => if a = np8 st then some ⟨nk8 st, Z.to_N (dvalue_base_int_unsigned
        (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 65536))), GlueF4.mallocAlign⟩ else log a

theorem hp_mSt (st : FusedS) :
    Maps.lookup pId (locals (mSt st)) = some (DVALUE_Base (DVALUE_Pointer (nk8 st, some [np8 st]))) :=
  Equiv.Sim.RMLaw.lookup_add_eq _ _ _

theorem mSt_genv (st : FusedS) : (mSt st).2.2 = st.2.2 := by
  obtain ⟨a, b, c⟩ := st
  unfold mSt Equiv.Sim.Call.callWrite
  split <;> rfl

theorem lcs_mallocM (F : FTab) (fr : VFrm) (cs : List VCaller) (st : FusedS) (log : N → Option LogE)
    (m : List (metadata dtyp)) (hm : metadata_range m = none) (c : code dtyp) (hxc : fr.code = mallocI m :: c) :
    GlueF4.LibCallStep F ⟨fr, cs, st, log⟩ ⟨{ fr with code := c }, cs, mSt st, logM st log⟩ :=
  GlueF4.LibCallStep.intr fr _ _ cs st _ log _ (string% "malloc") hxc rfl
    (mallocM_step F m hm fr.va st)
    (logAfter_mallocM F m st _ log (nk8 st) (np8 st) (hp_mSt st))

theorem vstep6_mallocM (q : mcfg dtyp) (F : FTab) (fr : VFrm) (cs : List VCaller) (st : FusedS) (log : N → Option LogE)
    (m : List (metadata dtyp)) (hm : metadata_range m = none) (c : code dtyp) (hxc : fr.code = mallocI m :: c) :
    VStep6 q F ⟨fr, cs, st, log⟩ ⟨{ fr with code := c }, cs, mSt st, logM st log⟩ :=
  ⟨.inr ⟨lcs_mallocM F fr cs st log m hm c hxc, GlueF4.LibHeadOK.of_intr (n := string% "malloc") hxc rfl⟩, mSt_genv st⟩

theorem isMalloc_mallocE : GlueF4.isMallocExp mallocE = true := by decide +kernel

theorem rq6_mallocM (fr : VFrm) (cs : List VCaller) (st : FusedS) (log : N → Option LogE)
    (m : List (metadata dtyp)) (c : code dtyp) (hxc : fr.code = mallocI m :: c) :
    Rq6 ⟨fr, cs, st, log⟩ = [.base .free, .place (nextAddr st.1 GlueF4.mallocAlign.toNat).toNat] := by
  have hH : (GlueF4.headMalloc ⟨fr, cs, st, log⟩).isSome = true := by
    unfold GlueF4.headMalloc
    rw [show (⟨fr, cs, st, log⟩ : VPos).top.code = mallocI m :: c from hxc]
    simp only [isMalloc_mallocE, ite_true, Option.isSome_some]
  unfold Rq6
  rw [show (⟨fr, cs, st, log⟩ : VPos).top.code = mallocI m :: c from hxc]
  exact ite_eq_left hH

def addrOf (env : FusedS) (s : String) : Nat :=
  match Maps.lookup (Name (string.ofString s)) env.2.2 with
  | some v => match Equiv.Whole.RunHypF3.ptrOf v with
    | some (c, _) => c.toInt.toNat
    | none => 0
  | none => 0

theorem initAns6_m2 (env : FusedS) :
    Equiv.Whole.F6.initAns6 mallocM env = [addrOf env "main", addrOf env "malloc", 0, Equiv.Whole.F6.argvLow, Equiv.Whole.F6.argvLow + 2 ^ 33] := by
  have h1 : mallocM.globals.toList = [] := by decide +kernel
  have h2 : mallocM.funcs.toList.map (·.name) = ["main"] := by decide +kernel
  have h3 : mallocM.decls.toList.map (·.name) = ["malloc"] := by decide +kernel
  have h4 : mallocM.funcs.toList.map (·.addrCount) = [1] := by decide +kernel
  have h5 : ((Equiv.Whole.mainIdx mallocM).bind (mallocM.funcs[·]?)).map (·.ty) = some ⟨[.int 32, .ptr], .int 32, false⟩ := by decide +kernel
  obtain ⟨fn, hfn, hty⟩ : ∃ fn, (Equiv.Whole.mainIdx mallocM).bind (mallocM.funcs[·]?) = some fn ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
    revert h5; cases (Equiv.Whole.mainIdx mallocM).bind (mallocM.funcs[·]?) <;> simp
  obtain ⟨f0, hf0, hf0n⟩ : ∃ f0, mallocM.funcs.toList = [f0] ∧ f0.name = "main" := by
    revert h2; cases mallocM.funcs.toList with
    | nil => simp
    | cons a t => cases t <;> simp
  obtain ⟨d0, hd0, hd0n⟩ : ∃ d0, mallocM.decls.toList = [d0] ∧ d0.name = "malloc" := by
    revert h3; cases mallocM.decls.toList with
    | nil => simp
    | cons a t => cases t <;> simp
  rw [hf0] at h4
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h4
  unfold initAns6
  simp only [h1, hfn, hty, hf0, hd0, hf0n, hd0n, h4, List.map_nil, List.nil_append, List.map_cons,
    List.flatMap_cons, List.flatMap_nil, List.replicate, List.append_nil, beq_self_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append]
  rfl

theorem addrOf_m2 {s1 : FusedS} (hA : Equiv.Ops.MainEntryF4.AInv [] s1)
    (h4 : s1.1 = Equiv.Ops.MemInvVOnlyExamples.a4) :
    addrOf (Equiv.Ops.MainEntryF4.allocBind s1 (Name (string.ofString "main")) Equiv.Whole.HeapGapEntryKey.ptrT) "main" = 24 ∧
    addrOf (Equiv.Ops.MainEntryF4.allocBind s1 (Name (string.ofString "main")) Equiv.Whole.HeapGapEntryKey.ptrT) "malloc" = 0 := by
  have hm := Equiv.Whole.HeapGapEntryKey.addrMain
  unfold Equiv.Whole.HeapGapEntryKey.A1 at hm
  obtain ⟨m, r⟩ := s1
  simp only at h4; subst h4
  constructor
  · unfold addrOf Equiv.Ops.MainEntryF4.allocBind
    simp only [Equiv.Sim.RMLaw.lookup_add_eq]
    simp only [Equiv.Ops.memV] at hm
    simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some]
    rw [hm]; rfl
  · unfold addrOf Equiv.Ops.MainEntryF4.allocBind
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (by decide +kernel)]
    rw [hA.2.2.2.1 _ (by simp)]

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
theorem S0_nk8 : (next_key_with_alignment (Equiv.Ops.memV Equiv.Whole.HeapGapEntryKey.S0) 8).toInt = 32 := by
  rw [Equiv.Whole.F6Mutations.nextKey_of_top _ 8 (Z.ofInt 31) Equiv.Whole.HeapGapEntryKey.S0_find31 (by rw [Z.toInt_ofInt]; omega)]
  · rw [Z.toInt_ofInt]; decide
  · intro k hk
    obtain ⟨b, hb⟩ : ∃ b, read_byte_raw_mem (Equiv.Ops.memV Equiv.Whole.HeapGapEntryKey.S0) k = some b := by
      cases h : read_byte_raw_mem (Equiv.Ops.memV Equiv.Whole.HeapGapEntryKey.S0) k with
      | none => exact absurd h hk
      | some b => exact ⟨b, rfl⟩
    have := Equiv.Whole.HeapGapEntryKey.S0_keys k b hb
    rw [Z.toInt_ofInt]; omega

/-- **The entry memory**: `@main`'s entry state has `HeapGapEntryKey.S0`'s memory map (the varargs
struct is empty), from `VMainEntry` and `PinF4` only. `entry_m2`'s next key and
`RunHypF6Malloc2p16.m2_entry` both read it. -/
theorem m2_entry_mem {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry (lower m2P) F fv a s0 x0) (hP : GlueF4.PinF4 (lower m2P) F s0 a) :
    Equiv.Ops.memV x0.st.1 = Equiv.Ops.memV Equiv.Whole.HeapGapEntryKey.S0 := by
  obtain ⟨hV, -, -, ha⟩ := hP
  have hs0 := vpre_m2_mem hV
  obtain ⟨s1, -, -, rfl⟩ := vpre_m2 hV
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, -, hcomb, hAl, hS, rfl⟩ := hVE
  obtain ⟨hdf, -, -, hargs, -⟩ := m2_facts
  rw [lower_m2, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm ha
  have e : combine_lists_varargs (df_args m2Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret (List.zip (df_args m2Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])), []) :=
    Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by simp [mainArgs, hargs])
  rw [e] at hcomb; cases hcomb
  simp only [List.map_nil] at hAl hS
  rw [Equiv.Sim.VInstr.alloca_ok] at hAl
  cases Equiv.Ops.MemInvInitF4.ret_inj'' hAl
  rw [Equiv.Sim.VInstr.store_ok] at hS
  cases Equiv.Ops.MemInvInitF4.ret_inj'' hS
  rw [← hs0]; rfl

/-- **`malloc_2p16.ll`'s entry**: the initial answers, `@main`'s first instruction, and the next
`malloc` key `32`. -/
theorem entry_m2 {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 m2P e) :
    Equiv.Whole.F6.initAns6 mallocM e.2.2.2.1 = [24, 0, 0, Equiv.Whole.F6.argvLow, Equiv.Whole.F6.argvLow + 2 ^ 33] ∧
    ∃ m1 c, e.2.2.2.2.top.code = mallocI m1 :: c ∧ metadata_range m1 = none ∧
      nextAddr e.2.2.2.2.st.1 GlueF4.mallocAlign.toNat = 32 := by
  obtain ⟨F, fv, a, s0, x0⟩ := e
  obtain ⟨-, hVE, -, -, -, hP4⟩ := he
  simp only at hVE hP4 ⊢
  have hnk : nextAddr x0.st.1 GlueF4.mallocAlign.toNat = 32 := by
    show (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment (Equiv.Ops.memV x0.st.1) 8).toInt = 32
    rw [m2_entry_mem hVE hP4]; exact S0_nk8
  obtain ⟨hV, -, -, ha⟩ := hP4
  obtain ⟨s1, hA, h4, rfl⟩ := vpre_m2 hV
  have hm := addrOf_m2 hA h4
  refine ⟨by rw [initAns6_m2, hm.1, hm.2], ?_⟩
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb0, hcomb, hAl, hS, rfl⟩ := hVE
  obtain ⟨hdf, -, hfind, hargs, m1, c, hcode, hm1⟩ := m2_facts
  rw [lower_m2, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm ha
  rw [hfind] at hb0; cases hb0
  have e : combine_lists_varargs (df_args m2Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret (List.zip (df_args m2Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])), []) :=
    Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ (by simp [mainArgs, hargs])
  rw [e] at hcomb; cases hcomb
  simp only [List.map_nil] at hAl hS
  rw [Equiv.Sim.VInstr.alloca_ok] at hAl
  cases Equiv.Ops.MemInvInitF4.ret_inj'' hAl
  rw [Equiv.Sim.VInstr.store_ok] at hS
  cases Equiv.Ops.MemInvInitF4.ret_inj'' hS
  exact ⟨m1, c, hcode, hm1, hnk⟩

open Equiv.Whole.F6 in
/-- **The first seven internal answers of `oracleOf6`** on `malloc_2p16.ll` (given an entry). -/
theorem ticks_m2 (hE : ∃ e, Entry6 m2P e) (n : Nat) (hn : n < 7) :
    (oracleOf6 m2P mallocM "todo").int n = [24, 0, 0, argvLow, argvLow + 2 ^ 33, 0, 32].getD n 0 := by
  obtain ⟨e, he, hini, hOF⟩ := oracleFrom6_oracleOf6 inF6_m2 mallocM "todo" hE
  obtain ⟨hI, m1, c, hc, hm1, hnk⟩ := entry_m2 he
  rw [hI] at hini hOF
  obtain ⟨F, fv, a, s0, ⟨fr, cs, st, log⟩⟩ := e
  simp only at hc hnk hOF
  have hs := vstep6_mallocM (lower m2P) F fr cs st log m1 hm1 c hc
  have hR := ReadsTo6.step (S := VStep6 (lower m2P) F) (Rq := Rq6) hs (ReadsTo6.refl _)
  rw [rq6_mallocM fr cs st log m1 c hc, hnk, List.append_nil] at hR
  have h5 := hOF _ _ hR 0 (by simp)
  have h6 := hOF _ _ hR 1 (by simp)
  simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ] at h5 h6
  have h5' : (oracleOf6 m2P mallocM "todo").int 5 = 0 := h5.trans rfl
  have h6' : (oracleOf6 m2P mallocM "todo").int 6 = 32 := h6.trans rfl
  match n, hn with
  | 0, _ => exact hini 0 (by simp)
  | 1, _ => exact hini 1 (by simp)
  | 2, _ => exact hini 2 (by simp)
  | 3, _ => exact hini 3 (by simp)
  | 4, _ => exact hini 4 (by simp)
  | 5, _ => exact h5'
  | 6, _ => exact h6' 

section assembly
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.ArgvStrLowNewMallocExamples (instB instB_sound placeB)
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (RunHypF6 oracleOf6 argvLow)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (ReachL)

/-- The first seven internal answers (`ticks_m2`). -/
def tbl : List Nat := [24, 0, 0, argvLow, argvLow + 2 ^ 33, 0, 32]

/-- An oracle answering `tbl` below tick 7 and `g` from tick 7. -/
noncomputable def oMix (g : Nat → Nat) : Orc := ⟨fun n => if n < 7 then tbl.getD n 0 else g n, fun _ => 0⟩

theorem entry_m2_ex : ∃ e, Entry6 m2P e :=
  (Equiv.Whole.EntryF6Ptr.entry_of_F6p
    (Equiv.Whole.GlueF6GeneralAssembly.partsN Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry
    m2P mallocM inF6_m2 corrP_m2).1

/-- An oracle whose internal answers are `t`'s below tick 7 and `g`'s from tick 7, and whose
environment answers are `0`, is `⟨fun n => if n < 7 then t.getD n 0 else g n, fun _ => 0⟩`
(`oracle_m2` and `oHi_eq`). -/
theorem orc_eq_tbl {O : Orc} {t : List Nat} {g : Nat → Nat} (hi : ∀ n, n < 7 → O.int n = t.getD n 0)
    (hg : ∀ n, 7 ≤ n → O.int n = g n) (henv : ∀ n, O.env n = 0) :
    O = ⟨fun n => if n < 7 then t.getD n 0 else g n, fun _ => 0⟩ := by
  obtain ⟨oi, oe⟩ := O
  congr 1
  · funext n
    split
    · rename_i h; exact hi n h
    · rename_i h; exact hg n (by omega)
  · funext n; exact henv n

theorem oracle_m2 : oracleOf6 m2P mallocM "todo" = oMix (oracleOf6 m2P mallocM "todo").int :=
  orc_eq_tbl (ticks_m2 entry_m2_ex) (fun _ _ => rfl)
    (Equiv.Whole.F6.oracleOf6_entry mallocM "todo" entry_m2_ex).choose_spec.2.2

set_option maxRecDepth 100000 in
theorem instB_mix : instB (oMix (oracleOf6 m2P mallocM "todo").int) (· ≤ argvLow) true = true := by
  decide +kernel

theorem instB_m2 : instB (oracleOf6 m2P mallocM "todo") (· ≤ argvLow) true = true := by
  have h := instB_mix
  rwa [← oracle_m2] at h

theorem mainIdx_m2 : Equiv.Whole.mainIdx mallocM = some 0 := by decide +kernel

theorem fn_m2 : ∃ fn, mallocM.funcs[0]? = some fn ∧
    fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by
  have h : (mallocM.funcs[0]?.map (·.ty)) = some ⟨[.int 32, .ptr], .int 32, false⟩ := by
    decide +kernel
  revert h
  cases mallocM.funcs[0]? with
  | none => intro h; cases h
  | some fn => intro h; exact ⟨fn, rfl, Option.some.inj h⟩

theorem init_m2_any (o : Orc) :
    ∃ s1, (letI : Who := Who.main; (IR.initModule mallocM : M Unit)).run o St.init =
      .ret [] (.ok (), s1) :=
  have hg : mallocM.globals.toList = [] := by decide +kernel
  Equiv.Ops.InitModuleNoOom.initModule_ret (by decide +kernel) (by simp [hg]) (by simp [hg])
    (by simp [hg]) (by decide +kernel) o

theorem strCtx_m2 (hrun : RunHypF6 m2P) : ∃ fn l s1, StrCtx m2P mallocM 0 fn l s1 := by
  obtain ⟨fn, hf, hty⟩ := fn_m2
  obtain ⟨s1, hi⟩ := init_m2_any (oracleOf6 m2P mallocM "todo")
  exact ⟨fn, [], s1, inF6_m2, corrP_m2, hrun, mainIdx_m2, hf, hty, hi⟩

/-- **Instance of `NewLowMallocStmt`** on `malloc_2p16.ll` at `oracleOf6 m2P mallocM "todo"`, given
`RunHypF6 m2P`: a real `StrCtx`, a reached acting `malloc` frame at which `StrLockV` holds, and
`NewLow` across its step (from `newLowMalloc`), which adds a block of positive size. -/
theorem m2_newLow (hrun : RunHypF6 m2P) :
    ∃ fn l s1, StrCtx m2P mallocM 0 fn l s1 ∧
    ∃ e st s dc x' l', ReachL mallocM 0 (argcArgsL "todo") (oracleOf6 m2P mallocM "todo")
        (.exec (.env e) st, s) ∧
      StrLockV mallocM (oracleOf6 m2P mallocM "todo") s1.mem.blocks.size (.exec (.env e) st, s) ∧
      e.exit = none ∧ mallocM.decls[e.decl]? = some dc ∧ dc.name = "malloc" ∧
      machineT {} mallocM (oracleOf6 m2P mallocM "todo") (.exec (.env e) st, s) = .ret l' (.inl x') ∧
      (∃ k', x'.2.mem.meta? s.mem.blocks.size = some k' ∧ 0 < k'.size) ∧
      NewLow s.mem x'.2.mem := by
  obtain ⟨fn, l, s1, hc⟩ := strCtx_m2 hrun
  obtain ⟨e, st, s, dc, x', l', hR, hex, -, hd, hn, -, -, hpl, hm, k', hk, hpos, -⟩ :=
    instB_sound instB_m2
  have hV : StrLockV mallocM (oracleOf6 m2P mallocM "todo") s1.mem.blocks.size
      (.exec (.env e) st, s) := by
    refine ⟨⟨fun fr st' i h _ => ?_, fun e' st' dc' h _ hd' hfp => ?_⟩,
      ⟨fun fr st' _ _ _ _ _ h => ?_, fun e' st' dc' kb h _ _ hd' _ hk' _ _ => ?_⟩⟩
    · cases h
    · simp only at h
      cases h
      rw [hd] at hd'; cases hd'
      rw [hn] at hfp; simp at hfp
    · cases h
    · cases h
      have := hpl rfl _ hk'
      simp only [placeB, decide_eq_true_eq] at this
      exact this
  exact ⟨fn, l, s1, hc, e, st, s, dc, x', l', hR, hV, hex, hd, hn, hm, ⟨k', hk, hpos⟩,
    newLowMalloc _ _ _ _ _ _ hc _ _ _ e st dc hR hV rfl hex hd hn hm⟩


/-- `tbl` with the tick-6 placement answer `argvLow + 2^34`. -/
def tblHi : List Nat := [24, 0, 0, argvLow, argvLow + 2 ^ 33, 0, argvLow + 2 ^ 34]

noncomputable def oMixHi (g : Nat → Nat) : Orc :=
  ⟨fun n => if n < 7 then tblHi.getD n 0 else g n, fun _ => 0⟩

/-- `oracleOf6 m2P mallocM "todo"` with its tick-6 answer replaced by `argvLow + 2^34`. -/
noncomputable def oHi : Orc :=
  ⟨fun n => if n = 6 then argvLow + 2 ^ 34 else (oracleOf6 m2P mallocM "todo").int n,
    (oracleOf6 m2P mallocM "todo").env⟩

theorem oHi_eq : oHi = oMixHi (oracleOf6 m2P mallocM "todo").int := by
  have hi := ticks_m2 entry_m2_ex
  refine orc_eq_tbl (fun n hn => ?_) (fun n hn => ?_)
    (Equiv.Whole.F6.oracleOf6_entry mallocM "todo" entry_m2_ex).choose_spec.2.2
  · show (if n = 6 then argvLow + 2 ^ 34 else (oracleOf6 m2P mallocM "todo").int n) = tblHi.getD n 0
    split
    · rename_i h6; subst h6; rfl
    · rename_i h6; rw [hi n hn]
      match n, hn, h6 with
      | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => rfl
      | 6, _, h6 => exact absurd rfl h6
      | _ + 7, hn, _ => omega
  · show (if n = 6 then argvLow + 2 ^ 34 else (oracleOf6 m2P mallocM "todo").int n) = _
    split
    · omega
    · rfl

set_option maxRecDepth 100000 in
theorem instB_mixHi : instB (oMixHi (oracleOf6 m2P mallocM "todo").int) (argvLow < ·) false = true := by
  decide +kernel

/-- **Mutation**: with the tick-6 answer `argvLow + 2^34`, the step from the reached acting `malloc`
environment frame (the frame `m2_newLow` is about: `e.exit = none`, declaration `malloc`) adds a
block ending above `argvLow`: `NewLow` fails. -/
theorem m2_not_newLow_hi : ∃ e st s dc x' l', ReachL mallocM 0 (argcArgsL "todo") oHi
      (.exec (.env e) st, s) ∧
    e.exit = none ∧ mallocM.decls[e.decl]? = some dc ∧ dc.name = "malloc" ∧
    machineT {} mallocM oHi (.exec (.env e) st, s) = .ret l' (.inl x') ∧
    ¬ NewLow s.mem x'.2.mem := by
  have h := instB_mixHi
  rw [← oHi_eq] at h
  obtain ⟨e, st, s, dc, x', l', hR, hex, -, hd, hn, -, -, -, hm, k', hk, hpos, hhi⟩ := instB_sound h
  refine ⟨e, st, s, dc, x', l', hR, hex, hd, hn, hm, fun hN => ?_⟩
  have := hN _ k' (Nat.le_refl _) hk hpos
  simp only [decide_eq_true_eq] at hhi
  omega

end assembly

end Equiv.Whole.Malloc2p16NewLowInst
