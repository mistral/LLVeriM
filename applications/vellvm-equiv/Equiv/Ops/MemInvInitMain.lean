import Equiv.Ops.MemInvInitL
import Equiv.Ops.PtrRun
import Equiv.Ops.MemInvLateExamples
import Equiv.Ops.LiveBound
import Equiv.Ops.EntryBound
import Equiv.Ops.MemF3
import Equiv.Ops.MainEntryF4Main
import Equiv.Sim.LCfg

/-!
# `MemInv` at `@main`'s entry for F3 modules (`memInv_init`)

F3 modules have definitions only (no globals, no declarations, no kernels). At `@main`'s call the
two sides have allocated:

* **Vellvm** (`interpreter ["todo"]`, from `initial_state`): `build_main_args ["todo"]` (`argv`'s
  `[1 x ptr]`, id 1 at 8; the string `"todo\0"`, id 2 at 16; the two stores), then one
  pointer-sized slot per definition (`allocate_declaration`), all in its globals' frame.
* **LLVM2Lean** (`St.init`): `initModule`'s code blocks (`allocFunc`, size 0, one per function),
  then, for `i32 @main(i32, ptr)` only, `argvSetup`'s string and 16-byte array
  (`Sim/LCfg.argvSetupL`, `Interp.lean:504`).

F3 has no function-pointer values (no pointer to a definition is ever related), so every Vellvm
allocation starts Vellvm-only (`VOnly`, `MemInv.alloca_vonly_global`, `MemInv.store_vonly`) and
LLVM2Lean's code blocks stay unmapped (`MemInv.alloc_func_unmapped`). For the argc shape, `argv`
and its string are then **paired late** (`MemInv.pair_late`) with `argvSetup`'s two blocks: `argv`
is mapped, not Vellvm-only (case (1)), under H13 (the file is `"todo"`). LLVM2Lean's array is 16
bytes against Vellvm's 8, and its string block is the file name's length plus one: `μ.size` is below
the block's size there.

* `VEntryF3 μ σ`: Vellvm's entry memory facts (`MemInv` against `Mem.empty`, no id mapped, one
  frame, ids 1 and 2 Vellvm-only with `build_main_args`' bytes).
* `interpreter_main_entry_F3`: `VMainF1.interpreter_main_entry_F1` plus `VEntryF3` at its `s0`,
  `argv = (8, some [1])` and `s0`'s provenance `2 + |definitions|` (`build_main_args`' two ids, one
  per definition's slot; F3 has no globals or declarations, so every slot is counted). With
  `VEntryF3.bound` (`EntryBound`: keys `< 16 · prov`, live bytes `≤ 8 · prov`) this bounds Vellvm's
  entry memory by the module's size (`RunHypF3`'s `∀`-`Reach` controls).
* `initModule_memInv` / `argvSetupL_memInv`: the LLVM2Lean side as `QT` triples.
* **`memInv_init_main0`** (`i32 @main()`): for every oracle `o` and every run of `initModule` from
  `St.init` to `s1`, `∃ μ0, MemInv μ0 σ s1.mem ∧ SizeBound μ0 s1.mem ∧ NoCopy s1.mem ∧
  PtrFragCanon μ0 σ s1.mem ∧ VAddrBound μ0 σ s1.mem ∧ NoStack s1.mem` (the last three for the F3
  step's memory invariant, `MemF3`; `VAddrBound` is a local copy of `InstrF3.VAddrBound`;
  `NoStack`, no stack block before `@main`'s frame, gives `MemF3.nofrag` by `NoStack.nofrag`).
* **`memInv_init_argc`** (`i32 @main(i32, ptr)`, file `"todo"`): for every run of `mainSetupL` to
  the call of `f` with `[i32 1, ptr pl]`, the same plus `PtrRel μ0.ι (8, some [1]) (.val pl)`.
  `PtrFragCanon`: the only Vellvm pointer bytes in mapped ids are `argv`'s, all of the string's
  pointer (`a4_ptr`). `VAddrBound`: the two mapped blocks are at 16 (5 bytes) and 8 (16 bytes).
* **`memInv_init_main0_pushed`** (`i32 @main()`, the form of `GlueF3.e1_main0_F3`'s lock): the
  same after Vellvm's `@main` push, varargs `alloca` and store (`σ2`) against `s1.mem.pushFrame`,
  through `main_varargs_F3` (`MemInv.push_vonly` with `SizeBound`, `PtrFragCanon`, `VAddrBound`
  carried; the varargs id is Vellvm-only, so it adds no fragment and no mapped block).
  `runMemE_of_memM_interp` turns the glue's `memM_interp … = Ret …` runs into `runMemE` runs.

Notes:
* `μ0` is existential, and the late pairing does not extend the map (`MemMap.Le` keeps
  Vellvm-only ids unmapped): no later step compares `μ0` with an earlier map.
* The results hold for every oracle, so for every `chooseInt` result.
* Loads through a definition's slot are out of scope (F3 has none; F4's function pointers,
  D-0041). Name-wise pairing of globals with LLVM2Lean's is F4's.
-/

namespace Equiv.Ops.MemInvInitMain

open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV read_byte_raw_mem
  Memory_stack_memory state_memory_stack Memory_stack_frame_stack)
open LLVM2Lean.IR (Mem Byte)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `build_main_args ["todo"]`'s bytes: `σ`'s bytes of ids 1 (`argv`) and 2 (the string) are
those of `MemInvVOnlyExamples.a4`, the state after `build_main_args` from `initial_state`. -/
def ArgsBytes (σ : VState) : Prop :=
  ∀ a mb (aid : N), (aid = N.ofNat 1 ∨ aid = N.ofNat 2) →
    (read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) a = some (mb, some aid) ↔
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack MemInvVOnlyExamples.a4)) a =
        some (mb, some aid))

/-- **No initialiser padding in the map** (`μ.pad`, `MemMap.PadOf`): F3 has no globals, so no
block has padding. It gives `InstrF3.MemF3.padG` vacuously (`NoPad.padG`). The map's `pad` is
fixed by every later step (`MemMap.Le.pad`, `MemMap.extend`, `MemMap.addVo`).

**F3 only.** At F4, globals with padded initialisers set `μ.pad`, so F4's entry
(`MemInvInitF4.memInv_init_F4_*`) concludes `PadG` instead and must not take `NoPad` (nor copy
`VEntryF3.nopad`). -/
def NoPad (μ : MemMap) : Prop := ∀ b o, μ.pad b o = false

theorem NoPad.padG {μ : MemMap} (h : NoPad μ) (m : Mem) :
    ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack := by
  intro b o hp; rw [h b o] at hp; cases hp

theorem NoPad.le {μ μ' : MemMap} (h : NoPad μ) (hle : μ.Le μ') : NoPad μ' := by
  intro b o; rw [hle.pad]; exact h b o

/-- **Vellvm's entry memory facts for F3** (module docstring). -/
structure VEntryF3 (μ : MemMap) (σ : VState) : Prop where
  inv : MemInv μ σ Mem.empty
  unmapped : ∀ aid, μ.ι.blockOf aid = none
  single : ∃ g, Memory_stack_frame_stack (state_memory_stack σ) = .Singleton g
  vo1 : VOnly μ.ι μ.vo (N.ofNat 1)
  vo2 : VOnly μ.ι μ.vo (N.ofNat 2)
  args : ArgsBytes σ
  /-- No Vellvm byte at address `0` (allocations start at `next_key_with_alignment ≥ 1`). -/
  zero : read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) (Z.ofInt 0) = none
  /-- Keys below `16 · prov`, live bytes at most `8 · prov` (`EntryBound`, for `RunHypF3`'s
  `∀`-`Reach` controls). -/
  bound : EntryBound.EntryBound σ
  /-- No initialiser padding (`NoPad`): F3 has no globals. -/
  nopad : NoPad μ


/-! ## `build_main_args`' bytes (kernel facts on `a4`, carried over by `ArgsBytes`) -/

section Args
open Vellvm.Semantics.MemoryBytes (memory_byte)
open MemInvVOnlyExamples MemInvLateExamples

/-- A Vellvm byte that is the `i`-th byte of the pointer `(a, pr)` (decidable by comparing the
integer images). -/
def ptrByte? (a : Z) (pr : Option (List N)) (i : N) : memory_byte → Bool
  | .BYTE_Pointer (a', pr') j => decide (a'.toInt = a.toInt) &&
      decide (pr'.map (·.map N.toNat) = pr.map (·.map N.toNat)) && decide (j.toNat = i.toNat)
  | _ => false

theorem ptrByte?_eq {a : Z} {pr : Option (List N)} {i : N} {mb : memory_byte}
    (h : ptrByte? a pr i mb = true) : mb = .BYTE_Pointer (a, pr) i := by
  unfold ptrByte? at h; split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e1 := Equiv.Bridge.Num.Z_toInt_inj h1; have e3 := Equiv.Bridge.Num.N_toNat_inj h3
    have hi : Function.Injective (List.map N.toNat) := fun x y hxy => by
      induction x generalizing y with
      | nil => cases y <;> simp_all
      | cons a x ih =>
        cases y with
        | nil => simp at hxy
        | cons b y =>
          simp only [List.map_cons, List.cons.injEq] at hxy
          rw [Equiv.Bridge.Num.N_toNat_inj hxy.1, ih _ hxy.2]
    have e2 : _ = pr := Option.map_injective hi h2
    subst e1 e2 e3; rfl
  · cases h

/-- `argv`'s eight bytes in `a4` are those of the string's pointer `(16, some [2])`. -/
theorem a4_arg : (List.range 8).all (fun o =>
      match read_byte_raw_mem (Memory_stack_memory (state_memory_stack a4)) (Z.ofInt ((Z.ofInt 8).toInt + o)) with
      | some (mb, _) => ptrByte? (Z.ofInt 16) (some [N.ofNat 2]) (N.ofNat o) mb
      | none => true) = true := by decide +kernel

/-- The string's five bytes in `a4` are `\"todo\\0\"`'s, `argvSetup`'s bytes for the file `\"todo\"`. -/
theorem a4_str : (List.range 5).all (fun o =>
      match read_byte_raw_mem (Memory_stack_memory (state_memory_stack a4)) (Z.ofInt ((Z.ofInt 16).toInt + o)) with
      | some (mb, _) => byteRel? PtrMap.empty mb ((strBytes "todo").getD o Byte.poison)
      | none => true) = true := by decide +kernel

abbrev rdA4 (a : Z) := read_byte_raw_mem (Memory_stack_memory (state_memory_stack a4)) a

theorem a4_own2 : ∀ a mb, rdA4 a = some (mb, some (N.ofNat 2)) →
    (Z.ofInt 16).toInt ≤ a.toInt ∧ (a.toInt - (Z.ofInt 16).toInt).toNat < 5 :=
  hown_of (by decide +kernel)
theorem a4_full2 : ∀ o < 5, ∃ mb, rdA4 (Z.ofInt ((Z.ofInt 16).toInt + (o : Nat))) = some (mb, some (N.ofNat 2)) :=
  hfull_of (s := a4) (aid := N.ofNat 2) (base := Z.ofInt 16) (n := 5) (by decide +kernel)
theorem a4_own1 : ∀ a mb, rdA4 a = some (mb, some (N.ofNat 1)) →
    (Z.ofInt 8).toInt ≤ a.toInt ∧ (a.toInt - (Z.ofInt 8).toInt).toNat < 8 :=
  hown_of (by decide +kernel)
theorem a4_full1 : ∀ o < 8, ∃ mb, rdA4 (Z.ofInt ((Z.ofInt 8).toInt + (o : Nat))) = some (mb, some (N.ofNat 1)) :=
  hfull_of (s := a4) (aid := N.ofNat 1) (base := Z.ofInt 8) (n := 8) (by decide +kernel)

theorem len_todo : "todo".toUTF8.toList.length = 4 := by decide +kernel

/-- Every pointer byte of `a4` is a byte of the string's pointer `(16, some [2])` (`argv`'s eight
bytes; the string's bytes are not pointer bytes). -/
theorem a4_ptrs : (Vellvm.Utils.IntMaps.IM.elements
      (Memory_stack_memory (state_memory_stack a4))).all (fun x => match x.2.1 with
      | .BYTE_Pointer _ j => ptrByte? (Z.ofInt 16) (some [N.ofNat 2]) j x.2.1
      | _ => true) = true := by decide +kernel

theorem a4_ptr {a : Z} {p i} {aid : Option N} (h : rdA4 a = some (.BYTE_Pointer p i, aid)) :
    p = (Z.ofInt 16, some [N.ofNat 2]) := by
  have := List.all_eq_true.1 a4_ptrs _ (IM_mem_elements h)
  simp only at this
  cases ptrByte?_eq this; rfl

theorem a4_zero : rdA4 (Z.ofInt 0) = none := by decide +kernel

end Args

/-! ## Vellvm: the F1 entry with the memory facts -/

section V
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Denotation Vellvm.Semantics.Interfaces.Pointer Equiv.Sim Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Handlers.Global
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VMainF1

/-- **`VEntryF3` after `build_main_args [\"todo\"]`** (`a4`): `MemMap.empty` with ids 1 and 2
Vellvm-only (`MemInvVOnlyExamples.main_args_inv`'s chain). -/
theorem entryF3_a4 : ∃ μ, VEntryF3 μ MemInvVOnlyExamples.a4 := by
  open MemInvVOnlyExamples MemInvLateExamples in
  have h0 := memInv_empty (fun _ _ => false)
  obtain ⟨ad1, id1, e1, -, h1, -⟩ := h0.alloca_vonly_global Equiv.Ops.ptrT (N.ofNat 1) none
    (by decide +kernel) rfl avRun
  obtain ⟨g1, hg1⟩ := a1_singleton
  obtain ⟨ad2, id2, e2, -, h2, hv2⟩ := h1.alloca_vonly_global i8T (N.ofNat 5) none
    (by decide +kernel) hg1 svRun
  have hav : ptrOf av = some (Z.ofInt 8, some [N.ofNat 1]) := by decide +kernel
  have hsv : ptrOf sv = some (Z.ofInt 16, some [N.ofNat 2]) := by decide +kernel
  rw [e1] at hav; rw [e2] at hsv
  simp only [ptrOf, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hav hsv
  obtain ⟨-, rfl⟩ := hav; obtain ⟨-, rfl⟩ := hsv
  have hv1 : VOnly ((MemMap.empty.addVo (N.ofNat 1)).addVo (N.ofNat 2)).ι
      ((MemMap.empty.addVo (N.ofNat 1)).addVo (N.ofNat 2)).vo (N.ofNat 1) :=
    ⟨by simp [MemMap.addVo], rfl⟩
  have h3 := h2.store_vonly strT ad2 hv2 todoV (by rw [← e2]; exact s3Run)
  have h4 := h3.store_vonly argvT ad1 hv1 _ (by rw [← e1]; exact s4Run)
  exact ⟨_, h4, fun _ => rfl, singleton_of (by decide +kernel), hv1, hv2, fun _ _ _ _ => Iff.rfl,
    a4_zero, EntryBound.entryBound_a4, fun _ _ => rfl⟩

/-- **A definition's slot keeps `VEntryF3`** (`allocate_declaration`'s `alloca ptr` in the globals'
frame, `VMainF1.decl_loop`'s step): the fresh id joins `vo` (`MemInv.alloca_vonly_global`), and
`argv`'s and the string's bytes are untouched (fresh addresses, fresh id). -/
theorem VEntryF3.slot {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) :
    ∃ μ', VEntryF3 μ' (VState.allocStack
      ⟨σ.state_memory_stack, Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance⟩
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance)
      (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment σ.state_memory_stack.Memory_stack_memory
        (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment)
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
        (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes ptrT)))) := by
  obtain ⟨g, hg⟩ := hV.single
  have hr := AllocaAux.alloca_run ptrT (N.ofNat 1) none σ (by decide +kernel)
  obtain ⟨addr', aid', -, hle, hinv, -⟩ := hV.inv.alloca_vonly_global ptrT (N.ofNat 1) none
    (by decide +kernel) hg hr
  have hgt := next_provenance_toNat_gt σ.state_provenance
  have h1 := hV.inv.prov.2 _ hV.vo1.1
  have h2 := hV.inv.prov.2 _ hV.vo2.1
  refine ⟨_, hinv, hV.unmapped, ?_, hle.vo _ hV.vo1, hle.vo _ hV.vo2, ?_, ?_, hV.bound.slot,
    hV.nopad.le hle⟩
  · exact ⟨_, allocStack_frames_singleton _ _ _ _ hg⟩
  · intro a mb aid haid
    refine Iff.trans ?_ (hV.args a mb aid haid)
    have hne : aid ≠ Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance := by
      rintro rfl
      rcases haid with e | e <;> rw [e] at hgt
      · exact absurd h1 (by simp only [show (N.ofNat 1).toNat = 1 from rfl] at hgt ⊢; omega)
      · exact absurd h2 (by simp only [show (N.ofNat 2).toNat = 2 from rfl] at hgt ⊢; omega)
    by_cases hin : ∃ j : Nat, j < (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
        (Vellvm.Semantics.Implementations.Memory.generate_poison_bytes ptrT))).length ∧
        a = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          σ.state_memory_stack.Memory_stack_memory
          (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in _ _ _ _ j hj]
      have hfr := AllocaAux.next_key_fresh σ.state_memory_stack.Memory_stack_memory
        (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment j
      constructor
      · intro h; cases h; exact absurd rfl hne
      · intro h; exact absurd (hfr.symm.trans h) (by simp)
    · rw [read_allocStack_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)]
  · rw [read_allocStack_out]
    · exact hV.zero
    · intro j _ e
      have hpos := (Equiv.Ops.next_key_fresh σ.state_memory_stack.Memory_stack_memory
        (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment).1
      have := congrArg Z.toInt e
      simp only [Z.toInt_ofInt] at this
      omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`@main`'s entry for F3, with memory** (`VMainF1.interpreter_main_entry_F1`'s conclusions,
plus `VEntryF3` at the entry state `s0` and `argv = (8, some [1])`). The extra facts follow
`build_main_args` (`MemInvVOnlyExamples.main_args_inv`) and the declaration loop
(`MemInv.alloca_vonly_global` per definition's slot). -/
theorem interpreter_main_entry_F3 (prog : ll_toplevel_entities) (q : mcfg dtyp)
  (ds : List (definition dtyp (cfg dtyp))) (df : definition dtyp (cfg dtyp))
  (hq : Vellvm.Syntax.TypToDtyp.convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hg : q.m_globals = []) (hd : q.m_declarations = []) (hdefs : q.m_definitions = ds)
  (hba : mcfg_block_addresses q = [])
  (hni : ∀ d ∈ ds, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
  (hnd : (ds.map fun d => dc_name (df_prototype d)).Nodup) (hmain : df ∈ ds)
  (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
  ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (p : ptr) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs p)) s0)
       mainK)
   ∧ lookup_defn fv F = some (denote_function df)
   ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ p = (Z.ofInt 8, some [N.ofNat 1])
   ∧ Vellvm.Utils.IntMaps.lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ ds, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d))
   ∧ (∃ μ, VEntryF3 μ s0.1)
   ∧ s0.1.state_provenance.toNat = 2 + ds.length := by
  generalize hX : interpreter [string.ofString "todo"] prog = X
  vstepE [hq, hg, hd, hdefs, hba, allocate_arg, i8_array_of_string, i8] at hX
  erw [interp_mcfg_fold] at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  generalize ha : ((_ :: _) : List (dtyp × dvalue)) = a at hX
  have hfs : ∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0 := by subst hs; exact ⟨_, rfl⟩
  have hls : s0.2.1.2 = [] := by subst hs; rfl
  have hpa : a = mainArgs (Z.ofInt 8, some [N.ofNat 1]) := by subst ha; with_unfolding_all rfl
  have h40 : s0.1 = MemInvVOnlyExamples.a4 := by subst hs; with_unfolding_all rfl
  clear hs ha
  have hX' : TauTo X (ITree.bind (interp_mcfg (Vellvm.Utils.ListUtil.loop_monad allocate_declaration (List.map df_prototype ds)) s0)
     (fun sx => interp_mcfg (bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a)) sx.1)) := by
    subst hX
    iterate 8 apply TauTo.tau
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext sx
    unfold interp_mcfg interp_intrinsics mainTail
    congr 2
    apply congrArg
    funext defns
    congr 1
    funext addr
    congr 1
    funext rv
    cases rv <;> rfl
  clear hX
  rw [fold_bind _ (fun _ => bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a))] at hX'
  have hni' : ∀ d ∈ ds.map df_prototype, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = false := by
    intro d hd'; obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd'; exact hni d0 h0
  have hnd' : ((ds.map df_prototype).map dc_name).Nodup := by rw [List.map_map]; exact hnd
  have hp0 : s0.1.state_provenance.toNat = 2 := by rw [h40]; decide +kernel
  obtain ⟨s', h1, hP, ⟨f1, hf1⟩, h2, -, -, h5, h6, hcnt⟩ := decl_loop (R := dvalue) _ (fun _ => bindH (Vellvm.Utils.ListUtil.map_monad address_one_function ds) (mainTail a)) s0 hfs hni' hnd'
    (fun σ => ∃ μ, VEntryF3 μ σ) (by rw [h40]; exact entryF3_a4)
    (fun σ ⟨μ, hV⟩ _ => hV.slot)
  have haddr : ∀ d ∈ ds, ∃ x, AddrOf s'.2.2 (dc_name (df_prototype d)) x ∧ 0 < x.toInt :=
    fun d hd' => by obtain ⟨x, hx, hp, -⟩ := h5 _ (List.mem_map_of_mem hd'); exact ⟨x, hx, hp⟩
  have hlk : ∀ d ∈ ds, Maps.lookup (dc_name (df_prototype d)) s'.2.2 =
      some (DVALUE_Base (DVALUE_Pointer (addrF s'.2.2 d))) ∧ 0 < (addrF s'.2.2 d).1.toInt := by
    intro d hd'; obtain ⟨x, hx, hp⟩ := haddr d hd'
    obtain ⟨e1, e2⟩ := addrF_of hx; exact ⟨e1, e2 ▸ hp⟩
  have h3 := addr_loop ds (mainTail a) s' (addrF s'.2.2) (fun d hd' => (hlk d hd').1)
  let defns := ds.map fun d => (ptr_to_int (addrF s'.2.2 d), denote_function d)
  have hF : ∀ d ∈ ds, Vellvm.Utils.IntMaps.lookup (ptr_to_int (addrF s'.2.2 d)) (IP.of_list defns) = some (denote_function d) := by
    intro d hd'
    refine find_of_list_some ds (fun d => ptr_to_int (addrF s'.2.2 d)) denote_function _ _ ⟨d, hd', rfl⟩ ?_
    intro d2 hd2 he
    obtain ⟨x1, hx1, -⟩ := haddr d hd'
    obtain ⟨x2, hx2, -⟩ := haddr d2 hd2
    have e1 := (addrF_of hx1).2; have e2 := (addrF_of hx2).2
    have := h6 _ (List.mem_map_of_mem hd2) _ (List.mem_map_of_mem hd') x2 x1 hx2 hx1
      (by rw [← e1, ← e2]; exact he)
    rw [mem_eq_of_nodup_map _ ds hnd d2 hd2 d hd' this]
  have hnull : Vellvm.Utils.IntMaps.lookup (ptr_to_int null) (IP.of_list defns) = none := by
    refine find_of_list_none ds (fun d => ptr_to_int (addrF s'.2.2 d)) denote_function _ ?_
    intro d hd' he
    have := (hlk d hd').2
    have h0 : (ptr_to_int null).toInt = 0 := rfl
    have h1 : (ptr_to_int (addrF s'.2.2 d)).toInt = (addrF s'.2.2 d).1.toInt := rfl
    omega
  obtain ⟨hm1, hm2⟩ := hlk df hmain
  rw [hn] at hm1
  rw [main_str] at hm1
  subst hpa
  refine ⟨IP.of_list defns, DVALUE_Base (DVALUE_Pointer (addrF s'.2.2 df)), _, s', ?_, ?_, ?_, ⟨f1, hf1⟩, by rw [h2]; exact hls, rfl, hnull, ?_, hP, by rw [hcnt, hp0, List.length_map]⟩
  · refine hX'.trans (h1.trans (h3.trans ?_))
    unfold mainTail
    rw [top_greadVis _ _ _ _ hm1]
    refine .tau (.tau ?_)
    rw [← fold_bind]
    refine tauTo_bind_k _ _ _ _ rfl ?_
    funext p
    rcases p with ⟨s, e | v⟩
    · show _ = interp_mcfg (raiseLLVM e) s
      rfl
    · show _ = interp_mcfg (pure v) s
      rfl
  · exact hF df hmain
  · refine check_callee_ptr _ ?_
    rw [Equiv.Bridge.Num.Z_eqb_toInt]
    have h0 : (ptr_to_int null).toInt = 0 := rfl
    have h1 : (ptr_to_int (addrF s'.2.2 df)).toInt = (addrF s'.2.2 df).1.toInt := rfl
    rw [h0]
    have : (ptr_to_int (addrF s'.2.2 df)).toInt ≠ 0 := by omega
    simpa using this
  · intro d hd'
    exact ⟨_, (hlk d hd').1, hF d hd'⟩

end V

/-! ## LLVM2Lean: `initModule` and `argvSetup` -/

section L
variable [Who]

omit [Who] in
/-- A block that is not a copy keeps `NoCopy`. -/
theorem NoCopy.alloc {m m' : Mem} (h : NoCopy m) {size al c : Nat} {kind : Kind} {live : Live}
    {u l : Bool} {sp r} {q : Ptr} (hL : m.alloc size al kind live c u l sp r false = .ok (q, m')) :
    NoCopy m' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  intro b k hk hal
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; rfl
  · exact h b k hk hal

omit [Who] in
/-- A code block is not a copy. -/
theorem NoCopy.allocFunc {m m' : Mem} (h : NoCopy m) {c : Nat} {u l : Bool} {q : Ptr}
    (hL : m.allocFunc c u l = .ok (q, m')) : NoCopy m' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  intro b k hk hal
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; rfl
  · exact h b k hk hal

/-- No block is a stack block: what holds before `@main`'s frame (only code and global blocks).
It gives `InstrF3`'s `MemF3.nofrag` at the entry (`NoStack.nofrag`). -/
def NoStack (m : Mem) : Prop := ∀ b k, m.meta? b = some k → k.kind ≠ .stack

omit [Who] in
/-- **`NoStack` gives `MemF3.nofrag`** (`InstrF3` field): no stack block, so no
stack byte at all. -/
theorem NoStack.nofrag {m : Mem} (h : NoStack m) :
    ∀ b k, m.meta? b = some k → k.kind = .stack → ∀ o q j as, m.byteAt b o ≠ .frag q j as :=
  fun b k hk hs => (h b k hk hs).elim

omit [Who] in
/-- A block that is not a stack block keeps `NoStack`. -/
theorem NoStack.alloc {m m' : Mem} (h : NoStack m) {size al c : Nat} {kind : Kind} {live : Live}
    {u l : Bool} {sp r} {cp : Bool} {q : Ptr} (hkd : kind ≠ .stack)
    (hL : m.alloc size al kind live c u l sp r cp = .ok (q, m')) : NoStack m' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  intro b k hk
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; exact hkd
  · exact h b k hk

omit [Who] in
theorem NoStack.allocFunc {m m' : Mem} (h : NoStack m) {c : Nat} {u l : Bool} {q : Ptr}
    (hL : m.allocFunc c u l = .ok (q, m')) : NoStack m' :=
  h.alloc (by decide) hL

omit [Who] in
theorem NoStack.allocGlobal {m m' : Mem} (h : NoStack m) {size al c : Nat} {ro : Bool} {q : Ptr}
    (hL : m.allocGlobal size al ro c = .ok (q, m')) : NoStack m' := by
  unfold Mem.allocGlobal at hL
  exact h.alloc (by split <;> decide) hL

omit [Who] in
theorem NoStack.writeBytes {m : Mem} (h : NoStack m) (b : LLVM2Lean.IR.BlockId) (o : Nat)
    (bs : List Byte) : NoStack (m.writeBytes b o bs) := h

omit [Who] in
/-- `pushFrame` changes no block record. -/
theorem NoStack.push {m : Mem} (h : NoStack m) : NoStack m.pushFrame := h

omit [Who] in
theorem noStack_empty : NoStack Mem.empty := fun b k hk => by
  have : k = BlockMeta.null := by
    simp only [Mem.meta?, Mem.empty] at hk
    rcases b with _ | b
    · simpa using hk.symm
    · simp at hk
  subst this; decide

/-- **`initModule` keeps `MemInv`, `NoCopy` and `NoStack`** at a map with no id mapped (F3: code blocks are
unmapped, `MemInv.alloc_func_unmapped`). -/
theorem initModule_memInv {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} :
    Sim.L.QT (fun s => MemInv μ σ s.mem ∧ NoCopy s.mem ∧ NoStack s.mem) (IR.initModule m)
      (fun _ s => MemInv μ σ s.mem ∧ NoCopy s.mem ∧ NoStack s.mem) :=
  Sim.L.QT.initModule_of_globals' hg hk (fun _ _ h => h)
    (fun _ _ _ _ _ _ h e => ⟨h.1.alloc_func_unmapped e, NoCopy.allocFunc h.2.1 e,
      NoStack.allocFunc h.2.2 e⟩) (fun _ _ h => h)

omit [Who] in
/-- **`argvSetup "todo"`'s memory effect, paired late** (the pure part of `argvSetupL_memInv`):
the string block (`MemInv.pair_late` with id 2 at 16, five bytes) and then the 16-byte array (id 1
at 8, eight bytes, LLVM2Lean's eight extra zero bytes past `μ.size`). The bytes of ids 1 and 2
are `build_main_args`' (`ArgsBytes`, the kernel facts `a4_*`). -/
theorem argv_pair {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) {m m1 mB : Mem}
    (h0 : MemInv μ σ m) (hn : NoCopy m) {c c2 : Nat} {str arr : Ptr}
    (e1 : m.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1))
    (e2 : (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
      .ok (arr, mB)) :
    ∃ μ0, MemInv μ0 σ (mB.writeBytes arr.blk 0
        (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) ∧
      SizeBound μ0 (mB.writeBytes arr.blk 0
        (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) ∧
      NoCopy (mB.writeBytes arr.blk 0
        (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val arr) ∧
      PtrFragCanon μ0 σ (mB.writeBytes arr.blk 0
        (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) ∧
      VAddrBound μ0 σ (mB.writeBytes arr.blk 0
        (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) ∧ NoPad μ0 := by
  obtain ⟨g, hst⟩ := hV.single
  have h12 : N.ofNat 1 ≠ N.ofNat 2 := by decide
  have rd : ∀ a mb (aid : N), (aid = N.ofNat 1 ∨ aid = N.ofNat 2) →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) a = some (mb, some aid) →
      rdA4 a = some (mb, some aid) :=
    fun a mb aid ha h => (hV.args a mb aid ha).1 h
  have rd' : ∀ a mb (aid : N), (aid = N.ofNat 1 ∨ aid = N.ofNat 2) →
      rdA4 a = some (mb, some aid) →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) a = some (mb, some aid) :=
    fun a mb aid ha h => (hV.args a mb aid ha).2 h
  obtain ⟨x1, -, hstr, hm1⟩ := Mem.alloc_eq_ok e1
  obtain ⟨x2, -, harr, hmB⟩ := Mem.alloc_eq_ok e2
  -- the string
  have h2 := h0.pair_late hst hV.vo2 (Z.ofInt 16) 5
    (fun a mb h => a4_own2 a mb (rd a mb _ (Or.inr rfl) h))
    (fun o ho => let ⟨mb, h⟩ := a4_full2 o ho; ⟨mb, rd' _ mb _ (Or.inr rfl) h⟩)
    e1 (Or.inl rfl) (Or.inl (by rw [len_todo]; decide)) (MemInvLateExamples.strBytes "todo")
    (by simp [MemInvLateExamples.strBytes])
    (fun o mb ho _ h => ByteRel.mono (fun _ _ h => by cases h)
      (MemInvLateExamples.hrel_of (size := 5) (ι := PtrMap.empty) a4_str o mb ho ho
        (rd _ mb _ (Or.inr rfl) h)))
  -- the array
  have hvo1 : VOnly (μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).ι
      (μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).vo (N.ofNat 1) :=
    ⟨hV.vo1.1, by simp only [MemMap.extend, if_neg h12]; exact hV.vo1.2⟩
  have hstrR : ∀ ι : PtrMap, ι.blockOf (N.ofNat 2) = some (str.blk, Z.ofInt 16) →
      PtrRel ι (Z.ofInt 16, some [N.ofNat 2]) (.val str) := by
    intro ι hb
    have := PtrRel.alloc (ι := ι) (Z.ofInt 16) (N.ofNat 2) str.blk (Z.ofInt 16) hb
    have e : (⟨str.blk, BitVec.ofInt 64 ((Z.ofInt 16).toInt - (Z.ofInt 16).toInt), []⟩ : Ptr) =
        str := by rw [hstr]; simp
    rwa [e] at this
  have h3 := h2.pair_late hst hvo1 (Z.ofInt 8) 8
    (fun a mb h => a4_own1 a mb (rd a mb _ (Or.inl rfl) h))
    (fun o ho => let ⟨mb, h⟩ := a4_full1 o ho; ⟨mb, rd' _ mb _ (Or.inl rfl) h⟩)
    e2 (Or.inl rfl) (Or.inl (by decide))
    (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))
    (by simp [encode, LLVM2Lean.IR.PPtr.encode])
    (fun o mb ho _ h => by
      have ha := List.all_eq_true.1 a4_arg o (List.mem_range.2 ho)
      rw [show read_byte_raw_mem (Memory_stack_memory (state_memory_stack MemInvVOnlyExamples.a4))
        (Z.ofInt ((Z.ofInt 8).toInt + o)) = some (mb, some (N.ofNat 1)) from
          rd _ mb _ (Or.inl rfl) h] at ha
      have hmb := ptrByte?_eq ha
      subst hmb
      have hget : (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)).getD o
          Byte.poison = .frag str ⟨o, ho⟩ 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by
          simp [encode, LLVM2Lean.IR.PPtr.encode]; exact ho)]
        rw [show encode .ptr (.ptr (.val str)) = str.frags 0 from rfl, frags_getElem str o ho]
        rfl
      rw [hget]
      have key : ∀ i : N, i.toNat = o →
          ByteRel ((μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1) arr.blk
            (Z.ofInt 8) 8).ι (.BYTE_Pointer (Z.ofInt 16, some [N.ofNat 2]) i) (.frag str ⟨o, ho⟩ 0) := by
        intro i hi; subst hi
        exact .frag _ str i ho (hstrR _ (by simp [MemMap.extend, h12.symm]))
      exact key _ (Equiv.Bridge.Num.N_toNat_ofNat o))
  refine ⟨_, h3, ?_, ?_, ?_, ?_, ?_, hV.nopad⟩
  · intro aid b base k hb hk hal
    simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    simp only [MemMap.extend] at hb ⊢
    by_cases a1 : aid = N.ofNat 1
    · rw [if_pos a1] at hb ⊢; cases hb
      rw [hmB, Mem.meta?_push, if_pos (by rw [harr])] at hk; cases hk; exact Nat.le_refl _
    · rw [if_neg a1] at hb ⊢
      by_cases a2 : aid = N.ofNat 2
      · rw [if_pos a2] at hb ⊢; cases hb
        have hne : str.blk ≠ (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).blocks.size := by
          rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1, hstr]; simp
        rw [hmB, Mem.meta?_push, if_neg hne, LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push,
          if_pos (by rw [hstr])] at hk
        cases hk; show "todo".toUTF8.toList.length + 1 ≤ 2 * 5; rw [len_todo]; decide
      · rw [if_neg a2, hV.unmapped] at hb; cases hb
  · intro b k hk hal
    simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    exact NoCopy.alloc (fun b k hk hal => by
      simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      exact NoCopy.alloc hn e1 b k hk hal) e2 b k hk hal
  · have := PtrRel.alloc (ι := ((μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1)
      arr.blk (Z.ofInt 8) 8).ι) (Z.ofInt 8) (N.ofNat 1) arr.blk (Z.ofInt 8)
      (by simp [MemMap.extend])
    have e : (⟨arr.blk, BitVec.ofInt 64 ((Z.ofInt 8).toInt - (Z.ofInt 8).toInt), []⟩ : Ptr) =
        arr := by rw [harr]; simp
    rwa [e] at this
  · -- every mapped id is 1 or 2, whose pointer bytes are all the string's pointer's (`a4_ptr`)
    intro x1 x2 p1 p2 q h1 h2
    have hp' : ∀ x p, FragAt ((μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1)
        arr.blk (Z.ofInt 8) 8) σ (mB.writeBytes arr.blk 0
          (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) x p q →
        p = (Z.ofInt 16, some [N.ofNat 2]) := by
      rintro x p ⟨i, aid, b, base, k, j, as, hr, hb, -⟩
      have ha : aid = N.ofNat 1 ∨ aid = N.ofNat 2 := by
        simp only [MemMap.extend] at hb
        by_cases a1 : aid = N.ofNat 1
        · exact Or.inl a1
        · by_cases a2 : aid = N.ofNat 2
          · exact Or.inr a2
          · rw [if_neg a1, if_neg a2, hV.unmapped] at hb; cases hb
      exact a4_ptr (rd _ _ _ ha hr)
    rw [hp' _ _ h1, hp' _ _ h2]
  · refine ⟨fun aid b base k hb hk => ?_, hV.zero⟩
    simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    simp only [MemMap.extend] at hb
    by_cases a1 : aid = N.ofNat 1
    · rw [if_pos a1] at hb; cases hb
      rw [hmB, Mem.meta?_push, if_pos (by rw [harr])] at hk; cases hk
      exact ⟨by decide, show (Z.ofInt 8).toInt + ((16 : Nat) : Int) < 2 ^ 63 by decide⟩
    · rw [if_neg a1] at hb
      by_cases a2 : aid = N.ofNat 2
      · rw [if_pos a2] at hb; cases hb
        have hne : str.blk ≠ (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).blocks.size := by
          rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1, hstr]; simp
        rw [hmB, Mem.meta?_push, if_neg hne, LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push,
          if_pos (by rw [hstr])] at hk
        cases hk; show 0 < (Z.ofInt 16).toInt ∧ (Z.ofInt 16).toInt + ("todo".toUTF8.toList.length + 1 : Nat) < 2 ^ 63
        rw [len_todo]; decide
      · rw [if_neg a2, hV.unmapped] at hb; cases hb

/-- No alive block takes addresses (only code blocks, size 0): what `argvSetup`'s two
allocations need to succeed (`Sim.L.allocGlobal_first`/`_second`). -/
def ZeroOcc (m : Mem) : Prop := ∀ r ∈ m.occupied, r.size = 0

omit [Who] in
theorem ZeroOcc.allocFunc {m m' : Mem} (h : ZeroOcc m) {c : Nat} {u l : Bool} {q : Ptr}
    (hL : m.allocFunc c u l = .ok (q, m')) : ZeroOcc m' := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok hL
  intro r hr
  rw [Sim.L.occupied_push] at hr
  rcases List.mem_append.1 hr with hr | hr
  · exact h r hr
  · simp at hr; subst hr; rfl

omit [Who] in
theorem zeroOcc_empty : ZeroOcc Mem.empty := fun r hr => by
  simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hr
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hr
  have : a = BlockMeta.null := by simpa [Mem.empty] using ha
  subst this; rfl

omit [Who] in
theorem noCopy_empty : NoCopy Mem.empty := fun b k hk _ => by
  have : k = BlockMeta.null := by
    simp only [Mem.meta?, Mem.empty] at hk
    rcases b with _ | b
    · simpa using hk.symm
    · simp at hk
  subst this; rfl

/-- **`initModule` keeps `MemInv`, `NoCopy`, `ZeroOcc` and `NoStack`** (F3: code blocks only). -/
theorem initModule_memInv' {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} :
    Sim.L.QT (fun s => MemInv μ σ s.mem ∧ NoCopy s.mem ∧ ZeroOcc s.mem ∧ NoStack s.mem)
      (IR.initModule m)
      (fun _ s => MemInv μ σ s.mem ∧ NoCopy s.mem ∧ ZeroOcc s.mem ∧ NoStack s.mem) :=
  Sim.L.QT.initModule_of_globals' hg hk (fun _ _ h => h)
    (fun _ _ _ _ _ _ h e => ⟨h.1.alloc_func_unmapped e, NoCopy.allocFunc h.2.1 e,
      ZeroOcc.allocFunc h.2.2.1 e, NoStack.allocFunc h.2.2.2 e⟩) (fun _ _ h => h)

/-- **`argvSetup "todo"` pairs `argv` and its string late**: from Vellvm's entry facts, LLVM2Lean's
two blocks are mapped from ids 2 and 1, `MemInv`, `SizeBound` and `NoCopy` hold, and Vellvm's
`argv` is related to the returned pointer. `ZeroOcc` (only code blocks so far) makes both
allocations succeed. -/
theorem argvSetupL_memInv {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) :
    Sim.L.QT (fun s => MemInv μ σ s.mem ∧ NoCopy s.mem ∧ ZeroOcc s.mem ∧ NoStack s.mem)
      (Sim.L.argvSetupL "todo" : M Val)
      (fun v s => ∃ μ0 pl, v = .ptr (.val pl) ∧ MemInv μ0 σ s.mem ∧ SizeBound μ0 s.mem ∧
        NoCopy s.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
        PtrFragCanon μ0 σ s.mem ∧ VAddrBound μ0 σ s.mem ∧ NoStack s.mem ∧ NoPad μ0) := by
  have hlen : "todo".toUTF8.toList.length < 2 ^ 32 := by rw [len_todo]; decide
  unfold Sim.L.argvSetupL
  refine Sim.L.QT.chooseInt.bind fun c => ?_
  refine (Sim.L.QT.liftMem (Q := fun str s => ∃ m0 c, MemInv μ σ m0 ∧ NoCopy m0 ∧ NoStack m0 ∧
      m0.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, s.mem) ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, "todo".toUTF8.toList.length + 1⟩)
    fun s hs => ?_).bind fun str => ?_
  · obtain ⟨s₀, ⟨h1, h2, h3, hns⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Sim.L.allocGlobal_first (m := (HasTicks.bump s₀ .int).mem)
      "todo".toUTF8.toList.length c hlen h3
    rw [h]
    refine ⟨_, c, h1, h2, hns, h, ?_⟩
    have h' := h
    unfold Mem.allocGlobal at h'
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h'
    refine ⟨(BitVec.ofNat 64 x).toNat, fun r hr => ?_⟩
    dsimp only [StG.setMem] at hr; rw [Sim.L.occupied_push] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl (h3 r hr)
    · simp at hr; subst hr; exact Or.inr rfl
  refine (Sim.L.QT.memWrite_ok (Q := fun _ s => ∃ m0 m1 c, MemInv μ σ m0 ∧ NoCopy m0 ∧ NoStack m0 ∧
      m0.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
      s.mem = m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo") ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, "todo".toUTF8.toList.length + 1⟩)
    fun s ⟨m0, c, h1, h2, hns, h3, b, h4⟩ => ⟨m0, s.mem, c, h1, h2, hns, h3, rfl, b, fun r hr => h4 r (by
      have e := LLVM2Lean.IR.Mem.occupied_congr (m := s.mem)
        (m' := s.mem.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")) (fun _ => rfl)
      exact e ▸ (show r ∈ (s.mem.writeBytes str.blk 0
        (MemInvLateExamples.strBytes "todo")).occupied from hr))⟩).bind fun _ => ?_
  refine Sim.L.QT.chooseInt.bind fun c2 => ?_
  refine (Sim.L.QT.liftMem (Q := fun arr s => ∃ m0 m1 c, MemInv μ σ m0 ∧ NoCopy m0 ∧ NoStack m0 ∧
      m0.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1) ∧
      (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
        .ok (arr, s.mem)) fun s hs => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨m0, m1, c, h1, h2, hns, h3, h4, b, h5⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Sim.L.allocGlobal_second (m := (HasTicks.bump s₀ .int).mem) c2 b
      "todo".toUTF8.toList.length hlen h5
    rw [h]
    exact ⟨m0, m1, c, h1, h2, hns, h3, by rw [← h4]; exact h⟩
  refine (Sim.L.QT.memWrite_ok (Q := fun _ s => ∃ μ0, MemInv μ0 σ s.mem ∧ SizeBound μ0 s.mem ∧
      NoCopy s.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val arr) ∧
      PtrFragCanon μ0 σ s.mem ∧ VAddrBound μ0 σ s.mem ∧ NoStack s.mem ∧ NoPad μ0)
    fun s ⟨m0, m1, c, h1, h2, hns, h3, h4⟩ =>
      let ⟨μ0, i1, i2, i3, i4, i5, i6, i7⟩ := argv_pair hV h1 h2 h3 h4
      ⟨μ0, i1, i2, i3, i4, i5, i6, ((hns.allocGlobal h3).writeBytes _ _ _).allocGlobal h4 |>.writeBytes _ _ _, i7⟩).bind fun _ => ?_
  exact Sim.L.QT.pure _ fun s ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨μ0, arr, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

end L

/-! ## The results -/

/-- **`memInv_init` for `i32 @main()`** (module docstring): Vellvm's entry state `σ` (with
`VEntryF3`) against LLVM2Lean's memory after `initModule`, at every oracle. -/
theorem memInv_init_main0 {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) (o : Orc) (s1 : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s1)) :
    ∃ μ0, MemInv μ0 σ s1.mem ∧ SizeBound μ0 s1.mem ∧ NoCopy s1.mem ∧
      PtrFragCanon μ0 σ s1.mem ∧ VAddrBound μ0 σ s1.mem ∧ NoStack s1.mem ∧ NoPad μ0 := by
  letI : Who := Who.main
  obtain ⟨_, s', hr, h1, h2, hns⟩ :=
    initModule_memInv hg hk o St.init ⟨hV.inv, noCopy_empty, noStack_empty⟩
  rw [hrun] at hr
  cases hr
  refine ⟨μ, h1, ?_, h2, ?_, ⟨fun aid b base k hb => ?_, hV.zero⟩, hns, hV.nopad⟩
  · intro aid b base k hb
    rw [hV.unmapped] at hb
    cases hb
  · rintro x1 x2 p1 p2 q ⟨i, aid, b, base, k, j, as, hr, hb, -⟩
    rw [hV.unmapped] at hb
    cases hb
  · rw [hV.unmapped] at hb
    cases hb

/-- **`memInv_init` for `i32 @main(i32, ptr)`** (module docstring), file `"todo"` (H13): Vellvm's
entry state `σ` against LLVM2Lean's memory after `mainSetupL`, with Vellvm's `argv` (id 1 at 8)
related to LLVM2Lean's, at every oracle. -/
theorem memInv_init_argc {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) (f : FnId) (file : String)
    (hfile : file = "todo") (o : Orc) (pl : Ptr) (s1 : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    ∃ μ0, MemInv μ0 σ s1.mem ∧ SizeBound μ0 s1.mem ∧ NoCopy s1.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 σ s1.mem ∧ VAddrBound μ0 σ s1.mem ∧ NoStack s1.mem ∧ NoPad μ0 := by
  subst hfile
  letI : Who := Who.main
  have hq : Sim.L.QT (fun s => MemInv μ σ s.mem ∧ NoCopy s.mem ∧ ZeroOcc s.mem ∧ NoStack s.mem)
      (Sim.L.mainSetupL m f "todo" : M CallTarget) (fun c s => ∃ μ0 pl,
        c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩ ∧ MemInv μ0 σ s.mem ∧
        SizeBound μ0 s.mem ∧ NoCopy s.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
        PtrFragCanon μ0 σ s.mem ∧ VAddrBound μ0 σ s.mem ∧ NoStack s.mem ∧ NoPad μ0) := by
    unfold Sim.L.mainSetupL
    refine (initModule_memInv' hg hk).bind fun _ => ?_
    rw [bind_assoc]
    refine (argvSetupL_memInv hV).bind fun v => ?_
    rw [pure_bind]
    exact Sim.L.QT.pure _ fun s ⟨μ0, p, hv, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      ⟨μ0, p, by subst hv; rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨_, s', hr, μ0, p, hc, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hq o St.init ⟨hV.inv, noCopy_empty, zeroOcc_empty, noStack_empty⟩
  rw [hrun] at hr
  cases hr
  simp only [CallTarget.mk.injEq, List.cons.injEq, Val.ptr.injEq, PPtr.val.injEq, and_true,
    true_and] at hc
  subst hc
  exact ⟨μ0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## `@main`'s varargs push (`i32 @main()`, the form `GlueF3.e1_main0_F3`'s lock takes) -/

section Pushed
open Vellvm.Semantics.Implementations.Memory (handle_memoryM)
open Vellvm.Semantics.LLVMEvents (Alloca Store)
open Vellvm.Semantics.MemoryBytes (memory_byte)

/-- Vellvm's `alloca` adds only poison bytes at fresh addresses `≥ 1`: every pointer byte after it
was there before, and a missing byte at `0` stays missing. -/
theorem alloca_bytes_back (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s s1 : VState} {va}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s1, va)) :
    (∀ x p i o, read_byte_raw_mem (memV s1) x = some (.BYTE_Pointer p i, o) →
      read_byte_raw_mem (memV s) x = some (.BYTE_Pointer p i, o)) ∧
    (read_byte_raw_mem (memV s) (Z.ofInt 0) = none →
      read_byte_raw_mem (memV s1) (Z.ofInt 0) = none) := by
  rw [AllocaAux.alloca_run dt n align s hv, AllocaAux.bytes_eq] at hr
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment _ _ = addr at hr
  have hpos : 0 < addr.toInt := haddr ▸ (Equiv.Ops.next_key_fresh _ _).1
  generalize hbs : List.replicate _ Vellvm.Semantics.MemoryBytes.poison_memory_byte = bytes at hr
  cases hr
  refine ⟨fun y p i o hy => ?_, fun h0 => ?_⟩
  · by_cases hin : ∃ j : Nat, j < bytes.length ∧ y = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in _ _ _ _ j hj] at hy
      subst hbs
      simp [Vellvm.Semantics.MemoryBytes.poison_memory_byte] at hy
    · rw [read_allocStack_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)] at hy
      exact hy
  · rw [read_allocStack_out]
    · exact h0
    · intro j _ e
      have := congrArg Z.toInt e
      simp only [Z.toInt_ofInt] at this
      omega

/-- **A Vellvm write into a Vellvm-only id keeps `PtrFragCanon`**: a fragment's Vellvm byte has a
mapped id, so it is not one of the written bytes (`VOnly.not_mapped`). -/
theorem _root_.Equiv.Ops.PtrFragCanon.setRange_vonly {μ : MemMap} {s : VState} {m : Mem} (hc : PtrFragCanon μ s m)
    {aid : N} (hvo : VOnly μ.ι μ.vo aid) (a : Int) (bs : List memory_byte) :
    PtrFragCanon μ (VState.setMem s (setRange (memV s) aid a bs)) m := by
  refine hc.of_back fun x p q h => ⟨x, ?_⟩
  obtain ⟨i, aid', b, base, k, j, as, hr, hb, hk, hal, hby⟩ := h
  change read_byte_raw_mem (setRange (memV s) aid a bs) x = _ at hr
  rw [find_setRange] at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact (VOnly.not_mapped hb hvo).elim
  · exact ⟨i, aid', b, base, k, j, as, hr, hb, hk, hal, hby⟩

/-- **`@main`'s varargs entry for F3's memory invariant** (`i32 @main()`):
`MemInv.main_varargs` with `SizeBound`, `PtrFragCanon` and `VAddrBound` carried along, from
the pre-call pair to Vellvm's state after `@main`'s push, the varargs `alloca` and its store (`σ2`
of `GlueF3.e1_main0_F3`) against LLVM2Lean's `m.pushFrame`. The extension only adds the varargs id
to `vo` (`μ'.ι = μ.ι`). The varargs block is fresh, poison and then written with its own
(Vellvm-only) id, so it adds no fragment pairing, no mapped block and no byte at `0`. -/
theorem main_varargs_F3_vo {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (hsb : SizeBound μ m) (hc : PtrFragCanon μ s m) (hab : VAddrBound μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) s.push = .raise_ret (s1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {s2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) s1 = .raise_ret (s2, u)) :
    ∃ μ', μ.Le μ' ∧ μ'.ι = μ.ι ∧ MemInv μ' s2 m.pushFrame ∧ SizeBound μ' m.pushFrame ∧
      PtrFragCanon μ' s2 m.pushFrame ∧ VAddrBound μ' s2 m.pushFrame ∧
      ∀ p aid, va = vptr p → VPtr.aid? p = some aid → VOnly μ'.ι μ'.vo aid := by
  obtain ⟨hback, hz⟩ := alloca_bytes_back dt n align hv hr1
  obtain ⟨addr, aid, rfl, hle, hi, hvo⟩ := h.push_vonly dt n align hv hr1
  have hva : ∀ p aid', vptr (addr, some [aid]) = vptr p → VPtr.aid? p = some aid' →
      VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid' := by
    intro p aid' hp ha
    cases hp
    cases ha
    exact hvo
  have hc1 : PtrFragCanon (μ.addVo aid) s1 m.pushFrame :=
    PtrFragCanon.frame (s := s.push) (m := m.pushFrame) h.push.rel hc hle hback (fun _ _ _ h1 h2 hal => by
      rw [h1] at h2; cases h2; exact hal) (fun _ _ _ _ _ _ _ h => h)
  have hz1 : read_byte_raw_mem (memV s1) (Z.ofInt 0) = none := hz hab.zero
  have hi2 := hi.store_vonly dt addr hvo v hr2
  obtain ⟨bs, hw⟩ := runMemE_store_write s1 dt addr aid v hr2
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s1) aid (Z.ofInt (addr.toInt + i))
  · rw [runMemE_write_bytes s1 addr aid bs hall] at hw
    cases hw
    refine ⟨_, hle, rfl, hi2, SizeBound.push (μ := μ.addVo aid) hsb,
      hc1.setRange_vonly hvo _ _, ⟨fun aid' b base k hb hk => hab.base aid' b base k hb hk, ?_⟩, hva⟩
    change read_byte_raw_mem (setRange (memV s1) aid addr.toInt bs) (Z.ofInt 0) = none
    rw [find_setRange]
    split
    · rename_i hr
      exfalso
      obtain ⟨mb0, h0⟩ := hall ((Z.ofInt 0).toInt - addr.toInt).toNat (by omega)
      have hz' : Z.ofInt (addr.toInt + (((Z.ofInt 0).toInt - addr.toInt).toNat : Nat)) =
          Z.ofInt 0 := by
        rw [show addr.toInt + (((Z.ofInt 0).toInt - addr.toInt).toNat : Nat) =
          (Z.ofInt 0).toInt by omega]
        exact Equiv.Bridge.Num.Z_ofInt_toInt _
      rw [hz', hz1] at h0
      cases h0
    · exact hz1
  · obtain ⟨i, hi', hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s1) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s1 addr aid bs
      (fun i _ => hi.rel.owned_or_not aid _) ⟨i, hi', (hi.rel.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hw; cases hw

/-- `main_varargs_F3_vo` without the varargs block's `VOnly`. -/
theorem main_varargs_F3 {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (hsb : SizeBound μ m) (hc : PtrFragCanon μ s m) (hab : VAddrBound μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) s.push = .raise_ret (s1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {s2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) s1 = .raise_ret (s2, u)) :
    ∃ μ', μ.Le μ' ∧ μ'.ι = μ.ι ∧ MemInv μ' s2 m.pushFrame ∧ SizeBound μ' m.pushFrame ∧
      PtrFragCanon μ' s2 m.pushFrame ∧ VAddrBound μ' s2 m.pushFrame := by
  obtain ⟨μ', a1, a2, a3, a4, a5, a6, -⟩ := main_varargs_F3_vo h hsb hc hab dt n align hv hr1 v hr2
  exact ⟨μ', a1, a2, a3, a4, a5, a6⟩

/-- A `memM_interp` run that returns is the `runMemE` run (`memM_interp_eq_runMemE`): the form in
which the glue (`VVarargs.va_ok`, `VRunner.mem`) has the varargs `alloca` and store. -/
theorem runMemE_of_memM_interp {E : Type → Type} [Vellvm.Semantics.LLVMEvents.FailureE -< E]
    [Vellvm.Semantics.LLVMEvents.UBE -< E] [Vellvm.Semantics.LLVMEvents.OOME -< E] {X : Type}
    {c : Vellvm.Semantics.Interfaces.Memory.memM X} {s s' : VState} {x : X}
    (h : Vellvm.Semantics.Handlers.Memory.memM_interp (E := E) c s = ITree.Ret (s', x)) :
    runMemE c s = .raise_ret (s', x) := by
  rw [memM_interp_eq_runMemE] at h
  revert h
  cases runMemE c s with
  | raise_ret v =>
    intro h
    have := congrArg ITree.observe h
    simp [Vellvm.Semantics.LLVMEvents.EOU_to_itree] at this
    cases this; rfl
  | _ =>
    intro h
    have := congrArg ITree.observe h
    simp [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise,
      Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB,
      Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger] at this

/-! ## The entry invariant in `MemF3`'s form -/

/-- **`MemF3` at `@main`'s entry from `memInv_init`'s conjuncts**: `NoStack` gives `nofrag`
(`NoStack.nofrag`), `NoPad` gives `padG` (`NoPad.padG`). -/
theorem memF3_of_init {μ : MemMap} {σ : VState} {m : Mem} (h1 : MemInv μ σ m)
    (h2 : SizeBound μ m) (h3 : NoCopy m) (h4 : PtrFragCanon μ σ m) (h5 : VAddrBound μ σ m)
    (h6 : NoStack m) (h7 : NoPad μ) : MemF3 μ σ m :=
  ⟨h1, h2, h3, h4, h5, h6.nofrag, h7.padG m⟩

/-- **`memInv_init_main0` as `MemF3`** (`i32 @main()`, before the push). -/
theorem memF3_init_main0 {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) (o : Orc) (s1 : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s1)) :
    ∃ μ0, MemF3 μ0 σ s1.mem := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7⟩ := memInv_init_main0 hg hk hV o s1 hrun
  exact ⟨μ0, memF3_of_init h1 h2 h3 h4 h5 h6 h7⟩

/-- **`memInv_init_argc` as `MemF3`** (`i32 @main(i32, ptr)`, file `"todo"`), with `argv` related. -/
theorem memF3_init_argc {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) (f : FnId) (file : String)
    (hfile : file = "todo") (o : Orc) (pl : Ptr) (s1 : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    ∃ μ0, MemF3 μ0 σ s1.mem ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) := by
  obtain ⟨μ0, h1, h2, h3, hP, h4, h5, h6, h7⟩ := memInv_init_argc hg hk hV f file hfile o pl s1 hrun
  exact ⟨μ0, memF3_of_init h1 h2 h3 h4 h5 h6 h7, hP⟩


/-- **`memInv_init` in the lock's form for `i32 @main()`** (`GlueF3.e1_main0_F3`'s `hlock`):
`memInv_init_main0`, then `main_varargs_F3` on Vellvm's push, varargs `alloca` and store from `σ`,
against LLVM2Lean's `s1.mem.pushFrame`. -/
theorem memInv_init_main0_pushed {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) (o : Orc) (s1 : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s1))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) σ.push = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemInv μ0 σ2 s1.mem.pushFrame ∧ SizeBound μ0 s1.mem.pushFrame ∧
      NoCopy s1.mem.pushFrame ∧ PtrFragCanon μ0 σ2 s1.mem.pushFrame ∧
      VAddrBound μ0 σ2 s1.mem.pushFrame ∧ NoStack s1.mem.pushFrame ∧ NoPad μ0 := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7⟩ := memInv_init_main0 hg hk hV o s1 hrun
  obtain ⟨μ', hle, -, i1, i2, i3, i4⟩ := main_varargs_F3 h1 h2 h4 h5 dt n align hv hr1 v hr2
  exact ⟨μ', i1, i2, NoCopy.push h3, i3, i4, NoStack.push h6, h7.le hle⟩

/-- **`memInv_init_main0_pushed` as `MemF3`** (the form of `RelF3.R_F3_main_entry0`'s premise). -/
theorem memF3_init_main0_pushed {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {μ : MemMap} {σ : VState} (hV : VEntryF3 μ σ) (o : Orc) (s1 : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s1))
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {σ1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) σ.push = .raise_ret (σ1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {σ2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) σ1 = .raise_ret (σ2, u)) :
    ∃ μ0, MemF3 μ0 σ2 s1.mem.pushFrame := by
  obtain ⟨μ0, h1, h2, h3, h4, h5, h6, h7⟩ :=
    memInv_init_main0_pushed hg hk hV o s1 hrun dt n align hv hr1 v hr2
  exact ⟨μ0, memF3_of_init h1 h2 h3 h4 h5 h6 h7⟩

end Pushed

end Equiv.Ops.MemInvInitMain
