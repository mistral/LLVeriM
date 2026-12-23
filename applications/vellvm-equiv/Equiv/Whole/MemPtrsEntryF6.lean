import Equiv.Whole.F6MemTypingEntry
import Equiv.Whole.MemPtrsF6Defs

/-!
# the pointer bytes at `@main`'s entry

The entry case of the memptrs invariant. At `@main`'s entry position
(`VMainEntry` from the initial state `s0`, pinned by `PinF4`), every `BYTE_Pointer` byte of Vellvm's
memory is one of `argv`'s two pointers: the array pointer `(8, some [1])` (in `@main`'s varargs
block) or the string pointer `(16, some [2])` (in `argv`'s array). Its premises are the module facts
`ModF4` and no block addresses, which every F4/F5/F6 program in correspondence has
(`modF4_of_inF4`/`_inF5`, `EntryF6.modF4_of_F6` under `NoPtrGlob6`; `BaFX.mcfg_ba_F4/F5/F6`).

The proof is `F6MemTyping.ptrBytesAvoid_entry`'s, stopped before its use of `UnnamedAid`.
-/

namespace Equiv.Whole.MemPtrsEntryF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6MemTyping
open Equiv.Whole.F6 (vmem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`@main`'s entry has only `argv`'s pointer bytes**: at the entry position `x0`, every
`BYTE_Pointer` byte of Vellvm's memory points to `argv`'s array `(8, some [1])` or `argv`'s string
`(16, some [2])`. -/
theorem entry_ptrBytes_argv {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} {F : FTab}
    {fv : dvalue} {a : List (dtyp × dvalue)} {s0} {x0 : VPos}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hba : mcfg_block_addresses q = [])
    (he : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0) (h4 : GlueF4.PinF4 q F s0 a) :
    ∀ (z : Z) (pp : ptr) (idx : N) (aid' : Option N),
      read_byte_raw_mem (vmem x0.st.1) z = some (BYTE_Pointer pp idx, aid') →
      pp = (Z.ofInt 8, some [N.ofNat 1]) ∨ pp = (Z.ofInt 16, some [N.ofNat 2]) := by
  obtain ⟨hV, -, -, ha⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, hcl, hA, hS, rfl⟩ := he
  subst ha
  have hP0 := ptrTo2_s0 hM hba hV
  have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
    cases vs <;> rfl
  have hA1 := (Equiv.Ops.MemInvInitMain.alloca_bytes_back _ 1 none hnv
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA)).1
  obtain ⟨sb, hsb, hk⟩ := Equiv.Whole.RelF4.store_kept σ1 _ _ _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  have hser := serChk_varargs _ hcl
  intro z pp idx aid' hz
  rcases hk z _ hz with h | h
  · exact .inr (hP0 z pp idx aid' (hA1 z pp idx aid' h))
  · exact .inl (serChk_ptr hser hsb h)

/-! ## `MemPtrsLive6` at `@main`'s entry

`MemPtrsF6Defs.memPtrsLive6_entry0_stmt`'s discharge and its `i32 @main(i32, ptr)` twin. Both read
the invariant `OwnClean8` of Vellvm's entry memory: every byte has an owner, and a byte whose owner
is not `argv`'s (allocations 1 and 2) has no pointer and no allocation id. `build_main_args`' bytes
are all `argv`'s; an allocation writes owned poison; an initialiser store keeps the owners and writes
the serialisation of a pointer-free value (`ModF4`), whose bytes are related to the bits of
LLVM2Lean's encoding (`mbAids_of_bytesRel`) and are not pointer fragments (`ser_noPtr`).

* `i32 @main()`: a byte whose owner is not Vellvm-only is neither `argv`'s (both Vellvm-only) nor
  the varargs block's (Vellvm-only), so it is an `s0` byte with a non-`argv` owner: clean.
* `i32 @main(i32, ptr)`: the memory is `s0`'s. A non-`argv` byte is clean; an `argv` byte is
  `build_main_args`' (`ArgsBytes`), whose only pointer is `(16, some [2])` (kernel evaluation of
  `a4`), and allocation 2 is a mapped, alive, visible, unpadded global block (premise `hA`, from
  `RelF6EntryProof`'s lock premises).
-/

open Equiv.Whole.MemPtrsF6Defs (MemPtrsLive6 MemPtrsByte6 mbPtrs mbitPtrs memPtrsByte6_int)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)

/-- A byte with no pointer and no allocation id. -/
def Clean8 (mb : memory_byte) : Prop := mbPtrs mb = [] ∧ GlueF4.mbAids mb = []

/-- **Vellvm's entry memory**: every byte has an owner; a byte not owned by `argv` is `Clean8`. -/
def OwnClean8 (M : memory) : Prop :=
  ∀ (z : Z) (b : memory_byte × Option N), read_byte_raw_mem M z = some b →
    ∃ w, b.2 = some w ∧ (¬ (w = N.ofNat 1 ∨ w = N.ofNat 2) → Clean8 b.1)

/-- The owners of `build_main_args`' bytes are `argv`'s, by evaluation. -/
def argvO : Option N → Bool
  | some k => k == N.ofNat 1 || k == N.ofNat 2
  | none => false

theorem a4_owners : (Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4)).all
    (fun p => argvO p.2.2) = true := by decide +kernel

theorem ownClean8_a4 : OwnClean8 (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) := by
  intro z b h
  have := List.all_eq_true.1 a4_owners _ (Equiv.Bridge.IM_mem_elements h)
  obtain ⟨mb, o⟩ := b
  cases o with
  | none => simp [argvO] at this
  | some w =>
    refine ⟨w, rfl, fun hn => absurd ?_ hn⟩
    simpa only [argvO, Bool.or_eq_true, beq_iff_eq] using this

theorem clean8_poison : Clean8 poison_memory_byte := ⟨rfl, rfl⟩

/-- **Vellvm's `alloca`, read back**: the result is a pointer `(a, some [w])`, and every byte after
it is an old byte or poison owned by `w`. -/
theorem alloca_read (dt : dtyp) (n : N) (align : Option N)
    (hv : dtyp_eqb dt (DTYPE_Base DTYPE_Void) = false) {s s1 : Equiv.Bridge.VState} {v : dvalue}
    (hr : Equiv.Ops.runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s1, v)) :
    ∃ a w, v = DVALUE_Base (DVALUE_Pointer (a, some [w])) ∧
      ∀ z b, read_byte_raw_mem (Equiv.Ops.memV s1) z = some b →
        read_byte_raw_mem (Equiv.Ops.memV s) z = some b ∨ b = (poison_memory_byte, some w) := by
  rw [Equiv.Ops.AllocaAux.alloca_run dt n align s hv, Equiv.Ops.AllocaAux.bytes_eq] at hr
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment _ _ = addr at hr
  generalize hbs : List.replicate _ poison_memory_byte = bytes at hr
  cases hr
  refine ⟨_, _, rfl, fun z b hz => ?_⟩
  by_cases hin : ∃ j : Nat, j < bytes.length ∧ z = Z.ofInt (addr.toInt + j)
  · obtain ⟨j, hj, rfl⟩ := hin
    right
    rw [Equiv.Bridge.read_allocStack_in _ _ _ _ j hj] at hz
    cases hz
    subst hbs
    simp
  · left
    rw [Equiv.Bridge.read_allocStack_out _ _ _ _ _ (fun j hj he => hin ⟨j, hj, he⟩)] at hz
    exact hz

theorem ownClean8_allocs {s s' : Equiv.Bridge.VState} {ys : List Equiv.Ops.AllocE}
    (h : Equiv.Ops.VAllocs s ys s') (hO : OwnClean8 (Equiv.Ops.memV s)) : OwnClean8 (Equiv.Ops.memV s') := by
  induction h with
  | nil => exact hO
  | cons dt n align hv hrun _ ih =>
    refine ih ?_
    obtain ⟨a, w, -, hrd⟩ := alloca_read dt n align hv hrun
    intro z b hz
    rcases hrd z b hz with h | rfl
    · exact hO z b h
    · exact ⟨w, rfl, fun _ => clean8_poison⟩

/-- A store's value serialises to `Clean8` bytes. -/
def IniClean8 (w : dtyp × (Z × N) × dvalue) : Prop :=
  ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes w.1 w.2.2 none = .raise_ret bs → ∀ mb ∈ bs, Clean8 mb

theorem ownClean8_stores {σ σ' : Equiv.Bridge.VState} {ws : List (dtyp × (Z × N) × dvalue)}
    (h : Equiv.Ops.MainEntryF4.VStores σ ws σ') (hw : ∀ w ∈ ws, IniClean8 w) :
    OwnClean8 (Equiv.Ops.memV σ) → OwnClean8 (Equiv.Ops.memV σ') := by
  induction h with
  | nil => exact id
  | cons dt a aid v hrun _ ih =>
    intro hO
    refine ih (fun w hm => hw w (List.mem_cons_of_mem _ hm)) ?_
    obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept _ dt _ v hrun
    have hp := Equiv.Ops.MemInvInitF4.store_pres _ dt a aid v hrun
    intro z b hb
    have e := (hp z).1
    rw [hb] at e
    cases hr : read_byte_raw_mem (Equiv.Ops.memV _) z with
    | none => rw [hr] at e; cases e
    | some b0 =>
      rw [hr] at e
      obtain ⟨w, hw0, hcl⟩ := hO z b0 hr
      have e' : b.2 = b0.2 := Option.some.inj e
      refine ⟨w, e'.trans hw0, fun hn => ?_⟩
      rcases hk z b hb with h1 | h1
      · rw [hr] at h1; cases h1; exact hcl hn
      · exact hw _ List.mem_cons_self bs hbs _ h1

theorem mbitPtrs_nil : ∀ (bits : List memory_bit),
    (∀ c ∈ bits, ∀ p i, c ≠ .Bit_ptr p i) → mbitPtrs bits = []
  | [], _ => rfl
  | c :: cs, h => by
    have ih := mbitPtrs_nil cs (fun c' hc => h c' (List.mem_cons_of_mem _ hc))
    cases c with
    | Bit_ptr p i => exact absurd rfl (h _ List.mem_cons_self p i)
    | Bit_psn => simpa [mbitPtrs] using ih
    | Bit_bit _ => simpa [mbitPtrs] using ih

/-- A byte related to a plain LLVM2Lean byte that is not a pointer fragment has no pointer. -/
theorem mbPtrs_of_byteRel {ι : Equiv.Bridge.PtrMap} {mb : memory_byte} {a b : BitVec 8}
    (h : Equiv.Bridge.ByteRel ι mb (.bits a b)) (hn : NotPtrB mb) : mbPtrs mb = [] := by
  cases h with
  | int x => rfl
  | noprov p a' res sole i hi hp => exact (hn p i rfl).elim
  | mixed bits v pm hlen hb =>
    show mbitPtrs bits = []
    refine mbitPtrs_nil bits fun c hc p i he => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
    have := hb j hj
    rw [he] at this
    exact this

theorem clean8_of_bytesRel {ι : Equiv.Bridge.PtrMap} : ∀ {vbs : List memory_byte} {bs : List LLVM2Lean.IR.Byte},
    Equiv.Ops.BytesRel ι vbs bs → (∀ x ∈ bs, ∃ a b, x = .bits a b) → AllNP vbs → ∀ mb ∈ vbs, Clean8 mb
  | _, _, .nil, _, _, _, h => by cases h
  | _, _, .cons hb hr, hx, hn, mb, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨a, b, rfl⟩ := hx _ List.mem_cons_self
      exact ⟨mbPtrs_of_byteRel hb (hn _ List.mem_cons_self), Equiv.Whole.RelF4.mbAids_of_byteRel hb⟩
    · exact clean8_of_bytesRel hr (fun x h => hx x (List.mem_cons_of_mem _ h))
        (fun x h => hn x (List.mem_cons_of_mem _ h)) mb hm

/-- **A global's initialiser serialises to `Clean8` bytes** under `ModF4`. -/
theorem iniClean8_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (g : global dtyp) (hg : g ∈ q.m_globals) :
    ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes g.g_typ (Equiv.Ops.GInitF4.iniOf g).1 none = .raise_ret bs →
      ∀ mb ∈ bs, Clean8 mb := by
  intro bs hbs
  have hnp := ser_noPtr (clean_iniOf hM hg) hbs
  obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
  obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  have hini := Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok g hg
  have hbs' : bs = (Equiv.Ops.GInitF4.iniOf g).2 := by
    obtain ⟨-, -, -, hb1, -⟩ := hini
    rw [hb1] at hbs; cases hbs; rfl
  subst hbs'
  let s : FusedS := (initial_state, ((Vellvm.Semantics.Handlers.Stack.stack_frame.Build_stack_frame Maps.empty none none, []), Maps.empty))
  rcases hM.ok g hg with ⟨ha, hbt⟩ | ⟨ha, hbt⟩
  · obtain ⟨v, bs', w, t, hgi, -, -, hgood, hbr⟩ :=
      Equiv.Ops.GInitF4.ginit_of_const (H := LLVM2Lean.IR.Mem) Equiv.Bridge.PtrMap.empty g e c he hc (ha e he) hbt
    have hT := Equiv.Ops.MemInvInitF4.bitsTy_of_byteTy (Equiv.Bridge.toTy?_sound hgood.1) hbt
    obtain ⟨-, e2⟩ := Equiv.Ops.GInitF4.GInit.unique s hgi hini
    rw [← e2] at hnp ⊢
    exact clean8_of_bytesRel hbr (Equiv.Ops.MemInvInitF4.encode_bits t hT w) hnp
  · obtain ⟨v, bs', w, t, hgi, -, -, hgood, hbr⟩ :=
      Equiv.Ops.GInitF5.ginit_of_const5 (H := LLVM2Lean.IR.Mem) Equiv.Bridge.PtrMap.empty g e c he hc (ha e he) hbt
    have hT := Equiv.Ops.MemInvInitF4.bitsTy_of_memTyD5 (Equiv.Bridge.toTy?_sound hgood.1) hbt
    obtain ⟨-, e2⟩ := Equiv.Ops.GInitF4.GInit.unique s hgi hini
    rw [← e2] at hnp ⊢
    exact clean8_of_bytesRel hbr (Equiv.Ops.MemInvInitF4.encode_bits t hT w) hnp

/-- **`OwnClean8` at the entry state `s0`** (`vpre_split`). -/
theorem ownClean8_s0 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    OwnClean8 (Equiv.Ops.memV s0.1) := by
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Ops.MemInvInitF4.vpre_split hM hba hV
  refine ownClean8_stores hS.stores ?_ (ownClean8_allocs hS.allocsG (ownClean8_allocs hS.allocsD ownClean8_a4))
  intro w hw bs hbs
  rw [hS.ws_eq] at hw
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
  exact iniClean8_of_modF4 hM _ (List.of_mem_zip hgy).1 bs hbs

/-- **`MemPtrsLive6` at a `VMainEntry`, any arity**: `memPtrsLive6_entry0` without its premise on
`@main`'s arguments, which the proof does not read (the varargs block is Vellvm-only by `hva`,
whatever its type). For `EntryF6Init`, whose `MemF6InitMain0` does not fix `@main`'s arity. -/
theorem memPtrsLive6_entry_va (q : mcfg dtyp) (m : LLVM2Lean.IR.Module) (F : FTab) (fv : dvalue)
    (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : VPos) (μ0 : Equiv.Bridge.MemMap)
    (mem : LLVM2Lean.IR.Mem) (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) (he : Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0)
    (h4 : Equiv.Whole.GlueF4.PinF4 q F s0 a)
    (hv1 : Equiv.Bridge.VOnly μ0.ι μ0.vo 1) (hv2 : Equiv.Bridge.VOnly μ0.ι μ0.vo 2)
    (hva : ∀ va aid, x0.top.va = some va → Equiv.Bridge.VPtr.aid? va = some aid →
      Equiv.Bridge.VOnly μ0.ι μ0.vo aid) :
    MemPtrsLive6 μ0 x0 mem := by
  obtain ⟨hV, -, -, -⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := he
  have hO := ownClean8_s0 hM hba hV
  have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
    cases vs <;> rfl
  obtain ⟨a', w, hv, hrd⟩ := alloca_read _ 1 none hnv (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA)
  cases hv
  have hw : Equiv.Bridge.VOnly μ0.ι μ0.vo w := hva _ w rfl rfl
  have hp := Equiv.Ops.MemInvInitF4.store_pres _ _ a' w _ (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  intro z mb o hr hn
  have e := (hp z).1
  change read_byte_raw_mem (Equiv.Ops.memV σ2) z = _ at hr
  rw [hr] at e
  cases h1 : read_byte_raw_mem (Equiv.Ops.memV σ1) z with
  | none => rw [h1] at e; cases e
  | some b1 =>
    rw [h1] at e
    have eo : b1.2 = o := (Option.some.inj e).symm
    rcases hrd z b1 h1 with h0 | rfl
    · obtain ⟨w', hw', hcl⟩ := hO z b1 h0
      have hnw' := hn w' (eo ▸ hw')
      have hne : ¬ w' = w := fun h => hnw' (h ▸ hw)
      have e2 := (hp z).2 w' (by rw [h1]; exact congrArg some hw') hne
      rw [hr, h1] at e2
      cases e2
      refine memPtrsByte6_int _ _ _ (hcl ?_).1 (hcl ?_).2 <;>
        rintro (rfl | rfl) <;> first | exact hnw' hv1 | exact hnw' hv2
    · exact (hn w eo.symm hw).elim

/-- **`MemPtrsLive6` at the entry of `i32 @main()`**: `MemPtrsF6Defs.memPtrsLive6_entry0_stmt`. -/
theorem memPtrsLive6_entry0 : MemPtrsF6Defs.memPtrsLive6_entry0_stmt :=
  fun q m F fv a s0 x0 μ0 mem hM hba he h4 _ hv1 hv2 hva =>
    memPtrsLive6_entry_va q m F fv a s0 x0 μ0 mem hM hba he h4 hv1 hv2 hva

/-- `build_main_args`' bytes: every pointer is `(16, some [2])`, and every allocation id is `2`, by
evaluation. -/
def a4Ok (mb : memory_byte) : Bool :=
  (mbPtrs mb).all (fun p => decide (p.1.toInt = 16) && match p.2 with | some [k] => k.toNat == 2 | _ => false) &&
    (GlueF4.mbAids mb).all (fun k => k.toNat == 2)

theorem a4_bytes : (Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4)).all
    (fun p => a4Ok p.2.1) = true := by decide +kernel

theorem a4Ok_read {z : Z} {b : memory_byte × Option N}
    (h : read_byte_raw_mem (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) z = some b) :
    (∀ p ∈ mbPtrs b.1, p.2 = some [N.ofNat 2]) ∧ ∀ k ∈ GlueF4.mbAids b.1, k = N.ofNat 2 := by
  have := List.all_eq_true.1 a4_bytes _ (Equiv.Bridge.IM_mem_elements h)
  simp only [a4Ok, Bool.and_eq_true, List.all_eq_true] at this
  have h2 : (N.ofNat 2).toNat = 2 := by decide
  refine ⟨fun p hp => ?_, fun k hk => Equiv.Bridge.Num.N_toNat_inj
    ((by simpa using this.2 k hk : k.toNat = 2).trans h2.symm)⟩
  have hp' := (this.1 p hp).2
  revert hp'
  rcases p with ⟨pa, _ | _ | ⟨k, _ | _⟩⟩ <;> simp
  intro hk
  exact Equiv.Bridge.Num.N_toNat_inj ((by simpa using hk : k.toNat = 2).trans h2.symm)

/-- **`MemPtrsLive6` at the entry of `i32 @main(i32, ptr)`**: Vellvm's memory is `s0`'s
(`callSt` pushes a frame and bumps the provenance counter). A byte not owned by `argv` is clean; an
`argv` byte is `build_main_args`' (`ArgsBytes`), whose pointers name allocation 2, a mapped global
block that is alive, visible and unpadded (`hA`, `RelF6EntryProof`'s lock premises for `argv`'s
string). Holds at every map `μ0` and log. -/
theorem memPtrsLive6_entry_argc {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 q m) (hba : mcfg_block_addresses q = []) {s0 : FusedS}
    (hV : Equiv.Ops.MemInvInitF4.VPre q s0) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (pv : ptr) (μ0 : Equiv.Bridge.MemMap) (mem : LLVM2Lean.IR.Mem)
    (hA : ∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ mem.meta? b = some k ∧
      (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
      ∀ o, μ0.pad b o = false) :
    MemPtrsLive6 μ0 (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) mem := by
  have hO := ownClean8_s0 hM hba hV
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Ops.MemInvInitF4.vpre_split hM hba hV
  intro z mb o hr _
  change read_byte_raw_mem (Equiv.Ops.memV s0.1) z = _ at hr
  obtain ⟨w, hw, hcl⟩ := hO z _ hr
  simp only at hw
  subst hw
  by_cases ha : w = N.ofNat 1 ∨ w = N.ofNat 2
  · have h4 := (hS.args z mb w ha).1 hr
    obtain ⟨hp, hk⟩ := a4Ok_read h4
    obtain ⟨b, r, k, hb, hk', hkd, hlv, hhd, hpd⟩ := hA
    refine ⟨fun p hpm => .inl ⟨_, hp p hpm⟩, fun aid haid => ?_⟩
    obtain rfl := hk aid haid
    exact ⟨.inl ⟨b, r, k, hb, hk', hkd⟩, fun _ => ⟨b, r, k, hb, hk', hlv, hhd, hpd⟩⟩
  · exact memPtrsByte6_int _ _ _ (hcl ha).1 (hcl ha).2

end Equiv.Whole.MemPtrsEntryF6
