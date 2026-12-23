import Equiv.Whole.PutsStrF6

/-!
# The owner of the byte a successful `i8` load reads

Vellvm-only inversion for `puts`' scan.
Vellvm's `Read_byte (x, some [aid])` reads the raw byte at `x` and checks
`access_allowed (some [aid]) aid'` on its owner `aid'`: an unmapped address or an owner `some a`
with `a ≠ aid` is UB (`Equiv.Ops.read_byte_notOwned`), and an owner `none` (a wildcard byte) is
allowed. So:

* `load_i8_owner` (`runMemE` level, next to `LibIOF4.Puts.load_i8_notOwned_ub`): if the `i8` load
  through `(x, some [aid])` returns, every raw byte at `x` has owner `none` or `some aid`, and there
  is one.
* `strByteLoad_owner` (the scan's form): if `GlueF4.strByteLoad (a, some [aid]) k` runs to some
  `d` (`RunsTo`, any final state), the raw byte at `a + k` has owner `none` or `some aid`.
* `owner_some_of_memRel`: under `MemRel μ s m`, no raw byte has owner `none` (`MemRel.bytesV`:
  both of its cases give `some`). No invariant is added; `MemRel` is the one `MemF6`/`Mid6` carry.
* `strByteLoad_owner_memRel`: the two together, owner `some aid` exactly.

`putsObs_logged_own` (`AARelocObsLogged`) takes `aid' = some aid` with `sp.2 = some [aid]`, so
`PutsByteOwned` follows at a scanned byte whose `i8` load runs (the `hk` binder on
`PutsScanOk`/`RelocLinkPuts`).

Rule 6: `PutsByteOwnerF6Examples`.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.MemoryBytes
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.PutsByteOwnerF6

open Equiv.Bridge Equiv.Ops Equiv.Sim.VInstr Equiv.Whole.RunHypF3

set_option autoImplicit false

/-- **A returning `i8` load reads a byte of `aid` or a wildcard byte** (Vellvm only). -/
theorem load_i8_owner (s : VState) (x : Z) (aid : N)
    (hok : ∀ msg, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (x, some [aid])))) s ≠ raiseUB msg) :
    (∃ mb aid', read_byte_raw_mem (memV s) x = some (mb, aid')) ∧
    ∀ mb aid', read_byte_raw_mem (memV s) x = some (mb, aid') → aid' = none ∨ aid' = some aid := by
  constructor
  · cases hr : read_byte_raw_mem (memV s) x with
    | none =>
      obtain ⟨msg, h⟩ := Equiv.Whole.LibIOF4.Puts.load_i8_notOwned_ub s x aid (.inl hr)
      exact absurd h (hok msg)
    | some p => exact ⟨p.1, p.2, rfl⟩
  · intro mb aid' hr
    cases aid' with
    | none => exact .inl rfl
    | some a =>
      by_cases ha : a = aid
      · exact .inr (ha ▸ rfl)
      · obtain ⟨msg, h⟩ :=
          Equiv.Whole.LibIOF4.Puts.load_i8_notOwned_ub s x aid (.inr ⟨mb, a, hr, ha⟩)
        exact absurd h (hok msg)

/-- `strByteLoad`'s load is UB-free when it runs: a raising `i8` load cannot `RunsTo` a value. -/
theorem strByteLoad_noUB {F : FTab} {a : Z} {pr : Option (List N)} {k : Nat} {s s' : FusedS}
    {d : dvalue} (hrun : RunsTo F (Equiv.Whole.GlueF4.strByteLoad (a, pr) (Z.of_nat k)) s d s') :
    ∀ msg, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
      (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (vptr (Z.ofInt (a.toInt + (k : Int)), pr)))) s.1 ≠ raiseUB msg := by
  intro msg hub
  have h0 := hrun (VRunner (mcfg_ctx F) dvalue) rfl (fun v => Ret v)
  have hp : ptr_byte_offset (a, pr) (Z.of_nat k) =
      Vellvm.Semantics.EOU.raise_ret (Z.ofInt (a.toInt + (k : Int)), pr) := by
    simp only [ptr_byte_offset, Equiv.Bridge.byte_alloc_size]
    show Vellvm.Semantics.EOU.raise_ret _ = _
    congr 2
    apply Z.toInt_inj
    simp [Z.toInt_ofInt, Z.toInt_of_N, Vellvm.Semantics.Interfaces.IPtr.to_Z,
      Equiv.Bridge.Num.Z_of_nat_toInt]
    rfl
  unfold Equiv.Whole.GlueF4.strByteLoad at h0
  have hz : (Vellvm.Semantics.Interfaces.IPtr.from_Z (Z.of_nat k) : Vellvm.Semantics.EOU.EOU Z) =
      Vellvm.Semantics.EOU.raise_ret (Z.of_nat k) := rfl
  rw [hz] at h0
  simp only [EOU_to_itree, pure_bind] at h0
  rw [hp] at h0
  simp only [pure_bind] at h0
  change TauTo (VRun (mcfg_ctx F) (ITree.bind (Vis (memE (Load (DTYPE_Base (DTYPE_I 8))
    (vptr (Z.ofInt (a.toInt + (k : Int)), pr)))) Ret) (fun v => Ret v)) s) _ at h0
  rw [bind_vis, VRun_mem_bind, hub] at h0
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, ITree.bind_vis,
    VRunner, VRun_ret] at h0
  exact TauTo.not_vis_ret h0

/-- **The byte `puts` scans at `k`, when its `i8` load runs** (Vellvm only): the raw byte at
`a + k` exists and its owner is `none` or `some aid`. -/
theorem strByteLoad_owner {F : FTab} {a : Z} {aid : N} {k : Nat} {s s' : FusedS} {d : dvalue}
    (hrun : RunsTo F (Equiv.Whole.GlueF4.strByteLoad (a, some [aid]) (Z.of_nat k)) s d s') :
    (∃ mb aid', read_byte_raw_mem (memV s.1) (Z.ofInt (a.toInt + (k : Int))) = some (mb, aid')) ∧
    ∀ mb aid', read_byte_raw_mem (memV s.1) (Z.ofInt (a.toInt + (k : Int))) = some (mb, aid') →
      aid' = none ∨ aid' = some aid :=
  load_i8_owner s.1 _ aid (strByteLoad_noUB hrun)

/-- **Under `MemRel`, every raw byte has an owner** (`MemRel.bytesV`; no wildcard bytes). -/
theorem owner_some_of_memRel {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (h : MemRel μ s m)
    {z : Z} {mb : memory_byte} {aid' : Option N}
    (hr : read_byte_raw_mem (memV s) z = some (mb, aid')) : ∃ a, aid' = some a := by
  rcases h.bytesV z mb aid' hr with ⟨a, ha, -⟩ | ⟨a, -, -, -, ha, -⟩
  · exact ⟨a, ha⟩
  · exact ⟨a, ha⟩

/-- **The owner of the byte `puts` scans at `k`** (`strByteLoad_owner` under `MemRel`): if its `i8`
load runs, every raw read at `a + k` has owner `some aid`. -/
theorem strByteLoad_owner_memRel {F : FTab} {μ : MemMap} {m : LLVM2Lean.IR.Mem} {a : Z} {aid : N}
    {k : Nat} {s s' : FusedS} {d : dvalue} (h : MemRel μ s.1 m)
    (hrun : RunsTo F (Equiv.Whole.GlueF4.strByteLoad (a, some [aid]) (Z.of_nat k)) s d s')
    {mb : memory_byte} {aid' : Option N}
    (hr : read_byte_raw_mem (memV s.1) (Z.ofInt (a.toInt + (k : Int))) = some (mb, aid')) :
    aid' = some aid := by
  rcases (strByteLoad_owner hrun).2 mb aid' hr with rfl | e
  · obtain ⟨_, e⟩ := owner_some_of_memRel h hr; cases e
  · exact e

end Equiv.Whole.PutsByteOwnerF6
