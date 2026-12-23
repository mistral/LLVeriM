import Equiv.Ops.MemInv
import Equiv.Ops.MemInvInit

/-!
# Vellvm-only allocations in `MemInv`

`MemMap.vo` (`Bridge/Mem.lean`, `VOnly`) is a ghost set of Vellvm allocation ids with no
LLVM2Lean counterpart. `MemRel` leaves their bytes and frame entries unconstrained. This file gives
the events that create and fill them, with LLVM2Lean's memory unchanged:

* `MemMap.addVo μ aid` adds `aid` to the set; it is an extension (`MemMap.le_addVo`).
* `MemRel.alloc_vonly` / `MemInv.alloca_vonly`: a Vellvm `alloca` into the innermost frame (above
  the globals') whose block LLVM2Lean does not allocate. The fresh id (`next_provenance`) goes to
  `vo`, and the returned pointer is `VOnly`.
* `MemInv.push_vonly`: a push on both sides, then such an `alloca` on Vellvm's side. This is
  `@main`'s entry when `@main` takes no parameter: `push_call_frame` allocates the varargs block
  `mainVaT` (`Sim/VVarargs.lean`) which LLVM2Lean does not have.
* `MemRel.write_vonly` / `MemInv.write_bytes_vonly` / `MemInv.store_vonly`: a Vellvm write through
  a `VOnly` pointer (the varargs store), LLVM2Lean unchanged.
* `MemInv.main_varargs`: the three composed (push, `alloca`, store), the shape of `va_ok`.

* `MemRel.alloc_vonly_singleton` / `MemInv.alloca_vonly_global`: the same `alloca` while Vellvm's
  only frame is the globals' (`build_main_args`'s `argv` array and its strings, allocated before
  `@main`'s push, when `@main` takes no parameter so LLVM2Lean allocates no `argv`). Their stores
  are `MemInv.store_vonly`, which needs no frame shape.
* `PtrRel.not_vonly` / `ValRel.ptr_not_vonly`: a pointer related to an LLVM2Lean pointer is never
  Vellvm-only, so the bytes and frame entries `MemRel` leaves unconstrained are unreachable through
  related values.

Equations only; the axioms are propext, Classical.choice and Quot.sound.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)
open Vellvm.Semantics.LLVMEvents (Alloca Store MemPush)
open LLVM2Lean.IR (Mem)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `μ` with `aid` added to the Vellvm-only set. -/
def _root_.Equiv.Bridge.MemMap.addVo (μ : MemMap) (aid : N) : MemMap :=
  { μ with vo := fun x => x == aid || μ.vo x }

theorem _root_.Equiv.Bridge.MemMap.addVo_vonly (μ : MemMap) {aid : N}
    (h : μ.ι.blockOf aid = none) : VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid :=
  ⟨by simp [MemMap.addVo], h⟩

/-- Adding a Vellvm-only id is an extension. -/
theorem _root_.Equiv.Bridge.MemMap.le_addVo (μ : MemMap) (aid : N) : μ.Le (μ.addVo aid) :=
  ⟨fun _ _ h => h, fun _ _ _ => rfl, rfl, fun x hx => ⟨by simp [MemMap.addVo, hx.1], hx.2⟩⟩

/-- `ProvBound` with the next id added to `vo`, once the counter has reached it. -/
theorem ProvBound.addVo {μ : MemMap} {s s' : VState} (h : ProvBound μ s)
    (hc : (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance).toNat ≤
      s'.state_provenance.toNat) :
    ProvBound (μ.addVo (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)) s' := by
  have hgt := next_provenance_toNat_gt s.state_provenance
  refine ⟨fun x e he => ?_, fun x hx => ?_⟩
  · have := h.1 x e he; omega
  · simp only [MemMap.addVo, Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with rfl | hx
    · exact hc
    · have := h.2 x hx; omega

/-- With a Vellvm frame above the globals', LLVM2Lean has a frame (`MemRel.frames`). -/
theorem frames_ne_nil_of_snoc {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m) {fs f}
    (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) : m.frames ≠ [] := by
  obtain ⟨fs0, g, h6a, h6b, -⟩ := hmem.frames
  rw [hst] at h6a
  intro hm
  rw [hm] at h6b
  cases h6b
  simp only [framesV, List.nil_append, List.cons.injEq] at h6a
  exact GlobalsNotHeap.framesV_ne_nil fs h6a.2

/-- **A Vellvm-only stack allocation**: Vellvm adds `bytes` at fresh addresses under the unmapped
id `aid` to its innermost frame `f` (above the globals'); LLVM2Lean does nothing. `MemRel` holds
with `aid` added to `vo`. -/
theorem _root_.Equiv.Bridge.MemRel.alloc_vonly {μ : MemMap} {s : VState} {m : Mem}
    (hmem : MemRel μ s m) (aid : N) (haid : μ.ι.blockOf aid = none) (addr : Z)
    (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none)
    {fs f} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f) :
    MemRel (μ.addVo aid) (s.allocStack aid addr bytes) m := by
  have hle := μ.le_addVo aid
  have hvn : VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid := μ.addVo_vonly haid
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs0, g, h6a, h6b, h6c⟩, h7⟩ := hmem
  refine ⟨h1, h2, fun a mb aid' ha => ?_, fun x b base k o hx hk hl ho => ?_, h5, ?_, ?_⟩
  · -- bytesV
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in s aid addr bytes j hj] at ha
      cases ha
      exact .inl ⟨aid, rfl, hvn⟩
    · have hout : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) :=
        fun j hj he => hin ⟨j, hj, he⟩
      rw [read_allocStack_out s aid addr bytes a hout] at ha
      rcases h3 a mb aid' ha with ⟨x, e1, hvx⟩ | ⟨x, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact .inl ⟨x, e1, hle.vo x hvx⟩
      · refine .inr ⟨x, b, base, k, e1, e2, e3, e4, e5, fun hl => ?_, e7, e8⟩
        have := e6 hl
        split at this
        · rename_i hc; simp only [hc, ite_true]; exact CellRel.mono hle this
        · rename_i hc; simp only [hc, ite_false]; exact this
  · -- bytesL: the mapped bytes were present, so outside the fresh range
    obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
    refine ⟨mb, ?_⟩
    rw [read_allocStack_out]; · exact hmb
    intro j hj he; rw [he, hfree j hj] at hmb; cases hmb
  · -- frames: the new pointers are Vellvm-only
    rw [hst] at h6a
    cases fs0 with
    | nil =>
      simp only [framesV, List.nil_append, List.cons.injEq] at h6a
      exact absurd h6a.2 (GlobalsNotHeap.framesV_ne_nil fs)
    | cons f0 fs' =>
    simp only [framesV, List.cons_append, List.cons.injEq] at h6a
    obtain ⟨hf0e, hfs⟩ := h6a
    subst hf0e
    generalize hmf : m.frames = mf at h6b
    cases h6b with
    | @cons _ fr _ frs hf0 hrest =>
    refine ⟨((allocPtrs aid addr bytes.length).reverse ++ f) :: fs', g, ?_, ?_,
      GlobalFrame.mono hle.ι hle.vo h6c⟩
    · rw [allocStack_frames s aid addr bytes hst, hfs]; rfl
    · refine .cons ⟨fun p hp => ?_, fun b hb hsz => ?_⟩
        (ListRel_frames_mono hle.ι hle.vo (fun _ _ _ _ h => h) hrest)
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
          exact .inl ⟨aid, rfl, hvn⟩
        · rcases hf0.toL p hp with ⟨x, a1, v⟩ | ⟨x, b, base, a1, a2, a3⟩
          · exact .inl ⟨x, a1, hle.vo x v⟩
          · exact .inr ⟨x, b, base, a1, a2, a3⟩
      · obtain ⟨p, hp, x, base, a1, a2⟩ := hf0.toV b hb hsz
        exact ⟨p, List.mem_append_right _ hp, x, base, a1, a2⟩
  · -- heap: unchanged
    rw [allocStack_heap]; exact h7

/-- **`alloca` on Vellvm's side only keeps `MemInv`**, LLVM2Lean's memory unchanged: the fresh id
joins `vo`, and the returned pointer is `VOnly`. The allocation goes to the innermost frame, which
is above the globals' (`hst`). -/
theorem MemInv.alloca_vonly {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {fs f} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Snoc fs f)
    {s' : VState} {v}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s', v)) :
    ∃ addr aid, v = vptr (addr, some [aid]) ∧ μ.Le (μ.addVo aid) ∧ MemInv (μ.addVo aid) s' m ∧
      VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid := by
  have hfr := frames_ne_nil_of_snoc h.rel hst
  have hvf := VFrameBytes.alloca h.rel h.prov h.vframes hfr dt n align hv hr
  have hvh := VHeapBytes.alloca h.rel h.prov h.vheap dt n align hv hr
  have hg := GlobalsNotHeap.alloca h.rel h.globs hfr dt n align hv hr
  rw [AllocaAux.alloca_run dt n align s hv] at hr
  cases hr
  have hm0 : MemRel μ { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance } m :=
    MemRel.of_memory_stack (s := s) rfl h.rel
  refine ⟨_, _, rfl, μ.le_addVo _, ⟨MemRel.alloc_vonly hm0 _ h.prov.fresh _ _
      (fun i _ => AllocaAux.next_key_fresh _ _ i) hst,
    h.prov.addVo (Nat.le_refl _), hvf, hvh, h.wf, h.heapNotDead, hg,
    h.copyStack⟩, μ.addVo_vonly h.prov.fresh⟩

/-- **Push, then a Vellvm-only `alloca`** in the new frame (`@main`'s varargs block): Vellvm's
`MemPush` and `alloca` against LLVM2Lean's `pushFrame`. -/
theorem MemInv.push_vonly {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s1 : VState} {v}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s.push = .raise_ret (s1, v)) :
    ∃ addr aid, v = vptr (addr, some [aid]) ∧ μ.Le (μ.addVo aid) ∧
      MemInv (μ.addVo aid) s1 m.pushFrame ∧ VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid :=
  h.push.alloca_vonly dt n align hv (f := []) rfl hr

/-- **A Vellvm write into a Vellvm-only allocation** (all of whose bytes are `aid`'s): `MemRel`
holds with the same `μ`, LLVM2Lean unchanged. -/
theorem _root_.Equiv.Bridge.MemRel.write_vonly {μ : MemMap} {s : VState} {m : Mem}
    (hmem : MemRel μ s m) {aid : N} (hvo : VOnly μ.ι μ.vo aid) (a : Z) (bs : List memory_byte)
    (hown : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i))) :
    MemRel μ (VState.setMem s (setRange (memV s) aid a.toInt bs)) m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hmem
  refine ⟨h1, h2, fun z mb aid' hz => ?_, fun x b base k o hx hk hl ho => ?_, h5, h6, h7⟩
  · change read_byte_raw_mem (setRange (memV s) aid a.toInt bs) z = _ at hz
    rw [find_setRange] at hz
    split at hz
    · cases hz; exact .inl ⟨aid, rfl, hvo⟩
    · exact h3 z mb aid' hz
  · obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
    change ∃ mb, read_byte_raw_mem (setRange (memV s) aid a.toInt bs) _ = _
    rw [find_setRange]
    split
    · rename_i hr
      exfalso
      obtain ⟨mb0, h0⟩ := hown ((Z.ofInt (base.toInt + o)).toInt - a.toInt).toNat (by omega)
      have hz' : Z.ofInt (a.toInt + (((Z.ofInt (base.toInt + o)).toInt - a.toInt).toNat : Nat)) =
          Z.ofInt (base.toInt + o) := by
        rw [show a.toInt + (((Z.ofInt (base.toInt + o)).toInt - a.toInt).toNat : Nat) =
          (Z.ofInt (base.toInt + o)).toInt by omega]
        exact Equiv.Bridge.Num.Z_ofInt_toInt _
      rw [hz'] at h0
      change read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) _ = _ at h0
      rw [hmb] at h0
      cases h0
      exact VOnly.not_mapped hx hvo
    · exact ⟨mb, hmb⟩

/-- **`write_bytes` through a Vellvm-only pointer keeps `MemInv`**, LLVM2Lean unchanged. -/
theorem MemInv.write_bytes_vonly {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    {aid : N} (hvo : VOnly μ.ι μ.vo aid) (a : Z) (bs : List memory_byte) {s' : VState} {u : Unit}
    (hr : runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u)) : MemInv μ s' m := by
  have hvh := h.vheap.of_write_bytes h.rel a aid bs hr
  have hg := write_bytes_globs h.rel a aid bs hr h.globs
  obtain ⟨hvf, hpr⟩ := write_bytes_inv h.rel a aid bs hr h.vframes
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s) aid (Z.ofInt (a.toInt + i))
  · rw [runMemE_write_bytes s a aid bs hall] at hr
    cases hr
    exact ⟨h.rel.write_vonly hvo a bs hall, h.prov.of_prov hpr, hvf, hvh, h.wf, h.heapNotDead, hg,
      h.copyStack⟩
  · obtain ⟨i, hi, hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (a.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s a aid bs
      (fun i _ => h.rel.owned_or_not aid _) ⟨i, hi, (h.rel.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hr; cases hr

/-- **A Vellvm `store` through a Vellvm-only pointer keeps `MemInv`** (the varargs store). -/
theorem MemInv.store_vonly {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (addr : Z) {aid : N} (hvo : VOnly μ.ι μ.vo aid)
    (v : Vellvm.Semantics.DynamicValues.dvalue) {s' : VState} {u : Unit}
    (hr : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s = .raise_ret (s', u)) :
    MemInv μ s' m := by
  obtain ⟨bs, hw⟩ := runMemE_store_write s dt addr aid v hr
  exact h.write_bytes_vonly hvo addr bs hw

/-- **`@main`'s varargs entry** (`push_call_frame` for `define i32 @main()`, `Sim/VVarargs.va_ok`):
Vellvm pushes a frame, allocates the varargs block and stores the arguments into it; LLVM2Lean
pushes a frame. `MemInv` holds after, at an extension of `μ`. -/
theorem MemInv.main_varargs {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) s.push = .raise_ret (s1, va))
    (v : Vellvm.Semantics.DynamicValues.dvalue) {s2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) s1 = .raise_ret (s2, u)) :
    ∃ μ', μ.Le μ' ∧ MemInv μ' s2 m.pushFrame := by
  obtain ⟨addr, aid, rfl, hle, hi, hvo⟩ := h.push_vonly dt n align hv hr1
  exact ⟨_, hle, hi.store_vonly dt addr hvo v hr2⟩

/-! ## Related pointers are never Vellvm-only -/

/-- **A related pointer is not Vellvm-only**: `PtrRel` with an allocation id needs `ι` to map it
(`.alloc`), and `VOnly` needs it unmapped. -/
theorem _root_.Equiv.Bridge.PtrRel.not_vonly {ι : PtrMap} {vo : N → Bool} {p : VPtr} {q : LLVM2Lean.IR.PPtr}
    (h : PtrRel ι p q) {aid : N} (ha : VPtr.aid? p = some aid) : ¬ VOnly ι vo aid := by
  cases h with
  | alloc a aid' b base hb =>
    simp only [VPtr.aid?, Option.some.injEq] at ha; subst ha
    exact VOnly.not_mapped hb
  | nullBlock => simp [VPtr.aid?] at ha
  | noprovNil => simp [VPtr.aid?] at ha
  | noprovWild => simp [VPtr.aid?] at ha
  | nullBlockWild => simp [VPtr.aid?] at ha

/-- `PtrRel.not_vonly` as `¬ VOnlyPtr`. -/
theorem _root_.Equiv.Bridge.PtrRel.not_vonlyPtr {ι : PtrMap} {vo : N → Bool} {p : VPtr} {q : LLVM2Lean.IR.PPtr}
    (h : PtrRel ι p q) : ¬ VOnlyPtr ι vo p := fun ⟨_, ha, hv⟩ => h.not_vonly ha hv

/-- **A related pointer value is not Vellvm-only** (the scalar `ValRel.ptr` case). -/
theorem _root_.Equiv.Bridge.ValRel.ptr_not_vonly {ι : PtrMap} {vo : N → Bool} {p : VPtr} {w : LLVM2Lean.IR.Val}
    {dt : Vellvm.Syntax.DynamicTypes.dtyp}
    (h : ValRel ι dt (.DVALUE_Base (.DVALUE_Pointer p)) w) : ¬ VOnlyPtr ι vo p := by
  cases h with
  | ptr _ q hp => exact hp.not_vonlyPtr

/-! ## Vellvm-only allocations in the globals' frame (`build_main_args`) -/

/-- **A Vellvm-only allocation in the globals' frame**: Vellvm adds `bytes` at fresh addresses under
the unmapped id `aid` to its only frame (the globals'); LLVM2Lean does nothing. `MemRel` holds with
`aid` added to `vo`. -/
theorem _root_.Equiv.Bridge.MemRel.alloc_vonly_singleton {μ : MemMap} {s : VState} {m : Mem}
    (hmem : MemRel μ s m) (aid : N) (haid : μ.ι.blockOf aid = none) (addr : Z)
    (bytes : List memory_byte)
    (hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (Z.ofInt (addr.toInt + i)) =
        none)
    {g} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g) :
    MemRel (μ.addVo aid) (s.allocStack aid addr bytes) m := by
  have hle := μ.le_addVo aid
  have hvn : VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid := μ.addVo_vonly haid
  obtain ⟨h1, h2, h3, h4, h5, ⟨fs0, g0, h6a, h6b, h6c⟩, h7⟩ := hmem
  rw [hst] at h6a
  have hfs : fs0 = [] ∧ g0 = g := by
    cases fs0 with
    | nil => simp [framesV] at h6a; exact ⟨rfl, h6a.symm⟩
    | cons _ fs => simp [framesV] at h6a
  obtain ⟨rfl, hgg⟩ := hfs
  rw [hgg] at h6c
  refine ⟨h1, h2, fun a mb aid' ha => ?_, fun x b base k o hx hk hl ho => ?_, h5, ?_, ?_⟩
  · -- bytesV
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [read_allocStack_in s aid addr bytes j hj] at ha
      cases ha
      exact .inl ⟨aid, rfl, hvn⟩
    · have hout : ∀ j : Nat, j < bytes.length → a ≠ Z.ofInt (addr.toInt + j) :=
        fun j hj he => hin ⟨j, hj, he⟩
      rw [read_allocStack_out s aid addr bytes a hout] at ha
      rcases h3 a mb aid' ha with ⟨x, e1, hvx⟩ | ⟨x, b, base, k, e1, e2, e3, e4, e5, e6, e7, e8⟩
      · exact .inl ⟨x, e1, hle.vo x hvx⟩
      · refine .inr ⟨x, b, base, k, e1, e2, e3, e4, e5, fun hl => ?_, e7, e8⟩
        have := e6 hl
        split at this
        · rename_i hc; simp only [hc, ite_true]; exact CellRel.mono hle this
        · rename_i hc; simp only [hc, ite_false]; exact this
  · -- bytesL: the mapped bytes were present, so outside the fresh range
    obtain ⟨mb, hmb⟩ := h4 x b base k o hx hk hl ho
    refine ⟨mb, ?_⟩
    rw [read_allocStack_out]; · exact hmb
    intro j hj he; rw [he, hfree j hj] at hmb; cases hmb
  · -- frames: LLVM2Lean has none; the new pointers of the globals' frame are Vellvm-only
    refine ⟨[], (allocPtrs aid addr bytes.length).reverse ++ g, ?_, ?_, fun p hp => ?_⟩
    · rw [allocStack_frames_singleton s aid addr bytes hst]; rfl
    · generalize m.frames = frs at h6b; cases h6b; exact .nil
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
        exact .inl ⟨aid, rfl, hvn⟩
      · exact GlobalFrame.mono hle.ι hle.vo h6c p hp
  · -- heap: unchanged
    rw [allocStack_heap]; exact h7

/-- **`alloca` on Vellvm's side only, in the globals' frame, keeps `MemInv`** (`build_main_args`'s
allocations before `@main`'s push), LLVM2Lean's memory unchanged: the fresh id joins `vo`, and the
returned pointer is `VOnly`. -/
theorem MemInv.alloca_vonly_global {μ : MemMap} {s : VState} {m : Mem} (h : MemInv μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {g} (hst : Memory_stack_frame_stack (state_memory_stack s) = .Singleton g)
    {s' : VState} {v}
    (hr : runMemE (handle_memoryM (Alloca dt n align)) s = .raise_ret (s', v)) :
    ∃ addr aid, v = vptr (addr, some [aid]) ∧ μ.Le (μ.addVo aid) ∧ MemInv (μ.addVo aid) s' m ∧
      VOnly (μ.addVo aid).ι (μ.addVo aid).vo aid := by
  rw [AllocaAux.alloca_run dt n align s hv] at hr
  cases hr
  have haid := h.prov.fresh
  have hnew : ∀ a mb, read_byte_raw_mem (memV s) a ≠
      some (mb, some (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance)) :=
    fun a mb hb => by
      rcases h.rel.bytesV a mb _ hb with ⟨aid, e1, hv⟩ | ⟨aid, b, base, k, e1, e2, -⟩
      · cases e1; have := hv.1; rw [h.prov.fresh_vo] at this; cases this
      · cases e1
        rw [haid] at e2; cases e2
  have hfrq : ∀ i : Nat, read_byte_raw_mem (memV s) (Z.ofInt
      ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        s.state_memory_stack.Memory_stack_memory (match align with
          | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
          | some a => a)).toInt + i)) = none :=
    fun i => AllocaAux.next_key_fresh _ _ i
  have hprov := h.prov.addVo (s' := { state_memory_stack := s.state_memory_stack, state_provenance :=
      Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance }) (Nat.le_refl _)
  have hvh := h.vheap
  have hgl := h.globs
  have hvf := h.vframes
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance = aid
    at haid hnew hprov ⊢
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.state_memory_stack.Memory_stack_memory _ = addr at hfrq ⊢
  generalize Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN n (generate_poison_bytes dt)) = bytes
  let s0 : VState := { state_memory_stack := s.state_memory_stack, state_provenance := aid }
  have hm0 : MemRel μ s0 m := MemRel.of_memory_stack (s := s) (s' := s0) rfl h.rel
  have hfree : ∀ i < bytes.length,
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack s0)) (Z.ofInt (addr.toInt + i)) =
        none := fun i _ => hfrq i
  refine ⟨_, _, rfl, μ.le_addVo _, ⟨MemRel.alloc_vonly_singleton hm0 aid haid addr bytes hfree hst,
    hprov, VFrameBytes.alloc_singleton (s := s0) ⟨hvf.bytes, hvf.disj⟩ aid hst addr _ hfree,
    VHeapBytes.allocStack (s := s0) (hvh.of_memory_stack rfl) aid addr _ hfree hnew, h.wf,
    h.heapNotDead, ?_, h.copyStack⟩, μ.addVo_vonly haid⟩
  intro fs g' hfg r ps hl p hp q' hq'
  rw [allocStack_frames_singleton s0 aid addr _ hst] at hfg
  rw [show heapV (s0.allocStack aid addr bytes) = heapV s from allocStack_heap s0 aid addr _] at hl
  have hfg' : fs = [] ∧ g' = (allocPtrs aid addr bytes.length).reverse ++ g := by
    cases fs with
    | nil => simp [framesV] at hfg; exact ⟨rfl, hfg.symm⟩
    | cons _ fs => simp [framesV] at hfg
  obtain ⟨rfl, rfl⟩ := hfg'
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨i, -, rfl⟩ := mem_allocPtrs.1 (List.mem_reverse.1 hp)
    obtain ⟨aid', mb, ha, hb⟩ := hvh.bytes r ps hl q' hq'
    rw [ha]
    intro he; cases he
    exact hnew _ _ hb
  · exact hgl [] g (by rw [hst]; rfl) r ps hl p hp q' hq'

end Equiv.Ops
