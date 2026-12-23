import Equiv.Whole.StartLinkRInitMemAF
import Equiv.Whole.StartLinkPrologue
import Equiv.Ops.MemInitStore

/-!
# The `argv` set-ups, address-free (option (4))

The address-free form of `StartLinkRInit.memRen_argv_stmt` (`StartLinkRInitArgv`),
on the address-paired `MemRen`, for `StartLinkRen.MemRen` without `X`:
from `StartLinkRInitMemAF.MemInit`, the linked `startVec` allocations (`str` then `arr`,
`StartLinkPrologue.argvMem`) and the unlinked `argvSetupL` allocations (LCfg.lean:623) are made on
the renamed blocks, and after both sides' writes `MemRen` holds with `Z = argvZ c.argvArr`.

* **Placements.** Under (4) the two sides place their blocks independently (`MemRen.alloc_ren`
  takes any `xU`, `xL`), so the template's `place8_addr`, `rivalsSub0` (`place_U_ne_one`) and
  `disj_extras` are gone, and so is its derivation of the unlinked allocations' success from the
  linked addresses: the unlinked allocations are premises (`hAU0`, `hAU1`; R-init discharges them
  from the unlinked run's no-oom, `InitModuleNoOom.argvSetupL_QT_live`).
* **Blocks.** `MemRen.alloc_ren` twice; `hnext` from `Cut.ren_succ` (past `initU`, `Cut.ren` is a
  shift) and `MemRen.next`. The unlinked memory has `initU` blocks (`MemInit`), so the array is
  block `initU + 1 = Cut.argvArr`.
* **Bytes.** `MemRen.writeBytes` for the string (`strBytes` has no pointer, `strBytes_ren`) and for
  the array's first cell (`str`'s fragments, renamed: `encode_ren`). The second cell is 8 zero bytes
  on the unlinked side against the null pointer's fragments on the linked side: `MemRen.writeZ`
  adds those cells to `Z` (`zcell`) and keeps `keys` (the two writes cover the same offsets).

Standard axioms only, no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkRInitArgvAF
set_option autoImplicit false

open Equiv.Whole.StartLinkRInitMemAF (MemInit)

/-! ## Statement -/

/-- **The `argv` set-ups are related** (address-free): from `MemInit`, the linked
`startVec` allocations (`str`, then `arr`) and the unlinked `argvSetupL` allocations (`strU`, then,
after the string's write, `arrU`), at any oracle answers: the linked pointers are the unlinked ones
renamed, the unlinked array is block `Cut.argvArr`, and after both sides' writes `MemRen` holds with
`Z = argvZ c.argvArr` (the array's second cell). -/
def memRen_argv_stmt : Prop :=
  ∀ (c : Cut) (δ : Nat) (mU mL : Mem) (file : String)
    (str : Ptr) (m1 : Mem) (arr : Ptr) (m2 : Mem) (cL0 cL1 : Nat)
    (strU : Ptr) (m1U : Mem) (arrU : Ptr) (m2U : Mem) (cU0 cU1 : Nat),
    MemInit c δ mU mL →
    mL.allocGlobal (file.utf8ByteSize + 1) 8 false cL0 = .ok (str, m1) →
    m1.allocGlobal 16 8 false cL1 = .ok (arr, m2) →
    mU.allocGlobal (file.toUTF8.toList.length + 1) 8 false cU0 = .ok (strU, m1U) →
    (m1U.writeBytes strU.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).allocGlobal 16 8
      false cU1 = .ok (arrU, m2U) →
    str = renPtr c.ren strU ∧ arr = renPtr c.ren arrU ∧ arrU.blk = c.argvArr ∧
      MemRen c.ren δ c.extra (argvZ c.argvArr)
        (m2U.writeBytes arrU.blk 0 (encode .ptr (.ptr (.val strU)) ++ List.replicate 8 (Byte.ofBits 0)))
        (StartLinkPrologue.argvMem m2 file str arr)

/-! ## Lemmas -/

theorem argv_utf8_length (file : String) : file.toUTF8.toList.length = file.utf8ByteSize := by
  rw [Equiv.Corr.ba_toList, Array.length_toList, ByteArray.size_data]; rfl

/-- Past the initialisation, `Cut.ren` is a shift. -/
theorem Cut.ren_succ (c : Cut) {b : Nat} (hb : c.initU ≤ b) : c.ren (b + 1) = c.ren b + 1 := by
  have hb' : 1 + c.g + c.f + c.d + c.lab ≤ b := hb
  unfold Cut.ren
  rw [ite_eq_right (show ¬ b + 1 ≤ c.g by omega), ite_eq_right (show ¬ b + 1 ≤ c.g + c.f by omega),
    ite_eq_right (show ¬ b + 1 ≤ c.g + c.f + c.d by omega),
    ite_eq_right (show ¬ b + 1 ≤ c.g + c.f + c.d + c.lab by omega),
    ite_eq_right (show ¬ b ≤ c.g by omega), ite_eq_right (show ¬ b ≤ c.g + c.f by omega),
    ite_eq_right (show ¬ b ≤ c.g + c.f + c.d by omega),
    ite_eq_right (show ¬ b ≤ c.g + c.f + c.d + c.lab by omega)]
  ac_rfl

/-- A write leaves `alloc` as it is (the placement reads no byte). -/
theorem alloc_writeBytes {m m' : Mem} {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {u l : Bool} {s : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (b : BlockId) (o : Nat)
    (bs : List Byte) (h : m.alloc size align kind live c u l s r cp = .ok (p, m')) :
    (m.writeBytes b o bs).alloc size align kind live c u l s r cp = .ok (p, m'.writeBytes b o bs) := by
  obtain ⟨x, hx, rfl, rfl⟩ := Mem.alloc_eq_ok h
  have hp : (m.writeBytes b o bs).place live size (max align 1) c = m.place live size (max align 1) c :=
    rfl
  simp only [Mem.alloc, hp, hx]
  rfl

theorem strBytes_ren (ren : BlockId → BlockId) (file : String) :
    (Equiv.Ops.MemInvLateExamples.strBytes file).map (renByte ren) =
      Equiv.Ops.MemInvLateExamples.strBytes file := by
  simp only [Equiv.Ops.MemInvLateExamples.strBytes, List.map_map]
  rfl

theorem length_encode_ptr (p : Ptr) : (encode .ptr (.ptr (.val p))).length = 8 := by
  simp [encode, PPtr.encode, Ptr.frags]

theorem allocGlobal_eq' (m : Mem) (size align c : Nat) :
    m.allocGlobal size align false c = m.alloc size align .global .alive c false false 0 .all false :=
  rfl

/-- **A zero cell**: 8 zero data bytes written on the unlinked side, the null pointer's fragments
on the linked side, at the renamed block and the same offsets; the 8 cells join `Z`
(`MemRen.zcell`), and `keys` holds since both writes cover the same offsets. -/
theorem MemRen.writeZ {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop}
    {Z : List (BlockId × Nat)} {mU mL : Mem} (h : MemRen ren δ extra Z mU mL)
    (b : BlockId) (o : Nat) :
    MemRen ren δ extra (zDrop Z b o 8 ++ (List.range 8).map fun i => (b, o + i))
      (mU.writeBytes b o (List.replicate 8 (Byte.ofBits 0)))
      (mL.writeBytes (ren b) o (encode .ptr (.ptr (.val Ptr.null)))) := by
  have hlen : (encode .ptr (.ptr (.val Ptr.null))).length = 8 := length_encode_ptr _
  have hcell : ∀ b' o', (b', o') ∈ ((List.range 8).map fun i => (b, o + i)) ↔
      (b = b' ∧ o ≤ o' ∧ o' < o + 8) := by
    intro b' o'
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨rfl, h1, h2⟩; exact ⟨o' - o, by omega, rfl, by omega⟩
  exact {
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := h.next
  «meta» := h.meta
  bytes := fun b' o' hz => by
    simp only [List.mem_append, not_or, hcell] at hz
    have hne : ¬ (ren b = ren b' ∧ o ≤ o' ∧ o' < o + (encode .ptr (.ptr (.val Ptr.null))).length) :=
      fun ⟨e, h1, h2⟩ => hz.2 ⟨h.ren_inj e, h1, by omega⟩
    have hne' : ¬ (b = b' ∧ o ≤ o' ∧ o' < o + (List.replicate 8 (Byte.ofBits 0)).length) :=
      fun ⟨e, h1, h2⟩ => hz.2 ⟨e, h1, by simpa using h2⟩
    simp only [Mem.byteAt_writeBytes]
    rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hne')]
    exact h.bytes b' o' fun hz' => hz.1 (mem_zDrop.mpr ⟨hz', fun ⟨e, h1, h2⟩ => hz.2 ⟨e.symm, h1, h2⟩⟩)
  zcell := fun b' o' hz => by
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨hz, hw⟩ := mem_zDrop.mp hz
      have hw' : ¬ (b = b' ∧ o ≤ o' ∧ o' < o + (List.replicate 8 (Byte.ofBits 0)).length) :=
        fun ⟨e, h1, h2⟩ => hw ⟨e.symm, h1, by simpa using h2⟩
      have hne : ¬ (ren b = ren b' ∧ o ≤ o' ∧ o' < o + (encode .ptr (.ptr (.val Ptr.null))).length) :=
        fun ⟨e, h1, h2⟩ => hw ⟨(h.ren_inj e).symm, h1, by omega⟩
      simp only [Mem.byteAt_writeBytes]
      rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hw')]
      exact h.zcell b' o' hz
    · obtain ⟨rfl, h1, h2⟩ := (hcell b' o').mp hz
      rw [Mem.byteAt_writeBytes, Mem.byteAt_writeBytes,
        dite_eq_left ⟨rfl, h1, by simpa using h2⟩,
        dite_eq_left ⟨rfl, h1, by omega⟩]
      refine ⟨List.getElem_replicate _, ⟨o' - o, by omega⟩, ?_⟩
      simp [encode, PPtr.encode, Ptr.frags]
  keys := fun b' o' => by
    have e1 := Mem.mem_writeList mU.contents b o (List.replicate 8 (Byte.ofBits 0)) (b', o')
    have e2 := Mem.mem_writeList mL.contents (ren b) o (encode .ptr (.ptr (.val Ptr.null))) (ren b', o')
    have hk := h.keys b' o'
    simp only [List.length_replicate] at e1
    rw [hlen] at e2
    simp only [Mem.writeBytes]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem, e1, e2]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem] at hk
    rw [hk]
    constructor
    · rintro (⟨e, h1, h2⟩ | hc)
      · exact .inl ⟨h.ren_inj e, h1, h2⟩
      · exact .inr hc
    · rintro (⟨e, h1, h2⟩ | hc)
      · exact .inl ⟨congrArg ren e, h1, h2⟩
      · exact .inr hc
  cover := h.cover
  extra_img := h.extra_img
  extra_alive := h.extra_alive
  extra_frame := h.extra_frame
  frames := h.frames
  used := h.used
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins }

/-! ## Proof -/

theorem memRen_argv : memRen_argv_stmt := by
  intro c δ mU mL file str m1 arr m2 cL0 cL1 strU m1U arrU m2U cU0 cU1 hI ha1 ha2 hAU0 hAU1
  obtain ⟨hR, hsz⟩ := hI
  rw [argv_utf8_length] at hAU0
  simp only [allocGlobal_eq'] at ha1 ha2 hAU0 hAU1
  -- the strings' block
  obtain ⟨xU0, hpU0, -, -⟩ := Mem.alloc_eq_ok hAU0
  obtain ⟨xL0, hpL0, -, -⟩ := Mem.alloc_eq_ok ha1
  have hn0 : c.ren (mU.blocks.size + 1) = mL.blocks.size + 1 := by
    rw [Cut.ren_succ c (by omega), hR.next]
  obtain ⟨pU, mU', mL', hAU, hAL, hpU, hR0⟩ := hR.alloc_ren (file.utf8ByteSize + 1) 8 .global
    .alive cU0 cL0 false false 0 .all false hpU0 hpL0 hn0
  rw [hAU0] at hAU
  obtain ⟨rfl, rfl⟩ : strU = pU ∧ m1U = mU' := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at hAU; exact hAU
  rw [ha1] at hAL
  obtain ⟨rfl, rfl⟩ : str = renPtr c.ren strU ∧ m1 = mL' := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at hAL; exact hAL
  have hszU' : m1U.blocks.size = mU.blocks.size + 1 := by
    obtain ⟨_, -, -, e⟩ := Mem.alloc_eq_ok hAU0
    rw [e]; simp
  -- the strings' bytes
  have hR1 := hR0.writeBytes strU.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)
  rw [strBytes_ren] at hR1
  have hz0 : zDrop ([] : List (BlockId × Nat)) strU.blk 0
      (Equiv.Ops.MemInvLateExamples.strBytes file).length = [] := rfl
  rw [hz0] at hR1
  -- the pointers' block
  have ha2' := alloc_writeBytes (c.ren strU.blk) 0 (Equiv.Ops.MemInvLateExamples.strBytes file) ha2
  obtain ⟨xU1, hpU1, -, -⟩ := Mem.alloc_eq_ok hAU1
  obtain ⟨xL1, hpL1, -, -⟩ := Mem.alloc_eq_ok ha2'
  have hn1 : c.ren ((m1U.writeBytes strU.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).blocks.size + 1) =
      (m1.writeBytes (c.ren strU.blk) 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).blocks.size + 1 := by
    have hs : (m1U.writeBytes strU.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).blocks.size =
        m1U.blocks.size := rfl
    rw [Cut.ren_succ c (by rw [hs, hszU']; omega)]
    exact congrArg (· + 1) hR1.next
  obtain ⟨pU2, mU2, mL2, hAU2, hAL2, hpU2, hR2⟩ := hR1.alloc_ren 16 8 .global .alive
    cU1 cL1 false false 0 .all false hpU1 hpL1 hn1
  rw [hAU1] at hAU2
  obtain ⟨rfl, rfl⟩ : arrU = pU2 ∧ m2U = mU2 := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at hAU2; exact hAU2
  rw [ha2'] at hAL2
  obtain ⟨rfl, hmL2⟩ : arr = renPtr c.ren arrU ∧
      m2.writeBytes (c.ren strU.blk) 0 (Equiv.Ops.MemInvLateExamples.strBytes file) = mL2 := by
    simp only [Except.ok.injEq, Prod.mk.injEq] at hAL2; exact hAL2
  have hblk : arrU.blk = c.argvArr := by
    rw [hpU2]
    show m1U.blocks.size = c.initU + 1
    rw [hszU', hsz]
  -- the pointers' bytes
  have hR3 := hR2.writeBytes arrU.blk 0 (encode .ptr (.ptr (.val strU)))
  rw [← encode_ren] at hR3
  have hR4 := MemRen.writeZ hR3 arrU.blk (0 + (encode .ptr (.ptr (.val strU))).length)
  refine ⟨rfl, rfl, hblk, ?_⟩
  rw [Equiv.Ops.writeBytes_append]
  unfold StartLinkPrologue.argvMem
  rw [Equiv.Ops.writeBytes_append, show (renPtr c.ren strU).blk = c.ren strU.blk from rfl,
    show (renPtr c.ren arrU).blk = c.ren arrU.blk from rfl, hmL2]
  have hz : zDrop (zDrop ([] : List (BlockId × Nat)) arrU.blk 0 (encode .ptr (.ptr (.val strU))).length)
      arrU.blk (0 + (encode .ptr (.ptr (.val strU))).length) 8 ++
      (List.range 8).map (fun i => (arrU.blk, 0 + (encode .ptr (.ptr (.val strU))).length + i)) =
      argvZ c.argvArr := by
    rw [← hblk]
    simp [zDrop, argvZ, length_encode_ptr, Nat.add_comm]
  rw [hz] at hR4
  simp only [renVal, renPPtr] at hR4
  exact hR4

end Equiv.Whole.StartLinkRInitArgvAF
