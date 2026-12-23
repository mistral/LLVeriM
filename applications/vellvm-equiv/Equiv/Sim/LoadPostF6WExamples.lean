import Equiv.Sim.LoadPostF6W
import Equiv.Sim.LoadPostF6Examples
import Equiv.Ops.PtrFragCanonRangeWildExamples

/-!
# Rule 6 for `LoadPostF6W`: reloading a stored `inttoptr` pointer

The pair is `PtrFragCanonRangeWildExamples`' (`wildV` / `ptrLNoprov`): `p = alloca i32` is
allocation 1 at Vellvm address 4 (LLVM2Lean block 1), `q = alloca ptr` is allocation 2 at address 8
(block 2), and `q`'s eight bytes hold the wildcard pointer `(16, none)` (`store ptr (inttoptr 16), q`)
on Vellvm's side and the eight `.bits` of `.noprov 16` on LLVM2Lean's. `MemRel` holds
(`wild_rel`). The Vellvm position is any `x0` with that memory (`posW`) and `LoadPostF6Examples.logP`.
* **Instance** `memPtrsLive6W_wild`: `MemPtrsLive6 … true` at the pair. Every byte is `p`'s `i32`
  slot or a byte of `(16, none)`, which carries no allocation id; (L0) at `true` admits it.
* **Instance** `loadPost_wildW`, `load_leafW_wild`: `load ptr q` returns `(16, none)`
  (`load_wild`), and `loadPost_livePtr6_mpW` / `load_leafW` apply: the leaf is `LivePtr6 … true`,
  by `NullOrWild6 true`'s second disjunct.
* **Instance** `loadPost_ptrPW`, `load_leaf_kindW_ptrP`: the W lemmas at `LoadPostF6Examples`'
  `ptrV` pair (`MemPtrsLive6.weaken`), whose leaf `(4, some [1])` is a stack pointer: the
  `some [aid]` case is unchanged.
* **Mutation (the flag)** `not_memPtrsLive6_wild_false`: at `wild := false` (F6a) the pair fails
  `MemPtrsLive6` (a wildcard byte is not `MemLeafProv6 false`), and `loadPost_wild_false_fails`: the
  reloaded leaf is not `LivePtr6 … false`, so `loadPost_livePtr6_mp`'s conclusion fails. The `true`
  texts are needed.
* **Mutation (the facing)** `not_memPtrsLive6W_unlogged` is `LoadPostF6Examples`' at `true` (an
  unlogged stack block is not `AdmAid6`): widening (L0) does not weaken (L1).
* **The (f) gap** `ld_wild_noprov`: LLVM2Lean's reload of `q` is a `noprov` value
  (`valNoprov = true`). So `InstrF6LoadNoprov.load_valNoprov6`'s conclusion fails at the pair; its
  `PtrBytesFrag … false` premise fails too (`not_ptrBytesFrag_wild_false`). (f) is re-proved in the
  `loadSim6W` delta at `MemF6 … true`, not by these lemmas.
-/

namespace Equiv.Sim.LoadPostF6WExamples

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.LLVMEvents (Load)
open Vellvm.Semantics.EOU (EOU)
open Equiv.Bridge (MemMap VPtr PtrMap VState)
open Equiv.Bridge.MemExamples (final)
open Equiv.Ops (memV runMemE vptr blockPtr)
open Equiv.Ops.LoadExamples (ptrV ptrL μP)
open Equiv.Ops.PtrFragCanonRangeExamples (ptrLNoprov)
open Equiv.Ops.PtrFragCanonRangeWildExamples (wildV wild_rel)
open Equiv.Sim.LoadPostF6Examples (logP posP memPtrsLive6_ptrP load_q_leaf blockOf_μP2 meta_ptrL1)
open Equiv.Whole.RunHypF3 (VPos LogE)
open Equiv.Whole.MemPtrsF6Defs (mbPtrs MemPtrsLive6 MemPtrsByte6 AdmAid6)
open Equiv.Whole.GlueF4 (mbAids)
open Equiv.Whole.WalkOkF6 (LivePtr6 NullOrWild6)
open Equiv.Sim.InstrF3 (PtrIn)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The position and the facts about the pair -/

/-- `x0` with Vellvm's state after `store ptr (inttoptr 16), q` (`final wildV`) and the log `L`. -/
def posW (x0 : VPos) (L : N → Option LogE) : VPos :=
  ⟨x0.top, x0.callers, (final wildV, x0.st.2), L⟩

/-- The wildcard pointer `inttoptr 16`. -/
def wildP : VPtr := (Z.ofInt 16, none)

/-- Every byte of Vellvm's memory carries only the pointer `(16, none)` and no allocation id. -/
def wildOk (M : memory) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements M).all fun e =>
    (mbPtrs e.2.1).all (· == wildP) && (mbAids e.2.1).isEmpty

theorem wildOk_final : wildOk (memV (final wildV)) = true := by decide +kernel

theorem mem_elements {M : memory} {a : Z} {mb : memory_byte} {o : Option N}
    (hr : read_byte_raw_mem M a = some (mb, o)) : (a, (mb, o)) ∈ Vellvm.Utils.IntMaps.IM.elements M :=
  (Std.TreeMap.mem_toList_iff_getElem?_eq_some
    (t := (M : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mpr hr

/-- A byte read from the memory carries only `(16, none)` and no allocation id. -/
theorem byte_wildOk {a : Z} {mb : memory_byte} {o : Option N}
    (hr : read_byte_raw_mem (memV (final wildV)) a = some (mb, o)) :
    (∀ p ∈ mbPtrs mb, p = wildP) ∧ mbAids mb = [] := by
  have h := List.all_eq_true.1 wildOk_final _ (mem_elements hr)
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  exact h

/-- Whether a Vellvm byte is byte `j` of the wildcard pointer `(16, none)`. -/
def isWildByte (j : Nat) : memory_byte → Bool
  | .BYTE_Pointer (a, none) i => a.toInt == 16 && i.toNat == j
  | _ => false

/-- Whether a list of Vellvm bytes is the eight bytes of `(16, none)`, in order. -/
def wildRun (l : List memory_byte) : Bool :=
  l.length == 8 && (List.range 8).all fun j => match l[j]? with
    | some mb => isWildByte j mb
    | none => false

/-- Whether Vellvm's `read_bytes` returned the eight bytes of `(16, none)`. -/
def readWild (r : EOU (VState × List memory_byte)) : Bool :=
  match r with
  | .raise_ret (_, l) => wildRun l
  | _ => false

theorem readWild_q : readWild (runMemE (read_bytes (Z.ofInt 8, some [N.ofNat 2]) (N.ofNat 8))
    (final wildV)) = true := by
  decide +kernel

theorem isWildByte_eq {j : Nat} {mb : memory_byte} (h : isWildByte j mb = true) :
    mb = .BYTE_Pointer wildP (N.ofNat j) := by
  unfold isWildByte at h
  split at h
  · rename_i a i
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hi⟩ := h
    rw [← hi, Equiv.Bridge.Num.N_ofNat_toNat]
    have : a = Z.ofInt 16 := by rw [← ha, Equiv.Bridge.Num.Z_ofInt_toInt]
    subst this; rfl
  · cases h

/-- **`load ptr q` returns the wildcard pointer** `(16, none)`: Vellvm reads the eight
`BYTE_Pointer (16, none) j` bytes (`readWild_q`) and deserialises them as the pointer they encode
(`Ops.ptr_run_decode`, with `PtrRel.nullBlockWild` as its witness of `PtrRel`). -/
theorem load_wild : ∃ σ', runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer)
      (vptr (Z.ofInt 8, some [N.ofNat 2])))) (final wildV) =
    .raise_ret (σ', .DVALUE_Base (.DVALUE_Pointer wildP)) := by
  rw [Equiv.Ops.load_run]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base .DTYPE_Pointer) =
      N.ofNat 8 := by
    decide +kernel
  rw [hn]
  have h := readWild_q
  revert h
  generalize runMemE (read_bytes (Z.ofInt 8, some [N.ofNat 2]) (N.ofNat 8)) (final wildV) = r
  intro h
  unfold readWild at h
  split at h
  · rename_i σ' l
    simp only [wildRun, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨hl, hall⟩ := h
    have hrun : ∀ k (hk : k < l.length), l[k] = .BYTE_Pointer wildP (N.ofNat k) := by
      intro k hk
      have := hall k (by omega)
      rw [List.getElem?_eq_getElem hk] at this
      exact isWildByte_eq this
    refine ⟨σ', ?_⟩
    change (fun v => (σ', v)) <$> memory_bytes_to_dvalue l (.DTYPE_Base .DTYPE_Pointer) = _
    rw [Equiv.Ops.ptr_run_decode (ι := μP.ι) (q := ⟨0, BitVec.ofInt 64 (Z.ofInt 16).toInt, []⟩)
      (.nullBlockWild _) l hl hrun (by unfold Equiv.Ops.StoreSizeAgree; decide +kernel)]
    rfl
  · cases h

/-- The reloaded value's pointer leaves are `(16, none)`. -/
theorem load_wild_leaf {q : VPtr}
    (hq : PtrIn q (.DVALUE_Base (.DVALUE_Pointer wildP))) : q = wildP := by
  cases hq; rfl

/-! ## Instances -/

/-- **Instance**: `MemPtrsLive6 … true` at the pair, with the log of the two `alloca`s. -/
theorem memPtrsLive6W_wild (x0 : VPos) : MemPtrsLive6 μP (posW x0 logP) ptrLNoprov true := by
  intro a mb o hr _
  obtain ⟨hp, ha⟩ := byte_wildOk hr
  refine ⟨fun p hpm => .inr (.inr (by rw [hp p hpm]; rfl)), fun aid haid => ?_⟩
  rw [ha] at haid; cases haid

/-- **Instance of `loadPost_livePtr6_mpW`**: at the pair, `load ptr q` (allocation 2, mapped)
returns `(16, none)`, and its leaf is `LivePtr6 … true` (`NullOrWild6 true`'s second disjunct). -/
theorem loadPost_wildW (x0 : VPos) : ∃ σ',
    runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (Z.ofInt 8, some [N.ofNat 2]))))
      (posW x0 logP).st.1 = .raise_ret (σ', .DVALUE_Base (.DVALUE_Pointer wildP)) ∧
    PtrIn wildP (.DVALUE_Base (.DVALUE_Pointer wildP)) ∧
    ∀ q, PtrIn q (.DVALUE_Base (.DVALUE_Pointer wildP)) → LivePtr6 μP ptrLNoprov q true := by
  obtain ⟨σ', hr⟩ := load_wild
  exact ⟨σ', hr, .base,
    Equiv.Sim.LoadPostF6W.loadPost_livePtr6_mpW (memPtrsLive6W_wild x0) blockOf_μP2 hr⟩

/-- **Instance of `load_leafW`**: the reloaded leaf is in the new `NullOrWild6 true` disjunct, by its
second (wildcard) arm. -/
theorem load_leafW_wild (x0 : VPos) : ∃ σ',
    runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (Z.ofInt 8, some [N.ofNat 2]))))
      (posW x0 logP).st.1 = .raise_ret (σ', .DVALUE_Base (.DVALUE_Pointer wildP)) ∧
    NullOrWild6 true wildP ∧ wildP.2 = none := by
  obtain ⟨σ', hr⟩ := load_wild
  refine ⟨σ', hr, ?_, rfl⟩
  have hR : Equiv.Bridge.MemRel μP (posW x0 logP).st.1 ptrLNoprov := wild_rel
  rcases Equiv.Sim.LoadPostF6W.load_leafW hR (memPtrsLive6W_wild x0) blockOf_μP2 hr wildP
      (by simp [Equiv.Whole.RelF3.dvPtrs]) with h | ⟨a, ha, -⟩
  · exact h
  · cases ha

/-- **Instance of `loadPost_livePtr6_mpW` at a provenance-carrying leaf**: `LoadPostF6Examples`'
`ptrV` pair, at `MemPtrsLive6 … true` (`MemPtrsLive6.weaken`); its leaf `(4, some [1])` is
`LivePtr6 … true`. -/
theorem loadPost_ptrPW (x0 : VPos) : ∃ σ' v',
    runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (Z.ofInt 8, some [N.ofNat 2]))))
      (posP x0 logP).st.1 = .raise_ret (σ', v') ∧
    (∃ q, PtrIn q v') ∧ ∀ q, PtrIn q v' → LivePtr6 μP (ptrL 0 0) q true := by
  obtain ⟨σ', v', hr, hq, -⟩ := load_q_leaf
  exact ⟨σ', v', hr, hq,
    Equiv.Sim.LoadPostF6W.loadPost_livePtr6_mpW (memPtrsLive6_ptrP x0).weaken blockOf_μP2 hr⟩

/-- **Instance of `load_leaf_kindW`**: at the `ptrV` pair, the loaded leaf `(_, some [1])`'s block
(block 1) meets (g), here by its stack disjunct (`meta_ptrL1`). -/
theorem load_leaf_kindW_ptrP (x0 : VPos) : ∃ σ' v',
    runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (Z.ofInt 8, some [N.ofNat 2]))))
      (posP x0 logP).st.1 = .raise_ret (σ', v') ∧
    (∃ a, PtrIn (a, some [N.ofNat 1]) v') ∧ ∃ k, (ptrL 0 0).meta? 1 = some k ∧
      (k.kind = .stack ∨ (∃ f, k.kind = .heap f) ∨
        ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false)) := by
  obtain ⟨σ', v', hr, ⟨q, hq⟩, h1⟩ := load_q_leaf
  obtain ⟨a, pr⟩ := q
  have hq1 : pr = some [N.ofNat 1] := h1 _ hq
  subst hq1
  have hR : Equiv.Bridge.MemRel μP (posP x0 logP).st.1 (ptrL 0 0) := Equiv.Ops.LoadExamples.ptr_rel0
  exact ⟨σ', v', hr, ⟨a, hq⟩, Equiv.Sim.LoadPostF6W.load_leaf_kindW hR (memPtrsLive6_ptrP x0).weaken
    blockOf_μP2 hr a (N.ofNat 1) hq 1 (Z.ofInt 4) Equiv.Sim.LoadPostF6Examples.blockOf_μP1⟩

/-! ## Mutations -/

/-- **Mutation (the flag)**: at `wild := false` (F6a) the pair fails `MemPtrsLive6`: `q`'s bytes
hold the wildcard pointer, which is not `MemLeafProv6 false`. -/
theorem not_memPtrsLive6_wild_false (x0 : VPos) : ¬ MemPtrsLive6 μP (posW x0 logP) ptrLNoprov := by
  intro h
  have hex : (Vellvm.Utils.IntMaps.IM.elements (memV (final wildV))).any
      (fun e => (mbPtrs e.2.1).any fun p => p.2.isNone) = true := by decide +kernel
  obtain ⟨⟨a, mb, o⟩, hm, he⟩ := List.any_eq_true.1 hex
  obtain ⟨p, hp, hpn⟩ := List.any_eq_true.1 he
  have hr : read_byte_raw_mem (memV (final wildV)) a = some (mb, o) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV (final wildV)) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _
        Vellvm.Utils.IntMaps.IM.cmp))).mp hm
  have hB := h a mb o hr (fun k _ hv => absurd hv.1 (by simp [μP, MemMap.ofList]))
  have hpn' : p.2 = none := Option.isNone_iff_eq_none.1 hpn
  rcases hB.1 p hp with ⟨aid, ha⟩ | ha <;> rw [hpn'] at ha <;> cases ha

/-- **Mutation (the flag)**: the reloaded leaf `(16, none)` is not `LivePtr6 … false`, so
`loadPost_livePtr6_mp`'s conclusion (F6a's text) fails at the pair. -/
theorem loadPost_wild_false_fails : ¬ LivePtr6 μP ptrLNoprov wildP := by
  rintro (⟨a, aid, b, base, k, h, -⟩ | ⟨a, aid, b, base, k, fam, h, -⟩ | ⟨a, aid, b, base, k, h, -⟩ | h)
  · cases h
  · cases h
  · cases h
  · cases h

/-- **Mutation ((L1), unlogged)**: with an empty log, `LoadPostF6Examples`' pair fails
`MemPtrsLive6 … true` as it fails at `false`: (L0)'s new disjunct does not weaken (L1). -/
theorem not_memPtrsLive6W_unlogged (x0 : VPos) :
    ¬ MemPtrsLive6 μP (posP x0 fun _ => none) (ptrL 0 0) true := by
  intro h
  obtain ⟨o, ho⟩ := Equiv.Ops.LoadExamples.ptr_run 0 (by decide)
  have hB := h _ _ _ ho (fun k _ hv => absurd hv.1 (by simp [μP, MemMap.ofList]))
  rcases (hB.2 (N.ofNat 1) (by simp [mbAids, Equiv.Bridge.VPtr.aid?])).1 with
    ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, -, -, -, -, hlog⟩ | ⟨le, b, k, hlog, -⟩
  · obtain ⟨k1, hk1, hks, -⟩ := meta_ptrL1
    rw [Equiv.Sim.LoadPostF6Examples.blockOf_μP1] at hb; cases hb
    rw [hk1] at hk; cases hk
    rw [hks] at hkd; rcases hkd with h | h <;> cases h
  · cases hlog
  · cases hlog

/-! ## The (f) gap: LLVM2Lean reloads a `noprov` value -/

/-- Whether LLVM2Lean's load result is a value with a `noprov` leaf. -/
def ldNoprov : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Val → Bool
  | .ok w => Equiv.Whole.RelF3.valNoprov w
  | .error _ => false

/-- **The (f) gap**: LLVM2Lean's `load ptr q` at the pair returns a `noprov` pointer: `q`'s bytes are
the `.bits` of `.noprov 16`, which `PtrBytesFrag … true` makes a wildcard byte face. So
`load_valNoprov6`'s conclusion `valNoprov w = false` fails at `MemF6 … true`; (f) is re-proved in
the `loadSim6W` delta, not here. -/
theorem ld_wild_noprov :
    ldNoprov (LLVM2Lean.IR.Mem.loadU ptrLNoprov (.ptr 0) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8) =
      true := by
  decide +kernel

end Equiv.Sim.LoadPostF6WExamples
