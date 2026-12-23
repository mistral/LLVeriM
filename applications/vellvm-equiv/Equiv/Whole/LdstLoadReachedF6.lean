import Equiv.Whole.LdstReachedF6
import Equiv.Sim.LoadWildPairF6W
import Equiv.Sim.LoadWildPairF6WExamples
import Equiv.Sim.InstrF6LoadNoprovExamples

/-!
# A reached load of a stored `inttoptr` result at `wild := true`

The load twin of `LdstReachedF6.g7_store_reached` (rule 6 for `load_wildPairV6W`). The program is
`g7_roundtrip.ll` (`fixtures/f6-badwild-footprint/`):

```
%a = alloca i32, align 4
%s = alloca ptr, align 8
%x = ptrtoint ptr %a to i64
%p = inttoptr i64 %x to ptr
store ptr %p, ptr %s, align 8
%q = load ptr, ptr %s, align 8      ; <- the reached position
```

`g7_load_reached` starts from `g7_store_reached`'s position, which is Vellvm's own run (`Reach6`)
up to the `load`. There `%p` is the wildcard pointer `(A, none)`, `%s` is `(sa, some [said])`, and
`%s`'s eight bytes are `BYTE_Pointer (A, none) i`. Then:

* **Vellvm's load** of `%s` returns `(A, none)` (`vload_run`: `runMemE_read_bytes` and
  `ptr_run_decodeW`). This holds at the reached state, with nothing quantified.
* **Instance, `wild := true`.** Take every `μ` mapping `said` to `(b, sa)` whose other mapped ids own
  no `BYTE_Pointer` byte, and every well-formed `m` whose block `b` (alive, metadata `k`) holds `A`'s
  address bits as `.bits` bytes. These are `g7_store_reached`'s premises. Then:
  - `PtrBytesFrag μ σ m true` holds (from `LockF6 … true`).
  - LLVM2Lean's `load ptr` through `blockPtr b sa sa` returns `.noprov` of `A`'s bits, once `Mem.check`
    accepts the access.
  - The two loaded values meet `WildPairV`. This is checked twice: directly, and through
    `load_wildPairV6W` under `MemRel μ σ m` and no padding in `b`. The second check discharges
    `load_wildPairV6W`'s premises at the reached Vellvm state: `hr` is `vload_run`, `hone` comes from
    the reached run (`ptrLeavesOne_of_run`), and `hfitV` comes from `MemRel.bytesV` at `%s`'s byte 7.
* **Mutation (a): `PtrBytesFrag … false` fails** at the same `μ` and `m`. Byte 0 of `%s` is a
  `BYTE_Pointer`, so at `false` it must face a `.frag`, but `m` holds `.bits` there.
* **Mutation (b): provenance fragments facing the wildcard bytes.** Take any `m` whose block `b`
  holds the fragments `q.frags 0` of some LLVM2Lean pointer `q`. Then:
  - `PtrBytesFrag … true` fails, because a `p.2 = none` byte must face its address bits.
  - LLVM2Lean's load returns `.val q`.
  - The pair `(A, none)` / `.val q` fails `WildPairV`.

Scope. The Vellvm side is reached. The LLVM2Lean memory `m`, the map `μ`, the block
metadata `k` and `Mem.check`'s acceptance are quantified, not reached. No reached LLVM2Lean run of
`g7_roundtrip.ll` with the oracle answering Vellvm's placements is given. `MemRel` is
a hypothesis of the `load_wildPairV6W` conjunct only. No shared statement changes. Standard axioms
only.
-/

namespace Equiv.Whole.LdstLoadReachedF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Equiv.Whole.WildPairsF6 (WildPair WildPairV)
open Equiv.Ops (blockPtr vptr memV runMemE PtrBytesFrag)
open Equiv.Whole.LdstReachedF6 (g7P)
open Equiv.Whole.RunHypF3Reach (ptrT al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6PtrMixRun (locE)
open LLVM2Lean.IR (Mem BlockMeta Byte Ptr PPtr Fixed)

/-- Vellvm's `load ptr` through `(sa, some [said])` over one pointer's run `pp` returns `pp`. -/
theorem vload_run (σ : Equiv.Bridge.VState) (sa : Z) (said : N) (pp : Equiv.Bridge.VPtr)
    (h : ∀ i : Nat, i < 8 → read_byte_raw_mem (memV σ) (Z.ofInt (sa.toInt + i)) =
      some (BYTE_Pointer pp (N.ofNat i), some said)) :
    runMemE (handle_memoryM (Load (DTYPE_Base DTYPE_Pointer) (vptr (sa, some [said])))) σ =
      .raise_ret (σ, vptr pp) := by
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ sa said
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer))
    (fun i hi => ⟨_, h i (by rw [Equiv.Whole.F6Mutations.ss_ptr] at hi; exact hi)⟩)
  rw [Equiv.Whole.F6Mutations.ss_ptr] at hl
  have hrun : ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer pp (N.ofNat k) := by
    intro k hk
    have := hv k (by rw [Equiv.Whole.F6Mutations.ss_ptr]; omega)
    rw [h k (by omega)] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this.1.symm
  rw [Equiv.Ops.load_run, hr]
  show (fun v => (σ, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue vbs _ = _
  rw [Equiv.Sim.LoadWildPairF6W.ptr_run_decodeW vbs hl hrun]; rfl

/-- `blockPtr` at an allocation's own base has offset 0. -/
theorem off0 (b : LLVM2Lean.IR.BlockId) (sa : Z) : (blockPtr b sa sa).off.toNat = 0 := by simp

/-- Block `b`'s first eight bytes are `A`'s address bytes. -/
theorem readBytes_bits (m : Mem) (b : LLVM2Lean.IR.BlockId) (A : Z)
    (hm : ∀ i : Nat, i < 8 → m.byteAt b i = .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) :
    m.readBytes b 0 8 = Equiv.Sim.LoadWildPairF6W.addrBytesL A := by
  apply List.ext_getElem (by simp [Equiv.Sim.LoadWildPairF6W.addrBytesL])
  intro j h1 h2
  have hj : j < 8 := by simpa using h1
  have e := Equiv.Ops.readBytes_getElem m b 0 8 j hj
  rw [List.getElem?_eq_getElem h1, Option.some.injEq] at e
  rw [e, Nat.zero_add, hm j hj]
  have e3 := Equiv.Ops.ofRaw_getElem 8 (BitVec.ofInt 64 A.toInt).toNat 0 j (by rw [Equiv.Ops.ofRaw_length]; exact hj)
  show _ = (LLVM2Lean.IR.Bytes.ofRaw 8 (BitVec.ofInt 64 A.toInt).toNat 0)[j]'(by rw [Equiv.Ops.ofRaw_length]; exact hj)
  rw [e3, Equiv.Ops.addrByte_eq]
  simp

/-- Block `b`'s first eight bytes are `q`'s fragments. -/
theorem readBytes_frags (m : Mem) (b : LLVM2Lean.IR.BlockId) (q : Ptr)
    (hm : ∀ (i : Nat) (hi : i < 8), m.byteAt b i = .frag q ⟨i, hi⟩ 0) :
    m.readBytes b 0 8 = q.frags 0 := by
  apply List.ext_getElem (by simp [Ptr.frags])
  intro j h1 h2
  have hj : j < 8 := by simpa using h1
  have e := Equiv.Ops.readBytes_getElem m b 0 8 j hj
  have e2 := Equiv.Ops.frags_getElem q j hj
  rw [List.getElem?_eq_getElem h1, Option.some.injEq] at e
  rw [List.getElem?_eq_getElem h2, Option.some.injEq] at e2
  rw [e, e2, Nat.zero_add, hm j hj]

/-- LLVM2Lean's `load ptr` at offset 0 of block `b` whose first 8 bytes are `bs`, when `bs` is one
pointer's fragments in order or data bytes (`hio`; `loadBytesBy` keeps those as stored). -/
theorem lload (m : Mem) (b : LLVM2Lean.IR.BlockId) (sa : Z) (a : Nat) (k : BlockMeta)
    (hc : m.check (blockPtr b sa sa) 8 a .read = .ok k) (hnd : k.live ≠ .dead) (bs : List Byte)
    (hbs : m.readBytes b 0 8 = bs) (href : Fixed.loadRefusal m.fixedOf (.ptr 0) bs = none)
    (hio : LLVM2Lean.IR.Bytes.ptrInOrder 0 bs = true ∨ LLVM2Lean.IR.Bytes.AllBits bs) :
    m.loadU (.ptr 0) (.val (blockPtr b sa sa)) a = .ok (.ptr (PPtr.decode bs 0)) := by
  rw [Equiv.Ops.loadU_val _ _ _ _ rfl]
  rw [show (LLVM2Lean.IR.Ty.ptr 0).storeSize = 8 from rfl, hc]
  have hbo := Equiv.Ops.bytesOf_of_check' hc (fun k' hk' => by
    have := (Mem.check_eq_ok_iff.1 hc).2.1
    rw [this] at hk'; cases hk'; exact hnd)
  dsimp only [Except.bind]
  rw [hbo, off0, show (blockPtr b sa sa).blk = b from rfl, hbs, href]
  simp only [Mem.loadBytes]
  rw [Equiv.Sim.LoadWildPairF6W.loadBytesBy_mask _ (Mem.resolveByte_bits m) _ _
    (by rw [← hbs]; simp) (fun _ h => by cases h; exact hio)]
  rw [show LLVM2Lean.IR.Ty.intMask (LLVM2Lean.IR.Ty.ptr 0) = List.replicate 8 false from rfl, LLVM2Lean.IR.resolveMask_false]
  rfl

/-- LLVM2Lean's decoding of `A`'s address bytes: the provenance-free `.noprov` of `A`'s bits. -/
theorem decode_addr (A : Z) :
    LLVM2Lean.IR.PPtr.decode (Equiv.Sim.LoadWildPairF6W.addrBytesL A) 0 =
      .noprov (BitVec.ofInt 64 A.toInt) := by
  rw [Equiv.Sim.LoadWildPairF6W.addrBytesL, LLVM2Lean.IR.PPtr.decode_of_raw
    (LLVM2Lean.IR.Bytes.raw_ofRaw_of_lt (by have := (BitVec.ofInt 64 A.toInt).isLt; omega) (by decide))]
  simp only [ite_true]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have := Int.emod_nonneg A.toInt (by decide : (2 ^ 64 : Int) ≠ 0)
  have := Int.emod_lt_of_pos A.toInt (by decide : (0 : Int) < 2 ^ 64)
  omega

/-- **`g7_roundtrip.ll` reaches a load of a stored `inttoptr` result** (module docstring): Vellvm's
load returns the wildcard `(A, none)`; at `wild := true` LLVM2Lean's returns `.noprov` of `A`'s bits
and the pair meets `WildPairV` (directly, and via `load_wildPairV6W` under `MemRel`); mutation (a),
`PtrBytesFrag … false` fails; mutation (b), provenance fragments under `%s` break `PtrBytesFrag … true`
and `WildPairV`. -/
theorem g7_load_reached : ∃ (F : FTab) (x : VPos) (A sa : Z) (said : N),
    Reach6 g7P F x ∧
    (∃ md c, x.top.code = ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), md) :: c) ∧
    Maps.lookup pId (locals x.st) = some (vptr (A, none)) ∧
    Maps.lookup sId (locals x.st) = some (vptr (sa, some [said])) ∧
    runMemE (handle_memoryM (Load ptrT (vptr (sa, some [said])))) x.st.1 =
      .raise_ret (x.st.1, vptr (A, none)) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId)
        (k : LLVM2Lean.IR.BlockMeta) (a : Nat),
      μ.ι.blockOf said = some (b, sa) →
      (∀ aid e z p k, μ.ι.blockOf aid = some e → aid ≠ said →
        read_byte_raw_mem (memV x.st.1) z ≠ some (BYTE_Pointer p k, some aid)) → m.Wf →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      m.meta? b = some k → k.live = .alive →
      m.check (blockPtr b sa sa) 8 a .read = .ok k →
      PtrBytesFrag μ x.st.1 m true ∧
      m.loadU (.ptr 0) (.val (blockPtr b sa sa)) a = .ok (.ptr (.noprov (BitVec.ofInt 64 A.toInt))) ∧
      WildPairV (vptr (A, none)) (.ptr (.noprov (BitVec.ofInt 64 A.toInt))) ∧
      (Equiv.Bridge.MemRel μ x.st.1 m → (∀ o, μ.pad b o = false) →
        WildPairV (vptr (A, none)) (.ptr (.noprov (BitVec.ofInt 64 A.toInt))))) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId)
        (k : LLVM2Lean.IR.BlockMeta),
      μ.ι.blockOf said = some (b, sa) → m.meta? b = some k → k.live = .alive →
      (∀ i : Nat, i < 8 → m.byteAt b i =
        .bits (Equiv.Bridge.addrByte (BitVec.ofInt 64 A.toInt) i) 0) →
      ¬ PtrBytesFrag μ x.st.1 m false) ∧
    (∀ (μ : Equiv.Bridge.MemMap) (m : LLVM2Lean.IR.Mem) (b : LLVM2Lean.IR.BlockId)
        (k : LLVM2Lean.IR.BlockMeta) (a : Nat) (q : LLVM2Lean.IR.Ptr),
      μ.ι.blockOf said = some (b, sa) → m.meta? b = some k → k.live = .alive →
      (∀ (i : Nat) (hi : i < 8), m.byteAt b i = .frag q ⟨i, hi⟩ 0) →
      ¬ PtrBytesFrag μ x.st.1 m true ∧
      (m.check (blockPtr b sa sa) 8 a .read = .ok k →
        m.loadU (.ptr 0) (.val (blockPtr b sa sa)) a = .ok (.ptr (.val q))) ∧
      ¬ WildPairV (vptr (A, none)) (.ptr (.val q))) := by
  obtain ⟨F, x, A, sa, said, hR, hc, hp, hs, h8, hT, -⟩ := Equiv.Whole.LdstReachedF6.g7_store_reached
  have hrun := vload_run _ _ _ _ h8
  -- byte `i` of `%s` sits at offset `i` of block `b`
  have hoffi : ∀ i : Nat, ((Z.ofInt (sa.toInt + i)).toInt - sa.toInt).toNat = i := by
    intro i; rw [Z.toInt_ofInt]; omega
  refine ⟨F, x, A, sa, said, hR, hc, hp, hs, hrun, ?_, ?_, ?_⟩
  · intro μ m b k a hμ hoth hw hm hk hal hck
    have hPF : PtrBytesFrag μ x.st.1 m true := (hT μ m b hμ hoth hw hm).2.2
    have hLd := lload m b sa a k hck (by rw [hal]; decide) _ (readBytes_bits m b A hm)
      (LLVM2Lean.IR.Fixed.loadRefusal_of_allBits (Equiv.Sim.InstrF6MemW.ofRaw_allBits _ _ _))
      (.inr (Equiv.Sim.InstrF6MemW.ofRaw_allBits _ _ _))
    rw [decode_addr] at hLd
    have hwp : WildPairV (vptr (A, none)) (.ptr (.noprov (BitVec.ofInt 64 A.toInt))) :=
      show WildPair _ _ from ⟨fun _ => ⟨_, _, _, _, rfl⟩, fun _ => rfl⟩
    refine ⟨hPF, hLd, hwp, fun hmem hpad => ?_⟩
    have hsz : 8 ≤ μ.size said := by
      rcases hmem.bytesV _ _ _ (h8 7 (by decide)) with ⟨aid, e, hv⟩ | ⟨aid, b', base, k', e, hb, -, -, hlt, -⟩
      · cases e; exact absurd hv (Equiv.Bridge.VOnly.not_mapped hμ)
      · cases e; rw [hμ] at hb; cases hb
        rw [hoffi] at hlt; omega
    exact Equiv.Sim.LoadWildPairF6W.load_wildPairV6W hmem hPF Equiv.Bridge.TyRel.ptr rfl
      (Equiv.Sim.InstrF6LoadNoprovExamples.ptrLeavesOne_of_run (fun j hj => ⟨_, h8 j hj⟩))
      hμ hk hal hpad (by simp) (by rw [off0]; exact hsz) hLd hrun
      (.ptr _ _ (.noprovWild A none false))
  · intro μ m b k hμ hk hal hm hF
    obtain ⟨q, j, as, h⟩ := hF _ _ _ _ _ _ _ (h8 0 (by decide)) hμ hk hal
    rw [hoffi, hm 0 (by decide)] at h
    cases h
  · intro μ m b k a q hμ hk hal hm
    refine ⟨fun hF => ?_, fun hck => ?_, ?_⟩
    · have h := (hF _ _ _ _ _ _ _ (h8 0 (by decide)) hμ hk hal).2 rfl
      rw [hoffi, hm 0 (by decide)] at h
      cases h
    · have hLd := lload m b sa a k hck (by rw [hal]; decide) _ (readBytes_frags m b q hm)
        (Equiv.Ops.ptr_frags_refusal _ q) (.inl (LLVM2Lean.IR.Bytes.ptrInOrder_frags q 0))
      rwa [LLVM2Lean.IR.PPtr.decode_frags] at hLd
    · intro h
      obtain ⟨_, _, _, _, h⟩ := (show WildPair (A, none) (.val q) from h).1 rfl
      cases h

end Equiv.Whole.LdstLoadReachedF6
