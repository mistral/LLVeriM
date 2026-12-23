import Equiv.Sim.LoadPtrsF6
import Equiv.Whole.WalkOkF6
import Equiv.Whole.LiveBridgeF3

/-!
# A loaded value's pointer leaves are `LivePtr6`

`loadSim6`'s post, fact (e) (`hLP` in `InstrF6Mem.loadSim6`): every pointer leaf (`PtrIn`) of the
value `v'` a Vellvm `load` through `(addr, some [aid])` returns, with `aid` mapped by `μ`, is a
pointer F6's locals may hold (`WalkOkF6.LivePtr6`).

Its only invariant premise is `InvF6` at the load's position (its `LiveF6`'s 7th conjunct,
`MemPtrsF6Defs.MemPtrsLive6`). Route:
1. `LoadPtrsF6.load_bytes`: `v'` is deserialised from bytes `bs` of Vellvm's memory that
   `some [aid]` may access, so each byte's owner is `none` or `aid`, which is mapped, so not
   Vellvm-only; `MemPtrsLive6` then gives `MemPtrsByte6` at each of them.
2. `LoadPtrsF6.deser_ptrs`: each pointer leaf of `v'` is a pointer of a byte of `bs`, or has
   empty provenance (`LivePtr6`'s 4th disjunct).
3. A byte's pointer has provenance `some [a']` or `some []` ((L0)); at `some [a']`, `a'` is in the
   byte's `mbAids`, so (L1) gives `AdmAid6 a'`, which maps onto `LivePtr6`'s first three
   disjuncts: global/const (with `ArgvOnly4`'s block facts) to `GlobalPtr`, `HeapAid` to `HeapPtr`,
   and the logged visible stack block to `StackPtr6`.

No `PtrBytesFrag` is used.
-/

namespace Equiv.Sim.LoadPostF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.LLVMEvents
open Equiv.Bridge (MemMap VPtr)
open Equiv.Whole.MemPtrsF6Defs (mbPtrs mbitPtrs MemPtrsByte6 MemPtrsLive6 AdmAid6)
open Equiv.Whole.GlueF4 (mbAids mbitAids)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A `some [a]` pointer of a list of memory bits carries `a` among the bits' allocation ids. -/
theorem mem_mbitAids {p : VPtr} {a : N} (ha : p.2 = some [a]) :
    ∀ {bs : List memory_bit}, p ∈ mbitPtrs bs → a ∈ mbitAids bs
  | [], h => by cases h
  | b :: bs, h => by
    cases b with
    | Bit_ptr q i =>
      simp only [mbitPtrs, List.mem_cons] at h
      simp only [mbitAids, List.mem_append]
      rcases h with rfl | h
      · left
        obtain ⟨z, pr⟩ := p
        simp only at ha; subst ha
        simp [Equiv.Bridge.VPtr.aid?]
      · exact .inr (mem_mbitAids ha h)
    | _ => simp only [mbitPtrs, mbitAids] at h ⊢; exact mem_mbitAids ha h

/-- A `some [a]` pointer of a memory byte carries `a` among the byte's allocation ids. -/
theorem mem_mbAids {p : VPtr} {a : N} (ha : p.2 = some [a]) {mb : memory_byte}
    (h : p ∈ mbPtrs mb) : a ∈ mbAids mb := by
  cases mb with
  | BYTE_Pointer q i =>
    simp only [mbPtrs, List.mem_singleton] at h; subst h
    obtain ⟨z, pr⟩ := p
    simp only at ha; subst ha
    simp [mbAids, Equiv.Bridge.VPtr.aid?]
  | BYTE_I _ => simp [mbPtrs] at h
  | BYTE_Mixed bits => exact mem_mbitAids ha h

/-- **(e) at `MemPtrsLive6`**: `loadPost_livePtr6` from the one conjunct of `InvF6` it reads. At a
position `x` whose Vellvm memory meets `MemPtrsLive6`, a Vellvm `load` of `dt` through
`(addr, some [aid])`, with `aid` mapped by `μ`, that returns `v'` returns a value whose every pointer
leaf is `LivePtr6`. Rule 6 is in `LoadPostF6Examples`. -/
theorem loadPost_livePtr6_mp {μ : MemMap} {x : Equiv.Whole.RunHypF3.VPos} {mem : LLVM2Lean.IR.Mem}
    (hMP : MemPtrsLive6 μ x mem)
    {dt : dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {σ' : Equiv.Bridge.VState} {v' : dvalue}
    (hι : μ.ι.blockOf aid = some (b, base))
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v')) :
    ∀ q, Equiv.Sim.InstrF3.PtrIn q v' → Equiv.Whole.WalkOkF6.LivePtr6 μ mem q := by
  intro q hq
  obtain ⟨bs, hd, hbs⟩ := Equiv.Sim.LoadPtrsF6.load_bytes hr
  rcases Equiv.Sim.LoadPtrsF6.deser_ptrs hd q (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hq) with
    ⟨mb, hmb, hqm⟩ | hnil
  rotate_left
  · exact .inr (.inr (.inr hnil))
  obtain ⟨z, o, hz, hac⟩ := hbs mb hmb
  -- the byte's owner is `none` or `aid`, which `μ` maps, so it is not Vellvm-only
  have hB : MemPtrsByte6 μ x mem mb := by
    refine hMP z mb o hz ?_
    intro k hk hvo
    subst hk
    simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    have e : k = aid := by
      rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac; exact Equiv.Bridge.Num.N_toNat_inj hac
    subst e
    rw [hvo.2] at hι; cases hι
  obtain ⟨hL0, hL1⟩ := hB
  rcases hL0 q hqm with ⟨a', ha'⟩ | hnil
  rotate_left
  · exact .inr (.inr (.inr hnil))
  obtain ⟨hadm, hgc⟩ := hL1 a' (mem_mbAids ha' hqm)
  obtain ⟨z', pr⟩ := q
  simp only at ha'; subst ha'
  rcases hadm with hg | hh | ⟨le, b1, k, -, hb1, hk, hhid, -, hkind, hpad⟩
  · obtain ⟨b1, r, k, hb1, hk, hkk⟩ := hg
    obtain ⟨b2, r2, k2, hb2, hk2, hlive, hhid, hpad⟩ := hgc ⟨b1, r, k, hb1, hk, hkk⟩
    rw [hb1] at hb2; cases hb2
    rw [hk] at hk2; cases hk2
    exact .inr (.inr (.inl ⟨z', a', b1, r, k, rfl, hb1, hk, hkk, hlive, hhid, hpad⟩))
  · obtain ⟨b1, r, k, fam, hb1, hk, hkk, hpad, -⟩ := hh
    exact .inr (.inl ⟨z', a', b1, r, k, fam, rfl, hb1, hk, hkk, hpad⟩)
  · exact .inl ⟨z', a', b1, le.base, k, rfl, hb1, hk, hkind, hhid, hpad⟩

/-- **(e) A loaded value's pointer leaves are `LivePtr6`**. At a
position `x` meeting `InvF6`, a Vellvm `load` of `dt` through `(addr, some [aid])`, with `aid` mapped
by `μ` to LLVM2Lean's block, that returns `v'` returns a value whose every pointer leaf a local may
hold. It reads only `InvF6`'s `MemPtrsLive6` (`loadPost_livePtr6_mp`). -/
theorem loadPost_livePtr6 {μ : MemMap} {ex : Option Vellvm.Syntax.LLVMAst.raw_id}
    {x : Equiv.Whole.RunHypF3.VPos} {cl : Equiv.Whole.GlueF1.SegL} {ρ : LLVM2Lean.IR.Env}
    {mem : LLVM2Lean.IR.Mem}
    (hinv : Equiv.Whole.RelF6.InvF6 μ ex x cl ρ mem)
    {dt : dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {σ' : Equiv.Bridge.VState} {v' : dvalue}
    (hι : μ.ι.blockOf aid = some (b, base))
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v')) :
    ∀ q, Equiv.Sim.InstrF3.PtrIn q v' → Equiv.Whole.WalkOkF6.LivePtr6 μ mem q :=
  loadPost_livePtr6_mp hinv.1.2.2.2.2.2.2 hι hr

end Equiv.Sim.LoadPostF6
