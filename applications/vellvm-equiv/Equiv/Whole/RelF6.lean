import Equiv.Whole.RelF6Defs
import Equiv.Whole.MemPtrsF6Defs
import Equiv.Whole.RelF5
import Equiv.Whole.F6Oracle
import Equiv.Ops.PtrFragCanonRange
import Equiv.Whole.GlueF6NullBlk
import Equiv.Whole.WildPairsF6

/-!
# F6's block relation `R_F6` (statements)

F6's relation is `R_F5`'s shape (`RelF5.AtBlockF5`/`MidBlockF5`: F4's block positions plus the
oracle conjunct `Tr (tick s .int)`) with F6's memory invariant `MemF6` in place of `Ops.MemF3`, F6's
block invariant `InvF6` in place of `RelF4.InvF4`, and the oracle invariant at F6's machine
(`F6.OracleFrom6 (VStep6 q F) Rq6 o x`).
`R_F6 := R_F5 ∧ AddrAgree ∧ LiveAgree ∧ lock`, written as a relation of its own because two of
F5's conjuncts are false on F6 runs and have to be dropped, not added to:

* **`MemF3.nofrag` is dropped.** F6 stores pointers: after `store ptr %p, ptr %s` the stack block
  of `%s` holds `Byte.frag` bytes (`sir_store_ok.ll`). `MemF6` keeps the
  other MemF3 fields and adds `addr : AddrAgreeNoArgv μ.ι m` (`AddrAgree` outside `argv`'s two
  allocations, which the oracle places at `argvLow`), `live : LiveAgree μ.ι σ m`,
  `owned : StackOwned m`, `vcover : VFrameCover σ` and `place : PlaceInv μ m` (`RelF6Defs`), and
  `glue : GlueInvF6 μ m` (`GlueF6NullBlk`: the null block and no mapped label block).
* **`InvF4`'s `NoFrag4` and `CalleeKeep4`'s no-new-fragment clause are dropped** for the same
  reason (`CalleeKeep6`).
* **`LocalsLiveF4`'s stack disjunct loses `k.live = .alive` and the frame-ownership clause**
  (`LocalsLiveF6`): a returned `alloca` pointer, or one into a popped frame, is a legal value until
  it is accessed (`dangle_stack.ll`; `NoDanglingObs` excludes only the access).

The **lock** is named: `LockF6 μ σ m := PtrBytesOk μ σ ∧ FragsIn m ∧ PtrBytesFrag μ σ m`
(`Ops/PtrFragCanonRange.lean`): every Vellvm pointer byte of a mapped allocation holds an in-range
pointer with a provenance, every LLVM2Lean fragment lies inside its block, and every Vellvm pointer
byte of a mapped allocation with an alive block faces an LLVM2Lean fragment. These are per-byte
facts, so `store`/`memcpy` preserve them byte by byte. The pairwise invariant follows from it
Each `load ptr` gives the pairwise invariant (`MemF6.canon`, by `PtrFragCanon.of_ptrBytes` over
`MemInv.rel`).

So there is no forgetful lemma `R_F6 → R_F5`: an F6 position is not an F5 one (it may have
pointer fragments in a stack block). The other direction (an F5 position with `AddrAgree`,
`LiveAgree` is an F6 one) holds field by field.

## Open points

1. `StepF6` and the entry/lock statements (`R_F6` at `Entry6`, and `R_F6` kept by `VStep6` or
   ended in agreeing outcomes) are stated on top of `GlueF5Step` (`StepF5G`/`RetK5`/`S5s`).
2. The entry obligation is `LockF6` itself, `PtrBytesOk ∧ FragsIn ∧ PtrBytesFrag` at the initial
   memory. `PtrBytesOk`'s `p.2 ≠ none` is F6a-only in the same way as (3) below: a stored
   `inttoptr` result has wildcard provenance. The F6 form takes a flag: `LockF6 … wild`,
   `MemF6 … wild` and `LiveF6`'s `MemPtrsLive6 … wild`; at `wild := true` a mapped wildcard pointer
   byte is admitted and faces LLVM2Lean's data bits (`PtrBytesFrag … true`), and `LockF6.canon` holds
   at both values. The default is `false`, so no F6a statement changes.
3. `LocalsLiveF6`'s (L0) and (L4) keep F4's "no `noprov` value" clauses at `wild := false`, the
   default and the only form `R_F6` uses. They are F6a-only: F6 with `inttoptr` gives wildcard
   provenance. In F6a they are closed by `BadIntPtrLoad` (`NoPtrMix` arm 2): a `load ptr` of integer
   bytes, which gives `nil_prov` (`ptrmix_intbytes.ll`, `pun_noderef.ll`, `bytewise_cmp.ll`), is
   `Bad6`, so no reached state of a run under `RunHypF6` holds such a value. Their F6 form is
   `wild := true`: (L0) is `LeafProv6 true`, which also admits a wildcard leaf `p.2 = none`, and (L4)
   is `NoprovOk6 true`, which admits `noprov` values with any `I2PStamp`. `LocalsLiveF6.weaken` turns
   the F6a form into the F6 one, so every F6a producer is an F6 one.
4. Value typing comes from the lock's `EnvRel`; the Vellvm-side typing invariant is not part of
   `R_F6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.RelF6

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3 VAddrBound PtrBytesOk FragsIn PtrBytesFrag)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.RelF4

/-! ## 1. The memory invariant -/

/-- **F6's lock**, the per-byte form (module docstring): Vellvm's pointer bytes in mapped
allocations hold in-range pointers with a provenance (`Ops.PtrBytesOk`), LLVM2Lean's fragments
lie inside their blocks (`Ops.FragsIn`), and a Vellvm pointer byte of a mapped allocation whose
block is alive faces an LLVM2Lean fragment (`Ops.PtrBytesFrag`). Without it, `MemRel`'s
`ByteRel.noprov` arm allows provenance-free `.bits` against a `BYTE_Pointer`, and `loadSim6` could
not exclude LLVM2Lean's refusal. The first two give `Ops.PtrFragCanon` under `MemRel`
(`LockF6.canon`).

`wild`: at the default `wild := false` (F6a) it is the text above. At
`wild := true` (F6 with `inttoptr`) a mapped Vellvm pointer byte may have the wildcard provenance
(`PtrBytesOk … true`), and such a byte faces LLVM2Lean's data bits, a provenance-carrying one a
fragment (`PtrBytesFrag … true`). Same three conjuncts, same order. -/
def LockF6 (μ : MemMap) (σ : VState) (m : Mem) (wild : Bool := false) : Prop :=
  PtrBytesOk μ σ wild ∧ FragsIn m ∧ PtrBytesFrag μ σ m wild

/-- **The lock gives the pairwise invariant**, at either `wild` (`PtrFragCanon.of_ptrBytes` at
`false`; `PtrFragCanon.of_ptrBytesW` at `true`, where a wildcard byte faces `.bits` and so is in no
`FragAt`). -/
theorem LockF6.canon {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hr : Equiv.Bridge.MemRel μ σ m) (h : LockF6 μ σ m wild) : PtrFragCanon μ σ m := by
  cases wild
  · exact PtrFragCanon.of_ptrBytes hr h.2.1 h.1
  · exact PtrFragCanon.of_ptrBytesW hr h.2.1 h.1 h.2.2

/-- `LockF6` is monotone in `wild` (`PtrBytesOk.weaken`, `PtrBytesFrag.weaken`). -/
theorem LockF6.weaken {μ : MemMap} {σ : VState} {m : Mem} (h : LockF6 μ σ m) :
    LockF6 μ σ m true :=
  ⟨h.1.weaken, h.2.1, h.2.2.weaken h.1⟩

/-- **F6's memory invariant**: `Ops.MemF3` without `nofrag` (F6 stores pointers, so a stack block
may hold `Byte.frag` bytes), with the lock named (`LockF6`), and with F6's new invariants
`AddrAgreeNoArgv` (every mapped block other than `argv`'s is at Vellvm's address; `argv` is placed
by the oracle, `RelF6Defs`), `LiveAgree` (Vellvm liveness of a mapped allocation is LLVM2Lean's
`alive`), `StackOwned` (every alive stack block is in a frame), `VFrameCover` (every byte of a
Vellvm frame entry's allocation is an entry of that frame) and `PlaceInv` (LLVM2Lean's blocks are
no larger than Vellvm's, `argv` is high; what `Mem.place` needs to take Vellvm's address).
`Ad` (default `AddrAgreeNoArgv`) is the `addr` field's
address agreement; every existing use is at the default.
`wild` is the lock's (`LockF6 … wild`); the other fields do not depend on it. -/
structure MemF6 (μ : MemMap) (σ : VState) (m : Mem) (wild : Bool := false)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop where
  inv : MemInv μ σ m
  sb : SizeBound μ m
  nc : Equiv.Ops.LiveBound.NoCopy m
  lock : LockF6 μ σ m wild
  vab : VAddrBound μ σ m
  /-- `Ops.MemF3.padG`: initialiser padding names only existing non-stack blocks. -/
  padG : ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack
  addr : Ad μ.ι m
  live : LiveAgree μ.ι σ m
  owned : StackOwned m
  vcover : VFrameCover σ
  /-- `PlaceInv`: LLVM2Lean's alive mapped blocks outside `argv` are no larger than Vellvm's, and
  `argv`'s blocks are at or above `argvLow`. -/
  place : PlaceInv μ m
  /-- `GlueF6NullBlk.GlueInvF6`: block 0 is LLVM2Lean's null block (`NullBlk`) and no mapped block
  is a label block (`NoLabelMapped`), what `InstrF6Ptr`'s `ptrtoint_step`/`icmpPtr_step` read. -/
  glue : GlueF6NullBlk.GlueInvF6 μ m
  /-- `HeapMalloc`: every heap block is a `malloc` block, what `free`'s step reads. -/
  heap : HeapMalloc m
  /-- `StackSized`: every mapped stack block, alive or dead, is no smaller in LLVM2Lean than its
  Vellvm allocation, what `gep` at a dangling stack base reads. -/
  stackSz : StackSized μ m

/-- **`MemF6` gives `PtrFragCanon`**, the form `load ptr` uses (`LockF6.canon`), at either `wild`. -/
theorem MemF6.canon {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool} {Ad : PtrMap → Mem → Prop}
    (h : MemF6 μ σ m wild Ad) :
    PtrFragCanon μ σ m :=
  LockF6.canon h.inv.rel h.lock

/-- **`MemF6` is monotone in `wild`** (`LockF6.weaken` in the lock; the other fields are unchanged). -/
theorem MemF6.weaken {μ : MemMap} {σ : VState} {m : Mem} {Ad : PtrMap → Mem → Prop}
    (h : MemF6 μ σ m false Ad) : MemF6 μ σ m true Ad :=
  { h with lock := h.lock.weaken }

/-- **`MemF3` with the lock and the new invariants is `MemF6`** (forgets `nofrag` and
`MemF3.canon`, which the lock implies), at any address agreement `Ad` (the `addr` field is `ha`).
At `Ad := AddrAgreeNoArgv`, inferred from `ha`, it is
the F6 statement. -/
theorem MemF6.of_memF3 {μ : MemMap} {σ : VState} {m : Mem} {Ad : PtrMap → Mem → Prop}
    (h : MemF3 μ σ m) (hk : LockF6 μ σ m)
    (ha : Ad μ.ι m) (hl : LiveAgree μ.ι σ m) (ho : StackOwned m) (hv : VFrameCover σ)
    (hp : PlaceInv μ m) (hg : GlueF6NullBlk.GlueInvF6 μ m) (hh : HeapMalloc m)
    (hs : StackSized μ m) : MemF6 μ σ m false Ad :=
  ⟨h.inv, h.sb, h.nc, hk, h.vab, h.padG, ha, hl, ho, hv, hp, hg, hh, hs⟩

/-! ## 2. The block invariant -/

/-- **(L0)'s per-leaf provenance clause.** At `wild := false` (F6a) it is F4's: the leaf has one
allocation id or the empty provenance (`nil_prov`). At `wild := true` (F6 with `inttoptr`) it also
admits Vellvm's wildcard provenance `p.2 = none`, which `inttoptr` produces and `EnvRel` relates to
an LLVM2Lean `noprov` pointer (`PtrRel.noprovWild`). The extra disjunct makes `true` weaker, not
stronger (`LeafProv6.weaken`): the only new obligation, `p.2 = none` for an `inttoptr` result, falls
on the producer, the I2P step, which reads it off Vellvm's result. A consumer at `true` gets one more
case, and at an access `F6.BadWild` excludes it. It is reducible, so at `false` it unfolds to F4's
clause by `rfl` and `.inl`/`.inr`/`rcases` on it work unchanged. -/
@[reducible] def LeafProv6 : Bool → Equiv.Bridge.VPtr → Prop
  | false, p => (∃ aid, p.2 = some [aid]) ∨ p.2 = some []
  | true, p => (∃ aid, p.2 = some [aid]) ∨ p.2 = some [] ∨ p.2 = none

/-- **(L4)'s environment clause.** At `wild := false` (F6a) it is F4's: no LLVM2Lean local holds a
`noprov` pointer at any depth (`RelF3.valNoprov`). At `wild := true` it is `True`: an `inttoptr`
result, or a frozen poison pointer, is a `noprov` value, with or without an `I2PStamp`. A consumer
that needs to know what a `noprov` leaf of `ρ` is reads it off `EnvRel`'s `PtrRel` (only
`noprovNil`/`noprovWild` relate to `.noprov`, so the Vellvm leaf is `(a, some [])` or
`(a, none)`), and excludes its use as an address with `F6.BadWild`; it is not restated here.
Reducible, like `LeafProv6`. -/
@[reducible] def NoprovOk6 : Bool → Env → Prop
  | false, ρ => ∀ w ∈ ρ.toList, RelF3.valNoprov w = false
  | true, _ => True

/-- **F6's `LocalsLive`**: `RelF4.LocalsLiveF4` whose stack disjunct no longer requires the block to
be alive or owned by a frame of `mem` (a dangling stack pointer is a value; only its access is
excluded, by `NoDanglingObs`). (L0) is `LeafProv6 wild` and (L4) is `NoprovOk6 wild`. At the default
`wild := false` they are F4's and F6a-only; `wild := true` is their F6 form (module docstring, open
point 3). The conjunct shape is the same at both values. -/
def LocalsLiveF6 (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) (wild : Bool := false) : Prop :=
  (∀ i v, Maps.lookup i (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v, LeafProv6 wild p) ∧
  NoprovOk6 wild ρ ∧
  (∀ i v, Maps.lookup i (locals x.st) = some v → ∀ aid ∈ RelF3.dvAids v,
    GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false) ∧
  RelF3.LogMatch μ x mem

/-- **F4's `LocalsLive` gives F6's** (the stack disjunct only loses conjuncts). -/
theorem LocalsLiveF6.of_F4 {μ : MemMap} {x : VPos} {ρ : Env} {mem : Mem}
    (h : LocalsLiveF4 μ x ρ mem) : LocalsLiveF6 μ x ρ mem := by
  obtain ⟨l0, l4, l1, lm⟩ := h
  refine ⟨l0, l4, fun i v hv aid ha => ?_, lm⟩
  rcases l1 i v hv aid ha with hg | hh | ⟨le, b, k, hl, hb, hk, -, hh, hr, hs, -, hp⟩
  · exact .inl hg
  · exact .inr (.inl hh)
  · exact .inr (.inr ⟨le, b, k, hl, hb, hk, hh, hr, hs, hp⟩)

/-- `LeafProv6` is monotone in `wild`. -/
theorem LeafProv6.weaken {p : Equiv.Bridge.VPtr} (h : LeafProv6 false p) : LeafProv6 true p := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **The F6a `LocalsLive` gives the F6 one** (`wild := false` to `wild := true`): (L0) gains a
disjunct and (L4) becomes `True`; (L1) and `LogMatch` are the same. -/
theorem LocalsLiveF6.weaken {μ : MemMap} {x : VPos} {ρ : Env} {mem : Mem}
    (h : LocalsLiveF6 μ x ρ mem) : LocalsLiveF6 μ x ρ mem true :=
  ⟨fun i v hv p hp => LeafProv6.weaken (h.1 i v hv p hp), trivial, h.2.2.1, h.2.2.2⟩

mutual
/-- **No wildcard on either side gives the pairing clause**: `ValRel`-related values, the Vellvm one
with no pointer leaf at the wildcard provenance and the LLVM2Lean one with no `noprov` leaf, meet
`WildPairsF6.WildPairV`. Each pointer leaf pair is a `PtrRel` pair: `alloc`/`nullBlock` meet it
(`False ↔ False`), `noprovNil` is excluded by `valNoprov`, `noprovWild`/`nullBlockWild` by the
provenance. It goes through `PtrRel`, so it holds whatever `I2PStamp` `PtrRel` admits. -/
theorem wildPairV_of_rel {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : Val}, ValRel ι dt v w →
    (∀ p ∈ RelF3.dvPtrs v, p.2 ≠ none) → RelF3.valNoprov w = false → WildPairsF6.WildPairV v w
  | _, _, _, .int _ _, _, _ => trivial
  | _, _, _, .float _, _, _ => trivial
  | _, _, _, .double _, _, _ => trivial
  | _, _, _, .none, _, _ => trivial
  | _, _, _, .poison _ _ _, _, _ => trivial
  | _, _, _, .ptr p _ hpq, hv, hw => by
    have hp := hv p (by simp [RelF3.dvPtrs])
    simp only [WildPairsF6.WildPairV, WildPairsF6.WildPair]
    cases hpq with
    | alloc => simp
    | nullBlock => simp
    | noprovNil => simp [RelF3.valNoprov] at hw
    | noprovWild => exact absurd rfl hp
    | nullBlockWild => exact absurd rfl hp
  | _, _, _, .struct _ _ _ _ hf, hv, hw =>
    wildPairL_of_fields hf (fun p hp => hv p (by simpa [RelF3.dvPtrs] using hp))
      (by simpa [RelF3.valNoprov] using hw)
  | _, _, _, .arr _ _ _ _ _ _ _ he, hv, hw =>
    wildPairL_of_elts he (fun p hp => hv p (by simpa [RelF3.dvPtrs] using hp))
      (by simpa [RelF3.valNoprov] using hw)
  | _, _, _, .vec _ _ _ _ _ _ _ he, hv, hw =>
    wildPairL_of_elts he (fun p hp => hv p (by simpa [RelF3.dvPtrs] using hp))
      (by simpa [RelF3.valNoprov] using hw)

/-- `wildPairV_of_rel` at a structure's fields. -/
theorem wildPairL_of_fields {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelFields ι dts vs ws → (∀ p ∈ RelF3.dvPtrs.dvPtrsL vs, p.2 ≠ none) →
    RelF3.valNoprov.valNoprovL ws = false → WildPairsF6.WildPairV.WildPairL vs ws
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons hv hf, hp, hw => by
    simp only [RelF3.dvPtrs.dvPtrsL, List.mem_append] at hp
    simp only [RelF3.valNoprov.valNoprovL, Bool.or_eq_false_iff] at hw
    exact ⟨wildPairV_of_rel hv (fun p h => hp p (.inl h)) hw.1,
      wildPairL_of_fields hf (fun p h => hp p (.inr h)) hw.2⟩

/-- `wildPairV_of_rel` at an array's or vector's elements. -/
theorem wildPairL_of_elts {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelElts ι dt vs ws → (∀ p ∈ RelF3.dvPtrs.dvPtrsL vs, p.2 ≠ none) →
    RelF3.valNoprov.valNoprovL ws = false → WildPairsF6.WildPairV.WildPairL vs ws
  | _, _, _, .nil _, _, _ => trivial
  | _, _, _, .cons hv he, hp, hw => by
    simp only [RelF3.dvPtrs.dvPtrsL, List.mem_append] at hp
    simp only [RelF3.valNoprov.valNoprovL, Bool.or_eq_false_iff] at hw
    exact ⟨wildPairV_of_rel hv (fun p h => hp p (.inl h)) hw.1,
      wildPairL_of_elts he (fun p h => hp p (.inr h)) hw.2⟩
end

/-- **F6a's (L0) and (L4) give the pairing clause**: under `EnvRel`, at `wild := false` no local of
Vellvm has the wildcard provenance (`LeafProv6 false`) and no level of `ρ` has a `noprov` leaf
(`NoprovOk6 false`), so every pointer leaf pair is (provenance, `.val`). This is what makes
`EnvRel6 false` weaken to `EnvRel6 true` (`AtBlockF6.weaken`). -/
theorem wildPairs6_of_false {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} (hE : EnvRel ι sc Γ l ρ)
    (hL0 : ∀ i v, Maps.lookup i l = some v → ∀ p ∈ RelF3.dvPtrs v, LeafProv6 false p)
    (hL4 : NoprovOk6 false ρ) : WildPairsF6.WildPairs6 sc l ρ := by
  intro lvl x dv w hsc hx hw
  obtain ⟨dv', w', _, hx', hw', _, _, _, hrel⟩ := hE.2.2 lvl x hsc
  rw [hx, Option.some.injEq] at hx'; rw [hw, Option.some.injEq] at hw'
  subst hx' hw'
  refine wildPairV_of_rel hrel (fun p hp hn => ?_) (hL4 w ?_)
  · rcases hL0 x dv hx p hp with ⟨aid, h⟩ | h <;> simp [hn] at h
  · exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hw)

/-- `EnvRel6` survives masking dead slots (`RelF4.EnvRel.mask`; a masked slot constrains nothing,
so the pairing clause only loses levels). -/
theorem _root_.Equiv.Whole.WildPairsF6.EnvRel6.mask {wild : Bool} {ι : PtrMap} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} (dead : List local_id)
    (hE : WildPairsF6.EnvRel6 wild ι sc Γ l ρ) : WildPairsF6.EnvRel6 wild ι (maskSc dead sc) Γ l ρ := by
  cases wild
  · exact EnvRel.mask dead hE
  · exact ⟨EnvRel.mask dead hE.1, fun lvl x dv w h => hE.2 lvl x dv w (maskSc_getElem? h).1⟩

/-- **`R_F6`'s invariant at the block's environment and memory**: `RelF4.LiveF4` with
`LocalsLiveF6 … wild`, and `MemPtrsF6Defs.MemPtrsLive6 … wild` (Vellvm memory's
pointer bytes name admissible blocks, what a `load ptr` needs to re-establish (L0)/(L1)/`ArgvOnly4`
for the new local; at `wild := true` a stored pointer may have the wildcard provenance). -/
def LiveF6 (μ : MemMap) (ex : Option local_id) (x : VPos) (ρ : Env) (mem : Mem)
    (wild : Bool := false) : Prop :=
  LocalsLiveF6 μ x ρ mem wild ∧ RelF3.StackLogged μ x mem ∧ RelF4.HeapLogged μ x mem ∧
    ArgvOnly4 μ ex x mem ∧ PadG μ mem ∧ RelF3.AlignInv μ x mem ∧
    MemPtrsF6Defs.MemPtrsLive6 μ x mem wild

/-- **The callee keeps every visible stack block visible** (`CalleeKeep6`'s third conjunct): a stack
block of the caller's memory `m` that is not `hidden` is still a record of `m'` that is not
`hidden`. `StackKept` says this only for *alive* frame blocks. `LocalsLiveF6`'s stack disjunct also
admits a dead block (a dangling pointer), and it asks `hidden = false`. LLVM2Lean hides only the
innermost frame's blocks at a `tail` call (`Mem.setFrameHidden`) and reveals them when it returns, and
a dead block is in no frame, so a callee that returns keeps this. Every segment producer proves it:
the callee's entry (`calleeKeep6_enterSt`), the pop at `ret`, and the walk's code steps (`RecKeep6`). -/
def StackVisKept6 (m m' : Mem) : Prop :=
  ∀ b k, m.meta? b = some k → k.kind = .stack → k.hidden = false →
    ∃ k', m'.meta? b = some k' ∧ k'.hidden = false

theorem StackVisKept6.refl (m : Mem) : StackVisKept6 m m :=
  fun _ k hk _ hh => ⟨k, hk, hh⟩

/-- `StackVisKept6` composes when the middle memory keeps the fixed fields (`FixedKept` keeps
`kind = .stack`). -/
theorem StackVisKept6.trans {m1 m2 m3 : Mem} (h12 : StackVisKept6 m1 m2)
    (hF : Equiv.Whole.GlueF3.FixedKept m1 m2) (h23 : StackVisKept6 m2 m3) : StackVisKept6 m1 m3 := by
  intro b k hk hs hh
  obtain ⟨k2, hk2, hh2⟩ := h12 b k hk hs hh
  obtain ⟨k2', hk2', hfx⟩ := hF b k hk
  rw [hk2] at hk2'; cases hk2'
  have hs2 : k2.kind = .stack := by
    have := congrArg LLVM2Lean.IR.Fixed.kind hfx
    exact this.trans hs
  exact h23 b k2 hk2 hs2 hh2

/-- `LiveF6.weaken`: `LocalsLiveF6.weaken` in the first conjunct and `MemPtrsLive6.weaken` in the
7th. -/
theorem LiveF6.weaken {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (h : LiveF6 μ ex x ρ mem) : LiveF6 μ ex x ρ mem true :=
  ⟨h.1.weaken, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.weaken⟩

/-- `MemPtrsF6Defs.MemLeafProv6` is `LeafProv6` (the copy that file keeps because this one imports
it). -/
theorem memLeafProv6_eq (wild : Bool) (p : Equiv.Bridge.VPtr) :
    MemPtrsF6Defs.MemLeafProv6 wild p = LeafProv6 wild p := by
  cases wild <;> rfl

/-- **What a segment keeps from its entry state, F6**: `GlueF4.CalleeKeep4` without its first
clause (no new fragment byte), which a pointer store breaks, and with `StackVisKept6` (a visible
stack block stays visible, read by the caller's `LocalsLiveF6` at the resume). -/
def CalleeKeep6 (s1 s2 : St) : Prop :=
  s2.addrs.globals = s1.addrs.globals ∧ GlueF4.GlobsKept s1.mem s2.mem ∧
    StackVisKept6 s1.mem s2.mem

theorem CalleeKeep6.of_F4 {s1 s2 : St} (h : GlueF4.CalleeKeep4 s1 s2)
    (hv : StackVisKept6 s1.mem s2.mem) : CalleeKeep6 s1 s2 :=
  ⟨h.2.1, h.2.2, hv⟩

/-- **`CalleeKeep6` with the OS pin**: `CalleeKeep6` and the callee keeps `os.started = false`
(`s1.os.started = false → s2.os.started = false`), as `GlueF4.CalleeKeep4Os` is to `CalleeKeep4`. It is
`StepF6`'s `keepG`: the caller's `R_F6` carries the os fact at its block state (`MidBlockF6Os`), which
the resume re-establishes from this clause, and the callee meets it by its own `R_F6` at its `ret`
(`AtTermF6`'s os conjunct). A separate definition so that `CalleeKeep6`, which `InvF6` names, keeps its
text (the `CalleeKeep4Os` split). -/
def CalleeKeep6Os (s1 s2 : St) : Prop :=
  CalleeKeep6 s1 s2 ∧ (s1.os.started = false → s2.os.started = false)

/-- `CalleeKeep6Os` forgets to `CalleeKeep6`. -/
theorem CalleeKeep6Os.toKeep {s1 s2 : St} (h : CalleeKeep6Os s1 s2) : CalleeKeep6 s1 s2 := h.1

theorem CalleeKeep6Os.of_F4Os {s1 s2 : St} (h : GlueF4.CalleeKeep4Os s1 s2)
    (hv : StackVisKept6 s1.mem s2.mem) : CalleeKeep6Os s1 s2 :=
  ⟨CalleeKeep6.of_F4 h.1 hv, h.2⟩

/-- **A callee's entry keeps `CalleeKeep6`**: `enterSt` only pushes a frame, so the records are
`s1`'s (`RelF4.calleeKeep4_enterSt` and the same `meta?`). -/
theorem calleeKeep6_enterSt [Who] {s1 : St} {cfg : SemCfg} {g : FnId} {a : FnAttrs} :
    CalleeKeep6 s1 (s1.setMem (enterSt cfg g a s1).mem) :=
  CalleeKeep6.of_F4 RelF4.calleeKeep4_enterSt fun b k hk _ hh =>
    ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hh⟩

/-- **`R_F6`'s block invariant**: `RelF4.InvF4` with `LiveF6 … wild`, without `NoFrag4`, and with
`CalleeKeep6`. -/
def InvF6 (μ : MemMap) (ex : Option local_id) (x : VPos) (cl : SegL) (ρ : Env) (mem : Mem)
    (wild : Bool := false) : Prop :=
  LiveF6 μ ex x ρ mem wild ∧ Equiv.Whole.GlueF3.StackKept cl.s0.mem mem ∧
    Equiv.Whole.GlueF3.FixedKept cl.s0.mem mem ∧ CalleeKeep6 cl.s0 (cl.s0.setMem mem) ∧
    Equiv.Sim.BlockSane4.BlockSane4 μ mem

/-- **`InvF4` gives `InvF6`** (F6's block invariant drops conjuncts, and adds `StackVisKept6`,
given by `hv`, and `MemPtrsLive6`, given by `hmp`). -/
theorem InvF6.of_F4 {μ : MemMap} {ex : Option local_id} {x : VPos} {cl : SegL} {ρ : Env} {mem : Mem}
    (h : InvF4 μ ex x cl ρ mem) (hv : StackVisKept6 cl.s0.mem mem)
    (hmp : MemPtrsF6Defs.MemPtrsLive6 μ x mem) : InvF6 μ ex x cl ρ mem := by
  obtain ⟨⟨ll, sl, hl, ao, pg, ai⟩, sk, fk, -, ck, bs⟩ := h
  exact ⟨⟨LocalsLiveF6.of_F4 ll, sl, hl, ao, pg, ai, hmp⟩, sk, fk, CalleeKeep6.of_F4 ck hv, bs⟩

/-- `InvF6.weaken`: `LiveF6.weaken` in the first conjunct. -/
theorem InvF6.weaken {μ : MemMap} {ex : Option local_id} {x : VPos} {cl : SegL} {ρ : Env}
    {mem : Mem} (h : InvF6 μ ex x cl ρ mem) : InvF6 μ ex x cl ρ mem true :=
  ⟨h.1.weaken, h.2⟩

/-! ## 3. Activations -/

/-- **No `nofree` activation without a `nofree` definition**: when no definition of `m` is `nofree`, no live activation
is. At F4/F5 a program with a `nofree` definition is outside the fragment unless `FragX.freeOk`
holds, so `RootsF4` gives `free`'s `NofreeYoung`; at F6 `defX` keeps `freeOk` only when some
definition is `nofree` (`FragX.noNofreeDef`), and in the other case this conjunct gives
`NofreeYoung` for every block. -/
def NofreeDefs (m : Module) (s : St) : Prop :=
  (∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn → fn.attrs.nofree = false) →
    ∀ a ∈ s.acts, a.nofree = false

/-- **F6's activation invariant**: `RelF4.ActsF4` (plain activations, marks within the block
count) and `NofreeDefs`. It replaces `ActsF4` in place in `AtBlockF6`/`MidBlockF6`; `ActsF4` itself
is shared with F4/F5 and unchanged. -/
def ActsF6 (m : Module) (s : St) : Prop := ActsF4 s ∧ NofreeDefs m s

/-- **A step that keeps the activations keeps `NofreeDefs`.** -/
theorem NofreeDefs.of_acts_eq {m : Module} {s s' : St} (h : NofreeDefs m s) (ha : s'.acts = s.acts) :
    NofreeDefs m s' := fun hn => by unfold NofreeDefs at h; rw [ha]; exact h hn

/-- **A step that keeps the activations and every block record keeps `ActsF6`**
(`RelF4.actsF4_step`'s premises; the class owners' one-line case). -/
theorem ActsF6.of_acts_eq {m : Module} {s s' : St} (h : ActsF6 m s) (ha : s'.acts = s.acts)
    (hk : ∀ b k, s.mem.meta? b = some k → s'.mem.meta? b = some k) : ActsF6 m s' :=
  ⟨actsF4_step h.1 ha hk, h.2.of_acts_eq ha⟩

/-- **A call that returns keeps `ActsF6`** (`RelF4.actsF4_resume`'s premises). -/
theorem ActsF6.resume {m : Module} {s s' : St} (h : ActsF6 m s) (ha : s'.acts = s.acts)
    (hk : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem) : ActsF6 m s' :=
  ⟨actsF4_resume h.1 ha hk, h.2.of_acts_eq ha⟩

/-- **No activation** (before `@main` is entered). -/
theorem actsF6_nil {m : Module} {s : St} (h : s.acts = []) : ActsF6 m s :=
  ⟨actsF4_nil h, fun _ a ha => by rw [h] at ha; cases ha⟩

/-- **Entering a definition of `m` keeps `ActsF6`**: the pushed activation's `nofree` is the
definition's met with the call site's `{}` (`FnAttrs.act`, `FnAttrs.meet`), so it is `false` when no
definition of `m` is `nofree`. -/
theorem actsF6_enter (cfg : SemCfg) (g : FnId) {m : Module} {fn : Func} (hfn : m.funcs[g]? = some fn)
    (ha : Equiv.Corr.inertAttrsL fn.attrs = true) {s : St} (h : ActsF6 m s) :
    ActsF6 m (haveI : Who := Who.main; enterSt cfg g (fn.attrs.meet {}) s) := by
  letI : Who := Who.main
  refine ⟨actsF4_enter cfg g ha h.1, fun hn a ha' => ?_⟩
  rw [enterSt_acts] at ha'
  rcases List.mem_cons.mp ha' with rfl | ha'
  · simp [FnAttrs.act, FnAttrs.meet, hn g fn hfn]
  · exact h.2 hn a ha'

/-! ## 4. Block positions -/

/-- **At a block's entry, F6**: `RelF5.AtBlockF5`'s body with `MemF6` in place of `MemF3`. `wild`
(default `false`, F6a) is the memory lock's form, `MemF6 … wild`; full F6 uses `true`, where a stored
pointer byte may carry the wildcard provenance. -/
def AtBlockF6 (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop := fun _ _ => True)
    (x? : Option VPos := none) (wild : Bool := false)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue))
      (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    Equiv.Sim.TermF5.phiVals5 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs ∧
    WildPairsF6.EnvRel6 wild μ.ι (maskSc dead sc0) (cl.fn.inCtx lb ++ b.params.toArray)
      (addAll (locals cv.st) vs) ρ ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 cv.st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF6 μ cv.st.1 s.mem wild Ad ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s (GlueF4.declFix m X)) ∧
    Equiv.Whole.RelF1.nCalls vb.blk_code ≤ cl.fuel ∧
    RelF3.PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs)) ∧
    RootsF4 μ d sc0 (addAll (locals cv.st) vs) ρ s ∧ ActsF6 m s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧ (∀ x, x? = some x → UnnamedOk6 q μ x.st s.mem) ∧
    Tr (FVM.HasTicks.tick s .int)

/-- **In a block, F6**: `RelF5.MidBlockF5`'s body with `MemF6` in place of `MemF3`, at `MemF6 … wild`
as in `AtBlockF6`. -/
def MidBlockF6 (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id) (cv : SegV)
    (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop := fun _ _ => True) (x? : Option VPos := none)
    (wild : Bool := false) (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    WildPairsF6.EnvRel6 wild μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF6 μ st.1 s.mem wild Ad ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF6 m s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧ (∀ x, x? = some x → UnnamedOk6 q μ x.st s.mem) ∧
    Tr (FVM.HasTicks.tick s .int)

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr Tr' : Nat → Prop} {inv inv' : Env → Mem → Prop} {x? : Option VPos} {wild : Bool}
  {Ad : PtrMap → Mem → Prop}

/-- **`AtBlockF6` is monotone in the counter predicate and the block invariant.** -/
theorem AtBlockF6.mono (hT : ∀ k, Tr k → Tr' k) (hI : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad) :
    AtBlockF6 q μ m o genv w d dead cv cl Tr' inv' x? wild Ad := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hI _ _ h14, h15, h16, h17, h18, h19, h20, h21, hU, hT _ ht⟩

/-- **`MidBlockF6` is monotone in the counter predicate and the block invariant.** -/
theorem MidBlockF6.mono (hT : ∀ k, Tr k → Tr' k) (hI : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr' inv' x? wild Ad := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hI _ _ h16, h17, h18, h19, h20, h21, h22, h23, hU, hT _ ht⟩

/-- **`AtBlockF6` at F6a's block invariant weakens to full F6's memory lock and environment
relation** (`MemF6.weaken`): `EnvRel6 true`'s pairing clause comes from the
invariant's (L0)/(L4) at `false` at the position's locals (`wildPairs6_of_false`, `PosAt`). The block
invariant stays F6a's; `R_F6.weaken` widens it with `.mono`. -/
theorem AtBlockF6.weaken {ex : Option local_id} {x : VPos}
    (h : AtBlockF6 q μ m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) false Ad) :
    AtBlockF6 q μ m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) true Ad := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩ := h
  have hl : locals x.st = addAll (locals cv.st) vs := by
    rw [(h17 x rfl).2.2.2]; rfl
  refine ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, ⟨h7, ?_⟩, h8, h9, h10.weaken, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩
  exact wildPairs6_of_false h7 (hl ▸ h14.1.1.1) h14.1.1.2.1

/-- **`MidBlockF6` at F6a's block invariant weakens to full F6's memory lock and environment
relation** (as `AtBlockF6.weaken`). -/
theorem MidBlockF6.weaken {ex : Option local_id} {x : VPos}
    (h : MidBlockF6 q μ F m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) false Ad) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) true Ad := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩ := h
  have hl : locals x.st = locals st := by rw [(h19 x rfl).2.2.2]
  refine ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, ⟨h8, ?_⟩, h9, h10, h11, h12.weaken, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩
  exact wildPairs6_of_false h8 (hl ▸ h16.1.1.1) h16.1.1.2.1

/-- **An F5 entry position with the lock, `AddrAgree` and `LiveAgree` at its memory is an F6 one**
(with the block invariant widened by `hI`, e.g. `InvF6.of_F4`). `hN` quantifies over every state, and
`ActsF4` says nothing about `nofree`, so `hN` is dischargeable only when `m` has a `nofree`
definition (the antecedent of `NofreeDefs` is then false); a consumer at a module with none needs the
state's own `NofreeDefs` instead. -/
theorem AtBlockF6.ofF5 (h : RelF5.AtBlockF5 q μ m o genv w d dead cv cl Tr inv x?)
    (hI : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (hA : ∀ σ mem, MemF3 μ σ mem →
      LockF6 μ σ mem ∧ AddrAgreeNoArgv μ.ι mem ∧ LiveAgree μ.ι σ mem ∧ StackOwned mem ∧
        VFrameCover σ ∧ PlaceInv μ mem ∧ GlueF6NullBlk.GlueInvF6 μ mem ∧ HeapMalloc mem ∧
        StackSized μ mem)
    (hN : ∀ s : St, ActsF4 s → NofreeDefs m s)
    (hU : ∀ mem, GlueF4.ConstGlobals μ q genv mem → ∀ x, x? = some x → UnnamedOk6 q μ x.st mem) :
    AtBlockF6 q μ m o genv w d dead cv cl Tr inv' x? := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, ht⟩ := h
  obtain ⟨hk, ha, hl, ho, hv, hp, hg, hh, hs⟩ := hA _ _ h10
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, MemF6.of_memF3 h10 hk ha hl ho hv hp hg hh hs, h11, h12, h13, hI _ _ h14, h15, h16, h17, h18, ⟨h19, hN s h19⟩, h20, h21, hU _ h21, ht⟩

/-- **Rule 6, mutation: the counter conjunct is not vacuous** (as `RelF5.AtBlockF5.not_false`). -/
theorem AtBlockF6.not_false (h : AtBlockF6 q μ m o genv w d dead cv cl (fun _ => False) inv x? wild Ad) :
    False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := h
  exact ht

/-- **Rule 6, mutation (in a block).** -/
theorem MidBlockF6.not_false
    (h : MidBlockF6 q μ F m o genv w d dead cv cl (fun _ => False) inv x? wild Ad) :
    False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := h
  exact ht

/-- **The memory conjunct is not vacuous**: an F6 entry position has `MemF6` at its state. -/
theorem AtBlockF6.memF6 (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad) :
    ∃ s : St, MemF6 μ cv.st.1 s.mem wild Ad := by
  obtain ⟨-, -, -, -, -, -, s, -, -, -, -, -, -, -, -, -, h10, -⟩ := h
  exact ⟨s, h10⟩

end

/-! ### `AtBlockF6` and `MidBlockF6` at pinned witnesses, and with LLVM2Lean's OS state unstarted

`ArgvStrEq.AtBlockF6At`/`MidBlockF6At` and their `_iff`s are moved here unchanged from `ArgvStrAccInst`
(same names, declared in namespace `Equiv.Whole.ArgvStrEq`). `AtBlockF6Os`/`MidBlockF6Os` are
`RelF4.AtBlockF4Os`/`MidBlockF4Os` at F6: the pinned position at some block state `s` with
`s.os.started = false` (condition C1 of `RelF4`'s section on the OS state: a library output call writes
to stream `fd` exactly when the OS table is unstarted, llvm2lean `IR/Sem/Libc/Base.lean:222-234`).
`R_F6` uses them; `AtBlockF6`/`MidBlockF6` do not change. -/

/-- **`AtBlockF6` at given L-side witnesses**: `RelF6.AtBlockF6`'s body with the label `lb`, the
registers `ρ` and the state `s` as parameters, at RelF6's `Ad` (default `AddrAgreeNoArgv`). -/
def _root_.Equiv.Whole.ArgvStrEq.AtBlockF6At (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop)
    (inv : Env → Mem → Prop) (x? : Option VPos) (wild : Bool) (lb : Label) (ρ : Env) (s : St)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue)),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    Equiv.Sim.TermF5.phiVals5 (locals cv.st) (globals cv.st) cv.fr vb.blk_phis = some vs ∧
    WildPairsF6.EnvRel6 wild μ.ι (maskSc dead sc0) (cl.fn.inCtx lb ++ b.params.toArray)
      (addAll (locals cv.st) vs) ρ ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 cv.st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF6 μ cv.st.1 s.mem wild Ad ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s (GlueF4.declFix m X)) ∧
    Equiv.Whole.RelF1.nCalls vb.blk_code ≤ cl.fuel ∧
    RelF3.PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs)) ∧
    RootsF4 μ d sc0 (addAll (locals cv.st) vs) ρ s ∧ ActsF6 m s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧ (∀ x, x? = some x → UnnamedOk6 q μ x.st s.mem) ∧
    Tr (FVM.HasTicks.tick s .int)

/-- **`MidBlockF6` at given L-side witnesses**: `RelF6.MidBlockF6`'s body with the label `lb`, the
executed prefix `isp`, the registers `ρ` and the state `s` as parameters, at RelF6's `Ad` (default
`AddrAgreeNoArgv`). -/
def _root_.Equiv.Whole.ArgvStrEq.MidBlockF6At (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop) (x? : Option VPos)
    (wild : Bool) (lb : Label) (isp : List Inst) (ρ : Env) (s : St)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isr : List Inst) (st : FusedS),
    cl.fn.blocks[lb]? = some b ∧ Equiv.Whole.Scope.vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre) rest isr ∧
    WildPairsF6.EnvRel6 wild μ.ι (maskSc dead (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    Equiv.Whole.RelF1.FramesV genv cv.s0 st ∧ RelF3.FramesF3 m cl.f cl.s0 s ∧
    MemF6 μ st.1 s.mem wild Ad ∧ Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s ∧
    s.addrs.globals = cl.s0.addrs.globals ∧ μ.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    Equiv.Whole.RelF1.nCalls rest ≤ cl.fuel ∧ RelF3.PosAt x? vb.blk_id rest vb.blk_term st ∧
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s ∧ ActsF6 m s ∧
    (∀ x, x? = some x → LocalsInLogG q x (Equiv.Corr.argvOf d) ∧ GlueF4.MemInLogG q x) ∧
    GlueF4.ConstGlobals μ q genv s.mem ∧ (∀ x, x? = some x → UnnamedOk6 q μ x.st s.mem) ∧
    Tr (FVM.HasTicks.tick s .int)

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
  {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
  {cv : SegV} {cl : SegL} {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos}
  {wild : Bool} {Ad : PtrMap → Mem → Prop}

/-- **`AtBlockF6` is `AtBlockF6At` at some label, registers and state.** -/
theorem _root_.Equiv.Whole.ArgvStrEq.atBlockF6_iff :
    AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad ↔
      ∃ lb ρ s, ArgvStrEq.AtBlockF6At q μ m o genv w d dead cv cl Tr inv x? wild lb ρ s Ad :=
  ⟨fun ⟨lb, b, vb, sc0, vs, ρ, s, h⟩ => ⟨lb, ρ, s, b, vb, sc0, vs, h⟩,
    fun ⟨lb, ρ, s, b, vb, sc0, vs, h⟩ => ⟨lb, b, vb, sc0, vs, ρ, s, h⟩⟩

/-- **`MidBlockF6` is `MidBlockF6At` at some label, prefix, registers and state.** -/
theorem _root_.Equiv.Whole.ArgvStrEq.midBlockF6_iff :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad ↔
      ∃ lb isp ρ s, ArgvStrEq.MidBlockF6At q μ F m o genv w d dead cv cl Tr inv x? wild lb isp ρ s Ad :=
  ⟨fun ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩ =>
      ⟨lb, isp, ρ, s, b, vb, sc0, pre, rest, isr, st, h⟩,
    fun ⟨lb, isp, ρ, s, b, vb, sc0, pre, rest, isr, st, h⟩ =>
      ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h⟩⟩

end

open Equiv.Whole.ArgvStrEq (AtBlockF6At MidBlockF6At atBlockF6_iff midBlockF6_iff)

/-- **`AtBlockF6` with the OS state unstarted at its block state**: `ArgvStrEq.AtBlockF6At` at some
`lb ρ s` with `s.os.started = false`. -/
def AtBlockF6Os (q : mcfg dtyp) (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit)
    (d : VDef) (dead : List local_id) (cv : SegV) (cl : SegL) (Tr : Nat → Prop)
    (inv : Env → Mem → Prop) (x? : Option VPos) (wild : Bool)
    (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ lb ρ s, AtBlockF6At q μ m o genv w d dead cv cl Tr inv x? wild lb ρ s Ad ∧ s.os.started = false

/-- **`MidBlockF6` with the OS state unstarted at its block state**: `ArgvStrEq.MidBlockF6At` at some
`lb isp ρ s` with `s.os.started = false`. -/
def MidBlockF6Os (q : mcfg dtyp) (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (dead : List local_id)
    (cv : SegV) (cl : SegL) (Tr : Nat → Prop) (inv : Env → Mem → Prop) (x? : Option VPos)
    (wild : Bool) (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∃ lb isp ρ s, MidBlockF6At q μ F m o genv w d dead cv cl Tr inv x? wild lb isp ρ s Ad ∧
    s.os.started = false

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos} {wild : Bool}
  {Ad : PtrMap → Mem → Prop}

/-- `AtBlockF6Os` forgets to `AtBlockF6`. -/
theorem AtBlockF6Os.toAt (h : AtBlockF6Os q μ m o genv w d dead cv cl Tr inv x? wild Ad) :
    AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad :=
  let ⟨lb, ρ, s, h, _⟩ := h
  atBlockF6_iff.2 ⟨lb, ρ, s, h⟩

/-- `MidBlockF6Os` forgets to `MidBlockF6`. -/
theorem MidBlockF6Os.toMid (h : MidBlockF6Os q μ F m o genv w d dead cv cl Tr inv x? wild Ad) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad :=
  let ⟨lb, isp, ρ, s, h, _⟩ := h
  midBlockF6_iff.2 ⟨lb, isp, ρ, s, h⟩

end

section
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr Tr' : Nat → Prop} {inv inv' : Env → Mem → Prop} {x? : Option VPos} {wild : Bool}
  {Ad : PtrMap → Mem → Prop}

/-- **`AtBlockF6Os` is monotone in the counter predicate and the block invariant** (`AtBlockF6.mono` at
the same block state). -/
theorem AtBlockF6Os.mono (hT : ∀ k, Tr k → Tr' k) (hI : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : AtBlockF6Os q μ m o genv w d dead cv cl Tr inv x? wild Ad) :
    AtBlockF6Os q μ m o genv w d dead cv cl Tr' inv' x? wild Ad := by
  obtain ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩, hos⟩ := h
  exact ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hI _ _ h14, h15, h16, h17, h18, h19, h20, h21, hU, hT _ ht⟩, hos⟩

/-- **`MidBlockF6Os` is monotone in the counter predicate and the block invariant.** -/
theorem MidBlockF6Os.mono (hT : ∀ k, Tr k → Tr' k) (hI : ∀ ρ mem, inv ρ mem → inv' ρ mem)
    (h : MidBlockF6Os q μ F m o genv w d dead cv cl Tr inv x? wild Ad) :
    MidBlockF6Os q μ F m o genv w d dead cv cl Tr' inv' x? wild Ad := by
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, hos⟩ := h
  exact ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hI _ _ h16, h17, h18, h19, h20, h21, h22, h23, hU, hT _ ht⟩, hos⟩

/-- **`AtBlockF6Os` at F6a weakens to full F6's lock** (`AtBlockF6.weaken` at the same block state). -/
theorem AtBlockF6Os.weaken {ex : Option local_id} {x : VPos}
    (h : AtBlockF6Os q μ m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) false Ad) :
    AtBlockF6Os q μ m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) true Ad := by
  obtain ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩, hos⟩ := h
  have hl : locals x.st = addAll (locals cv.st) vs := by
    rw [(h17 x rfl).2.2.2]; rfl
  refine ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, ⟨h7, ?_⟩, h8, h9, h10.weaken, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩, hos⟩
  exact wildPairs6_of_false h7 (hl ▸ h14.1.1.1) h14.1.1.2.1

/-- **`MidBlockF6Os` at F6a weakens to full F6's lock** (`MidBlockF6.weaken` at the same block state). -/
theorem MidBlockF6Os.weaken {ex : Option local_id} {x : VPos}
    (h : MidBlockF6Os q μ F m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) false Ad) :
    MidBlockF6Os q μ F m o genv w d dead cv cl Tr (fun ρ mem => InvF6 μ ex x cl ρ mem) (some x) true Ad := by
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, hos⟩ := h
  have hl : locals x.st = locals st := by rw [(h19 x rfl).2.2.2]
  refine ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, ⟨h8, ?_⟩, h9, h10, h11, h12.weaken, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, hos⟩
  exact wildPairs6_of_false h8 (hl ▸ h16.1.1.1) h16.1.1.2.1

end

/-! ## 5. The relation -/

/-- **The F6 block relation**: `RelF4.R_F4`'s shape, with `AtBlockF6Os`/`MidBlockF6Os` (`AtBlockF6`/
`MidBlockF6` pinned at a block state with LLVM2Lean's OS state unstarted, as `R_F4`'s
`AtBlockF4Os`/`MidBlockF4Os`) at the oracle
invariant of F6's machine (`F6.OracleFrom6 (VStep6 q F) Rq6 o x`, from the state's internal counter)
and the block invariant `InvF6`. `wild` (default `false`) is both the block invariant's form
(`InvF6 … wild`) and the memory lock's (`AtBlockF6`/`MidBlockF6 … wild`, i.e. `MemF6 … wild`); full F6
uses `true`, since an `inttoptr` result puts a `noprov` local in `ρ` and a store can put its bytes in
memory. `Rq` (default `F6.Rq6`)
is the request map the oracle invariant answers; every existing use is at the default, and the
relocation route instantiates it at its own map (pass it by name, `(Rq := …)`). -/
def R_F6 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (wild : Bool := false)
    (Rq : VPos → List F6.Req6 := F6.Rq6) (Ad : PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  SegAt F cv x ∧
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    GlobalsInv μ q genv cl.s0 ∧ GlueF4.GlobalsLogInv μ q genv cl.s0.mem ∧ LibTable q F genv ∧
    (AtBlockF6Os q μ m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (F6.OracleFrom6 (F6.VStep6 q F) Rq o x)
        (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad ∨
      MidBlockF6Os q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
        (F6.OracleFrom6 (F6.VStep6 q F) Rq o x)
        (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem wild) (some x) wild Ad)

/-- **`R_F6` weakens to the full-F6 block invariant** (`wild := true`): `InvF6.weaken` under
`AtBlockF6.mono`/`MidBlockF6.mono`, after `AtBlockF6.weaken`/`MidBlockF6.weaken` for the memory lock.
At any request map `Rq`. -/
theorem R_F6.weaken {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {Rq : VPos → List F6.Req6}
    {Ad : PtrMap → Mem → Prop} (h : R_F6 q ws m F genv o μ x cv cl false Rq Ad) :
    R_F6 q ws m F genv o μ x cv cl true Rq Ad := by
  obtain ⟨hS, d, w, hH, hG, hGL, hLib, hA⟩ := h
  refine ⟨hS, d, w, hH, hG, hGL, hLib, ?_⟩
  rcases hA with hA | hM
  · exact .inl (AtBlockF6Os.mono (fun _ h => h) (fun _ _ h => InvF6.weaken h) hA.weaken)
  · exact .inr (MidBlockF6Os.mono (fun _ h => h) (fun _ _ h => InvF6.weaken h) hM.weaken)

/-- `R_F6` at `false` gives `R_F6` at any `wild` (`R_F6.weaken` at `true`). -/
theorem R_F6.toWild {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {Rq : VPos → List F6.Req6}
    {Ad : PtrMap → Mem → Prop} (wild : Bool) (h : R_F6 q ws m F genv o μ x cv cl false Rq Ad) :
    R_F6 q ws m F genv o μ x cv cl wild Rq Ad := by
  cases wild
  · exact h
  · exact h.weaken

end Equiv.Whole.RelF6
