import Equiv.Whole.RelF6

/-!
# An accessed pointer of F6 is an allocation's live pointer

F6's locals invariant `RelF6.LocalsLiveF6` drops `LocalsLiveF4`'s `k.live = .alive` and frame-ownership
conjuncts from its stack arm: a dangling stack pointer is a value (`dangle_stack.ll`). Only its
*access* is excluded, by RunHypF6's clause 5 (`F6.NoDanglingObs`, `F6.BadDangling`). This file turns
the two back into `InstrF4Mem.LivePtrB`, which `addr_opd4` and every F4/F5 access lemma read, at the
pointer that is accessed. It replaces `RelF4.localsLive4_of_liveF4` at F6.

* `RelF6.StackOwned m` (`RelF6Defs`, the `MemF6.owned` field): every alive stack block of LLVM2Lean's
  memory is owned by a frame. `Mem.Wf.owned` gives only the other direction. The lemmas take it, with
  `LiveAgree`, as separate premises so that they also apply off `MemF6`; `livePtr4_access_memF6`
  reads both from `MemF6` (`.owned`, `.live`).
* `livePtrB_of_vlive`: a pointer leaf `(addr, some [aid])` of a local other than `ex`, with `aid`
  live in Vellvm (`F6.VLiveAid`), is `LivePtrB`. The stack arm gets `alive` from `LiveAgree` and the
  frame from `StackOwned`; the heap arm needs no liveness; the global arm is `ArgvOnly4`'s, as in F4.
* `livePtr4_access`: at a position where `F6.BadDangling` fails, a local accessed by the head
  (`F6.headAccessOps`) holds a `LivePtr4` pointer. This is the per-operand premise of `addr_opd4`.

Rule 6 (`RelF6LiveExamples`): `StackOwned` at `Mem.empty` and its mutation (an alive stack block in
no frame), and a dead stack block that satisfies `LocalsLiveF6`'s stack arm but is not `LivePtrB`
(so `VLiveAid` is needed). The program where `¬ BadDangling` fails is `F6Dangle.dangle_stack`.
-/

namespace Equiv.Whole.RelF6

open Equiv.Bridge (MemMap)
open Equiv.Whole.RelF4 (LiveF4 GlobalConstAid HeapAid ArgvOnly4)
open Equiv.Sim.InstrF3 (PtrIn LiveStackPtr)
open Equiv.Sim.InstrF4Mem (LivePtrB)
open Equiv.Sim.LocalsLive4 (LivePtr4 HeapPtr GlobalPtr)
open Equiv.Whole.RunHypF3 (VPos FTab EvalTo ptrOf)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
open LLVM2Lean.IR (Mem Env)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A live allocation's pointer leaf of a local is `LivePtrB`** (module docstring). -/
theorem livePtrB_of_vlive {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (hL : LiveF6 μ ex x ρ mem) (hA : LiveAgree μ.ι x.st.1 mem) (hO : StackOwned mem)
    {i : local_id} {v : dvalue} (hv : Maps.lookup i (locals x.st) = some v) (hex : ex ≠ some i)
    {addr : Z} {aid : N} (hp : PtrIn (addr, some [aid]) v) (hlv : F6.VLiveAid x.st.1 aid) :
    LivePtrB μ mem (addr, some [aid]) := by
  obtain ⟨⟨-, -, h1, -⟩, -, -, hAO, -⟩ := hL
  have hpm := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
  have haid := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs (p := (addr, some [aid])) rfl hpm
  rcases h1 i v hv aid haid with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad, -⟩ |
      ⟨le, b, k, -, hb, hk, hh, -, hs, hpad⟩
  · obtain ⟨b, r, k, hb, hk, hgc⟩ := hG
    obtain ⟨b', r', k', hb', hk', hl, hh, hpad⟩ := hAO i v hv hex aid haid ⟨b, r, k, hb, hk, hgc⟩
    rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
    exact .inr (.inr ⟨addr, aid, b, r, k, rfl, hb, hk, hgc, hl, hh, hpad⟩)
  · exact .inr (.inl ⟨addr, aid, b, r, k, fam, rfl, hb, hk, hkind, hpad⟩)
  · obtain ⟨k', hk', hal⟩ := (hA aid b le.base hb).1 hlv
    rw [hk] at hk'; cases hk'
    exact .inl ⟨addr, aid, b, le.base, k, rfl, hb, hk, hs, hal, hh, hO b k hk hs hal, hpad⟩

/-- **An accessed local holds a `LivePtr4` pointer** where `F6.BadDangling` fails (module
docstring): the per-operand premise of `InstrF4Mem.addr_opd4`. -/
theorem livePtr4_access {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    {F : FTab} (hL : LiveF6 μ ex x ρ mem) (hA : LiveAgree μ.ι x.st.1 mem) (hO : StackOwned mem)
    (hD : ¬ F6.BadDangling F x) {o : dtyp × exp dtyp} (ho : o ∈ F6.headAccessOps x)
    {i : local_id} {q : Equiv.Bridge.VPtr} (he : o.2 = EXP_Ident (ID_Local i))
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer q))) (hex : ex ≠ some i) :
    LivePtr4 μ mem q := by
  have h0 := hL.1.1 i _ hv q (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn .base)
  obtain ⟨addr, pr⟩ := q
  rcases h0 with ⟨aid, ha⟩ | ha
  · simp only at ha; subst ha
    have hlv : F6.VLiveAid x.st.1 aid := by
      refine Classical.byContradiction fun hn => ?_
      refine hD ⟨o, DVALUE_Base (DVALUE_Pointer (addr, some [aid])), addr, aid, ho, ?_, rfl, hn⟩
      rw [he]
      exact fun r _ k => Equiv.Sim.InstrF4Mem.VRun_atom4 r (some o.1) _ k x.st _
        (by simpa [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3,
          Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal] using hv)
    exact (livePtrB_of_vlive hL hA hO hv hex .base hlv).live4
  · exact .inr (.inr (.inr ha))

/-- `livePtr4_access` with `LiveAgree` and `StackOwned` read from `MemF6` (`.live`, `.owned`). -/
theorem livePtr4_access_memF6 {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    {F : FTab} (hL : LiveF6 μ ex x ρ mem) (hM : MemF6 μ x.st.1 mem)
    (hD : ¬ F6.BadDangling F x) {o : dtyp × exp dtyp} (ho : o ∈ F6.headAccessOps x)
    {i : local_id} {q : Equiv.Bridge.VPtr} (he : o.2 = EXP_Ident (ID_Local i))
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer q))) (hex : ex ≠ some i) :
    LivePtr4 μ mem q :=
  livePtr4_access hL hM.live hM.owned hD ho he hv hex

end Equiv.Whole.RelF6
