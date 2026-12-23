import Equiv.Sim.InstrF6Store
import Equiv.Ops.SerFragFacingW

/-!
# `MemF6 … true` after a store

The `wild := true` twins of `InstrF6Store.MemF6.write` / `MemF6.store`. At `wild := true` the lock asks
less of a Vellvm pointer byte (`PtrBytesOk … true`: in range
only, the wildcard provenance allowed) and more of the LLVM2Lean byte facing it
(`PtrBytesFrag … true`: a wildcard byte faces the address's data byte). So:

* `MemF6.writeW`: `MemF6.write` at `true`, with `hbs` only `InRange64` and `PtrBytesFrag … true`
  of the new states given (`hPF`).
* `MemF6.storeW`: `MemF6.store` at `true`. The pointer leaves of the stored value are in range
  (`hleaf`, no provenance condition), and the value's leaves are paired (`WildPairV v w`,
  `SerFragFacingW`): with it, `PtrBytesFrag.storeW` gives `hPF` through `serFragFacingW`, so the
  store needs no `StoreFragFacing`-style premise.

`MemF6` reaches the input by `MemF6.weaken`. `MemPtrsLive6 … true` after the store is in
`MemPtrsStoreW6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Sim.InstrF6StoreW

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU
open LLVM2Lean.IR (Mem BlockId)
open Equiv.Whole.RelF6 (MemF6 LockF6 AdCarry)
open Equiv.Sim.MemIntrF6Copy (CopyL write_shape none_setRange vlive_setRange vcover_setRange)
open Equiv.Sim.InstrF6Store (AllPB CleanP ser_ptrs noBV_of_valRel runMemE_store_ser copyL_store)
open Equiv.Ops.SerFragFacingW (serFragFacingW)
open Equiv.Whole.WildPairsF6 (WildPairV)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`MemF6 … true` after a write of bytes** on both sides (`MemF6.write` at `true`): every
Vellvm pointer byte written is in range (`hbs`, `PtrBytesOk … true`'s condition), and the new
states keep `PtrBytesFrag … true` (`hPF`). -/
theorem MemF6.writeW {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {μ : MemMap} {σ σ' : VState} {m m' : Mem} (hM : MemF6 μ σ m true Ad)
    (hI : MemInv μ σ' m') (a : Z) (aid : N) (bs : List memory_byte)
    (hbs : AllPB (fun p => InRange64 p) bs) {u : Unit}
    (hw : runMemE (write_bytes (a, some [aid]) bs) σ = .raise_ret (σ', u))
    (hL : CopyL m m') (hPF : PtrBytesFrag μ σ' m' true) : MemF6 μ σ' m' true Ad := by
  obtain ⟨hown, hσ⟩ := write_shape hM.inv.rel a aid bs hw
  have hms := hL.metaSame
  have hfr := hL.frames
  have hback : ∀ b k, m'.meta? b = some k → m.meta? b = some k := fun b k hk => by
    rw [← hms b]; exact hk
  have hP : PtrBytesOk μ σ' true := by
    intro x p i aid' e hx he
    subst hσ
    change read_byte_raw_mem (setRange (memV σ) aid a.toInt bs) x = _ at hx
    rw [find_setRange] at hx
    split at hx
    · exact hbs _ (List.getElem_mem _) p i (Prod.mk.inj (Option.some.inj hx)).1
    · exact hM.lock.1 x p i aid' e hx he
  refine
    { inv := hI
      sb := hM.sb.of_metaSame hms
      nc := hM.nc.of_metaSame hms
      lock := ⟨hP, hL.fragsIn hM.lock.2.1, hPF⟩
      vab := ⟨fun aid' b base k hb hk => hM.vab.base aid' b base k hb (hback b k hk), ?_⟩
      padG := fun b o hp => by
        obtain ⟨k, hk, hs⟩ := hM.padG b o hp
        exact ⟨k, by rw [hms b]; exact hk, hs⟩
      addr := AdCarry.of_addr hM.addr fun b k' hk' => ⟨k', hback b k' hk', rfl, rfl⟩
      live := ?_
      owned := fun b k hk hs hl => by
        obtain ⟨fr, hf, hb⟩ := hM.owned b k (hback b k hk) hs hl
        exact ⟨fr, by rw [hfr]; exact hf, hb⟩
      vcover := ?_
      place := hM.place.of_fixed fun b k' hk' => ⟨k', (hms b) ▸ hk', rfl, id⟩
      glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_of_meta hM.glue.1 (hms 0),
        hM.glue.2.fixedKept hM.inv.rel.mapped fun b k hk => ⟨k, (hms b).trans hk, rfl⟩⟩
      heap := hM.heap.congr hms
      stackSz := hM.stackSz.congr hms }
  · subst hσ
    exact none_setRange hown _ hM.vab.zero
  · intro aid' b base hb
    subst hσ
    rw [vlive_setRange hown aid', hM.live aid' b base hb, hms b]
  · subst hσ
    exact vcover_setRange hM.vcover hown

section Store
open Vellvm.Semantics.LLVMEvents (Store)
open LLVM2Lean.IR (Ty Val encode)

/-- **`MemF6 … true` after a successful `store`** on both sides (`MemF6.store` at `true`): every
pointer leaf of the stored value is in range (`hleaf`), and its leaves are paired (`hpr`, so the
bytes written face as `PtrBytesFrag … true` asks, `serFragFacingW`). -/
theorem MemF6.storeW {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ σ' : VState} {m m' : Mem} (hM : MemF6 μ σ m true Ad)
    (hI : MemInv μ σ' m') (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t)
    (hst : t.storable = true) (v : dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (hleaf : ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, InRange64 a)
    (hpr : WildPairV v w)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64) (al : Nat) {u : Unit}
    (hr : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) σ = .raise_ret (σ', u))
    (hL : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m') : MemF6 μ σ' m' true Ad := by
  obtain ⟨bs, hser, hw⟩ := runMemE_store_ser σ dt addr aid v hr
  exact MemF6.writeW hM hI addr aid bs
    (ser_ptrs (P := fun p => InRange64 p) ⟨noBV_of_valRel hv, hleaf⟩ hser) hw (copyL_store hL)
    (PtrBytesFrag.storeW μ σ m hM.inv.rel hM.lock.2.2 dt t hlay hbv hst v w hv addr aid b base hι
      hoff (serFragFacingW μ.ι dt v t w hv hlay hbv hst hpr) hr hL)

end Store

end Equiv.Sim.InstrF6StoreW
