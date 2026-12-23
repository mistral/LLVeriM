import Equiv.Whole.StartLinkIntrPair
import LLVM2Lean.IR.Own.Bytes

/-!
# `load` and `store`: the memory core under the address-free `MemRen`

This file holds the part of the `.mem` arm's `load` and `store` cases that sees only memories.
The arm (`MemCase QLoad`/`QStore`, StartLinkStepMem) is a thin wrapper over
`StRen`/`Rel`. This is the same split as the intrinsics' StartLinkIntrPair.

On the fast path (`accessFree`, `accessFreeL_stmt`), `checkInstEffect` gives `ur = []`. The `load`
has `sp = {}`, so `Inst.exec .load` ends in
`LHeap.access (.load {} t p al [] none bar vol)`. At `Mem` that is
`memRead fun mm => (mm.maskUnread p []).loadViaUB bar {} t p al`
(LLVM2Lean `Sem/Access.lean`, `memAccess_loadB`), which is `mm.loadUB bar t p al`. The `store` is
`memWrite (·.storeVia {} t p v al)`, which is `·.store t p v al`.

* `ByteReadOk` (X-free): what a read of `n` bytes at `q` needs. It is shared by the
  `load` arm and `puts`' `readCStr`.
* `loadViaUB_pair`: the two loads, related. The **bar sets may differ** (`barU`, `barL`). The bytes
  read hold no fragment (`ByteReadOk.frags`), so no bar refuses them (`loadAddrBarred_of_unbarred`).
  Hence the linked activations' `addrBarSet` (which also lists the start activation `sa`) need not
  match the unlinked one.
* `storeVia_pair`: the two stores, related, at the pointer (`PNotDead`,
  StartLinkIntrPair). Nothing is read, so there is no fragment or `Z` premise; the written cells
  leave `Z` (`zDrop`).

No address is paired, and no new hypothesis is introduced.
-/

namespace Equiv.Whole.StartLinkRen
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **A read of `n` bytes at `q` is renaming-safe** between `mU` and `mL` (the shared byte-read
`Prop`; the X-free form):
* `reuse`: the reuse verdicts agree on the read block (`MemRen.loadU_ren`'s `hre`). This is S1
  (an accessed block is not dead, `reused_of_rel_not_dead`), and it is the only place it is read;
* `offZ`: no cell read is an exception cell (`loadU_ren`'s `hz`);
* `frags`: no byte read is a pointer fragment (`NoFrag`, `NoFragReach`). This is
  `loadU_ren`'s `hf`, and it also clears the capture bar (`loadViaUB_pair`);
* `keys`: the written-cell keys agree on the cells read. `Mem.uninitAt` (CStr.lean:19) reads them
  for `readCStr.go`'s UB message. It is a projection of `MemRen.keys`
  (`MemRen.byteReadOk` builds the structure from the other three fields).

Shared by the `load` arm (`RdLoad`) and `puts`' `readCStr` (`RdCStr`). -/
structure ByteReadOk (ren : BlockId → BlockId) (Z : List (BlockId × Nat)) (mU mL : Mem) (q : Ptr)
    (n : Nat) : Prop where
  reuse : ∀ k kL, mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
    mL.reused kL = mU.reused k
  offZ : ∀ i < n, (q.blk, q.off.toNat + i) ∉ Z
  frags : ∀ i < n, NoFrag [mU.byteAt q.blk (q.off.toNat + i)]
  keys : ∀ i < n, mL.contents.contains (ren q.blk, q.off.toNat + i) =
    mU.contents.contains (q.blk, q.off.toNat + i)

/-- `ByteReadOk.reuse` from S1 at the read block (`MemRen.hre_of_notDead`). -/
theorem MemRen.reuse_of_notDead (h : MemRen ren δ extra Z mU mL) {q : Ptr}
    (hp : PNotDead mU (.val q)) :
    ∀ k kL, mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
      mL.reused kL = mU.reused k :=
  h.hre_of_notDead (hp q rfl)

/-- **`ByteReadOk` from `offZ` and `frags`**: `keys` is a projection of `MemRen.keys`
(unconditional), so a discharge of `byteReadReach_stmt` supplies only the other three fields. -/
theorem MemRen.byteReadOk (h : MemRen ren δ extra Z mU mL) {q : Ptr} {n : Nat}
    (hp : PNotDead mU (.val q)) (hz : ∀ i < n, (q.blk, q.off.toNat + i) ∉ Z)
    (hf : ∀ i < n, NoFrag [mU.byteAt q.blk (q.off.toNat + i)]) : ByteReadOk ren Z mU mL q n :=
  ⟨h.reuse_of_notDead hp, hz, hf, fun _ _ => h.keys _ _⟩

/-- **The bytes a check-passing read returns hold no fragment**, from `ByteReadOk.frags` (a dead
block reads poison). -/
theorem ByteReadOk.noFrag {q : Ptr} {n : Nat} (h : ByteReadOk ren Z mU mL q n) (k : BlockMeta) :
    NoFrag (mU.bytesOf k q n) := by
  intro b hb r i as e
  unfold Mem.bytesOf at hb
  split at hb
  · obtain ⟨-, rfl⟩ := List.mem_replicate.1 hb
    simp [Byte.poison] at e
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact h.frags j (List.mem_range.1 hj) _ (List.mem_singleton_self _) r i as e

/-- Bytes with no fragment: no capture bar refuses them. -/
theorem loadAddrBarred_noFrag (bar : List (Nat × Nat)) (t : Ty) {bs : List Byte} (h : NoFrag bs) :
    Fixed.loadAddrBarred bar t bs = false :=
  Own.loadAddrBarred_of_unbarred bar t fun b hb => by
    cases b with
    | frag p i as => exact absurd rfl (h _ hb p i as)
    | bits => rfl
    | unspec => rfl

/-- **`loadUB` is `loadU`** at a read `ByteReadOk` covers, whatever the bar. -/
theorem ByteReadOk.loadUB_eq {q : Ptr} {t : Ty} (h : ByteReadOk ren Z mU mL q t.storeSize)
    (bar : List (Nat × Nat)) (a : Nat) : mU.loadUB bar t (.val q) a = mU.loadU t (.val q) a :=
  Mem.loadUB_of_unbarred fun q' k hd _ => by
    cases hd
    exact loadAddrBarred_noFrag bar t (h.noFrag k)

/-- **`loadU` under the renaming from `ByteReadOk`** (`MemRen.loadU_ren`). -/
theorem MemRen.loadU_pair (hM : MemRen ren δ extra Z mU mL) {q : Ptr} (t : Ty) (a : Nat)
    (h : ByteReadOk ren Z mU mL q t.storeSize) :
    mL.loadU t (renPPtr ren (.val q)) a = renVal ren <$> mU.loadU t (.val q) a :=
  hM.loadU_ren t (.val q) a (fun _ k kL e => by cases e; exact h.reuse k kL)
    (fun _ e => by cases e; exact h.offZ) (fun _ k e _ => by cases e; exact h.noFrag k)

/-- **`loadUB` under the renaming, at independent bars**: the linked load at `barL` is the unlinked
load at `barU`, renamed. -/
theorem MemRen.loadUB_pair (hM : MemRen ren δ extra Z mU mL) {q : Ptr} (t : Ty) (a : Nat)
    (barU barL : List (Nat × Nat)) (h : ByteReadOk ren Z mU mL q t.storeSize) :
    mL.loadUB barL t (renPPtr ren (.val q)) a = renVal ren <$> mU.loadUB barU t (.val q) a := by
  rw [hM.loadUB_ren barL t (.val q) a (fun _ k kL e => by cases e; exact h.reuse k kL)
    (fun _ e => by cases e; exact h.offZ) (fun _ k e _ => by cases e; exact h.noFrag k),
    h.loadUB_eq barL, h.loadUB_eq barU]

/-- **A load at a pointer that is not `.val`** fails the same way on both sides (`Mem.deref`). -/
theorem loadUB_ren_nonval (mU mL : Mem) (t : Ty) (p : PPtr) (a : Nat) (barU barL : List (Nat × Nat))
    (hp : ∀ q, p ≠ .val q) :
    mL.loadUB barL t (renPPtr ren p) a = renVal ren <$> mU.loadUB barU t p a := by
  cases p with
  | val q => exact absurd rfl (hp q)
  | noprov => rfl
  | poison => rfl

/-- **The `load` request's memory step on both sides** (`memAccess_loadB` at `sp = {}`, `ur = []`):
the linked load of the renamed pointer is the unlinked load, renamed, when `ByteReadOk` holds at
the pointer (if it is a `.val`). -/
theorem MemRen.loadViaUB_pair (hM : MemRen ren δ extra Z mU mL) (t : Ty) (p : PPtr) (a : Nat)
    (barU barL : List (Nat × Nat))
    (h : ∀ q, p = .val q → ByteReadOk ren Z mU mL q t.storeSize) :
    (mL.maskUnread (renPPtr ren p) []).loadViaUB barL {} t (renPPtr ren p) a =
      renVal ren <$> (mU.maskUnread p []).loadViaUB barU {} t p a := by
  simp only [Mem.maskUnread_nil, Mem.loadViaUB_zero]
  cases p with
  | val q => exact hM.loadUB_pair t a barU barL (h q rfl)
  | noprov => rfl
  | poison => rfl

/-- **The `store` request's memory step on both sides** (`memAccess_store` at `sp = {}`), under S1
at the pointer: both fail with the same outcome, or both succeed into `MemRen` memories, with the
written cells out of `Z`. -/
theorem MemRen.storeVia_pair (hM : MemRen ren δ extra Z mU mL) (t : Ty) (p : PPtr) (v : Val)
    (a : Nat) (hp : PNotDead mU p) :
    ExRel (fun mU' mL' => ∃ q, p = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat t.storeSize) mU' mL')
      (mU.storeVia {} t p v a) (mL.storeVia {} t (renPPtr ren p) (renVal ren v) a) :=
  hM.store_ren t p v a fun q _ _ e => hM.hre_of_notDead (hp q e) _ _

end Equiv.Whole.StartLinkRen
