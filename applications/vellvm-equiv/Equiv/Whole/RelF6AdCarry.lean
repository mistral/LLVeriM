import Equiv.Whole.RelF6AddrExcept
import Equiv.Whole.RelF6
import Equiv.Whole.RelocRegions

/-!
# the carry interface of `MemF6`'s `Ad`

`MemF6`'s `addr` field is `Ad μ.ι m` for a parameter `Ad` (default `AddrAgreeNoArgv`). The `MemF6`
preservers use `Ad` only through `AdCarry Ad E New`:

* `read`: outside the exemption `E`, a mapped allocation sits at Vellvm's address (the pointwise read
  of `AddrAgreeExcept E`);
* `of_addr`: a memory change that keeps every block's address and size;
* `extend`: an allocation of block `bn`, with the placement premise on `bn` stated as `New aid base k'`
  (`hold`/`hι` as in `AddrAgreeNoArgv.extend`, `hold` also keeping `size`).

`size` is in `of_addr`'s and `hold`'s premise so that
the AA instance can carry the placement regions `RegionsR` (`RelocRegions`), which read a block's end
`addr + size`. Every producer's step keeps both (a block's address and size are fixed at allocation).

`AdCarry` is a `Prop` class with `E` and `New` as `outParam`s, so a producer generalised to
`{Ad E New} [AdCarry Ad E New]` finds the instance from `hM : MemF6 … Ad`, and callers at the default
elaborate unchanged. `of_addr'`, `pushFrame`, `writeBytes`, `setLive`, `popFrame` and `free` are
derived from `of_addr`.

Instances: `adCarry_default` (an `instance`) at `AddrAgreeNoArgv`/`ArgvAid`, whose fields are the
existing `AddrAgreeNoArgv` lemmas (`RelF6Defs`, `RelF6LivePres`), not reading `size`; `adCarry_AA`
(a `theorem`: `R` and `K` are not inferable) at the relocation route's `AdAA R K = AddrAgreeExcept
(ArgvAid ∨ R) ∧ RelocAgree R K ∧ RegionsR R` (`RelF6AddrExcept`, `RelocRegions`), generic in `R` and
`K`, whose placement fact `NewAA` adds `NewR` (the `PlaceOk`/`RelocOk` bounds: `newR_of_placeOk`,
`newR_of_relocOk`). `AdAA.except`, `AdAA.reloc`, `AdAA.regions`, `AdAA.placeInvR` and
`AdAA.addr_cases` are its AA-only reads (the relocated address is not an interface field).

Entry: the entry producers stay at the default; `MemF6.mapAd` changes `Ad` along an implication, and
`adAA_of_noArgv` is that implication into `AdAA` when no relocated id is mapped yet and the entry's
regions hold (`argv`'s band, from the entry's placement).

Examples: `RelF6AdCarryExamples`.
-/

namespace Equiv.Whole.RelF6

open LLVM2Lean.IR (Mem BlockMeta BlockId Fam)
open Equiv.Bridge (PtrMap)

set_option autoImplicit false

/-- **The carry interface of `MemF6.addr`.** `Ad` is the address agreement, `E` the allocation ids
it exempts from Vellvm's address, and `New aid base k'` the placement fact an allocation must provide
for an id `aid` mapped to the new block at Vellvm base `base`, LLVM2Lean metadata `k'`. -/
class AdCarry (Ad : PtrMap → Mem → Prop) (E : outParam (N → Prop))
    (New : outParam (N → Z → BlockMeta → Prop)) : Prop where
  /-- The pointwise read off the exemption. -/
  read : ∀ {ι : PtrMap} {m : Mem}, Ad ι m → AddrAgreeExcept E ι m
  /-- A memory change that keeps every block's address. -/
  of_addr : ∀ {ι : PtrMap} {m m' : Mem}, Ad ι m →
    (∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.addr = k'.addr ∧
      k.size = k'.size) → Ad ι m'
  /-- An allocation of block `bn`. -/
  extend : ∀ {ι ι' : PtrMap} {m m' : Mem} {bn : BlockId}, Ad ι m →
    (∀ b, b ≠ bn → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr ∧
      k'.size = k.size) →
    (∀ aid b base, ι'.blockOf aid = some (b, base) → b ≠ bn → ι.blockOf aid = some (b, base)) →
    (∀ aid base k', ι'.blockOf aid = some (bn, base) → m'.meta? bn = some k' → New aid base k') →
    Ad ι' m'

namespace AdCarry

variable {Ad : PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}

/-- The pointwise read, unfolded. -/
theorem read_at [AdCarry Ad E New] {ι : PtrMap} {m : Mem} (h : Ad ι m) {aid : N}
    {b : BlockId} {base : Z} {k : BlockMeta} (hE : ¬ E aid) (hb : ι.blockOf aid = some (b, base))
    (hk : m.meta? b = some k) : k.addr = BitVec.ofInt 64 base.toInt :=
  AdCarry.read h aid b base k hE hb hk

theorem of_addr' [AdCarry Ad E New] {ι : PtrMap} {m m' : Mem} (h : Ad ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr ∧
      k'.size = k.size) : Ad ι m' :=
  AdCarry.of_addr h fun b k' hk' =>
    let ⟨k, hk, he, hs⟩ := hm b k' hk'; ⟨k, hk, he.symm, hs.symm⟩

theorem pushFrame [AdCarry Ad E New] {ι : PtrMap} {m : Mem} (h : Ad ι m) :
    Ad ι m.pushFrame :=
  AdCarry.of_addr' h fun _ k' hk' => ⟨k', hk', rfl, rfl⟩

theorem writeBytes [AdCarry Ad E New] {ι : PtrMap} {m : Mem} (h : Ad ι m) (b : BlockId)
    (o : Nat) (bs : List LLVM2Lean.IR.Byte) : Ad ι (m.writeBytes b o bs) :=
  AdCarry.of_addr' h fun _ k' hk' => ⟨k', hk', rfl, rfl⟩

theorem setLive [AdCarry Ad E New] {ι : PtrMap} {m : Mem} (h : Ad ι m) (b0 : BlockId)
    (l : LLVM2Lean.IR.Live) : Ad ι (m.setLive b0 l) :=
  AdCarry.of_addr' h fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k => rw [hk] at hk'; cases hk'; exact ⟨k, rfl, rfl, rfl⟩
    · exact ⟨k', hk', rfl, rfl⟩

theorem popFrame [AdCarry Ad E New] {ι : PtrMap} {m m' : Mem} (h : Ad ι m)
    (hL : m.popFrame = .ok m') : Ad ι m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine AdCarry.of_addr' h fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL b] at hk'
  cases hk : m.meta? b with
  | none => rw [hk] at hk'; cases hk'
  | some k =>
    rw [hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    subst hk'; split <;> exact ⟨k, rfl, rfl, rfl⟩

theorem free [AdCarry Ad E New] {ι : PtrMap} {m m' : Mem} {fam : Fam}
    {p : LLVM2Lean.IR.PPtr} (h : Ad ι m) (hF : m.free fam p = .ok m') : Ad ι m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact AdCarry.setLive h _ _

end AdCarry

/-- **The default instance**: `AddrAgreeNoArgv`, exempting `argv`; a new block must sit at Vellvm's
address for every non-`argv` id mapped to it. The `size` conjuncts are not read. -/
instance adCarry_default :
    AdCarry AddrAgreeNoArgv ArgvAid
      (fun aid base k' => ¬ ArgvAid aid → k'.addr = BitVec.ofInt 64 base.toInt) where
  read h := addrAgreeNoArgv_iff.mp h
  of_addr h hm := h.of_addr fun b k' hk' => let ⟨k, hk, he, _⟩ := hm b k' hk'; ⟨k, hk, he⟩
  extend h hold hι hnew :=
    h.extend (fun b hb k' hk' => let ⟨k, hk, he, _⟩ := hold b hb k' hk'; ⟨k, hk, he⟩) hι
      fun aid base k' hA hb hk' => hnew aid base k' hb hk' hA

/-- The default instance is found from `AddrAgreeNoArgv` alone (`E`, `New` are `outParam`s), so a
producer generalised over `[AdCarry Ad E New]` is used at the default with no edit. -/
example {ι : PtrMap} {m m' : Mem} (h : AddrAgreeNoArgv ι m) (hL : m.popFrame = .ok m') :
    AddrAgreeNoArgv ι m' := AdCarry.popFrame h hL

open Equiv.Whole.RelF6.Reloc (RegionsR NewR PlaceInvR)

/-- **The relocation route's address agreement**: `AddrAgreeExcept (ArgvAid ∨ R)` with the relocated
ids `R` at Vellvm's address plus `K` (`RelocAgree`), and the placement regions over every mapped
block, alive or not (`RegionsR`: unrelocated blocks below `argvLow`, `argv` below
`argvLow + 2^34`, relocated blocks in `[argvLow + 2^34, 2^47]`). -/
def AdAA (R : N → Prop) (K : Int) (ι : PtrMap) (m : Mem) : Prop :=
  AddrAgreeExcept (fun a => ArgvAid a ∨ R a) ι m ∧ RelocAgree R K ι m ∧ RegionsR R ι m

/-- **The relocation route's placement fact** for a new block: Vellvm's address outside
`ArgvAid ∨ R`, Vellvm's address plus `K` in `R`, and its region's bound (`NewR`: from `PlaceOk` by
`newR_of_placeOk`, from `RelocOk` by `newR_of_relocOk`). -/
def NewAA (R : N → Prop) (K : Int) (aid : N) (base : Z) (k' : BlockMeta) : Prop :=
  (¬ (ArgvAid aid ∨ R aid) → k'.addr = BitVec.ofInt 64 base.toInt) ∧
    (R aid → k'.addr = BitVec.ofInt 64 (base.toInt + K)) ∧ NewR R aid k'

/-- **The AA instance**, generic in the relocated set `R` and the offset `K`. -/
theorem adCarry_AA (R : N → Prop) (K : Int) :
    AdCarry (AdAA R K) (fun a => ArgvAid a ∨ R a) (NewAA R K) where
  read h := h.1
  of_addr h hm :=
    ⟨h.1.of_addr fun b k' hk' => let ⟨k, hk, he, _⟩ := hm b k' hk'; ⟨k, hk, he⟩,
     h.2.1.of_addr fun b k' hk' => let ⟨k, hk, he, _⟩ := hm b k' hk'; ⟨k, hk, he.symm⟩,
     h.2.2.of_addrSize hm⟩
  extend h hold hι hnew :=
    ⟨h.1.extend (fun b hb k' hk' => let ⟨k, hk, he, _⟩ := hold b hb k' hk'; ⟨k, hk, he⟩) hι
       fun aid base k' hA hb hk' => (hnew aid base k' hb hk').1 hA,
     h.2.1.extend (fun b hb k' hk' => let ⟨k, hk, he, _⟩ := hold b hb k' hk'; ⟨k, hk, he⟩) hι
       fun aid base k' hr hb hk' => (hnew aid base k' hb hk').2.1 hr,
     h.2.2.extend hold hι fun aid base k' hb hk' => (hnew aid base k' hb hk').2.2⟩

namespace AdAA

variable {R : N → Prop} {K : Int} {ι : PtrMap} {m : Mem}

/-- Outside `argv` and `R`, a mapped allocation is at Vellvm's address. -/
theorem except (h : AdAA R K ι m) : AddrAgreeExcept (fun a => ArgvAid a ∨ R a) ι m := h.1

/-- A relocated allocation's block is at Vellvm's base plus `K`. -/
theorem reloc (h : AdAA R K ι m) {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} (hr : R aid)
    (hb : ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) :
    k.addr = BitVec.ofInt 64 (base.toInt + K) :=
  h.2.1 aid b base k hr hb hk

/-- The placement regions, over every mapped block. -/
theorem regions (h : AdAA R K ι m) : RegionsR R ι m := h.2.2

/-- `PlaceInvR` (`PlaceInvReloc`, read by the A5 consumers) from `MemF6.place`'s `PlaceInv`. -/
theorem placeInvR {μ : Equiv.Bridge.MemMap} (h : AdAA R K μ.ι m) (hp : PlaceInv μ m) :
    PlaceInvR R μ m :=
  Equiv.Whole.RelF6.Reloc.PlaceInvR.of_regions hp h.2.2

/-- `addr_cases` (`RelF6AddrExcept`) at `AdAA`: an allocation outside `argv` is at Vellvm's base,
plus `K` if it is relocated. -/
theorem addr_cases [DecidablePred R] (h : AdAA R K ι m) {aid : N} {b : BlockId} {base : Z}
    {k : BlockMeta} (hna : ¬ ArgvAid aid) (hb : ι.blockOf aid = some (b, base))
    (hk : m.meta? b = some k) :
    k.addr = BitVec.ofInt 64 (base.toInt + if R aid then K else 0) :=
  RelF6.addr_cases h.1 h.2.1 hna hb hk

end AdAA

/-- **The entry map into `AdAA`**: F6's `argv`-free form gives the route's agreement when no mapped
allocation is relocated (at entry, only `argv`'s allocations are mapped) and the entry's regions
hold (`hg`: at entry, `argv`'s band). -/
theorem adAA_of_noArgv {R : N → Prop} {K : Int} {ι : PtrMap} {m : Mem}
    (hR : ∀ aid e, ι.blockOf aid = some e → ¬ R aid) (h : AddrAgreeNoArgv ι m)
    (hg : RegionsR R ι m) : AdAA R K ι m :=
  ⟨AddrAgreeExcept.of_noArgv h, fun aid _ _ _ hr hb _ => absurd hr (hR aid _ hb), hg⟩

/-- **Change `MemF6`'s address agreement** along an implication (every other field is unchanged). -/
theorem MemF6.mapAd {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {m : Mem} {wild : Bool}
    {Ad Ad' : PtrMap → Mem → Prop} (h : MemF6 μ σ m wild Ad) (f : ∀ ι m, Ad ι m → Ad' ι m) :
    MemF6 μ σ m wild Ad' :=
  { h with addr := f _ _ h.addr }

end Equiv.Whole.RelF6
