import Equiv.Whole.RelF6LivePres

/-!
# The address invariant with a parameter exemption

The relocation route
places some `malloc` blocks of LLVM2Lean at Vellvm's base plus a constant `K` (the *relocated*
allocations `R`), so `MemF6.addr`'s `AddrAgreeNoArgv` (`RelF6Defs`) no longer holds of them. This
file states the two pieces for the memory relation to use instead, and their carry lemmas
along LLVM2Lean's memory operations. No existing definition or proof is changed.

* `AddrAgreeExcept E ι m`: every mapped allocation outside `E` sits at Vellvm's address, modulo
  `2^64`. `AddrAgreeNoArgv` is `AddrAgreeExcept ArgvAid` (`addrAgreeNoArgv_iff`); the route's
  exemption is `E := fun a => ArgvAid a ∨ R a`.
* `RelocAgree R K ι m`: every mapped allocation in `R` sits at Vellvm's address plus `K`, modulo
  `2^64` (`RelocAgree` field).

Carry lemmas, each generic in `E` (resp. `R`, `K`) and with the proof of its
`AddrAgreeNoArgv` twin (`RelF6LivePres`, the section "The `argv`-free form"): `of_addr`, `of_addr'`,
`pushFrame`, `writeBytes`, `setLive`, `popFrame`, `free`, and `extend` (an allocation: the new
block's placement premise `hnew` only for ids outside `E`, resp. in `R`). `AddrAgreeExcept.mono`
widens the exemption, so `AddrAgreeNoArgv` gives the route's form (`of_noArgv`).

`addr_cases` combines the two at an allocation outside `argv`: its block's address is Vellvm's base,
plus `K` if it is relocated.

The edits (`PlaceF6`, `AllocaF6Mem`, `HeapF6`'s `malloc` `hnew`) consume
`AddrAgreeExcept.extend` and `RelocAgree.extend` here. Rule 6 is in
`RelF6AddrExceptExamples`.
-/

namespace Equiv.Whole.RelF6

open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Fam)
open Equiv.Bridge (PtrMap)

set_option autoImplicit false

/-- **F6's address invariant outside an exempt set `E`** of allocation ids: every mapped allocation
not in `E` sits at Vellvm's address, modulo `2^64`. -/
def AddrAgreeExcept (E : N → Prop) (ι : PtrMap) (m : Mem) : Prop :=
  ∀ aid b base k, ¬ E aid → ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.addr = BitVec.ofInt 64 base.toInt

/-- **The relocated allocations' addresses**: every mapped allocation in `R` sits at Vellvm's
address plus `K`, modulo `2^64`. -/
def RelocAgree (R : N → Prop) (K : Int) (ι : PtrMap) (m : Mem) : Prop :=
  ∀ aid b base k, R aid → ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.addr = BitVec.ofInt 64 (base.toInt + K)

/-- `AddrAgreeNoArgv` is `AddrAgreeExcept ArgvAid`, by definition. -/
theorem addrAgreeNoArgv_iff {ι : PtrMap} {m : Mem} :
    AddrAgreeNoArgv ι m ↔ AddrAgreeExcept ArgvAid ι m := Iff.rfl

namespace AddrAgreeExcept

/-- **A wider exemption is weaker.** -/
theorem mono {E E' : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgreeExcept E ι m)
    (hE : ∀ a, E a → E' a) : AddrAgreeExcept E' ι m :=
  fun aid b base k hA hb hk => h aid b base k (fun he => hA (hE aid he)) hb hk

/-- `AddrAgree` over every allocation gives every exempt form. -/
theorem of_addrAgree {E : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgree ι m) :
    AddrAgreeExcept E ι m :=
  fun aid b base k _ hb hk => h aid b base k hb hk

/-- **F6's `argv`-free form gives the relocation route's form** `E := ArgvAid ∨ R`. -/
theorem of_noArgv {R : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgreeNoArgv ι m) :
    AddrAgreeExcept (fun a => ArgvAid a ∨ R a) ι m :=
  mono (addrAgreeNoArgv_iff.mp h) fun _ h => .inl h

/-- **Back to the `argv`-free form** when no mapped allocation is exempt for another reason. -/
theorem noArgv {E : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgreeExcept E ι m)
    (hE : ∀ aid e, ι.blockOf aid = some e → E aid → ArgvAid aid) : AddrAgreeNoArgv ι m :=
  fun aid b base k hA hb hk => h aid b base k (fun he => hA (hE aid _ hb he)) hb hk

/-- **Common step**: each block of `m'` existed in `m` at the same address. -/
theorem of_addr {E : N → Prop} {ι : PtrMap} {m m' : Mem} (h : AddrAgreeExcept E ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.addr = k'.addr) :
    AddrAgreeExcept E ι m' := fun aid b base k' hA hb hk' => by
  obtain ⟨k, hk, he⟩ := hm b k' hk'
  rw [← he]; exact h aid b base k hA hb hk

/-- `of_addr` with the address equation the other way round (`k'.addr = k.addr`), which is the
orientation `RelocAgree.of_addr` takes. -/
theorem of_addr' {E : N → Prop} {ι : PtrMap} {m m' : Mem} (h : AddrAgreeExcept E ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr) :
    AddrAgreeExcept E ι m' :=
  h.of_addr fun b k' hk' => let ⟨k, hk, he⟩ := hm b k' hk'; ⟨k, hk, he.symm⟩

theorem pushFrame {E : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgreeExcept E ι m) :
    AddrAgreeExcept E ι m.pushFrame :=
  h.of_addr' fun _ k' hk' => ⟨k', hk', rfl⟩

theorem writeBytes {E : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgreeExcept E ι m) (b : BlockId)
    (o : Nat) (bs : List LLVM2Lean.IR.Byte) : AddrAgreeExcept E ι (m.writeBytes b o bs) :=
  h.of_addr' fun _ k' hk' => ⟨k', hk', rfl⟩

theorem setLive {E : N → Prop} {ι : PtrMap} {m : Mem} (h : AddrAgreeExcept E ι m) (b0 : BlockId)
    (l : LLVM2Lean.IR.Live) : AddrAgreeExcept E ι (m.setLive b0 l) :=
  h.of_addr' fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k => rw [hk] at hk'; cases hk'; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hk', rfl⟩

theorem popFrame {E : N → Prop} {ι : PtrMap} {m m' : Mem} (h : AddrAgreeExcept E ι m)
    (hL : m.popFrame = .ok m') : AddrAgreeExcept E ι m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine h.of_addr' fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL b] at hk'
  cases hk : m.meta? b with
  | none => rw [hk] at hk'; cases hk'
  | some k =>
    rw [hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k, rfl, ?_⟩
    subst hk'; split <;> rfl

theorem free {E : N → Prop} {ι : PtrMap} {m m' : Mem} {fam : Fam} {p : LLVM2Lean.IR.PPtr}
    (h : AddrAgreeExcept E ι m) (hF : m.free fam p = .ok m') : AddrAgreeExcept E ι m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-- **An allocation**: as `AddrAgreeNoArgv.extend`, with the placement agreement `hnew` needed only
for ids outside `E`. -/
theorem extend {E : N → Prop} {ι ι' : PtrMap} {m m' : Mem} {bn : BlockId}
    (h : AddrAgreeExcept E ι m)
    (hold : ∀ b, b ≠ bn → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr)
    (hι : ∀ aid b base, ι'.blockOf aid = some (b, base) → b ≠ bn → ι.blockOf aid = some (b, base))
    (hnew : ∀ aid base k', ¬ E aid → ι'.blockOf aid = some (bn, base) →
      m'.meta? bn = some k' → k'.addr = BitVec.ofInt 64 base.toInt) :
    AddrAgreeExcept E ι' m' := fun aid b base k' hA hb hk' => by
  by_cases hbn : b = bn
  · subst hbn; exact hnew aid base k' hA hb hk'
  · obtain ⟨k, hk, he⟩ := hold b hbn k' hk'
    rw [he]; exact h aid b base k hA (hι aid b base hb hbn) hk

end AddrAgreeExcept

namespace RelocAgree

/-- **A smaller relocated set.** -/
theorem mono {R R' : N → Prop} {K : Int} {ι : PtrMap} {m : Mem} (h : RelocAgree R K ι m)
    (hR : ∀ a, R' a → R a) : RelocAgree R' K ι m :=
  fun aid b base k hr hb hk => h aid b base k (hR aid hr) hb hk

/-- Nothing relocated: `RelocAgree` holds vacuously (F6's current runs). -/
theorem of_empty {R : N → Prop} {K : Int} {ι : PtrMap} {m : Mem} (hR : ∀ a, ¬ R a) :
    RelocAgree R K ι m :=
  fun aid _ _ _ hr => absurd hr (hR aid)

/-- **Common step**: each block of `m'` existed in `m` at the same address. Its premise is oriented
`k'.addr = k.addr`, as in `AddrAgreeExcept.of_addr'` (`AddrAgreeExcept.of_addr` takes `k.addr = k'.addr`).
`K` is one constant for every relocated id: `oracleOf6AA` adds the single `relocK`
(`mallocAnsAA`), with no per-allocation offset. -/
theorem of_addr {R : N → Prop} {K : Int} {ι : PtrMap} {m m' : Mem} (h : RelocAgree R K ι m)
    (hm : ∀ b k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr) :
    RelocAgree R K ι m' := fun aid b base k' hr hb hk' => by
  obtain ⟨k, hk, he⟩ := hm b k' hk'
  rw [he]; exact h aid b base k hr hb hk

theorem pushFrame {R : N → Prop} {K : Int} {ι : PtrMap} {m : Mem} (h : RelocAgree R K ι m) :
    RelocAgree R K ι m.pushFrame :=
  h.of_addr fun _ k' hk' => ⟨k', hk', rfl⟩

theorem writeBytes {R : N → Prop} {K : Int} {ι : PtrMap} {m : Mem} (h : RelocAgree R K ι m)
    (b : BlockId) (o : Nat) (bs : List LLVM2Lean.IR.Byte) : RelocAgree R K ι (m.writeBytes b o bs) :=
  h.of_addr fun _ k' hk' => ⟨k', hk', rfl⟩

theorem setLive {R : N → Prop} {K : Int} {ι : PtrMap} {m : Mem} (h : RelocAgree R K ι m)
    (b0 : BlockId) (l : LLVM2Lean.IR.Live) : RelocAgree R K ι (m.setLive b0 l) :=
  h.of_addr fun b k' hk' => by
    rw [Mem.setLive, Mem.meta?_modifyMeta] at hk'
    split at hk'
    · cases hk : m.meta? b with
      | none => rw [hk] at hk'; cases hk'
      | some k => rw [hk] at hk'; cases hk'; exact ⟨k, rfl, rfl⟩
    · exact ⟨k', hk', rfl⟩

theorem popFrame {R : N → Prop} {K : Int} {ι : PtrMap} {m m' : Mem} (h : RelocAgree R K ι m)
    (hL : m.popFrame = .ok m') : RelocAgree R K ι m' := by
  obtain ⟨fr, frs, hf, -⟩ := Mem.popFrame_eq_ok hL
  refine h.of_addr fun b k' hk' => ?_
  rw [Mem.meta?_popFrame hf hL b] at hk'
  cases hk : m.meta? b with
  | none => rw [hk] at hk'; cases hk'
  | some k =>
    rw [hk] at hk'
    simp only [Option.map_some, Option.some.injEq] at hk'
    refine ⟨k, rfl, ?_⟩
    subst hk'; split <;> rfl

theorem free {R : N → Prop} {K : Int} {ι : PtrMap} {m m' : Mem} {fam : Fam}
    {p : LLVM2Lean.IR.PPtr} (h : RelocAgree R K ι m) (hF : m.free fam p = .ok m') :
    RelocAgree R K ι m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

/-- **An allocation**: `m'` adds block `bn` and keeps every other block's address; `ι'` extends `ι`
off `bn`; a relocated id mapped to `bn` has `bn` at its base plus `K` (`hnew`, the relocated
placement, which `malloc`'s A5 step provides). -/
theorem extend {R : N → Prop} {K : Int} {ι ι' : PtrMap} {m m' : Mem} {bn : BlockId}
    (h : RelocAgree R K ι m)
    (hold : ∀ b, b ≠ bn → ∀ k', m'.meta? b = some k' → ∃ k, m.meta? b = some k ∧ k'.addr = k.addr)
    (hι : ∀ aid b base, ι'.blockOf aid = some (b, base) → b ≠ bn → ι.blockOf aid = some (b, base))
    (hnew : ∀ aid base k', R aid → ι'.blockOf aid = some (bn, base) →
      m'.meta? bn = some k' → k'.addr = BitVec.ofInt 64 (base.toInt + K)) :
    RelocAgree R K ι' m' := fun aid b base k' hr hb hk' => by
  by_cases hbn : b = bn
  · subst hbn; exact hnew aid base k' hr hb hk'
  · obtain ⟨k, hk, he⟩ := hold b hbn k' hk'
    rw [he]; exact h aid b base k hr (hι aid b base hb hbn) hk

end RelocAgree

/-- **The address of an allocation outside `argv`** under the route's pair: its block is at
Vellvm's base, plus `K` if it is relocated. -/
theorem addr_cases {R : N → Prop} [DecidablePred R] {K : Int} {ι : PtrMap} {m : Mem}
    (hA : AddrAgreeExcept (fun a => ArgvAid a ∨ R a) ι m) (hR : RelocAgree R K ι m)
    {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} (hna : ¬ ArgvAid aid)
    (hb : ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) :
    k.addr = BitVec.ofInt 64 (base.toInt + if R aid then K else 0) := by
  by_cases hr : R aid
  · rw [ite_eq_left hr]; exact hR aid b base k hr hb hk
  · rw [ite_eq_right hr, Int.add_zero]
    exact hA aid b base k (fun h => h.elim hna hr) hb hk

end Equiv.Whole.RelF6
