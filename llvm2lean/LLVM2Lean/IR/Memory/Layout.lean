import FVM.Core.Choice.Partial

/-!
# The address of a new block (docs: pointers, "Block addresses as internal choices")

Every block gets a base address when it is allocated, drawn from the internal oracle as **one
positional choice** (docs: pointers, "Block addresses as internal choices") and decoded here onto
the addresses the new block may have. The layout (docs: pointers, "One layout and no provenance from
integers") is therefore read eagerly, one block at a time, and stored in the block's metadata
(`Fixed.addr`, `Memory/Mem.lean`); `Reloc` covers it like every other internal choice, and a safety
theorem, which quantifies over the oracle, holds for every layout.

The module is generic up to the target's two constants (`Cfg`): `top`, the end of the address
range blocks may occupy, and `maxAlign`, the alignment of the default placement. The memory gives
them for its targets (`Target.layout`, `Mem.layout`).

**Admissibility** (`Admissible`, per block) has a static part (`Static`), which reads only
the block: the address is not null, is a multiple of the block's alignment, and the block and its
one-past pointer lie below `top` (`x + size < top`; `LangRef c46feed:3797-3798`: "including the
pointer after the end of the object" must be in the address space, whose usable part the target
bounds); and the block is disjoint from every block alive at that moment (`Disjoint`). Zero-size
blocks overlap nothing (`LangRef c46feed:12327-12328`: "Allocating zero bytes is legal, but the
returned pointer may not be unique"), on either side.

**The decoder** (`decode`) is the identity on admissible answers and otherwise falls back to the
first admissible *candidate*. It is a partial decoder (`decode_partial`, `PartialDecoder` in
`FVM/Core/Choice/Partial.lean`), so faithful in the sense of `FVM/Core/Choice/Decoders.lean`:

* `decode_spec`: every address it returns is admissible (the ∀-form is sound);
* `decode_complete`: every admissible address is the decoding of some answer (itself), so the
  ∀-form loses no layout;
* `decode_eq_none`: it fails only when no address is admissible, which the semantics reports as
  `Outcome.oom` (an empty computed set is an outcome, not a decoder, docs: pointers, "Block
  addresses as internal choices"). The candidates are enough because the least admissible address is
  one of them (`exists_candidate`): it is the alignment itself, or the first aligned address past
  some occupied range.

The first candidate is the bump pointer (`floor`, supplied by the memory: past the newest block)
rounded up to `maxAlign` as well as the block's alignment, so the all-zero oracle, llubi's
deterministic mode, gives every block its own, maximally aligned addresses, as real allocators do:
a pointer one byte into an `align 1` block is then misaligned for `align 2`, as under llubi, whose
bump allocator starts at 8 (`llubi/lib/Context.h:247`). The default only picks among admissible
addresses; the set the oracle ranges over does not depend on it.

**Above a mark** (`decode_above_mark`, `decode_first_above_mark`): when every occupied range ends
at or below a bound `mk`, an answer at or above `mk` that passes the static part is its own
decoding, and so is the first candidate when the answer fails the static part. The memory keeps
such a bound, so that the bump-pointer case decides without reading the occupied ranges
(`Mem.place`).
-/

namespace LLVM2Lean.IR.Layout

open LLVM2Lean FVM

/-- **A target's layout constants.** -/
structure Cfg where
  /-- The end of the address range blocks occupy: a block and its one-past pointer lie below it.
  At most `2 ^ 64` for 64-bit addresses (`Mem.layout_top_le`). -/
  top : Nat
  /-- The alignment of the default placement: the alignment `malloc` guarantees. -/
  maxAlign : Nat
  deriving DecidableEq, Repr

/-- An address range `[base, base + size)` taken by a block alive at allocation time. -/
structure Range where
  base : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- The address one past the range. -/
def Range.stop (r : Range) : Nat := r.base + r.size

/-- `[x, x + s)` and `r` do not overlap; zero-size ranges overlap nothing. -/
def Disjoint (x s : Nat) (r : Range) : Prop :=
  s = 0 ∨ r.size = 0 ∨ x + s ≤ r.base ∨ r.stop ≤ x

instance (x s : Nat) (r : Range) : Decidable (Disjoint x s r) := by
  unfold Disjoint; infer_instance

theorem Disjoint.symm {x s : Nat} {r : Range} (h : Disjoint x s r) : Disjoint r.base r.size ⟨x, s⟩ := by
  simp only [Disjoint, Range.stop] at *; omega

section
variable (L : Cfg)

/-- **The static part of admissibility**: `x` may be the base address of a block of `size` bytes
aligned to `align`, whatever other blocks exist: not null, aligned, and below `L.top` with its
one-past pointer. -/
structure Static (size align x : Nat) : Prop where
  nonnull : x ≠ 0
  aligned : x % align = 0
  fits : x + size < L.top

instance (size align x : Nat) : Decidable (Static L size align x) :=
  if h : x ≠ 0 ∧ x % align = 0 ∧ x + size < L.top then .isTrue ⟨h.1, h.2.1, h.2.2⟩
  else .isFalse fun ⟨a, b, c⟩ => h ⟨a, b, c⟩

/-- `x` may be the base address of a new block of `size` bytes aligned to `align`, given the
ranges `occ` of the blocks alive at that moment (docs: pointers, "Admissible layouts and address
reuse"): the static part, and disjoint from every range of `occ`. -/
structure Admissible (occ : List Range) (size align x : Nat) : Prop extends Static L size align x where
  disjoint : ∀ r ∈ occ, Disjoint x size r

instance (occ : List Range) (size align x : Nat) : Decidable (Admissible L occ size align x) :=
  if h : Static L size align x ∧ ∀ r ∈ occ, Disjoint x size r then .isTrue ⟨h.1, h.2⟩
  else .isFalse fun ⟨a, b⟩ => h ⟨a, b⟩

/-- With no other block, admissibility is its static part. -/
theorem admissible_nil {size align x : Nat} : Admissible L [] size align x ↔ Static L size align x :=
  ⟨fun h => h.toStatic, fun h => ⟨h, fun _ h => nomatch h⟩⟩

end

/-- The least multiple of `a` at or above `n` (`a > 0`). -/
def alignUp (a n : Nat) : Nat := (n + a - 1) / a * a

section
variable (L : Cfg)

/-- The fallback candidates: the bump pointer `floor` rounded up to a multiple of both `align` and
`L.maxAlign`, the first aligned address, and the first aligned address past each occupied range. -/
def candidates (occ : List Range) (floor align : Nat) : List Nat :=
  alignUp (Nat.lcm align L.maxAlign) floor :: align :: occ.map (alignUp align ·.stop)

/-- Decode the oracle's answer `k`: `k` itself when it is admissible, else the first admissible
candidate; `none` iff no address is admissible (`decode_eq_none`). -/
def decode (occ : List Range) (floor size align k : Nat) : Option Nat :=
  if Admissible L occ size align k then some k
  else (candidates L occ floor align).find? (fun x => decide (Admissible L occ size align x))

variable {L}

/-- **Landing in the set**: a decoded address is admissible. -/
theorem decode_spec {occ : List Range} {floor size align k x : Nat}
    (h : decode L occ floor size align k = some x) : Admissible L occ size align x := by
  unfold decode at h
  split at h
  · cases h; assumption
  · simpa using List.find?_some h

/-- **Surjectivity**: every admissible address is decoded from some answer (itself). -/
theorem decode_complete {occ : List Range} {floor size align x : Nat}
    (h : Admissible L occ size align x) : decode L occ floor size align x = some x := by
  simp [decode, h]

end

/-- `alignUp a n` is the multiple of `a` in `(n - a, n + a)`'s upper half: `x` when
`x - a < n ≤ x` and `a ∣ x`. -/
theorem alignUp_eq {a n x : Nat} (ha : 0 < a) (hx : x % a = 0) (h1 : x - a < n) (h2 : n ≤ x) :
    alignUp a n = x := by
  have hq : x / a * a = x := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hx)
  unfold alignUp
  generalize hX : x / a = q at hq
  have hd : (n + a - 1) / a = q := by
    apply Nat.div_eq_of_lt_le
    · rw [hq]; omega
    · rw [Nat.succ_mul, hq]; omega
  rw [hd, hq]

/-- **Some candidate is admissible as soon as some address is** (the least admissible address is a
candidate; only the existence is stated). -/
theorem exists_candidate {L : Cfg} {occ : List Range} {floor size align : Nat} :
    ∀ x, Admissible L occ size align x →
      ∃ c ∈ candidates L occ floor align, Admissible L occ size align c := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
  intro h
  have ha : 0 < align := by
    rcases Nat.eq_zero_or_pos align with h0 | h0
    · exact absurd (by simpa [h0] using h.aligned) h.nonnull
    · exact h0
  have hdvd : align ∣ x := Nat.dvd_of_mod_eq_zero h.aligned
  have hle : align ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero h.nonnull) hdvd
  by_cases hx : x = align
  · exact ⟨x, by simp [candidates, hx], h⟩
  have hy0 : x - align ≠ 0 := by omega
  have hymod : (x - align) % align = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd (Nat.dvd_refl _))
  by_cases hd : ∀ r ∈ occ, Disjoint (x - align) size r
  · exact ih (x - align) (by omega) ⟨⟨hy0, hymod, by have := h.fits; omega⟩, hd⟩
  · simp only [Classical.not_forall] at hd
    obtain ⟨r, hr, hnd⟩ := hd
    have hdx := h.disjoint r hr
    unfold Disjoint Range.stop at hnd hdx
    refine ⟨x, ?_, h⟩
    simp only [candidates, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr ⟨r, hr, alignUp_eq ha h.aligned (by unfold Range.stop; omega)
      (by unfold Range.stop; omega)⟩)

/-- **Failure is exact**: the decoder fails only when no address is admissible. -/
theorem decode_eq_none {L : Cfg} {occ : List Range} {floor size align k : Nat}
    (h : decode L occ floor size align k = none) (x : Nat) : ¬ Admissible L occ size align x := by
  intro hx
  unfold decode at h
  split at h
  · cases h
  · obtain ⟨c, hc, hca⟩ := exists_candidate (floor := floor) x hx
    rw [List.find?_eq_none] at h
    exact h c hc (by simpa using hca)

/-- **The decoder is a partial decoder** onto the admissible addresses (`PartialDecoder`): it lands
in them, is onto them, and fails only when there is none. -/
theorem decode_partial (L : Cfg) (occ : List Range) (floor size align : Nat) :
    PartialDecoder (decode L occ floor size align) (Admissible L occ size align) :=
  ⟨decode_spec, fun h => ⟨_, decode_complete h⟩, fun h => decode_eq_none h⟩

/-- A decoded address lies below `top`. -/
theorem decode_lt {L : Cfg} {occ : List Range} {floor size align k x : Nat}
    (h : decode L occ floor size align k = some x) : x < L.top := by
  have := (decode_spec h).fits; omega

/-! ## Above a mark

When every occupied range ends at or below `mk`, an address at or above `mk` overlaps none of them,
so the static part decides its admissibility. -/

/-- An address at or above the end of every range is disjoint from all of them. -/
theorem disjoint_of_mark {occ : List Range} {mk x size : Nat} (hocc : ∀ r ∈ occ, r.stop ≤ mk)
    (hx : mk ≤ x) : ∀ r ∈ occ, Disjoint x size r := fun r hr => by
  have := hocc r hr; unfold Disjoint; omega

/-- **An answer at or above the mark** that passes the static part is its own decoding. -/
theorem decode_above_mark {L : Cfg} {occ : List Range} {mk floor size align k : Nat}
    (hocc : ∀ r ∈ occ, r.stop ≤ mk) (hs : Static L size align k) (hk : mk ≤ k) :
    decode L occ floor size align k = some k :=
  decode_complete ⟨hs, disjoint_of_mark hocc hk⟩

/-- **The first candidate at or above the mark**: when the answer fails the static part and the
first candidate (the bump pointer, rounded up) passes it at or above the mark, the decoding is
that candidate. -/
theorem decode_first_above_mark {L : Cfg} {occ : List Range} {mk floor size align k : Nat}
    (hocc : ∀ r ∈ occ, r.stop ≤ mk) (hk : ¬ Static L size align k)
    (hs : Static L size align (alignUp (Nat.lcm align L.maxAlign) floor))
    (hf : mk ≤ alignUp (Nat.lcm align L.maxAlign) floor) :
    decode L occ floor size align k = some (alignUp (Nat.lcm align L.maxAlign) floor) := by
  have hna : ¬ Admissible L occ size align k := fun h => hk h.toStatic
  have ha : Admissible L occ size align (alignUp (Nat.lcm align L.maxAlign) floor) :=
    ⟨hs, disjoint_of_mark hocc hf⟩
  simp [decode, hna, candidates, ha]

end LLVM2Lean.IR.Layout
