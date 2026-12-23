import LLVM2Lean.IR.Memory.Addr

/-!
# A small live footprint rules out `oom`, at every oracle

LLVM2Lean's `Mem.alloc` (`IR/Memory/Mem.lean:559`) places a new block at the address its oracle
answer decodes to (`Mem.place`, `Layout.decode`) and is `.oom` exactly when no address is
admissible (`Mem.alloc_oom`). An address `x` is admissible (`Layout.Admissible`) when it is not
null, is a multiple of the alignment, `x + size < top = 2^47` (`Target.layout`, x86, `Mem.lean:302`),
and `[x, x + size)` is disjoint from every block alive at that moment (`Mem.rivals`, `Mem.occupied`).
Vellvm's memory is unbounded, so an LLVM2Lean `oom` is a no-claim (H2) unless something excludes it.

Earlier blocks sit wherever the oracle put them, so `oom` does not depend on the total live bytes
alone (fragmentation). It does at a small enough total, though, by **pigeonhole**: the candidates
`A·j` (`A` the alignment, `j = 1 … N`) are spaced `A` apart, and an alive range of `s > 0` bytes
blocks at most `(s + S + 2A)/A` of them for a block of `S` bytes (`count_blocked`). So if the live
ranges total `T` bytes and `T·(1 + S + 2A) + A + S < 2^47`, some candidate below the top is free
(`exists_admissible`).

`B = 2^22` (`B`) makes that hold whenever `T + S ≤ B` and `A ≤ B`, since
`B·(1 + 3B) + 2B < 2^47` (`bound_ok`). Hence:

* `alloc_ne_oom`: `liveBytes m + size ≤ B` and `align ≤ B` ⇒ `m.alloc … ≠ .error .oom`, for every
  oracle answer `c`, kind and liveness;
* `alloca_ne_oom`, `malloc_ne_oom`: the same for `Mem.alloca` (`Mem.lean:1153`) and `Mem.malloc`
  (`Mem.lean:1287`). `calloc` goes through `malloc`.

`liveBytes m` is LLVM2Lean's side (the sum of `Mem.occupied`'s sizes). It counts every alive block:
globals as well as stack frames and the heap. `MemBound` (a `RunHypF3` clause) reads
Vellvm's state; `alloca_sim3` transports it through `MemRel`, so that transport must cover the
global blocks too, plus LLVM2Lean-only bytes (such as the harness's argv array) by an explicit
constant. `B = 2^22` is a scope limit: there is no claim about runs with more than 4 MiB live.
The alignment premise is explicit (`align ≤ B`).

**Instance and mutation.** `small_alloca_ok`: a 4-byte `alloca` in a fresh frame meets the bound
and is not `oom`. `big_oom`: an `alloca` of `2^47` bytes (the `[2^47 x i8]` witness) is `oom`
at every oracle, even in an empty memory, so a bound of `2^47` would not exclude `oom`.
-/

namespace Equiv.Ops.PlaceOk
open LLVM2Lean LLVM2Lean.IR
/-- An interval `[a, b)` holds at most `b - max a s` of `s, s+1, …`. -/
theorem countP_interval (a b : Nat) : ∀ (n s : Nat),
    (List.range' s n).countP (fun j => decide (a ≤ j ∧ j < b)) ≤ b - max a s
  | 0, _ => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.countP_cons]
    have ih := countP_interval a b n (s + 1)
    by_cases h : a ≤ s ∧ s < b
    · have : (decide (a ≤ s ∧ s < b)) = true := by simpa using h
      rw [this]; simp only [ite_true]
      have : max a (s+1) = s + 1 := by omega
      have : max a s = s := by omega
      omega
    · have : (decide (a ≤ s ∧ s < b)) = false := by simpa using h
      rw [this]; simp only [Bool.false_eq_true, ite_false]
      by_cases ha : a ≤ s
      · have : b ≤ s := by omega
        omega
      · have : max a (s+1) = a := by omega
        have : max a s = a := by omega
        omega

/-- `countP` is monotone in the predicate. -/
theorem countP_mono {α} {p q : α → Bool} (h : ∀ x, p x → q x) : ∀ l : List α,
    l.countP p ≤ l.countP q
  | [] => by simp
  | x :: l => by
    have ih := countP_mono h l
    simp only [List.countP_cons]
    by_cases hp : p x
    · simp [hp, h x hp]; omega
    · have : p x = false := by simpa using hp
      rw [this]; simp only [Bool.false_eq_true, ite_false]; split <;> omega

/-- `countP` of a disjunction is at most the sum. -/
theorem countP_or {α} (p q : α → Bool) : ∀ l : List α,
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q
  | [] => by simp
  | x :: l => by
    have ih := countP_or p q l
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

/-- Candidate `j` (address `A·j`) overlaps range `r` for a block of `S` bytes. -/
def blocked (S A : Nat) (r : Layout.Range) (j : Nat) : Bool :=
  !decide (Layout.Disjoint (A * j) S r)

/-- One range of `s > 0` bytes blocks at most `(s + S + 2A)/A` candidates (bounded by `s·(1 + S + 2A)`). -/
theorem count_blocked (S A : Nat) (hA : 0 < A) (r : Layout.Range) (n s : Nat) :
    A * (List.range' s n).countP (blocked S A r) ≤ r.size * (1 + S + 2 * A) := by
  by_cases h0 : r.size = 0
  · have : (List.range' s n).countP (blocked S A r) = 0 := by
      rw [List.countP_eq_zero]; intro j _; simp [blocked, Layout.Disjoint, h0]
    rw [this]; simp
  · let a := (r.base + 1 - S) / A
    let b := (r.base + r.size) / A + 1
    have hsub : ∀ j, blocked S A r j → decide (a ≤ j ∧ j < b) := by
      intro j hj
      have hj' : ¬ Layout.Disjoint (A * j) S r := by simpa [blocked] using hj
      simp only [Layout.Disjoint, Layout.Range.stop, not_or] at hj'
      obtain ⟨hS, -, h1, h2⟩ := hj'
      simp only [decide_eq_true_eq]
      constructor
      · apply Nat.div_le_of_le_mul; omega
      · rcases Nat.lt_or_ge j b with h | h
        · exact h
        · have h3 := Nat.lt_div_mul_add (a := r.base + r.size) hA
          have h4 : ((r.base + r.size) / A + 1) * A ≤ j * A := Nat.mul_le_mul_right A h
          rw [Nat.succ_mul] at h4; rw [Nat.mul_comm A j] at h2; omega
    have hc := Nat.le_trans (countP_mono hsub (List.range' s n)) (countP_interval a b n s)
    have hm := Nat.mul_le_mul_left A hc
    refine Nat.le_trans hm ?_
    have e1 : A * ((r.base + r.size) / A) ≤ r.base + r.size := Nat.mul_div_le _ _
    have e2 := Nat.lt_div_mul_add (a := r.base + 1 - S) hA
    have h5 : A * (b - max a s) ≤ A * (b - a) := Nat.mul_le_mul_left A (by omega)
    refine Nat.le_trans h5 ?_
    rw [Nat.mul_sub]
    simp only [b, a] at *
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm A ((r.base + 1 - S) / A)]
    have : r.size * (1 + S + 2 * A) = r.size + r.size * S + r.size * (2 * A) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have : S ≤ r.size * S := Nat.le_mul_of_pos_left S (by omega)
    have : 2 * A ≤ r.size * (2 * A) := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- The total size of a list of ranges. -/
def total (occ : List Layout.Range) : Nat := (occ.map (·.size)).sum

/-- Candidate `j` overlaps some range of `occ`. -/
def blockedAny (S A : Nat) (occ : List Layout.Range) (j : Nat) : Bool :=
  occ.any fun r => blocked S A r j

/-- The candidates blocked by `occ`, summed over its ranges. -/
theorem count_blockedAny (S A : Nat) (hA : 0 < A) (n s : Nat) : ∀ occ : List Layout.Range,
    A * (List.range' s n).countP (blockedAny S A occ) ≤ total occ * (1 + S + 2 * A)
  | [] => by
    have : (List.range' s n).countP (blockedAny S A []) = 0 := by
      rw [List.countP_eq_zero]; intro j _; simp [blockedAny]
    simp [this, total]
  | r :: occ => by
    have ih := count_blockedAny S A hA n s occ
    have h1 := count_blocked S A hA r n s
    have h2 := countP_or (blocked S A r) (blockedAny S A occ) (List.range' s n)
    have : (List.range' s n).countP (blockedAny S A (r :: occ)) =
        (List.range' s n).countP (fun j => blocked S A r j || blockedAny S A occ j) := by
      rfl
    rw [this]
    have h3 := Nat.mul_le_mul_left A h2
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [Nat.add_mul]
    rw [Nat.mul_add] at h3
    omega

/-- **Pigeonhole for the decoder**: when the occupied ranges are small enough, some address is
admissible. -/
theorem exists_admissible (occ : List Layout.Range) (S A : Nat) (hA : 0 < A)
    (h : total occ * (1 + S + 2 * A) + A + S < Mem.layout.top) :
    ∃ x, Layout.Admissible Mem.layout occ S A x := by
  have hc0 := count_blockedAny S A hA
  generalize hK : total occ * (1 + S + 2 * A) = K at h hc0
  let N := K / A + 1
  have hN : K < A * N := by
    have := Nat.lt_div_mul_add (a := K) hA
    simp only [N, Nat.mul_add, Nat.mul_one]; rw [Nat.mul_comm]; omega
  have hN' : A * N ≤ K + A := by
    simp only [N, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le K A; omega
  have hc := hc0 N 1 occ
  have hlt : (List.range' 1 N).countP (blockedAny S A occ) < (List.range' 1 N).length := by
    rw [List.length_range']
    rcases Nat.lt_or_ge ((List.range' 1 N).countP (blockedAny S A occ)) N with h' | h'
    · exact h'
    · have := Nat.mul_le_mul_left A h'; omega
  rw [List.countP_eq_length_filter, List.length_filter_lt_length_iff_exists] at hlt
  obtain ⟨j, hj, hnb⟩ := hlt
  rw [List.mem_range'_1] at hj
  refine ⟨A * j, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact Nat.ne_of_gt (Nat.mul_pos hA (by omega))
  · simp
  · have : A * j ≤ A * N := Nat.mul_le_mul_left A (by omega)
    omega
  · intro r hr
    have : blocked S A r j = false := by
      cases hb : blocked S A r j
      · rfl
      · exact absurd (by simp only [blockedAny, List.any_eq_true]; exact ⟨r, hr, hb⟩) hnb
    simpa [blocked] using this

/-- The bytes of the alive blocks. -/
def liveBytes (m : Mem) : Nat := total m.occupied

/-- **The memory bound**: `2^22` bytes. The pigeonhole needs
`T·(1 + S + 2A) + A + S < 2^47` at `T + S ≤ B` and `A ≤ B`; at `B = 2^22` the left side is at most
`B·(1 + 3B) + 2B < 3·2^44 + 2^24 < 2^47` (`bound_ok`), with `2^47` the x86 `top`
(`Target.layout`, `IR/Memory/Mem.lean:302`). `MemBound.B` is this constant. -/
def B : Nat := 2 ^ 22

/-- What a new block must avoid totals at most the live bytes. -/
theorem total_rivals_le (m : Mem) (live : Live) : total (m.rivals live) ≤ liveBytes m := by
  unfold Mem.rivals liveBytes; split <;> simp [total]

/-- The pigeonhole condition holds under `B`. -/
theorem bound_ok {T S A : Nat} (hT : T + S ≤ B) (hA : A ≤ B) :
    T * (1 + S + 2 * A) + A + S < Mem.layout.top := by
  have h1 : T * (1 + S + 2 * A) ≤ B * (1 + B + 2 * B) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : B * (1 + B + 2 * B) + B + B < Mem.layout.top := by decide
  omega

/-- **No `oom` under the bound**, at every oracle answer `c`. -/
theorem alloc_ne_oom (m : Mem) {size align : Nat} (kind : Kind) (live : Live) (c : Nat)
    (u l : Bool) (sp : AddrSpace) (r : Region) (cp : Bool)
    (hT : liveBytes m + size ≤ B) (hA : align ≤ B) :
    m.alloc size align kind live c u l sp r cp ≠ .error .oom := by
  intro h
  obtain ⟨-, hno⟩ := Mem.alloc_oom h
  have hR := total_rivals_le m live
  obtain ⟨x, hx⟩ := exists_admissible (m.rivals live) size (max align 1) (by omega)
    (bound_ok (T := total (m.rivals live)) (by omega) (by simp [B] at hA ⊢; omega))
  exact hno x hx

/-- **`alloca` is not `oom` under the bound** (it may still be UB at `2^63` bytes or more, or
ill-formed outside a frame). -/
theorem alloca_ne_oom (m : Mem) {size align : Nat} (d : Bool) (c : Nat)
    (hT : liveBytes m + size ≤ B) (hA : align ≤ B) :
    m.alloca size align d c ≠ .error .oom := by
  unfold Mem.alloca
  split
  · simp
  · split
    · simp [Mem.ub]
    · intro h
      cases ha : m.alloc size align .stack (if d then .dead else .alive) c with
      | error e =>
        rw [ha] at h
        cases h
        exact alloc_ne_oom m .stack _ c false false 0 .all false hT hA ha
      | ok pm =>
        rw [ha] at h
        cases h

/-- **`malloc` is not `oom` under the bound** (a failed choice gives null, not `oom`). -/
theorem malloc_ne_oom (m : Mem) (fam : Fam) {size align : Nat} (ok : Bool) (c : Nat)
    (hT : liveBytes m + size ≤ B) (hA : align ≤ B) :
    m.malloc fam size align ok c ≠ .error .oom := by
  unfold Mem.malloc
  split
  · simp
  · exact alloc_ne_oom m _ _ c false false 0 .all false hT hA

/-- A placed block lies below `top`. -/
theorem place_fits {m : Mem} {live : Live} {size align c x : Nat}
    (h : m.place live size align c = some x) : x + size < Mem.layout.top := by
  unfold Mem.place at h
  split at h
  · rename_i hs
    split at h
    · cases h; exact hs.fits
    · exact (Layout.decode_spec h).fits
  · dsimp only at h
    split at h
    · rename_i hf; cases h; exact hf.1.fits
    · exact (Layout.decode_spec h).fits

/-- Mutation: at `2^47` bytes the bound would let an `alloca` in the first frame of the empty
memory through, and that `alloca` is `oom` at every oracle. -/
theorem big_oom (c : Nat) :
    (Mem.empty.pushFrame).alloca (2 ^ 47) 1 false c = .error .oom := by
  unfold Mem.alloca
  simp only [Mem.pushFrame, Mem.empty]
  simp only [show ¬ (Mem.maxAlloc ≤ 2 ^ 47) by decide, ↓reduceIte]
  cases ha : Mem.alloc _ (2 ^ 47) 1 .stack (if false = true then .dead else .alive) c with
  | error e =>
    obtain ⟨rfl, -⟩ := Mem.alloc_oom ha
    rfl
  | ok pm =>
    obtain ⟨x, hx, -⟩ := Mem.alloc_eq_ok ha
    have := place_fits hx
    exact absurd this (by simp [Mem.layout, Target.layout])

/-- A fresh frame on the empty memory has no live bytes (the null block has size 0). -/
theorem liveBytes_empty_pushFrame : liveBytes Mem.empty.pushFrame = 0 := by decide

/-- Instance: a 4-byte `alloca` in a fresh frame meets the bound, so it is not `oom`. -/
theorem small_alloca_ok (c : Nat) : (Mem.empty.pushFrame).alloca 4 4 false c ≠ .error .oom :=
  alloca_ne_oom _ false c (by rw [liveBytes_empty_pushFrame]; decide) (by decide)

end Equiv.Ops.PlaceOk
