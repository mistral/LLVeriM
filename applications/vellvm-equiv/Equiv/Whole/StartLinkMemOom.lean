import Equiv.Whole.StartLinkRen
import Equiv.Ops.PlaceOk

/-!
# The linked side is not `oom` when the unlinked side has room

In the start link's simulation (`StartLinkRel`), a linked allocation sees more rivals than the
unlinked one: the extras (errno, the
start function's blocks). So "the unlinked placement succeeds" does not give "the linked one
does". This uses a **room premise on the
unlinked side**, `liveBytes mU + size ≤ PlaceOk.B ∧ align ≤ PlaceOk.B`, which the transfer
discharges at `o'`. This file turns it into "the linked allocation is not `oom`":

* `MemRen.liveBytes_le`: `liveBytes mL ≤ liveBytes mU + exBytes mL ex`, for any list `ex` that
  holds every extra (`exBytes`: the sizes of `ex`'s blocks). The renamed blocks have the unlinked
  sizes and liveness (`MemRen.meta` / `meta_rel`, `AddrRel`), and every other linked block is an
  extra (`cover`).
  The extras with a nonzero size are errno's 4 bytes.
* `alloc_ne_oom_slack`, `alloca_ne_oom_slack`, `malloc_ne_oom_slack`: `PlaceOk.alloc_ne_oom` and
  its two forms with the footprint bound widened by a slack `E ≤ 2^20`
  (`Bslack = B + 2^20`; `Bslack·(1 + Bslack + 2B) + B + Bslack < 2^47`, `bound_slack`).
* `MemRen.alloc_ne_oom_L`, `MemRen.alloca_ne_oom_L`, `MemRen.malloc_ne_oom_L`: the two combined, the
  form the `.mem`/`.env` arms use.
-/

namespace Equiv.Whole.StartLinkRen
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.PlaceOk (liveBytes B total total_rivals_le exists_admissible)

/-! ## `liveBytes` as a sum over block ids -/

/-- The bytes block `i` contributes to `liveBytes`: its size when alive. -/
def liveAt (m : Mem) (i : BlockId) : Nat :=
  match m.meta? i with
  | some k => if k.live = .alive then k.size else 0
  | none => 0

private def liveOpt : Option BlockMeta → Nat
  | some k => if k.live = .alive then k.size else 0
  | none => 0

private theorem sum_filter_eq_range : ∀ L : List BlockMeta,
    total ((L.filter (·.live = .alive)).map (·.range)) =
      ((List.range L.length).map fun i => liveOpt L[i]?).sum
  | [] => by simp [total]
  | k :: L => by
    have ih := sum_filter_eq_range L
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have e : ((fun i => liveOpt (k :: L)[i]?) ∘ Nat.succ) = fun i => liveOpt L[i]? := by
      funext i; simp
    rw [e, ← ih]
    by_cases hk : k.live = .alive
    · simp [hk, total, liveOpt, BlockMeta.range]
    · simp [hk, total, liveOpt]

theorem liveBytes_eq_sum (m : Mem) :
    liveBytes m = ((List.range m.blocks.size).map (liveAt m)).sum := by
  unfold liveBytes Mem.occupied
  rw [sum_filter_eq_range]
  simp only [Array.length_toList, Array.getElem?_toList]
  rfl

/-- A sum over a duplicate-free list is at most the sum over any list holding its nonzero terms. -/
theorem sum_le_of_nonzero_mem (f : Nat → Nat) : ∀ (L L' : List Nat), L.Nodup →
    (∀ i ∈ L, f i ≠ 0 → i ∈ L') → (L.map f).sum ≤ (L'.map f).sum
  | [], _, _, _ => by simp
  | a :: L, L', hn, hm => by
    have hn' := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases ha : f a = 0
    · have := sum_le_of_nonzero_mem f L L' hn'.2 (fun i hi => hm i (by simp [hi]))
      omega
    · have haL' : a ∈ L' := hm a (by simp) ha
      have hp := (List.perm_cons_erase haL').map f
      rw [hp.sum_nat, List.map_cons, List.sum_cons]
      have := sum_le_of_nonzero_mem f L (L'.erase a) hn'.2 (fun i hi hf => by
        have hne : i ≠ a := fun e => hn'.1 (e ▸ hi)
        exact (List.mem_erase_of_ne hne).mpr (hm i (by simp [hi]) hf))
      omega

/-- The sizes of the blocks `ex` names (a block named twice counts twice). -/
def exBytes (m : Mem) (ex : List BlockId) : Nat := (ex.map (liveAt m)).sum

section
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

theorem MemRen.liveAt_ren (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    liveAt mL (ren b) = liveAt mU b := by
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hk⟩
  · simp [liveAt, h1, h2]
  · simp [liveAt, h1, h2, hk.live, hk.size]

/-- **The linked live bytes are the unlinked ones plus the extras'.** -/
theorem MemRen.liveBytes_le (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) :
    liveBytes mL ≤ liveBytes mU + exBytes mL ex := by
  rw [liveBytes_eq_sum, liveBytes_eq_sum, exBytes]
  have e : ((List.range mU.blocks.size).map (liveAt mU)).sum =
      (((List.range mU.blocks.size).map ren).map (liveAt mL)).sum := by
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun b _ => (h.liveAt_ren b).symm
  rw [e, ← List.sum_append, ← List.map_append]
  apply sum_le_of_nonzero_mem _ _ _ List.nodup_range
  intro i hi hf
  have hlt : i < mL.blocks.size := List.mem_range.mp hi
  rcases h.cover i hlt with ⟨b, hb, rfl⟩ | hx
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)
  · exact List.mem_append_right _ (hex i hx)

/-- The same with the extras' bytes bounded by `E`. -/
theorem MemRen.liveBytes_le_of (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) {E : Nat} (hE : exBytes mL ex ≤ E) :
    liveBytes mL ≤ liveBytes mU + E :=
  Nat.le_trans (h.liveBytes_le ex hex) (Nat.add_le_add_left hE _)

end

/-! ## `oom` with a slack -/

/-- The bound with `2^20` bytes of slack. -/
def Bslack : Nat := B + 2 ^ 20

/-- The pigeonhole condition holds with `2^20` bytes of slack over `B`. -/
theorem bound_slack {T S A : Nat} (hT : T + S ≤ Bslack) (hA : A ≤ B) :
    T * (1 + S + 2 * A) + A + S < Mem.layout.top := by
  have hB : B ≤ Bslack := Nat.le_add_right _ _
  have h1 : T * (1 + S + 2 * A) ≤ Bslack * (1 + Bslack + 2 * B) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : Bslack * (1 + Bslack + 2 * B) + B + Bslack < Mem.layout.top := by decide
  omega

/-- **No `oom` with a slack `E ≤ 2^20` over the bound**, at every oracle answer `c`. -/
theorem alloc_ne_oom_slack (m : Mem) {size align E : Nat} (kind : Kind) (live : Live) (c : Nat)
    (u l : Bool) (sp : AddrSpace) (r : Region) (cp : Bool) (hE : E ≤ 2 ^ 20)
    (hT : liveBytes m + size ≤ B + E) (hA : align ≤ B) :
    m.alloc size align kind live c u l sp r cp ≠ .error .oom := by
  intro h
  obtain ⟨-, hno⟩ := Mem.alloc_oom h
  have hR := total_rivals_le m live
  have hs : B + E ≤ Bslack := by unfold Bslack; omega
  obtain ⟨x, hx⟩ := exists_admissible (m.rivals live) size (max align 1) (by omega)
    (bound_slack (T := total (m.rivals live)) (by omega) (by simp [B] at hA ⊢; omega))
  exact hno x hx

theorem alloca_ne_oom_slack (m : Mem) {size align E : Nat} (d : Bool) (c : Nat)
    (hE : E ≤ 2 ^ 20) (hT : liveBytes m + size ≤ B + E) (hA : align ≤ B) :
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
        exact alloc_ne_oom_slack m .stack _ c false false 0 .all false hE hT hA ha
      | ok pm =>
        rw [ha] at h
        cases h

theorem malloc_ne_oom_slack (m : Mem) (fam : Fam) {size align E : Nat} (ok : Bool) (c : Nat)
    (hE : E ≤ 2 ^ 20) (hT : liveBytes m + size ≤ B + E) (hA : align ≤ B) :
    m.malloc fam size align ok c ≠ .error .oom := by
  unfold Mem.malloc
  split
  · simp
  · exact alloc_ne_oom_slack m _ _ c false false 0 .all false hE hT hA

/-! ## The linked side under the unlinked room premise -/

section
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **The linked `alloc` is not `oom` when the unlinked side has room** (form (a)). -/
theorem MemRen.alloc_ne_oom_L (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) (hE : exBytes mL ex ≤ 2 ^ 20) {size align : Nat}
    (kind : Kind) (live : Live) (c : Nat) (u l : Bool) (sp : AddrSpace) (r : Region) (cp : Bool)
    (hT : liveBytes mU + size ≤ B) (hA : align ≤ B) :
    mL.alloc size align kind live c u l sp r cp ≠ .error .oom :=
  alloc_ne_oom_slack mL kind live c u l sp r cp hE
    (by have := h.liveBytes_le ex hex; omega) hA

theorem MemRen.alloca_ne_oom_L (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) (hE : exBytes mL ex ≤ 2 ^ 20) {size align : Nat}
    (d : Bool) (c : Nat) (hT : liveBytes mU + size ≤ B) (hA : align ≤ B) :
    mL.alloca size align d c ≠ .error .oom :=
  alloca_ne_oom_slack mL d c hE (by have := h.liveBytes_le ex hex; omega) hA

theorem MemRen.malloc_ne_oom_L (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) (hE : exBytes mL ex ≤ 2 ^ 20) (fam : Fam) {size align : Nat}
    (ok : Bool) (c : Nat) (hT : liveBytes mU + size ≤ B) (hA : align ≤ B) :
    mL.malloc fam size align ok c ≠ .error .oom :=
  malloc_ne_oom_slack mL fam ok c hE (by have := h.liveBytes_le ex hex; omega) hA

end

end Equiv.Whole.StartLinkRen
