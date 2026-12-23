import Equiv.Ops.PlaceOk
import Equiv.Ops.MemInv

/-!
# LLVM2Lean's live bytes are at most twice Vellvm's

`PlaceOk.alloca_ne_oom` (`Equiv/Ops/PlaceOk.lean`) excludes LLVM2Lean's `oom` when its live bytes
(`PlaceOk.liveBytes`, every alive block: globals, frames, heap) plus the request are at most
`PlaceOk.B = 2^22`. `MemBound` (a `RunHypF3` clause) reads Vellvm's state: at each `alloca`,
`VLive σ + request_V ≤ BV`, with `BV = B / 2` and
`request_V = n × Store_size_dtyp dt`, Vellvm's own count. This file is the transport.

**No additive constant works.** LLVM2Lean reserves `n × allocSize` bytes for an `alloca`, Vellvm
`n × store_size` (D-0026, `alloca_agree`): `alloca i24, i32 k` is `4k` bytes against `3k`, so the
gap grows with `k`. The gap is a factor of at most 2 instead:

* `allocSize_le_two_mul_storeSize`: `t.allocSize ≤ 2 · t.storeSize` for **every** `Ty`, proved on
  LLVM2Lean's size functions. Arrays and structs have `allocSize = storeSize`; integers, bytes,
  floats and pointers are padded to an alignment `≤ 2 · storeSize`; a vector to the next power of
  two of its store size, `< 2 · storeSize`. Zero-size types (`{}`, `[0 x T]`, `<0 x T>`) have
  `allocSize = 0`.
* `SizeBound μ m`: every alive LLVM2Lean block that `μ` maps has `k.size ≤ 2 · μ.size aid`.
  `MemRel` does not relate the two sizes (`bytesV`/`bytesL` bound Vellvm's side only), so this is a
  separate invariant, carried next to `PtrFragCanon` in `R_F3`. It is kept by `alloca`
  (`SizeBound.alloca`, through `allocSize_le_two_mul_storeSize`; a zero-byte Vellvm request gets a
  zero-byte block), push, pop, store and load (`SizeBound.push/pop/store`; load changes nothing).
  At entry it comes from `memInv_init`: the globals, and argv's array, 16 bytes on
  LLVM2Lean against 8 on Vellvm, inside the factor 2.
* `NoCopy m`: no alive `byval` copy (`allocCopy`). `MemRel.alive` exempts copies from the map, so
  their bytes would be uncounted. F3 has no `byval`, so the glue discharges it from the decider;
  it is a lemma premise only and does not reach `equiv_F3`.
* `liveBytes_le`: under `MemRel`, `Mem.Wf`, `SizeBound` and `NoCopy`, `liveBytes m ≤ 2 · VLive s`.
  Every alive block counts: block 0 has size 0 (`Wf`), a zero-size block adds nothing, and an alive
  non-copy block of positive size (function blocks included) is mapped (`MemRel.alive`). Vellvm's
  side is injective: `bytesL` gives each mapped offset its own Vellvm byte, owned by the block's
  allocation, so the sum of the `μ.size`s is at most `VLive s`, the number of Vellvm's bytes.
* `alloca_ne_oom_of_V`: `VLive s + n × Store_size_dtyp dt ≤ BV` and `align ≤ B` give
  `Mem.alloca … ≠ .oom` at every oracle answer.
* `malloc_ne_oom_of_V`: the same for the heap (`Mem.malloc`): `VLive s + size ≤ BV` and `align ≤ B`.
  Heap and stack blocks share one placement (`Mem.alloc`, `PlaceOk.alloc_ne_oom`), so it is a corollary.
* `MemInv.alloca_sb`: `MemInv.alloca` carrying `SizeBound`, and the extension `alloca_agree_ext`
  names (the new allocation, at Vellvm's address `addr`).
* Heap events (F4): `SizeBound.malloc` (the new block has exactly Vellvm's `n`
  bytes, at the extension `malloc_agree_ext` names; a null result changes nothing), `SizeBound.free`
  (one block stops being alive, no size changes), `NoCopy.malloc`/`NoCopy.free`, and
  `MemInv.malloc_sb` (`MemInv.malloc` carrying `SizeBound`). `free` keeps `μ`, so `MemInv.free`
  with `SizeBound.free` covers it.

The LLVM2Lean-only bytes are thus: the `allocSize − storeSize` padding of each `alloca` (D-0026),
argv's 16 vs 8, and `byval` copies (excluded by `NoCopy`; F5+ must count them).

**Instances and mutation** (`Equiv/Ops/LiveBoundExamples.lean`): an `alloca i24` where the
hypotheses hold and `liveBytes = 4 > 3 = VLive`, so the factor 1 fails; an `alloca {}` where both
sides have 0 bytes.
-/

namespace Equiv.Ops.LiveBound
open Equiv.Bridge
open _root_.LLVM2Lean.IR (Ty alignTo Layout intAlign alignTo_alignTo)


/-- Rounding `s` up to `a ≤ 2s` at most doubles it. -/
theorem alignTo_le_two_mul (s a : Nat) (h : s = 0 ∨ a ≤ 2 * s) : alignTo s a ≤ 2 * s := by
  unfold alignTo
  split
  · omega
  · rename_i ha
    have hpos : 0 < a := Nat.pos_of_ne_zero ha
    rcases h with rfl | h
    · have : (a - 1) / a = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    · by_cases has : a ≤ s
      · have := Nat.div_mul_le_self (s + a - 1) a
        omega
      · have : (s + a - 1) / a = 1 := by
          rw [Nat.div_eq_iff hpos]; constructor <;> omega
        rw [this]; omega

/-- The next power of two of a positive `s` is below `2s`. -/
theorem nextPowerOfTwo_le_two_mul (s : Nat) (hs : 0 < s) : s.nextPowerOfTwo ≤ 2 * s := by
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo s
  have hle := Nat.le_nextPowerOfTwo s
  cases k with
  | zero => rw [hk]; simp; omega
  | succ k =>
    have hmin : ∀ j, s ≤ j → j.isPowerOfTwo → s.nextPowerOfTwo ≤ j :=
      fun j h1 h2 => Nat.nextPowerOfTwo_le h1 h2
    by_cases hlt : s ≤ 2 ^ k
    · have := hmin _ hlt ⟨k, rfl⟩
      rw [hk, Nat.pow_succ] at this
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    · rw [hk, Nat.pow_succ]; omega

/-- **`allocSize ≤ 2·storeSize`** for every LLVM2Lean type, on LLVM2Lean's own size functions
(`DataLayout.lean`): arrays and structs are their own stride (`allocSize = storeSize` up to the
element's, which is counted inside), and a scalar or vector is padded to an alignment at most
twice its store size (`intAlign`, `nextPowerOfTwo`). -/
theorem allocSize_le_two_mul_storeSize (t : Ty) : t.allocSize ≤ 2 * t.storeSize := by
  cases t with
  | arr n e => rw [Ty.allocSize_arr, Ty.storeSize_arr]; omega
  | struct p fs =>
    have : (Ty.struct p fs).allocSize = (Ty.struct p fs).storeSize := by
      rw [Ty.storeSize_struct]
      show alignTo (Ty.struct p fs).layout.storeSize (Ty.struct p fs).layout.align = _
      simp only [Ty.layout, Layout.storeSize]
      have : (8 * alignTo (Ty.layoutFields p fs 0 1).1 (Ty.layoutFields p fs 0 1).2 + 7) / 8 =
        alignTo (Ty.layoutFields p fs 0 1).1 (Ty.layoutFields p fs 0 1).2 := by omega
      rw [this, alignTo_alignTo]
    omega
  | vec n e =>
    show alignTo _ _ ≤ 2 * Layout.storeSize _
    simp only [Ty.layout, Layout.storeSize]
    apply alignTo_le_two_mul
    rcases Nat.eq_zero_or_pos ((n * (Ty.layout e).bits + 7) / 8) with h | h
    · exact Or.inl h
    · exact Or.inr (nextPowerOfTwo_le_two_mul _ h)
  | void => decide
  | ptr _ => simp [Ty.allocSize, Ty.storeSize, Ty.layout, Layout.allocSize, Layout.storeSize, alignTo]
  | int w =>
    show alignTo _ _ ≤ 2 * Layout.storeSize _
    simp only [Ty.layout, Layout.storeSize]
    apply alignTo_le_two_mul
    rcases Nat.eq_zero_or_pos ((w + 7) / 8) with h | h
    · exact Or.inl h
    right; unfold intAlign; repeat' split
    all_goals omega
  | byte w =>
    show alignTo _ _ ≤ 2 * Layout.storeSize _
    simp only [Ty.layout, Layout.storeSize]
    apply alignTo_le_two_mul
    rcases Nat.eq_zero_or_pos ((w + 7) / 8) with h | h
    · exact Or.inl h
    right; unfold intAlign; repeat' split
    all_goals omega
  | fp f => cases f <;> decide



/-- Generic counting: injective addresses of `(i, o < f i)` into `S` bound `∑ f` by `|S|`. -/
theorem sum_le_length {α β : Type} (l : List α) (hl : l.Nodup) (f : α → Nat)
    (addr : α → Nat → β) (S : List β)
    (hinj : ∀ i ∈ l, ∀ j ∈ l, ∀ o < f i, ∀ o' < f j, addr i o = addr j o' → i = j ∧ o = o')
    (hmem : ∀ i ∈ l, ∀ o < f i, addr i o ∈ S) : (l.map f).sum ≤ S.length := by
  let D := l.flatMap fun i => (List.range (f i)).map (addr i)
  have hD : D.length = (l.map f).sum := by
    simp only [D, List.length_flatMap, List.length_map, List.length_range]
  have hnd : D.Nodup := by
    simp only [D, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.nodup_range).imp_of_mem ?_
      intro a b ha hb hab he
      exact hab (hinj i hi i hi a (List.mem_range.mp ha) b (List.mem_range.mp hb) he).2
    · refine hl.imp_of_mem ?_
      intro i j hi hj hij x hx y hy hxy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact hij (hinj i hi j hj a ha b hb hxy).1
  rw [← hD]
  refine hnd.length_le_of_subset ?_
  intro x hx
  simp only [D, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, a, ha, rfl⟩ := hx
  exact hmem i hi a ha


theorem sum_map_le_two_mul {α : Type} (f g : α → Nat) : ∀ (l : List α), (∀ x ∈ l, f x ≤ 2 * g x) →
    (l.map f).sum ≤ 2 * (l.map g).sum
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le_two_mul f g l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (List.mem_cons_self ..)
    omega

open Equiv.Ops
open Vellvm.Semantics.Implementations.Memory (Memory_stack_memory state_memory_stack read_byte_raw_mem handle_memoryM MemoryModelPrimitivesV)
open LLVM2Lean.IR (Mem BlockMeta)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Vellvm's allocated bytes: the bindings of its memory map. -/
def VLive (s : VState) : Nat :=
  (Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (state_memory_stack s))).length

/-- LLVM2Lean's alive mapped blocks are at most twice Vellvm's allocation. -/
def SizeBound (μ : MemMap) (m : Mem) : Prop :=
  ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.live = .alive →
    k.size ≤ 2 * μ.size aid

/-- No alive `byval` copy. -/
def NoCopy (m : Mem) : Prop := ∀ b k, m.meta? b = some k → k.live = .alive → k.copy = false

open Classical in
/-- An allocation mapped to `b`, with its base, if any. -/
noncomputable def pick (ι : PtrMap) (b : LLVM2Lean.IR.BlockId) : Option (N × Z) :=
  if h : ∃ p : N × Z, ι.blockOf p.1 = some (b, p.2) then some (Classical.choose h) else none

theorem pick_some {ι : PtrMap} {b : LLVM2Lean.IR.BlockId} {p : N × Z} (h : pick ι b = some p) :
    ι.blockOf p.1 = some (b, p.2) := by
  unfold pick at h
  split at h
  · rename_i hex; cases h; exact Classical.choose_spec hex
  · cases h

theorem pick_isSome {ι : PtrMap} {b : LLVM2Lean.IR.BlockId} {aid : N} {base : Z}
    (h : ι.blockOf aid = some (b, base)) : ∃ p, pick ι b = some p := by
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true ⟨(aid, base), h⟩)]
  exact ⟨_, rfl⟩

theorem liveBytes_le (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) (hw : m.Wf)
    (hsb : SizeBound μ m) (hnc : NoCopy m) :
    Equiv.Ops.PlaceOk.liveBytes m ≤ 2 * VLive s := by
  let L := m.blocks.toList
  let l := L.zipIdx.filter (fun x : BlockMeta × Nat => decide (x.1.live = .alive))
  let g : BlockMeta × Nat → Nat := fun x => match pick μ.ι x.2 with
    | some (aid, _) => μ.size aid
    | none => 0
  have hmeta : ∀ x ∈ l, m.meta? x.2 = some x.1 ∧ x.1.live = .alive := by
    intro x hx
    simp only [l, List.mem_filter, decide_eq_true_eq] at hx
    refine ⟨?_, hx.2⟩
    have := List.mem_zipIdx_iff_getElem?.mp hx.1
    simpa [L, Mem.meta?] using this
  have hlive : Equiv.Ops.PlaceOk.liveBytes m = (l.map (fun x => x.1.size)).sum := by
    simp only [Equiv.Ops.PlaceOk.liveBytes, Equiv.Ops.PlaceOk.total, Mem.occupied, List.map_map]
    have : m.blocks.toList = L.zipIdx.map Prod.fst := (List.zipIdx_map_fst 0 L).symm
    rw [this, List.filter_map, List.map_map]
    rfl
  have hnd : l.Nodup := by
    refine List.Nodup.sublist (List.filter_sublist) ?_
    refine List.Pairwise.of_map (S := fun x y : Nat => x ≠ y) Prod.snd (fun a b h e => h (congrArg Prod.snd e)) ?_
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  have h2 : (l.map (fun x => x.1.size)).sum ≤ 2 * (l.map g).sum := by
    refine sum_map_le_two_mul _ _ l fun x hx => ?_
    obtain ⟨hk, hal⟩ := hmeta x hx
    by_cases hz : x.1.size = 0
    · rw [hz]; exact Nat.zero_le _
    have hb : x.2 ≠ 0 := by
      intro h0; rw [h0] at hk; exact hz (hw.placed.null _ hk).2
    obtain ⟨aid, base, hab⟩ := hmem.alive x.2 x.1 hb hk hal (Nat.pos_of_ne_zero hz) (hnc _ _ hk hal)
    obtain ⟨⟨aid', base'⟩, hp⟩ := pick_isSome hab
    have hab' := pick_some hp
    simp only [g, hp]
    exact hsb aid' x.2 base' x.1 hab' hk hal
  have h3 : (l.map g).sum ≤ VLive s := by
    let addr : BlockMeta × Nat → Nat → Z := fun x o => match pick μ.ι x.2 with
      | some (_, base) => Z.ofInt (base.toInt + o)
      | none => Z.ofInt 0
    have hrd : ∀ x ∈ l, ∀ o < g x, ∃ p mb, pick μ.ι x.2 = some p ∧
        read_byte_raw_mem (Memory_stack_memory (state_memory_stack s)) (addr x o) = some (mb, some p.1) := by
      intro x hx o ho
      obtain ⟨hk, hal⟩ := hmeta x hx
      cases hp : pick μ.ι x.2 with
      | none => simp only [g, hp] at ho; exact absurd ho (Nat.not_lt_zero _)
      | some p =>
        obtain ⟨aid, base⟩ := p
        simp only [g, hp] at ho
        obtain ⟨mb, hmb⟩ := hmem.bytesL aid x.2 base x.1 o (pick_some hp) hk hal ho
        exact ⟨_, mb, rfl, by simpa [addr, hp] using hmb⟩
    have := sum_le_length l hnd g addr
      ((Vellvm.Utils.IntMaps.IM.elements (Memory_stack_memory (state_memory_stack s))).map Prod.fst)
      ?_ ?_
    · simpa [VLive] using this
    · intro x hx y hy o ho o' ho' he
      obtain ⟨⟨aid, base⟩, mb, hp, hr⟩ := hrd x hx o ho
      obtain ⟨⟨aid', base'⟩, mb', hp', hr'⟩ := hrd y hy o' ho'
      rw [he, hr'] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, hr⟩ := hr
      cases hr
      have e1 := pick_some hp; have e2 := pick_some hp'
      rw [e1] at e2
      simp only [Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨hb, hbase⟩ := e2
      have hxy : x = y := by
        have h1 := (hmeta x hx).1; have h2 := (hmeta y hy).1
        rw [hb, h2] at h1
        exact Prod.ext (Option.some.inj h1).symm hb
      subst hxy
      refine ⟨rfl, ?_⟩
      simp only [addr, hp] at he
      have := congrArg Z.toInt he
      simp only [Z.toInt_ofInt] at this
      omega
    · intro x hx o ho
      obtain ⟨p, mb, -, hr⟩ := hrd x hx o ho
      exact List.mem_map.mpr ⟨_, Equiv.Bridge.IM_mem_elements hr, rfl⟩
  rw [hlive]; omega


/-! ## The bound and the transport to `oom` -/

/-- Vellvm's live-byte bound in `MemBound`: half of `PlaceOk.B`, `2^21`. -/
def BV : Nat := Equiv.Ops.PlaceOk.B / 2

theorem two_mul_BV : 2 * BV = Equiv.Ops.PlaceOk.B := by decide

/-- **No `oom` under Vellvm's bound**: an `alloca` of `n` elements of `t`, whose Vellvm request
`n × Store_size_dtyp dt` keeps Vellvm's live bytes within `BV`, is not `oom` at any oracle answer. -/
theorem alloca_ne_oom_of_V (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) (hw : m.Wf)
    (hsb : SizeBound μ m) (hnc : NoCopy m) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty)
    (hss : Equiv.Ops.StoreSizeAgree dt t) (n : N) {al : Nat} (d : Bool) (c : Nat)
    (hV : VLive s + n.toNat * (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ≤ BV)
    (hA : al ≤ Equiv.Ops.PlaceOk.B) :
    m.alloca (n.toNat * t.allocSize) al d c ≠ .error .oom := by
  refine Equiv.Ops.PlaceOk.alloca_ne_oom m d c ?_ hA
  have h1 := liveBytes_le μ s m hmem hw hsb hnc
  have h2 : n.toNat * t.allocSize ≤ 2 * (n.toNat * t.storeSize) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 n.toNat, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (allocSize_le_two_mul_storeSize t)
  have h3 := two_mul_BV
  unfold Equiv.Ops.StoreSizeAgree at hss
  rw [hss] at hV
  omega

/-- **No heap `oom` under Vellvm's bound** (`MallocBound`):
heap and stack blocks share `Mem.alloc`'s placement, so a `malloc` whose request keeps Vellvm's live
bytes within `BV` is not `oom` at any oracle answer (a failed choice or a size `≥ 2^63` is null). -/
theorem malloc_ne_oom_of_V (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) (hw : m.Wf)
    (hsb : SizeBound μ m) (hnc : NoCopy m) (fam : LLVM2Lean.IR.Fam) {size al : Nat} (ok : Bool) (c : Nat)
    (hV : VLive s + size ≤ BV) (hA : al ≤ Equiv.Ops.PlaceOk.B) :
    m.malloc fam size al ok c ≠ .error .oom := by
  refine Equiv.Ops.PlaceOk.malloc_ne_oom m fam ok c ?_ hA
  have h1 := liveBytes_le μ s m hmem hw hsb hnc
  have h3 := two_mul_BV
  omega

/-! ## `SizeBound` and `NoCopy` are kept -/

/-- **`MemPush` keeps `SizeBound`**: no block record changes. -/
theorem SizeBound.push {μ : MemMap} {m : Mem} (h : SizeBound μ m) : SizeBound μ m.pushFrame := h

/-- **`popFrame` keeps `SizeBound`**: it only kills blocks. -/
theorem SizeBound.pop {μ : MemMap} {m m' : Mem} (h : SizeBound μ m) (hL : m.popFrame = .ok m') :
    SizeBound μ m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  intro aid b base k hx hk hal
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hk
  cases hk0 : m.meta? b with
  | none => rw [hk0] at hk; cases hk
  | some k0 =>
    rw [hk0] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    split at hk
    · subst hk; simp at hal
    · subst hk; exact h aid b base k0 hx hk0 hal

/-- **`store` keeps `SizeBound`**: it writes bytes, not block records. -/
theorem SizeBound.store {μ : MemMap} {m m' : Mem} {t : Ty} {p : LLVM2Lean.IR.PPtr}
    {w : LLVM2Lean.IR.Val} {al : Nat} (h : SizeBound μ m) (hL : Mem.store m t p w al = .ok m') :
    SizeBound μ m' := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hL
  exact h

/-- **`alloca` keeps `SizeBound`**, at the extension `alloca_agree_ext` builds: the new block's
`n × allocSize` bytes are at most twice Vellvm's `n × storeSize` (`allocSize_le_two_mul_storeSize`;
both are 0 for a zero-size type), and every other mapped block keeps its record. -/
theorem SizeBound.alloca {μ : MemMap} {m m' : Mem}
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (h : SizeBound μ m) {aid : N} (haid : μ.ι.blockOf aid = none) (addr : Z) (n : Nat) (t : Ty)
    {al c : Nat} {d : Bool} {q : LLVM2Lean.IR.Ptr}
    (hL : m.alloca (n * t.allocSize) al d c = .ok (q, m')) :
    SizeBound (μ.extend aid q.blk addr (n * t.storeSize)) m' := by
  intro x b base k hx hk hal
  by_cases hxa : x = aid
  · subst hxa
    simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    obtain ⟨-, -, k0, hk0, hks, -⟩ := LLVMKit.MemOps.alloca_new hL
    rw [hk0] at hk; cases hk
    simp only [MemMap.extend, ite_true]
    rw [hks, ← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (allocSize_le_two_mul_storeSize t)
  · have hx' : μ.ι.blockOf x = some (b, base) := by simpa [MemMap.extend, hxa] using hx
    obtain ⟨k0, hk0⟩ := hmapped _ _ _ hx'
    have hne : b ≠ q.blk := fun he => by
      rw [he, (LLVM2Lean.IR.Mem.alloca_fresh hL).2.1] at hk0; cases hk0
    rw [LLVM2Lean.IR.Mem.meta?_alloca hL hne] at hk
    simpa [MemMap.extend, hxa] using h x b base k hx' hk hal

theorem NoCopy.push {m : Mem} (h : NoCopy m) : NoCopy m.pushFrame := h

theorem NoCopy.pop {m m' : Mem} (h : NoCopy m) (hL : m.popFrame = .ok m') : NoCopy m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  intro b k hk hal
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hk
  cases hk0 : m.meta? b with
  | none => rw [hk0] at hk; cases hk
  | some k0 =>
    rw [hk0] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    split at hk
    · subst hk; simp at hal
    · subst hk; exact h b k0 hk0 hal

theorem NoCopy.store {m m' : Mem} {t : Ty} {p : LLVM2Lean.IR.PPtr} {w : LLVM2Lean.IR.Val} {al : Nat}
    (h : NoCopy m) (hL : Mem.store m t p w al = .ok m') : NoCopy m' := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hL
  exact h

/-- An `alloca`'s block is not a copy. -/
theorem NoCopy.alloca {m m' : Mem} (h : NoCopy m) {size al c : Nat} {d : Bool} {q : LLVM2Lean.IR.Ptr}
    (hL : m.alloca size al d c = .ok (q, m')) : NoCopy m' := by
  intro b k hk hal
  by_cases hb : b = q.blk
  · subst hb
    obtain ⟨-, -, ⟨a, hk0⟩, -⟩ := LLVM2Lean.IR.Mem.alloca_fresh hL
    rw [hk0] at hk; cases hk; rfl
  · rw [LLVM2Lean.IR.Mem.meta?_alloca hL hb] at hk
    exact h b k hk hal

/-! ## Heap events (F4): `malloc` and `free` keep `SizeBound` and `NoCopy` -/

/-- **`malloc` keeps `SizeBound`**, at the extension `malloc_agree_ext` builds: the new block has
exactly Vellvm's `n` bytes (`k.size = n ≤ 2 · n`), and every other mapped block keeps its record.
A failed `malloc` (null) changes nothing. -/
theorem SizeBound.malloc {μ : MemMap} {m m' : Mem}
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (h : SizeBound μ m) {aid : N} (haid : μ.ι.blockOf aid = none) (addr : Z) (n : Nat)
    {fam : LLVM2Lean.IR.Fam} {al c : Nat} {ok : Bool} {q : LLVM2Lean.IR.Ptr}
    (hq : q ≠ LLVM2Lean.IR.Ptr.null) (hL : m.malloc fam n al ok c = .ok (q, m')) :
    SizeBound (μ.extend aid q.blk addr n) m' := by
  obtain ⟨-, hfresh, ⟨a, hk0⟩, hother, -, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hq
  intro x b base k hx hk hal
  by_cases hxa : x = aid
  · subst hxa
    simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    rw [hk0] at hk; cases hk
    simp only [MemMap.extend, ite_true]
    omega
  · have hx' : μ.ι.blockOf x = some (b, base) := by simpa [MemMap.extend, hxa] using hx
    obtain ⟨k0, hk0'⟩ := hmapped _ _ _ hx'
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk0'; cases hk0'
    rw [hother b hne] at hk
    simpa [MemMap.extend, hxa] using h x b base k hx' hk hal

/-- **`free` keeps `SizeBound`**: it marks one block freed (no longer alive) and changes no size. -/
theorem SizeBound.free {μ : MemMap} {m m' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (h : SizeBound μ m) (hL : m.free fam p = .ok m') : SizeBound μ m' := by
  intro aid b base k hx hk hal
  unfold Mem.free at hL
  split at hL
  · cases hL
  · split at hL
    · cases hL; exact h aid b base k hx hk hal
    · cases hL
  · rename_i q
    split at hL
    · cases hL; exact h aid b base k hx hk hal
    · split at hL
      · cases hL
      · split at hL; · cases hL
        split at hL; · cases hL
        split at hL; · cases hL
        cases hL
        simp only [Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta] at hk
        split at hk
        · cases hk0 : m.meta? b with
          | none => rw [hk0] at hk; cases hk
          | some k0 =>
            rw [hk0] at hk; cases hk; simp at hal
        · exact h aid b base k hx hk hal

/-- A heap block is not a copy. -/
theorem NoCopy.malloc {m m' : Mem} (h : NoCopy m) {fam : LLVM2Lean.IR.Fam} {size al c : Nat}
    {ok : Bool} {q : LLVM2Lean.IR.Ptr} (hL : m.malloc fam size al ok c = .ok (q, m')) : NoCopy m' := by
  unfold Mem.malloc at hL
  split at hL
  · cases hL; exact h
  · obtain ⟨x, -, rfl, rfl⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
    intro b k hk hal
    rw [LLVM2Lean.IR.Mem.meta?_push] at hk
    split at hk
    · cases hk; rfl
    · exact h b k hk hal

/-- **`free` keeps `NoCopy`**: it only changes liveness. -/
theorem NoCopy.free {m m' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (h : NoCopy m) (hL : m.free fam p = .ok m') : NoCopy m' := by
  intro b k hk hal
  unfold Mem.free at hL
  split at hL
  · cases hL
  · split at hL
    · cases hL; exact h b k hk hal
    · cases hL
  · split at hL
    · cases hL; exact h b k hk hal
    · split at hL
      · cases hL
      · split at hL; · cases hL
        split at hL; · cases hL
        split at hL; · cases hL
        cases hL
        simp only [Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta] at hk
        split at hk
        · cases hk0 : m.meta? b with
          | none => rw [hk0] at hk; cases hk
          | some k0 =>
            rw [hk0] at hk; cases hk; simp at hal
        · exact h b k hk hal

/-- **`malloc` keeps `MemInv` and `SizeBound`** (`MemInv.malloc` at the extension
`malloc_agree_ext` names). -/
theorem MemInv.malloc_sb (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hsb : SizeBound μ m) (hpad : μ.PadOf gs) (sz : positive)
    (x : Vellvm.Numeric.Integers.bit_int sz) (n c : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < Mem.maxAlloc)
    (hoom : (Mem.malloc m .malloc n 16 true c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemInv μ' s' m' ∧ SizeBound μ' m' ∧
        ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)))
      (runMemE (Vellvm.Semantics.Implementations.Memory.handle_malloc [.DVALUE_I sz x] 8) s)
      (Mem.malloc m .malloc n 16 true c) := by
  have hA := malloc_agree_ext μ gs s m h.rel h.wf h.prov hpad sz x n c hn hpos hmax hoom
  have hB := MemInv.malloc μ gs s m h hpad sz x n c hn hpos hmax hoom
  generalize runMemE (Vellvm.Semantics.Implementations.Memory.handle_malloc [.DVALUE_I sz x] 8) s = r at hA hB ⊢
  generalize hy : Mem.malloc m .malloc n 16 true c = y at hA hB ⊢
  cases hA with
  | ub s why => exact .ub s why
  | oom s => exact .oom s
  | val a b hA =>
    obtain ⟨s', v⟩ := a
    obtain ⟨q, m'⟩ := b
    obtain ⟨μ', hle, hrel, hpb, hval, aid, addr, haid, rfl, -⟩ := hA
    cases hB with
    | val _ _ hB =>
    obtain ⟨μ2, -, hinv2, -⟩ := hB
    refine .val _ _ ⟨_, hle, ?_, ?_, hval⟩
    · exact ⟨hrel, hpb, hinv2.vframes, hinv2.vheap, hinv2.wf, hinv2.heapNotDead, hinv2.globs,
        hinv2.copyStack⟩
    · have hqn : q ≠ LLVM2Lean.IR.Ptr.null := by
        have hm : Mem.malloc m .malloc n 16 true c = m.alloc n 16 (.heap .malloc) .alive c := by
          unfold Mem.malloc; rw [if_neg (by simp; omega)]
        rw [hm] at hy
        obtain ⟨_, -, hq, -⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hy
        intro h0; rw [h0] at hq
        have h1 := congrArg LLVM2Lean.IR.Ptr.blk hq
        have h2 := h.wf.nonnull
        have h3 : LLVM2Lean.IR.Ptr.null.blk = 0 := rfl
        rw [h3] at h1; change 0 = m.blocks.size at h1; omega
      exact SizeBound.malloc (fun a b base hx => h.rel.mapped a b base hx) hsb haid addr n hqn hy

/-- **`alloca` keeps `MemInv` and `SizeBound`** (`MemInv.alloca` at the named extension). -/
theorem MemInv.alloca_sb (μ : MemMap) (gs) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hsb : SizeBound μ m)
    (hpad : μ.PadOf gs) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hty : TyRel dt t)
    (hvoid : t ≠ .void) (hss : StoreSizeAgree dt t)
    (n : N) (align : Option N) (al c : Nat) (hfr : m.frames ≠ [])
    (hmax : n.toNat * t.allocSize < Mem.maxAlloc)
    (hoom : (Mem.alloca m (n.toNat * t.allocSize) al false c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemInv μ' s' m' ∧ SizeBound μ' m' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)))
      (runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s)
      (Mem.alloca m (n.toNat * t.allocSize) al false c) := by
  have hv := AllocaAux.dtyp_eqb_void hty hvoid
  refine (alloca_agree_ext μ gs s m h.rel h.wf h.prov hpad dt t hty hvoid hss n align al c hfr hmax
    hoom).imp ?_
  rintro ⟨s', v⟩ ⟨q, m'⟩ hr hL ⟨μ', hle, hrel, hpb, hval, aid, addr, haid, hμ, -⟩
  subst hμ
  exact ⟨_, hle,
      ⟨hrel, hpb, VFrameBytes.alloca h.rel h.prov h.vframes hfr dt n align hv hr,
       VHeapBytes.alloca h.rel h.prov h.vheap dt n align hv hr, h.wf.alloca hL,
       h.heapNotDead.alloca hL, h.globs.alloca h.rel hfr dt n align hv hr,
       h.copyStack.alloca hL⟩,
      SizeBound.alloca h.rel.mapped hsb haid addr n.toNat t hL, hval⟩

/-- **`alloca` keeps `MemInv` and `SizeBound`** (`MemInv.alloca` at the named extension), without `PadOf`
(unused; InstrF3 delta G1). -/
theorem MemInv.alloca_sb' (μ : MemMap) (s : VState) (m : Mem) (h : MemInv μ s m)
    (hsb : SizeBound μ m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hty : TyRel dt t)
    (hvoid : t ≠ .void) (hss : StoreSizeAgree dt t)
    (n : N) (align : Option N) (al c : Nat) (hfr : m.frames ≠ [])
    (hmax : n.toNat * t.allocSize < Mem.maxAlloc)
    (hoom : (Mem.alloca m (n.toNat * t.allocSize) al false c).map Prod.fst ≠ .error .oom) :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μ.Le μ' ∧ MemInv μ' s' m' ∧ SizeBound μ' m' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)) ∧
        ∃ aid addr, μ.ι.blockOf aid = none ∧ μ' = μ.extend aid q.blk addr (n.toNat * t.storeSize) ∧
          v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])))
      (runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) s)
      (Mem.alloca m (n.toNat * t.allocSize) al false c) := by
  have hv := AllocaAux.dtyp_eqb_void hty hvoid
  refine (alloca_agree_ext' μ s m h.rel h.wf h.prov dt t hty hvoid hss n align al c hfr hmax
    hoom).imp ?_
  rintro ⟨s', v⟩ ⟨q, m'⟩ hr hL ⟨μ', hle, hrel, hpb, hval, aid, addr, haid, hμ, hv'⟩
  subst hμ
  exact ⟨_, hle,
      ⟨hrel, hpb, VFrameBytes.alloca h.rel h.prov h.vframes hfr dt n align hv hr,
       VHeapBytes.alloca h.rel h.prov h.vheap dt n align hv hr, h.wf.alloca hL,
       h.heapNotDead.alloca hL, h.globs.alloca h.rel hfr dt n align hv hr,
       h.copyStack.alloca hL⟩,
      SizeBound.alloca h.rel.mapped hsb haid addr n.toNat t hL, hval, aid, addr, haid, rfl, hv'⟩

end Equiv.Ops.LiveBound
