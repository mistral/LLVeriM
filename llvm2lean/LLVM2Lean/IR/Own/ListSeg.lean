import LLVM2Lean.IR.Own.PtrLoad
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Spec.Modifies

/-!
# Owned list segments

A list's nodes may lie in any blocks, several of them in one (a pool), so the list owns a set of
cells across blocks with the records of their blocks (`ownCells`), not one array per node: two
nodes in one block would own its record twice. The owned cells are the nodes' link fields, with the
values `f` they hold; a reader owns them at any permission.

- **The load of a link** (`ltripleL_loadPtr_ownCells`): a pointer load inside the owned cells
  answers `ptrAns` of their values over a snapshot of the global part whose blocks the state keeps
  (`load_localG_cells`, the multi-block form of `load_localG_sub`).
- **The list segment** (`LSegO`): `k` nodes from `p`, each satisfying a node predicate `N` (what the
  caller knows of a node: room, an address, the reads through it passing), whose link field at
  offset `o` is a readable owned field (`FieldO`) and decodes to the next node, the last one to
  `null`. The facts the walk asks of the head and of a link: a node or null for the comparison with
  `null` (`LSegO.nullOr`, `LSegO.null_iff`), its address (`LSegO.addr`).
- **From a list as loads see it** (`PtrChain`, `IR/Spec/Modifies.lean`): its link fields, owned in
  full with what the memory holds there, form an owned list segment
  (`own_lsegO_of_ptrChain`). The cells are a set: two nodes never need to be shown apart.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **Owned cells of several blocks**: exactly the cells `S` at permission `π` with the values `f`,
and the records of the blocks `B`, alive, at permission `π`. -/
def ownCells (S : BlockId × Nat → Prop) (B : BlockId → Prop) (π : Perm)
    (f : BlockId × Nat → Option Byte) : LProp := fun r =>
  (∀ l, S l → r.cells l = some (π, f l)) ∧ (∀ l, ¬ S l → r.cells l = none) ∧
    (∀ b, B b → r.recs b = some (π, .alive)) ∧ ∀ b, ¬ B b → r.recs b = none

/-- **A readable owned pointer field at `r`**, over the global part `g`: a load of 8 bytes at
alignment `al` passes the access guard, and the field's cells and its block are owned (`S`,
`B`). -/
def FieldO (g : Glob) (S : BlockId × Nat → Prop) (B : BlockId → Prop) (al : Nat) (r : Ptr) :
    Prop :=
  AccessOK g r 8 al .read ∧ (∀ l, cellsIn r.blk r.off.toNat 8 l → S l) ∧ B r.blk

/-- **An owned list segment**: `k` nodes from `p`, each a pointer satisfying `N`, whose link field
at offset `o` is a readable owned field (`FieldO`) that decodes, over the global part `g` and the
owned values `f`, to the next node (`ptrAns`); the last link is `null`. -/
def LSegO (N : Ptr → Prop) (g : Glob) (o al : Nat) (f : BlockId × Nat → Option Byte)
    (S : BlockId × Nat → Prop) (B : BlockId → Prop) : PPtr → Nat → Prop
  | p, 0 => p = .val Ptr.null
  | p, k + 1 => ∃ q : Ptr, p = .val q ∧ N q ∧ FieldO g S B al (q.add o) ∧
      LSegO N g o al f S B (ptrAns g (q.add o) f) k

end

section
variable {w : Who}

/-! ## The load of a link -/

/-- **`load` over owned cells of several blocks**: the read cells among `S`, the block among `B`
(alive), the bytes needing no refusal (`LoadOK`). The answer is `loadAns` of the global part and
the owned values; nothing changes; no failure. -/
theorem load_localG_cells (t : Ty) (r : Ptr) (a : Nat) (ht : t.storable = true)
    (S : BlockId × Nat → Prop) (B : BlockId → Prop) (π : Perm) (f : BlockId × Nat → Option Byte)
    (hS : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → S l) (hB : B r.blk) :
    LocalG Mem (Op.load {} t (.val r) a)
      (fun g => AccessOK g r t.storeSize a .read ∧ LoadOK g t r f .alive)
      (ownCells S B π f) (fun _ => ownCells S B π f)
      (fun v g g' => g' = g ∧ v = loadAns g t r f .alive) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj (hb.2.2.1 r.blk hB)
  have hc : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l (hS l hl))
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard hG.1 hi (by decide) (fun h => nomatch h)
  have hbytes := bytesOf_eq_readOwned (n := t.storeSize) hkl hc
  have hR : Fixed.loadRefusal m.fixedOf t (m.bytesOf k r t.storeSize) = none := by
    rw [hbytes, ← fixedOf_toMem]; exact hG.2
  have hrun : MemModel.run (μ := Mem) (Op.load {} t (.val r) a) m =
      .ok (decode t (m.loadBytes t (m.bytesOf k r t.storeSize)), m) := by
    show withMem m (m.loadViaU {} t (.val r) a) = _
    rw [Mem.loadViaU_generic, Mem.loadU_eq_load ht hck hR, Mem.load_eq ht hck]; rfl
  refine ⟨⟨fun l hl => ?_, fun _ h => h.elim, fun k' hk' => ?_, fun _ h => h.elim⟩, ?_⟩
  · rw [hb.1 l (hS l hl.1)]; rfl
  · rw [hk'.1, hb.2.2.1 r.blk hB]; rfl
  · rw [hrun]
    refine ⟨⟨rfl, ?_⟩, by rw [Res.after_self hj]; exact hb⟩
    show _ = decode t ((globOf m).toMem.loadBytes t _)
    rw [loadBytes_toMem, hbytes]

/-- **The load of a link inside owned cells** (`llvm_lvcgen`'s form): from a fact `Φ` on the
state that keeps the blocks of the snapshot `g₀`, a pointer load at a readable owned field of `g₀`
(`FieldO`, the side condition) answers the pointer its bytes decode to (`ptrAns`, with the roots
it was stored with), which is not poison (so the bytes need no refusal, `LoadOK.of_ptr`); the
cells, the frame `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadPtr_ownCells {S : BlockId × Nat → Prop} {B : BlockId → Prop} {π : Perm}
    {f : BlockId × Nat → Option Byte} {r : Ptr} {a : Nat} (Φ : St → Prop) (g₀ : Glob)
    (hK : ∀ s, Φ s → (globOf s.mem).blocks = g₀.blocks) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hr : FieldO g₀ S B a r) (hp : ∀ s, Φ s → ptrAns g₀ r f ≠ .poison) :
    LTriple stL (loadPtr (.val r) a)
      (fun _ s _ res => Φ s ∧ (ownCells S B π f ∗ F) res)
      (fun v _ s _ res => v = .ptr (ptrAns g₀ r f) ∧ Φ s ∧ (ownCells S B π f ∗ F) res) QE D := by
  have hL := LTriple.memOpF (L := stL) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (load_localG_cells .ptr r a rfl S B π f hr.2.1 hr.2.2)
    (φ := fun g => AccessOK g r Ty.ptr.storeSize a .read ∧ LoadOK g .ptr r f .alive)
    (ψ := fun v g => v = loadAns g .ptr r f .alive)
    (F := fun _ _ _ => True) (fun _ _ _ _ h => h) (fun _ h => h)
    (fun v g g' _ hg' => by rw [hg'.1]; exact hg'.2) (fun _ h => h.elim)
  have hacc : ∀ s, Φ s → AccessOK (globOf s.mem) r Ty.ptr.storeSize a .read ∧
      LoadOK (globOf s.mem) .ptr r f .alive := fun s hs => by
    obtain ⟨h0, k, hk, rest⟩ := hr.1
    exact ⟨⟨h0, k, by rw [hK s hs]; exact hk, rest⟩, LoadOK.of_ptr fun h => hp s hs (by
      rw [loadAns_ptr, ptrAns_congr (hK s hs)] at h; exact Val.ptr.inj h)⟩
  show LTriple stL (memRead (·.loadU .ptr (.val r) a) : M Val) _ _ QE D
  rw [memRead_load_generic]
  refine ((hL.frame F).andTriple (Φ := fun _ s _ => Φ s) (Ψ := fun _ _ s _ => Φ s)
    (D' := D) ?_).conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · rw [← memRead_load_generic]; exact triple_memRead_keep _ Φ D
  · rintro o s hi res ⟨hΦ, hres⟩
    refine ⟨?_, hΦ⟩
    rw [sep_comm] at hres
    exact SepTactic.sep_pure.mpr ⟨⟨hacc s hΦ, trivial⟩, hres⟩
  · rintro v o s hi res ⟨hres, hΦ⟩
    obtain ⟨⟨hv, -⟩, hres⟩ := SepTactic.sep_pure.mp hres
    refine ⟨?_, hΦ, by rw [sep_comm]; exact hres⟩
    rw [hv, loadAns_ptr]
    exact congrArg Val.ptr (ptrAns_congr (hK s hΦ) r f)
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim


/-! ## The list segment -/

section
variable {N : Ptr → Prop} {g : Glob} {o al : Nat} {f : BlockId × Nat → Option Byte}
  {S : BlockId × Nat → Prop} {B : BlockId → Prop}

/-- A node of a non-empty segment: the node predicate, its readable owned link field, the rest. -/
theorem LSegO.node {q : Ptr} {j : Nat} (h : LSegO N g o al f S B (.val q) (j + 1)) :
    N q ∧ FieldO g S B al (q.add o) ∧ LSegO N g o al f S B (ptrAns g (q.add o) f) j := by
  obtain ⟨q', hq, hn, hf, hs⟩ := h
  cases hq
  exact ⟨hn, hf, hs⟩

/-- **The head is null or a node**: what a comparison with `null` decides (`NullOr`), when every
node has an address other than 0. -/
theorem LSegO.nullOr {m : Mem} (hN : ∀ q, N q → NullOr m (.val q)) {p : PPtr} {k : Nat}
    (h : LSegO N g o al f S B p k) : NullOr m p := by
  cases k with
  | zero => exact .inl h
  | succ k => obtain ⟨q, rfl, hn, -⟩ := h; exact hN q hn

/-- **The head is null exactly for the empty segment**, when no node is null. -/
theorem LSegO.null_iff (hN : ∀ q, N q → q ≠ Ptr.null) {p : PPtr} {k : Nat}
    (h : LSegO N g o al f S B p k) : p = .val Ptr.null ↔ k = 0 := by
  cases k with
  | zero => exact ⟨fun _ => rfl, fun _ => h⟩
  | succ k =>
    obtain ⟨q, rfl, hn, -⟩ := h
    exact ⟨fun he => absurd (PPtr.val.inj he) (hN q hn), fun h => absurd h (by omega)⟩

/-- **The head has an address**, given the null block and the nodes' addresses. -/
theorem LSegO.addr {m : Mem} (hn : NullBlk m) (hN : ∀ q, N q → (m.addrOf q).isSome = true)
    {p : PPtr} {k : Nat} (h : LSegO N g o al f S B p k) : (p.addr? m).isSome = true := by
  cases k with
  | zero =>
    subst h; obtain ⟨k, hk, -, -⟩ := hn; simp [Mem.addrOf, hk, Ptr.null]
  | succ k => obtain ⟨q, rfl, hq, -⟩ := h; simpa using hN q hq

/-- A weaker node predicate. -/
theorem LSegO.mono {N' : Ptr → Prop} (hN : ∀ q, N q → N' q) :
    ∀ {p : PPtr} {k : Nat}, LSegO N g o al f S B p k → LSegO N' g o al f S B p k
  | _, 0, h => h
  | _, _ + 1, ⟨q, hq, hn, hf, hs⟩ => ⟨q, hq, hN q hn, hf, LSegO.mono hN hs⟩

end

/-! ## From a list as loads see it -/

/-- **A successful pointer load reads an alive block's bytes**, unless it answered poison: the
pointer is what the bytes held there decode to (`ptrAns` of the memory's contents), and the access
guard holds. -/
theorem ptrAns_of_load {m : Mem} {r : Ptr} {al : Nat} {nx : PPtr}
    (h : m.load .ptr (.val r) al = .ok (.ptr nx)) (hp : nx ≠ .poison) :
    AccessOK (globOf m) r 8 al .read ∧ (∃ k, m.meta? r.blk = some k ∧ k.live = .alive) ∧
      ptrAns (globOf m) r (fun l => m.contents[l]?) = nx := by
  obtain ⟨k, hc, hv⟩ := load_ok_check h
  have hacc := AccessOK.of_check_acc hc
  obtain ⟨-, hk, hfr, -⟩ := Mem.check_eq_ok_iff.mp hc
  have hl : k.live = .alive := by
    cases hkl : k.live with
    | alive => rfl
    | freed => exact absurd hkl hfr
    | dead =>
      exfalso; apply hp
      simp only [Mem.bytesOf, hkl, ite_true] at hv
      simpa [Mem.loadBytes, loadBytesBy, Byte.poisons, Byte.poison, IR.decode, PPtr.decode, Bytes.raw] using
        (Val.ptr.inj hv)
  refine ⟨hacc, ⟨k, hk, hl⟩, ?_⟩
  have e := Val.ptr.inj hv
  rw [e]
  unfold ptrAns
  rw [loadBytes_toMem]
  congr 2
  simp only [Mem.bytesOf, readOwned, hl, reduceCtorEq, ite_false, Mem.readBytes,
    Ty.storeSize_ptr]
  apply List.map_congr_left
  intro i _
  simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?]

section
variable [Who]

/-- **`q` is one of the first `k` nodes** of the chain from `p` whose links (offset `d`, alignment
`al`) the loads of `m` read. -/
def InChain (d al : Nat) (m : Mem) : PPtr → Nat → Ptr → Prop
  | _, 0, _ => False
  | p, k + 1, q => ∃ q', p = .val q' ∧
      (q = q' ∨ ∃ nx, m.load .ptr (.val (q'.add d)) al = .ok (.ptr nx) ∧ InChain d al m nx k q)

/-- The link fields of the first `k` nodes of the chain from `p`. -/
def chainCells (d al : Nat) (m : Mem) (p : PPtr) (k : Nat) : BlockId × Nat → Prop :=
  fun l => ∃ q, InChain d al m p k q ∧ cellsIn (q.add d).blk (q.add d).off.toNat 8 l

/-- The blocks of the first `k` nodes' link fields. -/
def chainBlks (d al : Nat) (m : Mem) (p : PPtr) (k : Nat) : BlockId → Prop :=
  fun b => ∃ q, InChain d al m p k q ∧ (q.add d).blk = b

end

/-- The chain read as an owned list segment, its nodes' fields in `S` and `B`. -/
theorem lsegO_of_ptrChain {N : Mem → Ptr → Prop} {d al : Nat} {m : Mem}
    {S : BlockId × Nat → Prop} {B : BlockId → Prop} :
    ∀ {p : PPtr} {k : Nat}, PtrChain N d al m p k →
      (∀ q, InChain d al m p k q →
        (∀ l, cellsIn (q.add d).blk (q.add d).off.toNat 8 l → S l) ∧ B (q.add d).blk) →
      LSegO (N m) (globOf m) d al (fun l => m.contents[l]?) S B p k
  | _, 0, h, _ => h
  | _, k + 1, ⟨q, hq, hn, nx, hl, hs⟩, hin => by
    subst hq
    have hnp : nx ≠ .poison := by
      cases k with
      | zero => rw [hs]; exact fun h => nomatch h
      | succ k => obtain ⟨q', rfl, -⟩ := hs; exact fun h => nomatch h
    obtain ⟨hacc, -, hpa⟩ := ptrAns_of_load hl hnp
    have hq := hin q ⟨q, rfl, .inl rfl⟩
    refine ⟨q, rfl, hn, ⟨hacc, hq.1, hq.2⟩, ?_⟩
    rw [hpa]
    exact lsegO_of_ptrChain hs fun q' h' => hin q' ⟨q, rfl, .inr ⟨nx, hl, h'⟩⟩

/-- The nodes of a chain: their link fields are readable, in alive blocks. -/
theorem InChain.field {N : Mem → Ptr → Prop} {d al : Nat} {m : Mem} :
    ∀ {p : PPtr} {k : Nat}, PtrChain N d al m p k → ∀ {q : Ptr}, InChain d al m p k q →
      AccessOK (globOf m) (q.add d) 8 al .read ∧
        ∃ kb, m.meta? (q.add d).blk = some kb ∧ kb.live = .alive
  | _, 0, _, _, h => h.elim
  | _, k + 1, ⟨q', hq, hn, nx, hl, hs⟩, q, ⟨q'', hq'', h⟩ => by
    subst hq
    cases hq''
    have hnp : nx ≠ .poison := by
      cases k with
      | zero => rw [hs]; exact fun h => nomatch h
      | succ k => obtain ⟨q', rfl, -⟩ := hs; exact fun h => nomatch h
    rcases h with rfl | ⟨nx', hl', h'⟩
    · obtain ⟨hacc, hal, -⟩ := ptrAns_of_load hl hnp; exact ⟨hacc, hal⟩
    · rw [hl] at hl'; cases hl'
      exact InChain.field hs h'

/-- **Cells a memory holds, owned in full**: cells `S` inside the blocks `B`, which are alive, are
owned with what the memory holds there (`own_part`). -/
theorem own_ownCells {m : Mem} {S : BlockId × Nat → Prop} {B : BlockId → Prop}
    (hS : ∀ l, S l → B l.1 ∧ ∃ k, m.meta? l.1 = some k ∧ l.2 < k.size)
    (hB : ∀ b, B b → ∃ k, m.meta? b = some k ∧ k.live = .alive) :
    own (ownCells S B Perm.full (fun l => m.contents[l]?)) m := by
  classical
  refine own_part S B ⟨fun l hl => ?_, fun l hl => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨-, k, hk, hlt⟩ := hS l hl
    simp only [hl, ite_true, Frag.view, cell?_eq, cellOf, hk, hlt]
    rfl
  · simp only [hl, ite_false]
  · obtain ⟨k, hk, hl⟩ := hB b hb
    simp only [hb, ite_true, Frag.view, info?_eq, infoOf, hk, hl, Option.map_some]
  · simp only [hb, ite_false]

/-- **A list as loads see it, owned** (`PtrChain`, the step for a list reader): its link fields
(`chainCells`), with the records of their blocks (`chainBlks`), owned in full with what the memory
holds there, form an owned list segment of the same nodes. -/
theorem own_lsegO_of_ptrChain {N : Mem → Ptr → Prop} {d al : Nat} {m : Mem} {p : PPtr} {k : Nat}
    (h : PtrChain N d al m p k) :
    own (ownCells (chainCells d al m p k) (chainBlks d al m p k) Perm.full
        (fun l => m.contents[l]?)) m ∧
      LSegO (N m) (globOf m) d al (fun l => m.contents[l]?) (chainCells d al m p k)
        (chainBlks d al m p k) p k := by
  refine ⟨own_ownCells (fun l ⟨q, hq, hc⟩ => ⟨⟨q, hq, hc.1.symm⟩, ?_⟩) (fun b ⟨q, hq, hb⟩ => ?_),
    lsegO_of_ptrChain h fun q hq => ⟨fun l hl => ⟨q, hq, hl⟩, ⟨q, hq, rfl⟩⟩⟩
  · obtain ⟨⟨-, kg, hkg, -, -, hsz, -⟩, kb, hkb, -⟩ := InChain.field h hq
    have hkg' : kg = normLive kb := by
      simp only [globOf, Array.getElem?_map] at hkg
      rw [show m.blocks[(q.add d).blk]? = some kb from hkb] at hkg
      exact (Option.some.inj hkg).symm
    subst hkg'
    obtain ⟨h1, -, h3⟩ := hc
    exact ⟨kb, by rw [h1]; exact hkb, by simp [normLive] at hsz; omega⟩
  · subst hb
    obtain ⟨-, kb, hkb, hl⟩ := InChain.field h hq
    exact ⟨kb, hkb, hl⟩

end

end LLVM2Lean.IR.Own
