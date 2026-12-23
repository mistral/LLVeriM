import FVM.Libraries.Memory.Binding.Bytes.Rule
import FVM.Libraries.Memory.WeakModels.C11Ord
import FVM.Libraries.Concurrency.Model.Check

/-!
# The byte binding when plain accesses do not tear

Which accesses do not tear is the language's (`ModeClass.untorn`), and the byte binding reads it
for its coherence keys and its tearing rules. Here a language makes its plain accesses untorn when
they are aligned to their size and of at most four bytes: its modes are a C11 ordering or plain
(`WMd.ord`), with a mark the language sets on such a plain access (`WMd.notears`, `plainAt`);
blocks are numbered by `Nat`, bytes are `Nat`, and unwritten memory is zero.

* **Keys**: an aligned two-byte plain write takes one coherence key at both bytes, as an atomic one
  does, so two such writes are ordered alike at both bytes; a misaligned one, or an eight-byte one,
  takes one key per byte. Per-byte keys for an aligned two-byte plain write are not admissible
  (`OneKey`).
* **No tearing**: a plain two-byte read that takes its first byte from one plain write and its
  second from another, coherence-after the first at both bytes (`tornG`), tears in coherence
  (`Graph.NoTearC`), so the byte model with no tearing in coherence rejects it; over the atomic
  modes, FVM's default, no tearing leaves plain reads alone and keeps it.
* **At FVM's default** (the instance `Option C11Ord`, which leaves `ModeClass.untorn` alone) the
  untorn modes are the atomic ones by `rfl`, the key is the atomic one, and the byte model with no
  tearing in coherence is the one over the atomic modes, by `rfl`.
* **The obligations hold for every choice**: the binding of a fit index under the race rule is
  lawful as a whole at these modes.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Bytes.Untorn

open FVM.Concurrency FVM.Concurrency.Check

/-- Unwritten memory is zero. -/
instance : ByteInit Nat := ⟨0⟩

/-- Every byte starts zero. -/
instance : ByteInitAt Nat Nat := ⟨fun _ => 0⟩

/-- A mode: plain (`none`) or atomic at a C11 ordering, and whether the language marks the access
untorn though it is plain. -/
structure WMd where
  ord : Option C11Ord
  notears : Bool
  deriving DecidableEq, Repr

/-- The orderings classify as C11's; an access is untorn when it is atomic or marked. -/
instance : ModeClass WMd where
  atomic m := ModeClass.atomic m.ord
  rel m := ModeClass.rel m.ord
  acq m := ModeClass.acq m.ord
  sc m := ModeClass.sc m.ord
  untorn m := ModeClass.atomic m.ord || m.notears

/-- A plain access of `x`: marked untorn when `x` is aligned to its size and of at most four
bytes. -/
def plainAt (x : AccLoc Nat) : WMd := ⟨none, decide (x.size ≤ 4) && x.off % x.size == 0⟩

/-- Two bytes at offset `8` of block `3`. -/
def w2 : AccLoc Nat := { blk := 3, off := 8, size := 2 }

/-- Two bytes at offset `9`: misaligned. -/
def m2 : AccLoc Nat := { blk := 3, off := 9, size := 2 }

/-- Eight bytes at offset `8`. -/
def w8 : AccLoc Nat := { blk := 3, off := 8, size := 8 }

#guard ModeClass.untorn (plainAt w2) && !ModeClass.atomic (plainAt w2)
#guard !ModeClass.untorn (plainAt m2)
#guard !ModeClass.untorn (plainAt w8)
#guard ModeClass.untorn (⟨some .relaxed, false⟩ : WMd)
#guard ModeClass.untorn (⟨plainAt w2, 1, w2, 0⟩ : ByteMode WMd Nat)

/-! ## Keys -/

-- An aligned two-byte plain write keyed `[4, 9]` takes the first key at both bytes.
#guard ((BReq.write (plainAt w2) 1 w2 [5, 6] : BReq WMd Nat Nat Unit).accs [4, 9]).map
  BAcc.akey == [some 4, some 4]
#guard ((BReq.write (plainAt w2) 1 w2 [5, 6] : BReq WMd Nat Nat Unit).accs [4, 9]).map
  (fun a : BAcc WMd Nat Nat => a.wk) == [4, 4]
-- A misaligned one takes a key per byte, and so does an eight-byte one.
#guard ((BReq.write (plainAt m2) 1 m2 [5, 6] : BReq WMd Nat Nat Unit).accs [4, 9]).map
  (fun a : BAcc WMd Nat Nat => a.wk) == [4, 9]
#guard (((BReq.write (plainAt w8) 1 w8 [] : BReq WMd Nat Nat Unit).accs
  [4, 9, 10, 11, 12, 13, 14, 15]).map (fun a : BAcc WMd Nat Nat => a.wk)).take 2 == [4, 9]

/-- **Per-byte keys for an aligned two-byte plain write are not admissible**: its two bytes are
untorn writes with keys `4` and `9`. -/
example : ¬ OneKey ([.write (3, 8) 5 (⟨plainAt w2, 1, w2, 0⟩, none, some 4),
    .write (3, 9) 6 (⟨plainAt w2, 1, w2, 1⟩, none, some 9)] : List (BAcc WMd Nat Nat)) :=
  fun h => absurd (h _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self) 4 9
    (by decide) (by decide)) (by decide)

/-! ## No tearing -/

/-- Byte `i` of a plain access of `w2`, in group `g`. -/
abbrev pm (g i : Nat) : ByteMode WMd Nat := ⟨plainAt w2, g, w2, i⟩

/-- Graphs of byte labels at these modes. -/
abbrev BG := Graph (ByteMode WMd Nat) (ByteLoc Nat) Nat Empty

/-- Thread `0` writes `w2 := [1, 1]` (group `1`), thread `1` writes `w2 := [2, 2]` (group `2`),
coherence-after at both bytes; thread `2` reads `[1, 2]`, its first byte from group `1` and its
second from group `2`, as group `3`. Every access is plain, aligned and of two bytes. -/
abbrev tornG : BG :=
  mkG [[.wr (pm 1 0) (3, 8) 1, .wr (pm 1 1) (3, 9) 1],
      [.wr (pm 2 0) (3, 8) 2, .wr (pm 2 1) (3, 9) 2],
      [.rd (pm 3 0) (3, 8) 1, .rd (pm 3 1) (3, 9) 2]]
    [(⟨2, 0⟩, ⟨0, 0⟩), (⟨2, 1⟩, ⟨1, 1⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

/-- **The plain read tears in coherence**: its first byte reads group `1`'s write, which group
`2`'s write follows in coherence there, and its second byte reads group `2`. -/
theorem tornG_notC : ¬ tornG.NoTearC ByteMode.group ByteMode.idx := fun h =>
  h ⟨2, 0⟩ ⟨2, 1⟩ (3, 2, 0) ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ (by decide) (by decide) (by decide) (by decide)
    (isWB_iff.mp (by decide)) (sameLocB_iff.mp (by decide)) (by decide) (by decide)
    ((coOf_iff _ _).mp (by decide))

/-- **The byte model with no tearing in coherence rejects it.** -/
example (b : BBase WMd Nat Nat Empty) (u : BUpd WMd Nat Nat Empty) :
    ¬ (byteModel (⟨b, u, .ntc⟩ : BIx WMd Nat Nat Empty)).pre tornG :=
  fun h => tornG_notC h.2

/-- No tearing in coherence holds of a graph none of whose events belongs to an access untorn
under `u`, checked on its events. -/
theorem noTearC_of_noAcc {Md : Type} [ModeClass Md]
    {G : Graph (ByteMode Md Nat) (ByteLoc Nat) Nat Empty} {u : ByteMode Md Nat → Bool}
    (h : ∀ e ∈ G.events, G.aacc ByteMode.group ByteMode.idx e u = none) :
    G.NoTearC ByteMode.group ByteMode.idx u := by
  intro r _ a _ _ _ hr
  have hm : r ∈ G.events := by
    simp only [Graph.aacc, Option.bind_eq_some_iff] at hr
    obtain ⟨l, hl, -⟩ := hr
    exact (Graph.mem_events r).mpr (Graph.mem_of_lab hl)
  rw [h r hm] at hr
  cases hr

/-- **Over the atomic modes, FVM's default, the plain read is kept**: it belongs to no untorn
access. -/
example : tornG.NoTearC ByteMode.group ByteMode.idx ModeClass.atomic :=
  noTearC_of_noAcc (by decide)

/-! ## At FVM's default -/

/-- **The untorn modes of `Option C11Ord` are its atomic ones**, as it leaves the default. -/
example : ModeClass.UntornAtomic (Option C11Ord) := fun _ => rfl

/-- **So the key is the atomic one.** -/
example (m : Option C11Ord) (i : Nat) : keyIx m i = if ModeClass.atomic m then 0 else i :=
  keyIx_default (fun _ => rfl) m i

/-- **And the byte model with no tearing in coherence is the former one**, over the atomic
modes. -/
example (b : BBase (Option C11Ord) Nat Nat Empty) (u : BUpd (Option C11Ord) Nat Nat Empty) :
    byteModel (⟨b, u, .ntc⟩ : BIx (Option C11Ord) Nat Nat Empty) =
      (byteCore b u).withNoTearC ByteMode.group ByteMode.idx ModeClass.atomic :=
  rfl

/-- At any mode type that keeps the default, a statement over the language's untorn byte modes is
the one over the atomic byte modes, by rewriting. -/
example {Md : Type} [ModeClass Md] (h : ModeClass.UntornAtomic Md)
    (s : SplitModel (ByteMode Md Nat) (ByteLoc Nat) Nat Empty) :
    s.withNoTearJ ByteMode.group ByteMode.idx =
      s.withNoTearJ ByteMode.group ByteMode.idx ModeClass.atomic := by
  rw [ModeClass.untorn_default (ByteMode.untornAtomic h)]

/-- **At the default, the untorn modes are the atomic ones**, as one equation. -/
example : (ModeClass.untorn : Option C11Ord → Bool) = ModeClass.atomic :=
  ModeClass.untorn_default fun _ => rfl

/-! ## The obligations hold for every choice -/

variable {E O : Type}

/-- **The binding of every fit index under the race rule is lawful as a whole** at these modes. -/
example (obs : E → Option O) (ix : BIx WMd Nat Nat O) (h : ix.Ok) :
    (byteBind ix (.rule RC11.rs20) PoolKinds.default obs).LawfulW :=
  byteBind_lawfulW h _ obs

end FVM.Tests.Memory.Binding.Bytes.Untorn
