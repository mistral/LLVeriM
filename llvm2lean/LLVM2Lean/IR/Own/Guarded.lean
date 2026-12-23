import LLVM2Lean.IR.Own.Arr32
import LLVM2Lean.IR.Own.Store
import LLVM2Lean.IR.Own.StoredBytes
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.Concrete

/-!
# Guarded ownership: an owned array together with its access guards

An access to an owned array needs two things: the bytes (owned, `ownInts`, `IR/Own/Bytes.lean`)
and the access guard of each element (room in the block, a visible block, writable when the access
writes, aligned: `AccessOK`). The guard reads the global part's records (static fields and the
`hidden` flag), which no resource owns. Stated as a separate fact on the state, it is easy to
leave out, and a specification stated without it is false of every real array.

`ownIntsG m₀ w q π acc al xs` bundles the two: the array of `iw` integers `xs` owned at `π`, and
its guards (`IntsOK`: room for the array, the guard of every element for the access `acc` at
alignment `al`) read off a memory `m₀`, a snapshot taken when the array was handed over (the
caller's state, for a call). The guard is part of the resource, so a contract that owns the array
owns its guards, and the frame rule and the call rules carry both. What connects the snapshot to
the current state is one relation, the same for every array: `GuardsKept m₀ s.mem` (every block of
`m₀` is still there with the same static fields and `hidden` flag). Inside a call it comes from the
call's own invariant (`InCallG`: the caller's blocks, unchanged), and a whole call that leaves
`KeptG` keeps it.

The specifications (`ltripleL_loadInt_ownIntsG`, `ltripleL_loadInt32G`, `ltripleL_loadInt8G`,
`ltripleL_storeInt_ownIntsG`, `ltripleL_storeInt32G`) take the guard from the resource and the
relation from the walk's fact `Φ` on the state; they are corollaries of the element-wise
specifications (`ltripleL_loadInt_ownInts`, `ltripleL_storeInt_ownInts`), which need only the
accessed element's guard. They are stated in `llvm_lvcgen`'s normal form of
`Φ s ∧ (ownIntsG m₀ … ∗ F) r` (`ownIntsG_sep`): the walk unfolds `ownIntsG` (`@[lvcgen_unfold]`),
its guard becomes a hypothesis, and a specification's frame is inferred against the unfolded
atoms. The guard's length `L` is a separate argument (`hL : ys.length = L`, a side condition), so
that the guard hypothesis matches whatever form of the length the walk carries. For the same reason
a `getelementptr`'s `Room` comes from that hypothesis (`WriterInvG.room32`, `WriterInvG.room64`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR MemInst

section
variable [Who]

/-- **The guards of an array of `L` `iw` integers at `q`** in the memory `m`: room for the array
(`Room`: no offset past `2⁶³`), and the guard of every element for the access `acc` at alignment
`al` (a visible block, writable for a write, in bounds, aligned). -/
def IntsOK (m : Mem) (w : Nat) (q : Ptr) (al L : Nat) (acc : Mem.Access) : Prop :=
  Room m q (L * (Ty.int w).storeSize) ∧
    ∀ i < L, AccessOK (globOf m) (q.add (i * (Ty.int w).storeSize)) (Ty.int w).storeSize al acc

/-- **A guarded array of `iw` integers**: `xs` owned at `π` from `q` (`ownInts`), with the guards
of every element for the access `acc` at alignment `al`, read off the snapshot `m₀` (`IntsOK`). -/
def ownIntsG (m₀ : Mem) (w : Nat) (q : Ptr) (π : Perm) (acc : Mem.Access) (al : Nat)
    (xs : List (BitVec w)) : LProp :=
  fun r => IntsOK m₀ w q al xs.length acc ∧ ownInts w q π xs r

/-- **A guarded byte string** (`i8` elements, alignment 1). -/
abbrev ownBytesG (m₀ : Mem) (q : Ptr) (π : Perm) (acc : Mem.Access) (xs : List (BitVec 8)) :
    LProp :=
  ownIntsG m₀ 8 q π acc 1 xs

/-- **Guarded stored bytes**: the bytes `bs` stored from `q`, whatever they are, owned at `π`
(`ownArr`), with the guards of every byte for the access `acc`, read off the snapshot `m₀`. -/
def ownArrG (m₀ : Mem) (q : Ptr) (π : Perm) (acc : Mem.Access) (bs : List Byte) : LProp :=
  fun r => IntsOK m₀ 8 q 1 bs.length acc ∧ ownArr q π bs r

/-- **The guards of the snapshot `m₀` hold in `m`**: every block of `m₀` is in `m` with the same
static fields and the same `hidden` flag, which is all an access guard and `Room` read. -/
def GuardsKept (m₀ m : Mem) : Prop :=
  ∀ (b : BlockId) (k : BlockMeta), (globOf m₀).blocks[b]? = some k →
    ∃ k' : BlockMeta, (globOf m).blocks[b]? = some k' ∧ k'.fixed = k.fixed ∧ k'.hidden = k.hidden

end

section
variable {w : Who}

/-- **A fact the precondition gives, as a hypothesis** (a guarded array's guards, read off a fixed
snapshot). -/
theorem ltripleL_pure_of {α : Type} {x : M α}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    {φ : Prop} (hφ : ∀ o s hi r, P o s hi r → φ) (h : φ → LTriple stL x P Q QE D) :
    LTriple stL x P Q QE D :=
  (LTriple.pure_pre h).pre fun o s hi r hp => ⟨hφ o s hi r hp, hp⟩

/-- **A call's entry keeps a pointer's anchors**: the pointer a parameter receives, `q`'s roots
pruned (`Ptr.pruneRoots` drops only `arg` roots) under a new `arg` root, keeps every `mask` root of
`q`, so it passes the guards `q` passes (`AccessOK.retag_kept`, `IntsOK.retag`). -/
theorem _root_.LLVM2Lean.IR.Ptr.masksKept_argRoot (q : Ptr) (acts : List Act) (x i : Nat)
    (k : Keep) :
    q.MasksKept { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } :=
  fun _ _ hm => List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hm, rfl⟩)

/-- That pointer's anchors are `q`'s (the way back, from a callee's pointer to its caller's). -/
theorem _root_.LLVM2Lean.IR.Ptr.masksKept_argRoot_back (q : Ptr) (acts : List Act) (x i : Nat)
    (k : Keep) :
    Ptr.MasksKept { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } q :=
  fun _ _ hm => by
    simp only [Ptr.pruneRoots, List.mem_cons, reduceCtorEq, false_or, List.mem_filter] at hm
    exact hm.1

/-- The anchors of that pointer align its address as `q`'s do (`Ptr.maskAligns` reads no `arg`
root). -/
theorem _root_.LLVM2Lean.IR.Ptr.maskAligns_argRoot (q : Ptr) (acts : List Act) (x i : Nat)
    (k : Keep) (a : Nat) :
    ({ q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } : Ptr).maskAligns a =
      q.maskAligns a := by
  simp only [Ptr.maskAligns, Ptr.pruneRoots, List.any_cons, List.any_filter, Bool.false_or]
  congr 1
  funext r
  cases r <;> simp

/-- **The guards of an array through another pointer to it**: `q'` with `q`'s block and offset,
keeping `q`'s anchors (`Ptr.MasksKept`), has `q`'s guards (`AccessOK.retag_kept`). -/
theorem IntsOK.retag {m : Mem} {w : Nat} {q q' : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) (hb : q'.blk = q.blk) (ho : q'.off = q.off)
    (hm : q.MasksKept q') : IntsOK m w q' al L acc := by
  refine ⟨?_, fun i hi => (h.2 i hi).retag_kept hb ?_ hm⟩
  · have h1 := h.1
    unfold Room at h1 ⊢
    rw [hb, ho]
    exact h1
  · show q'.off + _ = q.off + _
    rw [ho]

/-- **A parameter's pointer has its caller's guards**, both ways (`Ptr.masksKept_argRoot`,
`Ptr.masksKept_argRoot_back`). -/
theorem IntsOK.argRoot_iff {m : Mem} {w : Nat} (q : Ptr) (acts : List Act) (x i : Nat) (k : Keep)
    {al L : Nat} {acc : Mem.Access} :
    IntsOK m w { q.pruneRoots acts with tags := .arg x i k :: (q.pruneRoots acts).tags } al L acc ↔
      IntsOK m w q al L acc :=
  ⟨fun h => h.retag rfl rfl (Ptr.masksKept_argRoot_back q acts x i k),
    fun h => h.retag rfl rfl (Ptr.masksKept_argRoot q acts x i k)⟩

/-- `IntsOK.retag` at alignment 1, which every address meets: any roots (`AccessOK.retag_one`). -/
theorem IntsOK.retag_one {m : Mem} {w : Nat} {q q' : Ptr} {L : Nat} {acc : Mem.Access}
    (h : IntsOK m w q 1 L acc) (hb : q'.blk = q.blk) (ho : q'.off = q.off) :
    IntsOK m w q' 1 L acc := by
  refine ⟨?_, fun i hi => (h.2 i hi).retag_one hb ?_⟩
  · have h1 := h.1
    unfold Room at h1 ⊢
    rw [hb, ho]
    exact h1
  · show q'.off + _ = q.off + _
    rw [ho]

/-! ## The relation -/

theorem GuardsKept.refl (m : Mem) : GuardsKept m m := fun _ k h => ⟨k, h, rfl, rfl⟩

theorem GuardsKept.trans {m₁ m₂ m₃ : Mem} (h₁ : GuardsKept m₁ m₂) (h₂ : GuardsKept m₂ m₃) :
    GuardsKept m₁ m₃ := fun b k h => by
  obtain ⟨k₂, hk₂, hf₂, hh₂⟩ := h₁ b k h
  obtain ⟨k₃, hk₃, hf₃, hh₃⟩ := h₂ b k₂ hk₂
  exact ⟨k₃, hk₃, hf₃.trans hf₂, hh₃.trans hh₂⟩

/-- **Equal blocks give equal global blocks** (a congruence: `globOf` maps a memory's blocks
through `normLive`, so `(globOf m).blocks` is not `m.blocks`): what a relation that keeps the
blocks (`St.KeptR`, `InCallKept`, an entry) gives the guards (`GuardsKept.of_blocks`) and a
reading (`ReadsInts.congr`). -/
theorem globOf_blocks_congr {m m' : Mem} (h : m'.blocks = m.blocks) :
    (globOf m').blocks = (globOf m).blocks := by
  unfold globOf; rw [h]

/-- Equal global blocks keep the guards (`InCallG.blocks`, `KeptG.blocks`). -/
theorem GuardsKept.of_blocks {m₀ m : Mem} (h : (globOf m).blocks = (globOf m₀).blocks) :
    GuardsKept m₀ m := fun _ k hk => ⟨k, by rw [h]; exact hk, rfl, rfl⟩

/-- An access guard of the snapshot holds in `m`. -/
theorem GuardsKept.accessOK {m₀ m : Mem} (hk : GuardsKept m₀ m) {q : Ptr} {n a : Nat}
    {acc : Mem.Access} (h : AccessOK (globOf m₀) q n a acc) : AccessOK (globOf m) q n a acc := by
  obtain ⟨h0, k, hk0, hh, hro, hsz, hal, hoff⟩ := h
  obtain ⟨k', hk', hf, hhid⟩ := hk _ _ hk0
  have hs : k'.size = k.size := congrArg Fixed.size hf
  have ha : k'.align = k.align := congrArg Fixed.align hf
  have hr : k'.readOnly = k.readOnly := by rw [BlockMeta.readOnly_eq, BlockMeta.readOnly_eq, hf]
  refine ⟨h0, k', hk', hhid.trans hh, fun hw => hr.trans (hro hw), ?_, ?_, hoff⟩
  · rw [hs]; exact hsz
  · rw [ha]; exact hal

/-- `Room` in the snapshot holds in `m`. -/
theorem GuardsKept.room {m₀ m : Mem} (hk : GuardsKept m₀ m) {q : Ptr} {d : Nat}
    (h : Room m₀ q d) : Room m q d := by
  obtain ⟨h0, k, hk0, h1, h2⟩ := h
  have hg : (globOf m₀).blocks[q.blk]? = some (normLive k) := by
    simp only [globOf, Array.getElem?_map]
    rw [show m₀.blocks[q.blk]? = some k from hk0]; rfl
  obtain ⟨k', hk', hf, -⟩ := hk _ _ hg
  simp only [globOf, Array.getElem?_map] at hk'
  obtain ⟨k'', hk'', hn⟩ := Option.map_eq_some_iff.mp hk'
  have hs : k''.size = k.size := by
    have := congrArg Fixed.size hf
    rw [← hn] at this
    exact this
  exact ⟨h0, k'', hk'', by rw [hs]; exact h1, h2⟩

/-- An access guard gives the read guard. -/
theorem AccessOK.toRead' {g : Glob} {q : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) : AccessOK g q n a .read := by
  cases acc
  · exact h
  · exact AccessOK.toRead h

/-! ## The guards -/

/-- The guards of the snapshot hold in `m`. -/
theorem IntsOK.kept {m₀ m : Mem} {w : Nat} {q : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : IntsOK m₀ w q al L acc) (hk : GuardsKept m₀ m) : IntsOK m w q al L acc :=
  ⟨hk.room h.1, fun i hi => hk.accessOK (h.2 i hi)⟩

/-- No offset of the array reaches `2⁶³`. -/
theorem IntsOK.lt {m : Mem} {w : Nat} {q : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) : q.off.toNat + L * (Ty.int w).storeSize < 2 ^ 63 := by
  obtain ⟨-, -, -, -, h2⟩ := h.1; exact h2

/-- The write guards of an `i32` array at alignment 4 are `ArrW`. -/
theorem intsOK_iff_arrW {m : Mem} {a : Ptr} {L : Nat} :
    IntsOK m 32 a 4 L .write ↔ ArrW m a L := Iff.rfl

/-- **The guarded array, apart**: its guards beside the owned array, in any frame. -/
theorem ownIntsG_sep {m₀ : Mem} {w : Nat} {q : Ptr} {π : Perm} {acc : Mem.Access} {al : Nat}
    {xs : List (BitVec w)} {F : LProp} {r : MemInst.LRes} :
    (ownIntsG m₀ w q π acc al xs ∗ F) r ↔
      IntsOK m₀ w q al xs.length acc ∧ (ownInts w q π xs ∗ F) r :=
  SepTactic.pure_sep

/-! ## Loads -/

/-- **A load of element `i` of a guarded array of `iw` integers** (any access the guards were
given for): it answers `xs[i]`; the array, the framed `F` and the walk's fact `Φ` on the state,
which keeps the snapshot's guards (`hK`), are kept; no error. -/
theorem ltripleL_loadInt_ownIntsG {m₀ : Mem} {w : Nat} (hw : 0 < w) {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al : Nat} {xs : List (BitVec w)} {i : Nat} (hi : i < xs.length)
    (Φ : St → Prop) (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadInt w (.val (q.add (i * (Ty.int w).storeSize))) al)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ w q al xs.length acc ∧ (ownInts w q π xs ∗ F) r)
      (fun v _ s _ r => v = .int w (.val xs[i]) ∧ Φ s ∧ IntsOK m₀ w q al xs.length acc ∧
        (ownInts w q π xs ∗ F) r)
      QE D := by
  by_cases hnw : q.off.toNat + xs.length * (Ty.int w).storeSize < 2 ^ 64
  · refine (ltripleL_loadInt_ownInts (π := π) (a := al) hw hi hnw
      (fun s => Φ s ∧ IntsOK m₀ w q al xs.length acc)
      (fun s h => AccessOK.toRead' ((h.2.kept (hK s h.1)).2 i hi)) F QE D).conseq
      (fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ⟨⟨hΦ, hok⟩, hr⟩)
      (fun _ _ _ _ _ ⟨hv, ⟨hΦ, hok⟩, hr⟩ => ⟨hv, hΦ, hok, hr⟩)
      (fun _ _ _ _ h => h)
  · refine LTriple.of_false fun _ s _ _ h => hnw ?_
    have := h.2.1.lt
    omega

/-- **The load of the `i32` at byte offset `j` of a guarded array** (`llvm_lvcgen`'s form, a
`getelementptr` result): it answers element `j / 4`; the array, `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadInt32G {m₀ : Mem} {a : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    (Φ : St → Prop) (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (ys : List (BitVec 32)) (j : Nat)
    (F : LRes) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hj : j / 4 < ys.length) (hj4 : j % 4 = 0) (hL : ys.length = L) :
    LTriple stL (loadInt 32 (.val (a.add j)) 4)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L acc ∧ (ownInts 32 a π ys ∗ F) r)
      (fun v _ s _ r => v = .int 32 (.val (ys.getD (j / 4) 0)) ∧ Φ s ∧
        IntsOK m₀ 32 a 4 L acc ∧ (ownInts 32 a π ys ∗ F) r) QE D := by
  subst hL
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 4 := ⟨j / 4, by omega⟩
  have hi4 : i * 4 / 4 = i := by omega
  rw [hi4] at hj ⊢
  refine (ltripleL_loadInt_ownIntsG (w := 32) (π := π) (acc := acc) (al := 4) (by decide) hj Φ hK
    F QE D).conseq (fun _ _ _ _ h => h) (fun v _ _ _ _ ⟨hv, h⟩ => ⟨?_, h⟩) (fun _ _ _ _ h => h)
  rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- **The load of byte `i` of a guarded byte string** (`llvm_lvcgen`'s form, keyed on the byte
offset of a `getelementptr i8` result): it answers the byte; the string, `F` and `Φ` are kept; no
error. -/
theorem ltripleL_loadInt8G {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List (BitVec 8)} (Φ : St → Prop) (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (i : Nat)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < bs.length) (hL : bs.length = L) :
    LTriple stL (loadInt 8 (.val (q.add i)) 1)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 8 q 1 L acc ∧ (ownBytes q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 8 (.val (bs.getD i 0#8)) ∧ Φ s ∧ IntsOK m₀ 8 q 1 L acc ∧
        (ownBytes q π bs ∗ F) r)
      QE D := by
  subst hL
  have h := ltripleL_loadInt_ownIntsG (w := 8) (q := q) (π := π) (acc := acc) (al := 1) (by decide) hi Φ hK
    F QE D
  simp only [show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one] at h
  refine h.post fun v _ _ _ _ ⟨hv, hr⟩ => ⟨?_, hr⟩
  rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]


/-! ## Stores -/

/-- **A store of element `i` of a guarded array of `iw` integers** (full permission, write
guards): the array holds `xs.set i x` after it; the framed `F` and the walk's fact `Φ` on the
state, which keeps the snapshot's guards (`hK`) and which a write keeping the global part keeps
(`hkeep`), are kept; no error. -/
theorem ltripleL_storeInt_ownIntsG {m₀ : Mem} {w : Nat} (hw : 0 < w) {q : Ptr} {al : Nat}
    {xs : List (BitVec w)} {i : Nat} {v : Val} {x : BitVec w} (hi : i < xs.length)
    (hv : v = .int w (.val x)) (Φ : St → Prop) (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store (.int w) (.val (q.add (i * (Ty.int w).storeSize))) v al) :
        M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ w q al xs.length .write ∧ (ownInts w q Perm.full xs ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ w q al xs.length .write ∧
        (ownInts w q Perm.full (xs.set i x) ∗ F) r) QE D := by
  by_cases hnw : q.off.toNat + xs.length * (Ty.int w).storeSize < 2 ^ 64
  · refine (ltripleL_storeInt_ownInts (a := al) hw hi hnw hv
      (fun s => Φ s ∧ IntsOK m₀ w q al xs.length .write)
      (fun s h => (h.2.kept (hK s h.1)).2 i hi) (fun s m h hg => ⟨hkeep s m h.1 hg, h.2⟩)
      F QE D).conseq
      (fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ⟨⟨hΦ, hok⟩, hr⟩)
      (fun _ _ _ _ _ ⟨⟨hΦ, hok⟩, hr⟩ => ⟨hΦ, hok, hr⟩)
      (fun _ _ _ _ h => h)
  · refine LTriple.of_false fun _ s _ _ h => hnw ?_
    have := h.2.1.lt
    omega

/-- **The store of an `i32` at byte offset `j` of a guarded array** (full permission, write
guards; `llvm_lvcgen`'s form): of any operand value `v` that is a defined `i32` (`hv`), the array
then holds `ys.set (j / 4) (i32D v)`; `F` and `Φ` are kept; no error. -/
theorem ltripleL_storeInt32G {m₀ : Mem} {a : Ptr} {L : Nat} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (ys : List (BitVec 32)) (j : Nat) (v : Val) (F : LRes)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event)
    (hj : j / 4 < ys.length) (hj4 : j % 4 = 0) (hL : ys.length = L)
    (hv : v = .int 32 (.val (i32D v))) :
    LTriple stL (memWrite (·.store (.int 32) (.val (a.add j)) v 4) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L .write ∧ (ownInts 32 a Perm.full ys ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 a 4 L .write ∧
        (ownInts 32 a Perm.full (ys.set (j / 4) (i32D v)) ∗ F) r) QE D := by
  subst hL
  obtain ⟨i, rfl⟩ : ∃ i, j = i * 4 := ⟨j / 4, by omega⟩
  have hi4 : i * 4 / 4 = i := by omega
  rw [hi4] at hj ⊢
  exact ltripleL_storeInt_ownIntsG (w := 32) (al := 4) (by decide) hj hv Φ hK hkeep F QE D

/-! ## Splits and joins -/

/-- **Re-anchoring**: the guards of the snapshot `m₀` are the guards of any later snapshot `m`
that keeps them. -/
theorem ownIntsG_kept {m₀ m : Mem} (hk : GuardsKept m₀ m) {w : Nat} {q : Ptr} {π : Perm}
    {acc : Mem.Access} {al : Nat} {xs : List (BitVec w)} (r : MemInst.LRes)
    (h : ownIntsG m₀ w q π acc al xs r) : ownIntsG m w q π acc al xs r :=
  ⟨h.1.kept hk, h.2⟩

/-- Write guards give read guards. -/
theorem IntsOK.toRead {m : Mem} {w : Nat} {q : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) : IntsOK m w q al L .read :=
  ⟨h.1, fun i hi => AccessOK.toRead' (h.2 i hi)⟩

/-- A guarded array for any access is a guarded array for reading. -/
theorem ownIntsG_toRead {m₀ : Mem} {w : Nat} {q : Ptr} {π : Perm} {acc : Mem.Access} {al : Nat}
    {xs : List (BitVec w)} (r : MemInst.LRes) (h : ownIntsG m₀ w q π acc al xs r) :
    ownIntsG m₀ w q π .read al xs r :=
  ⟨h.1.toRead, h.2⟩

/-- **The guards of a prefix** of the array. -/
theorem IntsOK.take {m : Mem} {w : Nat} {q : Ptr} {al L k : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) (hk : k ≤ L) : IntsOK m w q al k acc :=
  ⟨h.1.mono (Nat.mul_le_mul_right _ hk), fun i hi => h.2 i (by omega)⟩

/-- **The guards of a suffix** of the array, from element `k` on. -/
theorem IntsOK.drop {m : Mem} {w : Nat} {q : Ptr} {al L k : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) (hk : k ≤ L) :
    IntsOK m w (q.add (k * (Ty.int w).storeSize)) al (L - k) acc := by
  obtain ⟨⟨h0, b, hb, h1, h2⟩, hA⟩ := h
  have ho : (q.add (k * (Ty.int w).storeSize)).off.toNat = q.off.toNat + k * (Ty.int w).storeSize :=
    Ptr.add_off_toNat q (by
      have := Nat.mul_le_mul_right (Ty.int w).storeSize hk
      omega)
  refine ⟨⟨h0, b, hb, ?_, ?_⟩, fun i hi => ?_⟩
  · rw [ho, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hk]; exact h1
  · rw [ho, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' hk]; exact h2
  · have he : (q.add (k * (Ty.int w).storeSize)).add (i * (Ty.int w).storeSize) =
        q.add ((k + i) * (Ty.int w).storeSize) := by
      rw [Nat.add_mul, Ptr.add_add]
    rw [he]; exact hA (k + i) (by omega)

/-- **The guard of element `i`**, for an access at the array's alignment. -/
theorem IntsOK.elem {m : Mem} {w : Nat} {q : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) {i : Nat} (hi : i < L) :
    AccessOK (globOf m) (q.add (i * (Ty.int w).storeSize)) (Ty.int w).storeSize al acc :=
  h.2 i hi

/-- **Room to element `d`** of the array (the guard of a `getelementptr inbounds` to it). -/
theorem IntsOK.room {m : Mem} {w : Nat} {q : Ptr} {al L : Nat} {acc : Mem.Access}
    (h : IntsOK m w q al L acc) {d : Nat} (hd : d ≤ L * (Ty.int w).storeSize) : Room m q d :=
  h.1.mono hd

/-! ## A writer's invariant over a guarded array -/

/-- **A writer's invariant inside its call**, its arrays guarded: inside the call of `g` from
`s₀` with the caller's blocks kept (`InCallG`), the loads and the stores through `p`, its rooted
first argument, passing the activations (`ArgPassR`). The arrays and their guards are the
resource's (`ownIntsG s₀.mem …`); `WriterInvG.kept` carries their guards to the current state. -/
structure WriterInvG [Who] (g : FnId) (s₀ : St) (p : Ptr) (s : St) : Prop where
  inG : InCallG g s₀ s
  passR : ArgPassR 0 false p s
  passW : ArgPassR 0 true p s

theorem WriterInvG.top {g : FnId} {s₀ : St} {p : Ptr} {s : St} (h : WriterInvG g s₀ p s) :
    TopFrameEmpty s.mem := h.inG.frame

/-- The caller's guards hold inside the call. -/
theorem WriterInvG.kept {g : FnId} {s₀ : St} {p : Ptr} {s : St} (h : WriterInvG g s₀ p s) :
    GuardsKept s₀.mem s.mem := .of_blocks h.inG.blocks

/-- Room to element `i` of a guarded array inside the call (`getelementptr`): its guards, read
off a snapshot `m₀` whose guards the caller's state keeps (`hK₀`). -/
theorem WriterInvG.room {g : FnId} {s₀ : St} {p : Ptr} {s : St} {m₀ : Mem} {w : Nat} {q : Ptr}
    {al L : Nat} {acc : Mem.Access} (h : WriterInvG g s₀ p s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ w q al L acc) {i : BitVec 64} (hi : i.toNat < L) :
    Room s.mem q (i.toNat * (Ty.int w).storeSize) :=
  (hK₀.trans h.kept).room (hA.room (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)))

/-- `WriterInvG.room` for an `i32` array, at the byte offset a `getelementptr` computes. -/
theorem WriterInvG.room32 {g : FnId} {s₀ : St} {p : Ptr} {s : St} {m₀ : Mem} {q : Ptr}
    {al L : Nat} {acc : Mem.Access} (h : WriterInvG g s₀ p s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ 32 q al L acc) {i : BitVec 64} (hi : i.toNat < L) :
    Room s.mem q (i.toNat * 4) :=
  h.room hK₀ hA hi

/-- `WriterInvG.room` for a 64-bit array, at the byte offset a `getelementptr` computes. -/
theorem WriterInvG.room64 {g : FnId} {s₀ : St} {p : Ptr} {s : St} {m₀ : Mem} {q : Ptr}
    {al L : Nat} {acc : Mem.Access} (h : WriterInvG g s₀ p s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ 64 q al L acc) {i : BitVec 64} (hi : i.toNat < L) :
    Room s.mem q (i.toNat * 8) :=
  h.room hK₀ hA hi

/-- The loads through the rooted `p` pass the policy with the state unchanged. -/
theorem WriterInvG.polR {g : FnId} {s₀ : St} {p : Ptr} {s : St} (h : WriterInvG g s₀ p s)
    (j n : Nat) : PolPass (WriterInvG g s₀ p) s (p.add j) n false :=
  polPass_of_passesPtr h n (h.passR.passesPtr rfl rfl)

/-- The stores through the rooted `p` pass the policy with the state unchanged. -/
theorem WriterInvG.polW {g : FnId} {s₀ : St} {p : Ptr} {s : St} (h : WriterInvG g s₀ p s)
    (j n : Nat) : PolPass (WriterInvG g s₀ p) s (p.add j) n true :=
  polPass_of_passesPtr h n (h.passW.passesPtr rfl rfl)

/-- An owned store keeps `WriterInvG`: it keeps the global part. -/
theorem WriterInvG.keep (g : FnId) (s₀ : St) (p : Ptr) :
    ∀ s m, WriterInvG g s₀ p s → glob m = glob (stL.get s) → WriterInvG g s₀ p (stL.set m s) :=
  fun _ _ h hg =>
    have hb := congrArg Glob.blocks hg
    ⟨h.inG.of_glob hg, h.passR.congr rfl (kind_of_globBlocks hb _),
      h.passW.congr rfl (kind_of_globBlocks hb _)⟩

/-- A call that leaves `KeptG` keeps the guards. -/
theorem KeptG.guardsKept {s₀ s : St} (h : KeptG s₀ s) : GuardsKept s₀.mem s.mem :=
  .of_blocks h.blocks

attribute [lvcgen_unfold] ownIntsG


/-! ## Stored bytes -/

/-- **The guards of a byte range give its readable range** (`RangeOK`, the stored-bytes reader's
guard), the range not empty. -/
theorem IntsOK.rangeOK {m : Mem} {q : Ptr} {L : Nat} {acc : Mem.Access}
    (h : IntsOK m 8 q 1 L acc) (hL : 0 < L) : RangeOK (globOf m) q L := by
  obtain ⟨⟨h0, k, hk, h1, h2⟩, hA⟩ := h
  obtain ⟨-, k', hk', hh, -, -, hal, -⟩ := hA 0 hL
  have hg : (globOf m).blocks[q.blk]? = some (normLive k) := by
    simp only [globOf, Array.getElem?_map]
    rw [show m.blocks[q.blk]? = some k from hk]; rfl
  have hk'' : (globOf m).blocks[q.blk]? = some k' := hk'
  have he : normLive k = k' := Option.some.inj (hg.symm.trans hk'')
  have hs : k'.size = k.size := by rw [← he]; rfl
  have h1' : q.off.toNat + L ≤ k.size := by
    simpa [show (Ty.int 8).storeSize = 1 from rfl] using h1
  have h2' : q.off.toNat + L < 2 ^ 63 := by
    simpa [show (Ty.int 8).storeSize = 1 from rfl] using h2
  refine ⟨⟨h0, k', hk'', hh, (fun hw => by cases hw), ?_, ⟨hal.1, .inl (Nat.mod_one _)⟩, .inl (Nat.mod_one _)⟩,
    by omega⟩
  rw [hs]; exact h1'

/-- **A load of byte `i` of guarded stored bytes** read as the string `xs` (`ReadsI8`, a fact on
the state that `Φ` gives; `llvm_lvcgen`'s form, keyed on the byte offset): it answers `xs`'s byte
`i`; the bytes, `F` and `Φ` are kept; no error. In the walk's normal form of
`Φ s ∧ (ownArrG m₀ q π acc bs ∗ F) r`. -/
theorem ltripleL_loadInt8G_ownArr {m₀ : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {L : Nat}
    {bs : List Byte} {xs : List (BitVec 8)} (Φ : St → Prop)
    (hK : ∀ s, Φ s → GuardsKept m₀ s.mem) (hR : ∀ s, Φ s → ReadsI8 (globOf s.mem) q bs xs)
    (i : Nat) (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < xs.length) (hL : bs.length = L) :
    LTriple stL (loadInt 8 (.val (q.add i)) 1)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 8 q 1 L acc ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 8 (.val (xs.getD i 0#8)) ∧ Φ s ∧ IntsOK m₀ 8 q 1 L acc ∧
        (ownArr q π bs ∗ F) r) QE D := by
  subst hL
  refine (ltripleL_loadInt8_ownArr (π := π) (fun s => Φ s ∧ IntsOK m₀ 8 q 1 bs.length acc)
    (fun s h => ⟨?_, hR s h.1⟩) i F QE D hi).conseq
    (fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ⟨⟨hΦ, hok⟩, hr⟩)
    (fun _ _ _ _ _ ⟨hv, ⟨hΦ, hok⟩, hr⟩ => ⟨hv, hΦ, hok, hr⟩) (fun _ _ _ _ h => h)
  have hl := (hR s h.1).1
  rw [← hl]
  exact (h.2.kept (hK s h.1)).rangeOK (by omega)

/-- The bytes of `iw = i8` integers are as many as the integers. -/
theorem length_intBytes8 (xs : List (BitVec 8)) : (intBytes 8 xs).length = xs.length := by
  rw [length_intBytes, show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one]

/-- **The read guards of an `i8` array as loads see it** (`IntArr`, the whole-state readers'
precondition; not empty): room and every byte's read guard. -/
theorem intsOK_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 8)} (h : IntArr m 8 1 1 q xs)
    (hne : 0 < xs.length) : IntsOK m 8 q 1 xs.length .read := by
  obtain ⟨hr, hroom⟩ := rangeOK_of_intArr h hne
  refine ⟨by simpa [show (Ty.int 8).storeSize = 1 from rfl] using hroom, fun i hi => ?_⟩
  simpa [show (Ty.int 8).storeSize = 1 from rfl] using hr.accessOK_byte hi

attribute [lvcgen_unfold] ownArrG

/-! ## Guarded arrays in the bridge and in concrete tests -/

/-- A guarded array owned: its guards, and the array owned. -/
theorem own_ownIntsG_of {m₀ m : Mem} {w : Nat} {q : Ptr} {π : Perm} {acc : Mem.Access} {al : Nat}
    {xs : List (BitVec w)} (hok : IntsOK m₀ w q al xs.length acc) (h : own (ownInts w q π xs) m) :
    own (ownIntsG m₀ w q π acc al xs) m :=
  own_mono (fun _ hr => ⟨hok, hr⟩) h

/-- Stored bytes owned with their guards: the guards, and the bytes owned. -/
theorem own_ownArrG_of {m₀ m : Mem} {q : Ptr} {π : Perm} {acc : Mem.Access} {bs : List Byte}
    (hok : IntsOK m₀ 8 q 1 bs.length acc) (h : own (ownArr q π bs) m) :
    own (ownArrG m₀ q π acc bs) m :=
  own_mono (fun _ hr => ⟨hok, hr⟩) h

/-- **The stored bytes of an `i8` array, owned in full with their read guards**, the guards read
off the same memory (`own_storedBytes_of_intArr`, `intsOK_of_intArr`). -/
theorem own_storedBytesG_of_intArr {m : Mem} {q : Ptr} {xs : List (BitVec 8)}
    (h : IntArr m 8 1 1 q xs) (hne : 0 < xs.length)
    (hf : NoArgFrag (storedBytes m q xs.length)) :
    own (ownArrG m q Perm.full .read (storedBytes m q xs.length)) m := by
  refine own_ownArrG_of ?_ (own_storedBytes_of_intArr h hne hf).1
  have hl : (storedBytes m q xs.length).length = xs.length := by simp [storedBytes]
  rw [hl]
  exact intsOK_of_intArr h hne

end

instance (m : Mem) (w : Nat) (q : Ptr) (al L : Nat) (acc : Mem.Access) :
    Decidable (IntsOK m w q al L acc) :=
  inferInstanceAs (Decidable (Room m q (L * (Ty.int w).storeSize) ∧
    ∀ i < L, AccessOK (globOf m) (q.add (i * (Ty.int w).storeSize)) (Ty.int w).storeSize al acc))

-- a hypothesis first (tried before `Bridge`'s closers, these must not fix a snapshot a
-- hypothesis gives); a snapshot's guards in the memory it was taken of; an `i8` array's stored
-- bytes owned with their read guards, from the array as loads see it (`IntArr`) and a non-empty
-- fact (`using`)
macro_rules | `(tactic| llvm_native_leaf) => `(tactic|
  first
  | assumption
  | exact GuardsKept.refl _
  | exact own_storedBytesG_of_intArr ‹_› ‹_› ‹_›)

-- a hypothesis first (as above); a snapshot's guards in the memory it was taken of; a guarded
-- array a block holds, its guards decided on the concrete memory
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first
  | assumption
  | exact GuardsKept.refl _
  | exact own_ownIntsG_of (by decide +kernel) (own_ownArr_of_holds (by decide +kernel))
  | exact own_ownArrG_of (by decide +kernel) (own_ownArr_of_holds (by decide +kernel)))

end LLVM2Lean.IR.Own
