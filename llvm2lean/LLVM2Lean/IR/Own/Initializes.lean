import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Spec.Call

/-!
# The exit of a function with `initializes` parameters

A pointer parameter with `initializes((lo, hi), …)` gets a shadow in its activation at entry
(`bindRoots`): the ranges, and the bytes a store based on the parameter marked so far, none at
entry. A store through the parameter marks its bytes; at the normal return the bytes of the ranges
left unmarked get an undef value (LangRef "Parameter Attributes", `initializes`; poison here),
`ParamShadow.finalize` through `finalizeInit` in `exitParams`. The exit is not UB, and a range
left unwritten is not either; what a caller later reads there is poison.

* **The marks, as the policy records them** (`polPass_marked`, `IR/Own/Policy.lean`): a store that
  every live activation admits with its marks (`StG.admitsMarkPtr`) passes the policy to the state
  `StG.markWriteAt`, where the shadows of the parameters it is based on marked its bytes and the
  activations that track their writes noted it. The effect check of an access whose verdict
  changes the fact on the state (`Φ` before, `Ψ` after), as a marked store does, is
  `ltripleL_checkInstEffect_polTo` (`IR/Own/Policy.lean`).
* **Inside the call** (`OutInv`): inside the call of `g` from `s₀` with the caller's blocks kept
  (`InCallG`), parameter `i`'s pointer `p` an out-parameter with ranges `R` of which the bytes
  `iv` are marked (`ArgMarked`). A marked store through `p` (or a pointer into its block with its
  roots) adds its bytes (`OutInv.polW`, `OutInv.markWriteAt`). These read only the marks
  (`ArgMark.polW`, `ArgMarked.markWriteAt`, `ArgMarked.finalizeMem`), so that a block entered from
  any state (`OutInvB`, `IR/Own/BlockExit.lean`) takes the same facts.
* **The destination, owned** (`ownOut`, `IR/Own/Bytes.lean`; `own_ownOut`,
  `IR/Own/StoredBytes.lean`): the cells of the out-parameter's bytes whatever they hold (poison, or
  no byte yet), with the block's record alive; a store inside it writes its bytes
  (`ltripleL_store_ownOut`, `ltripleL_store_ownOutAt`), and once every cell is written it is an owned
  array (`ownOut_eq_ownArr`). A writer's original statement over an out-parameter comes from its
  native contract with `Mem.Wf` only (`triple_of_ltripleL_out`, the case of
  `triple_of_ltripleL_writerS` with the destination owned whatever it held), at any start memory
  and any relation at the return (`triple_of_out32_at`, which serves a block lemma as well as a
  call) or at a call (`triple_of_out32`): `IntArrU` gives the destination owned. A store into
  element `j` of an owned `i32` array's cells leaves those of the array with the element replaced
  (`storeCells_updI32`).
* **One check per store** (`ltripleL_checkStore_polTo`, `IR/Own/Policy.lean`): keyed on the store's
  pointer local, so that in a block whose marked stores go through different pointer locals each
  instance applies to its own store only. Two stores through the same local match both instances.
* **A read back of marked bytes** (an out-parameter the function reads after writing it,
  `ArgMarked.polR`): the policy lets a read of bytes the parameter's shadow marked through, unmasked,
  the state unchanged, when the activation reads the parameter as it is (`Act.readsArg`, not
  `writeonly`; `polPass_readsMarked`, from `checkEffect_readsMarked_run`); the load answers the
  value a store left in the destination's cells (`ltripleL_loadInt32_ownOutAt`, `storeCells_at`,
  `loadAns_of_cells`, `IR/Own/Bytes.lean`).
* **The exit** (`ltripleL_finalizeInit_kept`): wherever the return is quiet (`FinalizeQuiet`: no
  byte of a range within the block unmarked, or the block freed), it judges nothing (`checkFinalize`, the poison judged as a store
  through the argument) and writes nothing, so the state is unchanged and any owned memory passes.
  The marks covering every range of the shadow give that (`OutInv.finalizeQuiet`); so do a
  parameter with no shadow and a state with no activation. The walk reaches it through the
  parameters' exit (`Spec.exitParams_nil`, `Spec.exitParams_cons`, whole-state step specifications
  of the literal parameter list). A finalisation that poisons bytes (`ParamShadow.finalize` on
  unmarked bytes of a live block) gets no rule here, so no contract can claim those bytes hold a
  value.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## Inside the call -/

section
variable [Who]

/-- **Inside the call of a function with an `initializes` out-parameter**: inside the call of `g`
from `s₀` with the caller's blocks kept (`InCallG`), and parameter `i`'s pointer `p` an
out-parameter with ranges `R` whose bytes `iv` are marked (`ArgMarked`). -/
structure OutInv (g : FnId) (s₀ : St) (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) (s : St) :
    Prop where
  inG : InCallG g s₀ s
  mark : ArgMarked i p R iv s

end

section
variable {w : Who}

variable {g : FnId} {s₀ : St} {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {s : St}

theorem OutInv.top (h : OutInv g s₀ i p R iv s) : TopFrameEmpty s.mem := h.inG.frame

/-- The caller's guards hold inside the call. -/
theorem OutInv.kept (h : OutInv g s₀ i p R iv s) : GuardsKept s₀.mem s.mem :=
  .of_blocks h.inG.blocks

/-- `StG.markWriteAt` is `StG.markWriteVia` through a local that holds the pointer. -/
theorem markWriteAt_eq_via (s : St) (q : Ptr) (n : Nat) :
    s.markWriteAt q n = s.markWriteVia #[.ptr (.val q)] 0 n := rfl

/-- A marked write changes only the activations. -/
theorem markWriteAt_fields (s : St) (q : Ptr) (n : Nat) :
    (s.markWriteAt q n).mem = s.mem ∧ (s.markWriteAt q n).active = s.active ∧
      (s.markWriteAt q n).tagged = s.tagged ∧ (s.markWriteAt q n).nextAct = s.nextAct := by
  unfold StG.markWriteAt
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### The marks alone

The facts below read only the parameter's marks (`ArgMark`, `ArgMarked`) or the global part's
blocks; `OutInv` here and `OutInvB` (a block entered from any state, `IR/Own/BlockExit.lean`) take
them from their fields. -/

/-- A block exists in a memory whose global part has the blocks of one where it exists. -/
theorem meta_isSome_of_globBlocks {m m' : Mem} (h : (globOf m').blocks = (globOf m).blocks)
    {b : BlockId} (hb : (m.meta? b).isSome = true) : (m'.meta? b).isSome = true := by
  have hk := kind_of_globBlocks h b
  revert hk hb
  cases m.meta? b <;> cases m'.meta? b <;> simp

/-- **A marked store through the out-parameter leaves the activations below the top one**, `q` a
pointer into `p`'s block with `p`'s roots (`ArgMark.markWriteVia_tail`). -/
theorem _root_.LLVM2Lean.IR.ArgMark.markWriteAt_tail (h : ArgMark i p s) {q : Ptr}
    (hq : q.tags = p.tags) (hb : q.blk = p.blk) (n : Nat) :
    (s.markWriteAt q n).acts.tail = s.acts.tail := by
  have hρ : (#[Val.ptr (.val q)] : Env)[0]? = some (.ptr (.val q)) := rfl
  rw [markWriteAt_eq_via]
  exact h.markWriteVia_tail hρ hq hb n

/-- **A marked store through the out-parameter adds its bytes** `[q, q + n)` to `ArgMarked`
(`ArgMarked.markWriteVia`), `q` a pointer into `p`'s block with `p`'s roots, the block existing. -/
theorem _root_.LLVM2Lean.IR.ArgMarked.markWriteAt (h : ArgMarked i p R iv s) (hR : R ≠ [])
    {q : Ptr} (hq : q.tags = p.tags) (hb : q.blk = p.blk)
    (hk : (s.mem.meta? p.blk).isSome = true) (n : Nat) :
    ArgMarked i p R ((q.off.toNat, q.off.toNat + n) :: iv) (s.markWriteAt q n) := by
  have hρ : (#[Val.ptr (.val q)] : Env)[0]? = some (.ptr (.val q)) := rfl
  rw [markWriteAt_eq_via]
  exact h.markWriteVia hR hρ hq hb hk n

/-- **The verdict on a marked store through the out-parameter**: it passes the policy, marking its
bytes (`polPass_marked`), to any fact `Ψ` that the marked state meets. -/
theorem _root_.LLVM2Lean.IR.ArgMark.polW (h : ArgMark i p s) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) {Ψ : St → Prop} (hΨ : Ψ (s.markWriteAt q n)) :
    PolPass Ψ s q n true := by
  have hρ : (#[Val.ptr (.val q)] : Env)[0]? = some (.ptr (.val q)) := rfl
  obtain ⟨hA, q', hq', hadm⟩ := h.effectMarked hρ hq hb
  simp only [hρ, Option.some.injEq, Val.ptr.injEq, PPtr.val.injEq] at hq'
  subst hq'
  exact polPass_marked hA hadm n hΨ

/-- **A read of marked bytes passes the policy**, the state unchanged: off the fast path, a read
of `n` bytes through `q` that every live activation lets through as marked (`StG.readsMarkedPtr`),
its mask empty, is masked nowhere and reads no unmarked `initializes` byte
(`checkEffect_readsMarked_run`, read by `polPass_of_run_nil`). -/
theorem polPass_readsMarked {Φ : St → Prop} {s : St} (hΦ : Φ s) {q : Ptr} {n : Nat}
    (hA : s.accessFree = false) (h : s.readsMarkedPtr q n = true) (hm : s.readMask q n = []) :
    PolPass Φ s q n false := by
  have hc := checkEffect_readsMarked_run hA h Orc.zero
  rw [hm] at hc
  exact polPass_of_run_nil hΦ hc

/-- **The verdict on a read of an out-parameter's marked bytes** (an `initializes` parameter the
function reads back): `q` a pointer into `p`'s block with `p`'s roots, its `n` bytes marked, the top
activation reading the parameter as it is (`Act.readsArg`, not `writeonly`): the read passes the
policy, the state and any fact `Φ` on it unchanged (`ArgMarked.effectRead`,
`ArgMark.readMaskVia_eq_nil`). -/
theorem _root_.LLVM2Lean.IR.ArgMarked.polR (h : ArgMarked i p R iv s)
    (hr : ∀ a ∈ s.acts.head?, a.readsArg i = true) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) {n : Nat} (hc : ∀ j < n, ivMem (q.off.toNat + j) iv = true)
    {Φ : St → Prop} (hΦ : Φ s) : PolPass Φ s q n false := by
  have hρ : (#[Val.ptr (.val q)] : Env)[0]? = some (.ptr (.val q)) := rfl
  obtain ⟨hA, q', hq', hrd⟩ := h.effectRead hρ hq hb hc
  simp only [hρ, Option.some.injEq, Val.ptr.injEq, PPtr.val.injEq] at hq'
  subst hq'
  exact polPass_readsMarked hΦ hA hrd (h.1.readMaskVia_eq_nil hr hρ hq hb n)

/-- **The return writes nothing** when the marks cover every range: each shadow of parameter `i`
in the top activation finalizes nothing (`ArgMarked.finalize`). -/
theorem _root_.LLVM2Lean.IR.ArgMarked.finalizeMem (h : ArgMarked i p R iv s)
    (hR : ∀ r ∈ R, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv = true) :
    finalizeMem i s = s.mem :=
  finalizeMem_of_all fun a ha pr hpr hi => h.finalize hR a ha pr hpr hi _

/-- **The return is quiet** when the marks cover every range (`FinalizeQuiet`): each shadow of
parameter `i` in the top activation leaves no byte unmarked, so the return judges nothing either
(`checkFinalize`). -/
theorem _root_.LLVM2Lean.IR.ArgMarked.finalizeQuiet (h : ArgMarked i p R iv s)
    (hR : ∀ r ∈ R, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv = true) :
    FinalizeQuiet i s := fun a ha pr hpr hi => by
  obtain ⟨-, h2, h3, h4⟩ := h.2 a ha pr hpr hi
  exact (ParamShadow.quiet_of_covered h3.1 (fun r hr => by
    rw [h2] at hr
    exact ⟨(hR r hr).1, fun y h1 h2 => h4 y ((hR r hr).2 y h1 h2)⟩)).quietIn _

/-! ### Inside the call -/

/-- The out-parameter's block exists inside the call when it existed in the caller's state. -/
theorem OutInv.blk_isSome (h : OutInv g s₀ i p R iv s) (hb₀ : (s₀.mem.meta? p.blk).isSome = true) :
    (s.mem.meta? p.blk).isSome = true :=
  meta_isSome_of_globBlocks h.inG.blocks hb₀

/-- **A marked store through the out-parameter adds its bytes** `[q, q + n)` to `OutInv`, `q` a
pointer into `p`'s block with `p`'s roots. -/
theorem OutInv.markWriteAt (h : OutInv g s₀ i p R iv s) (hR : R ≠ [])
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) :
    OutInv g s₀ i p R ((q.off.toNat, q.off.toNat + n) :: iv) (s.markWriteAt q n) := by
  obtain ⟨hm, ha, ht, hn⟩ := markWriteAt_fields s q n
  exact ⟨h.inG.of_acts_tail hm ha ht hn (h.mark.1.markWriteAt_tail hq hb n),
    h.mark.markWriteAt hR hq hb (h.blk_isSome hb₀) n⟩

/-- **The verdict on a store through the out-parameter**: it passes the policy, marking its bytes,
to a state where `OutInv` holds with them added. -/
theorem OutInv.polW (h : OutInv g s₀ i p R iv s) (hR : R ≠ [])
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) :
    PolPass (OutInv g s₀ i p R ((q.off.toNat, q.off.toNat + n) :: iv)) s q n true :=
  h.mark.1.polW hq hb n (h.markWriteAt hR hb₀ hq hb n)

/-- **An owned store keeps `OutInv`**: it keeps the global part (the blocks' records, so the
kind of `p`'s block), the activations and the root flag. -/
theorem OutInv.keep (g : FnId) (s₀ : St) (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) :
    ∀ s m, OutInv g s₀ i p R iv s → glob m = glob (stL.get s) →
      OutInv g s₀ i p R iv (stL.set m s) :=
  fun _ _ h hg =>
    ⟨h.inG.of_glob hg, h.mark.congr rfl rfl (kind_of_globBlocks (congrArg Glob.blocks hg) _)⟩

/-- **The return writes nothing** when the marks cover every range: each shadow of parameter `i`
in the top activation finalizes nothing (`ArgMarked.finalize`). -/
theorem OutInv.finalizeMem (h : OutInv g s₀ i p R iv s)
    (hR : ∀ r ∈ R, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv = true) :
    finalizeMem i s = s.mem :=
  h.mark.finalizeMem hR

/-- **The return is quiet** when the marks cover every range (`ArgMarked.finalizeQuiet`). -/
theorem OutInv.finalizeQuiet (h : OutInv g s₀ i p R iv s)
    (hR : ∀ r ∈ R, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv = true) :
    FinalizeQuiet i s :=
  h.mark.finalizeQuiet hR

end

/-! ## The destination, owned -/

section
variable [Who]

/-- **A guarded destination of `L` `iw` integers**: its cells owned whatever they hold
(`ownOut`), with the write guards of its elements at alignment `al`, read off the snapshot `m₀`
(`IntsOK`). -/
def ownOutG (m₀ : Mem) (w : Nat) (q : Ptr) (al L : Nat) (f : BlockId × Nat → Option Byte) :
    LProp :=
  fun r => IntsOK m₀ w q al L .write ∧ ownOut q (L * (Ty.int w).storeSize) f r

end

attribute [lvcgen_unfold] ownOutG

section
variable {w : Who}

/-- **A store that fills an owned destination**: from a fact `Φ` on the state that gives the
write guard and that a write keeping the global part keeps, the destination's `t.storeSize`
cells (whatever they hold) and any framed `F`, a store of `v : t` at `q` leaves them holding the
store's bytes (`ownArr`); `Φ` and `F` are kept; no error. -/
theorem ltripleL_store_ownOut {q : Ptr} {f : BlockId × Nat → Option Byte} {t : Ty} {a : Nat}
    {v : Val} (ht : t.storable = true) (hv : t.admits v = true) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) q t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (memWrite (·.store t (.val q) v a) : M Unit)
      (fun _ s _ r => Φ s ∧ (ownOut q t.storeSize f ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ (ownArr q Perm.full (encode t v) ∗ F) r) QE D := by
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (store_localG_sub t q v a ht hv (cellsIn q.blk q.off.toNat t.storeSize) (fun _ h => h)
      Perm.full f)
    (fun _ s _ => Φ s) (fun _ _ s _ => Φ s) (fun _ s _ h => hG s h)
    (fun _ _ s _ m' h hg => hkeep s m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro _ o s hi res ⟨a, b, hj, ha, hg, hb⟩
    refine ⟨hg, b, a, hj.comm, ?_, ha⟩
    unfold ownArr; rw [length_encode]
    refine blockPt_congr hb fun l hl => ?_
    simp only [arrCells, ite_eq_left hl]
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- **The store of an `i32` that fills a guarded destination of one element** (`llvm_lvcgen`'s
form): of any operand value `v` that is a defined `i32` (`hv`), the destination then holds it as an
owned array; the guards, `F` and `Φ` (which keeps the snapshot's guards, `hK`) are kept; no
error. The element count `L` and the cell count `n` are side conditions, so that the spec matches
whatever form of them the walk carries. -/
theorem ltripleL_storeInt32_ownOutG {m₀ : Mem} {q : Ptr} {L n : Nat}
    {f : BlockId × Nat → Option Byte} (Φ : St → Prop) (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (v : Val) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) (hL : L = 1) (hn : n = L * (Ty.int 32).storeSize)
    (hv : v = .int 32 (.val (i32D v))) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) v 4) : M Unit)
      (fun _ s _ r => Φ s ∧ IntsOK m₀ 32 q 4 L .write ∧ (ownOut q n f ∗ F) r)
      (fun _ _ s _ r => Φ s ∧ IntsOK m₀ 32 q 4 L .write ∧
        (ownInts 32 q Perm.full [i32D v] ∗ F) r) QE D := by
  subst hL hn
  have hb : intBytes 32 [i32D v] = encode (.int 32) v := by
    rw [hv]; simp [intBytes]
  have h := ltripleL_store_ownOut (q := q) (f := f) (t := .int 32) (a := 4) (v := v) rfl
    (by rw [hv]; rfl) (fun s => Φ s ∧ IntsOK m₀ 32 q 4 1 .write)
    (fun s h => by
      have := (h.2.kept (hK s h.1)).2 0 (by decide)
      rwa [Nat.zero_mul, Ptr.add_zero] at this)
    (fun s m h hg => ⟨hkeep s m h.1 hg, h.2⟩) F QE D
  rw [← hb] at h
  exact h.conseq (fun _ _ _ _ ⟨hΦ, hok, hr⟩ => ⟨⟨hΦ, hok⟩, by simpa using hr⟩)
    (fun _ _ _ _ _ ⟨⟨hΦ, hok⟩, hr⟩ => ⟨hΦ, hok, hr⟩) (fun _ _ _ _ h => h)

/-- The cells after a store of `v : t` at `r`: its bytes on the cells it writes, `f` elsewhere. -/
def storeCells (r : Ptr) (t : Ty) (v : Val) (f : BlockId × Nat → Option Byte) :
    BlockId × Nat → Option Byte :=
  fun l => if cellsIn r.blk r.off.toNat t.storeSize l then (encode t v)[l.2 - r.off.toNat]? else f l

/-- **A store inside a guarded destination** (`llvm_lvcgen`'s form, one instance per stored
pointer `r`): the store of `v : t` at `r`, whose cells lie in the destination's `[q, q + n)`, leaves
them holding its bytes (`storeCells`), the other cells as they were; the fact `Φ` on the state,
which with the destination's guards gives the store's guard (`hG`) and which a write keeping the
global part keeps, the guards and the framed `F` are kept; no error. -/
theorem ltripleL_store_ownOutAt {m₀ : Mem} {w : Nat} {q r : Ptr} {al L n : Nat}
    {f : BlockId × Nat → Option Byte} {t : Ty} {a : Nat} {v : Val} (ht : t.storable = true)
    (Φ : St → Prop)
    (hG : ∀ s, Φ s → IntsOK m₀ w q al L .write → AccessOK (glob (stL.get s)) r t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : LProp)
    (QE : OwnQE) (D : DivPost Event) (hv : t.admits v = true) (hr : r.blk = q.blk)
    (hin : q.off.toNat ≤ r.off.toNat ∧ r.off.toNat + t.storeSize ≤ q.off.toNat + n) :
    LTriple stL (memWrite (·.store t (.val r) v a) : M Unit)
      (fun _ s _ res => Φ s ∧ IntsOK m₀ w q al L .write ∧ (ownOut q n f ∗ F) res)
      (fun _ _ s _ res => Φ s ∧ IntsOK m₀ w q al L .write ∧
        (ownOut q n (storeCells r t v f) ∗ F) res) QE D := by
  rw [memWrite_store_eq]
  refine ((LTriple.memOp (QE := fun _ _ _ _ => False)
    (store_localG_sub t r v a ht hv (cellsIn r.blk q.off.toNat n)
      (fun l ⟨h1, h2, h3⟩ => ⟨h1, by omega, by omega⟩) Perm.full f)
    (fun _ s _ => Φ s ∧ IntsOK m₀ w q al L .write) (fun _ _ s _ => Φ s ∧ IntsOK m₀ w q al L .write)
    (fun _ s _ h => hG s h.1 h.2)
    (fun _ _ s _ m' h hg => ⟨hkeep s m' h.1 hg, h.2⟩) (fun _ he => he.elim)).frame F).conseq
    ?_ ?_ ?_
  · rintro o s hi res ⟨hg, hok, a, b, hj, ha, hb⟩
    refine ⟨b, a, hj.comm, hb, ⟨hg, hok⟩, ?_⟩
    unfold ownOut at ha; rw [← hr] at ha; exact ha
  · rintro _ o s hi res ⟨a, b, hj, ha, ⟨hg, hok⟩, hb⟩
    refine ⟨hg, hok, b, a, hj.comm, ?_, ha⟩
    unfold ownOut storeCells; rw [← hr]; exact hb
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

/-- The cells a store wrote hold its bytes. -/
theorem storeCells_at (r : Ptr) (t : Ty) (v : Val) (f : BlockId × Nat → Option Byte) {i : Nat}
    (hi : i < t.storeSize) : storeCells r t v f (r.blk, r.off.toNat + i) = (encode t v)[i]? := by
  have hc : cellsIn r.blk r.off.toNat t.storeSize (r.blk, r.off.toNat + i) :=
    ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
  unfold storeCells
  rw [ite_eq_left hc, Nat.add_sub_cancel_left]

/-- **A load inside a guarded destination, of cells that hold a store's bytes**
(`llvm_lvcgen`'s form, one instance per loaded pointer `r`): an `i32` load at `r`, whose cells lie
in the destination's `[q, q + n)` and hold the encoding of `x` (a store inside the destination wrote
them, `storeCells_at`), answers `x`; the destination, its guards, the fact `Φ` on the state, which
with the guards gives the load's guard (`hG`), and the framed `F` are kept; no error. -/
theorem ltripleL_loadInt32_ownOutAt {m₀ : Mem} {w : Nat} {q r : Ptr} {al L n : Nat}
    {f : BlockId × Nat → Option Byte} {x : BitVec 32} (Φ : St → Prop)
    (hG : ∀ s, Φ s → IntsOK m₀ w q al L .write → AccessOK (globOf s.mem) r 4 4 .read)
    (F : LProp) (QE : OwnQE) (D : DivPost Event) (hr : r.blk = q.blk)
    (hin : q.off.toNat ≤ r.off.toNat ∧ r.off.toNat + 4 ≤ q.off.toNat + n)
    (hf : ∀ i < 4, f (r.blk, r.off.toNat + i) = (encode (.int 32) (.int 32 (.val x)))[i]?) :
    LTriple stL (loadInt 32 (.val r) 4)
      (fun _ s _ res => Φ s ∧ IntsOK m₀ w q al L .write ∧ (ownOut q n f ∗ F) res)
      (fun v _ s _ res => v = .int 32 (.val x) ∧ Φ s ∧ IntsOK m₀ w q al L .write ∧
        (ownOut q n f ∗ F) res) QE D := by
  have hown : ownOut q n f = blockPt (cellsIn r.blk q.off.toNat n) Perm.full f r.blk Perm.full
      .alive := by
    unfold ownOut; rw [hr]
  have hans : ∀ g, loadAns g (.int 32) r f .alive = .int 32 (.val x) := fun g =>
    loadAns_of_cells g (by decide) (by simp [Ty.admits]) hf
  have hL := LTriple.memOpF (L := stL) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (load_localG_sub (.int 32) r 4 (by decide) (cellsIn r.blk q.off.toNat n)
      (fun l ⟨h1, h2, h3⟩ => ⟨h1, by omega, by simp only [Ty.storeSize_int] at h3; omega⟩)
      Perm.full Perm.full f .alive (by decide))
    (φ := fun g => AccessOK g r (Ty.int 32).storeSize 4 .read ∧ LoadOK g (.int 32) r f .alive)
    (ψ := fun v g => v = loadAns g (.int 32) r f .alive)
    (F := fun _ _ _ => True) (fun _ _ _ _ h => h) (fun _ h => h)
    (fun v g g' _ hg' => by rw [hg'.1]; exact hg'.2) (fun _ h => h.elim)
  refine ltripleL_loadInt_own (fun _ s _ _ hown =>
    intReadOK_of_cellsAt (q := q) (n := n) (π := Perm.full) (f := f)
      (own_weaken (own_mono (fun _ (hr : Φ s ∧ IntsOK m₀ w q al L .write ∧ (ownOut q n f ∗ F) _) =>
        hr.2.2) (own_weaken (by rwa [MProp.sep_comm] at hown)))) hr hin
      fun i hi b hb => barredByte_of_argFrag _ (argFragByte_of_frag (by
        rw [hf i hi] at hb
        exact intBytes_noFrag 32 [x] b (by simpa [intBytes] using List.mem_of_getElem? hb)))) ?_
  show LTriple stL (memRead (·.loadU (.int 32) (.val r) 4) : M Val) _ _ _ _
  rw [memRead_load_generic]
  refine ((hL.frame F).andTriple (Φ := fun _ s _ => Φ s ∧ IntsOK m₀ w q al L .write)
    (Ψ := fun _ _ s _ => Φ s ∧ IntsOK m₀ w q al L .write) (D' := D) ?_).conseq ?_ ?_
    (fun _ _ _ _ h => ?_)
  · rw [← memRead_load_generic]; exact triple_memRead_keep _ _ D
  · rintro o s hi res ⟨hΦ, hok, hres⟩
    refine ⟨?_, hΦ, hok⟩
    rw [hown, sep_comm] at hres
    exact SepTactic.sep_pure.mpr ⟨⟨⟨hG s hΦ hok, LoadOK.of_int_val (hans _)⟩, trivial⟩, hres⟩
  · rintro v o s hi res ⟨hres, hΦ, hok⟩
    obtain ⟨⟨hv, -⟩, hres⟩ := SepTactic.sep_pure.mp hres
    refine ⟨?_, hΦ, hok, by rw [hown, sep_comm]; exact hres⟩
    rw [hv]
    exact hans _
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- **A store of an `i32` into element `j` of an owned array's cells**: on the array's cells, the
cells after the store at `r` (element `j`'s pointer) are those of the array with the element
replaced (`updI32`), when the cells `g` before it are the array's. -/
theorem storeCells_updI32 {a r : Ptr} {bs : List Byte} {j : Nat} (x : BitVec 32)
    (hj : j * 4 + 4 ≤ bs.length) (hb : r.blk = a.blk) (ho : r.off.toNat = a.off.toNat + j * 4)
    {g : BlockId × Nat → Option Byte} {l : BlockId × Nat}
    (hl : cellsIn a.blk a.off.toNat bs.length l) (hg : g l = arrCells a bs l) :
    storeCells r (.int 32) (.int 32 (.val x)) g l = arrCells a (updI32 bs j x) l := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨h1, h2, h3⟩ := hl
  simp only at h1 h2 h3
  subst h1
  have hs : (Ty.int 32).storeSize = 4 := rfl
  unfold storeCells
  split
  · rename_i hc
    obtain ⟨-, hc2, hc3⟩ := hc
    simp only [ho, hs] at hc2 hc3
    simp only [arrCells, ho]
    rw [show l2 - a.off.toNat = j * 4 + (l2 - (a.off.toNat + j * 4)) by omega,
      getElem?_updI32_self hj x (by omega)]
  · rename_i hc
    rw [hg]
    simp only [arrCells]
    refine (getElem?_updI32_of_ne hj x ?_).symm
    rcases Nat.lt_or_ge (l2 - a.off.toNat) (j * 4) with h' | h'
    · exact Or.inl h'
    · refine Or.inr (Nat.le_of_not_lt fun h'' => hc ⟨hb.symm, ?_, ?_⟩)
      · simp only [ho]; omega
      · simp only [ho, hs]; omega

/-- **A destination every cell of which was stored is an owned array**: `ownOut q bs.length f` is
`ownArr q Perm.full bs` when `f` holds `bs` on the destination's cells. -/
theorem ownOut_eq_ownArr {q : Ptr} {bs : List Byte} {f : BlockId × Nat → Option Byte}
    (hf : ∀ l, cellsIn q.blk q.off.toNat bs.length l → f l = arrCells q bs l) :
    ownOut q bs.length f = ownArr q Perm.full bs := by
  funext r
  apply propext
  constructor
  · intro h; exact blockPt_congr h hf
  · intro h; exact blockPt_congr h fun l hl => (hf l hl).symm

/-- **The destination of an `iw` array whatever it holds, owned with its write guards**, from
the array as a writer's precondition states it (`IntArrU`: room and every slot's write check):
the cells with what the memory stores there, and the guards read off the same memory. -/
theorem own_ownOutG_of_intArrU {m : Mem} {wd al : Nat} {q : Ptr} {L : Nat}
    (h : IntArrU m wd (Ty.int wd).storeSize al q L) (hL : 0 < L) :
    own (ownOutG m wd q al L fun l => m.contents[l]?) m := by
  obtain ⟨⟨hr0, k, hk, h1, h2⟩, hc⟩ := h
  obtain ⟨k', hck⟩ := hc 0 hL
  obtain ⟨-, hk', -, -, hw, -⟩ := Mem.check_eq_ok_iff.mp hck
  simp only [Nat.zero_mul, Ptr.add_zero, hk, Option.some.injEq] at hk'
  subst hk'
  refine own_mono (fun _ hr => ⟨⟨⟨hr0, k, hk, h1, h2⟩, fun i hi => ?_⟩, hr⟩)
    (own_ownOut hk (hw rfl).1 h1)
  obtain ⟨k₁, hc₁⟩ := hc i hi
  exact AccessOK.of_check_acc hc₁

end

/-! ## A writer's contract over an out-parameter -/

section
variable {w : Who}

/-- **A writer's native contract over an out-parameter read as a whole-state triple**
(`triple_of_ltripleL_writerS`, `IR/Own/Bridge.lean`, with the destination owned whatever it held
and nothing given back): its precondition pure facts `A` and the destination's `n` cells at `q`
owned (`ownOut`); its postcondition pure facts `B` and an array of bytes at `q`, everything else
framed. Each start state of `Φ` gives `Mem.Wf`, `A` and the owned destination; at the return, `B`
gives the global records kept, and then `Ψ` follows from the end memory's `Mem.Wf`, the array
owned, and the start memory written only in `[q, q + n)` (`Mem.WritesOnly`). -/
theorem triple_of_ltripleL_out {α : Type} {x : M α} {A : SemM.Assn St Event}
    {B : α → SemM.Assn St Event} {q : Ptr} {n : Nat} {f : BlockId × Nat → Option Byte}
    {bs' : List Byte} {D : DivPost Event}
    (h : LTriple stL x (fun o s hi r => A o s hi ∧ ownOut q n f r)
      (fun v o s hi r => B v o s hi ∧ ownArr q Perm.full bs' r) (fun _ _ _ _ => False) D)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hP : ∀ o s hi, Φ o s hi → s.mem.Wf ∧ A o s hi ∧ own (ownOut q n f) s.mem)
    (hQ : ∀ o s hi, Φ o s hi → ∀ v o' s' hi', B v o' s' hi' →
      (globOf s'.mem).blocks = (globOf s.mem).blocks ∧
      (s'.mem.Wf → own (ownArr q Perm.full bs') s'.mem →
        Mem.WritesOnly [(q.blk, q.off.toNat, n)] s.mem s'.mem → Ψ v o' s' hi')) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_ltripleL_writerS (d := q) (n := n) (P := ownOut q n f) (S := MProp.emp)
    (R := ownArr q Perm.full bs')
    (h.conseq (fun _ _ _ _ ⟨hA, hr⟩ => ⟨hA, by rwa [MProp.sep_emp] at hr⟩)
      (fun _ _ _ _ _ ⟨hB, hr⟩ => ⟨hB, by rwa [MProp.sep_emp]⟩) (fun _ _ _ _ h => h))
    (fun _ h => ⟨Perm.full, f, h⟩) (fun _ _ h h' => h.trans h'.symm)
    (fun _ h => ⟨Perm.full, h.2.2.1⟩)
    (fun o s hi hΦ => by rw [MProp.sep_emp]; exact hP o s hi hΦ) hQ

/-- **A writer's original statement over an `i32` out-parameter, from its native contract, at any
start memory** (the snapshot `m₀` any start memory, the return's fact `B` any relation, the global
part's blocks kept; a call is `triple_of_out32`, a block lemma reads it at the block's start
memory): the native contract owns the destination of `L` `i32`s at `a` whatever it holds, with its
write guards read off `m₀` (`ownOutG m₀`), and gives it back holding `ys` (`ownIntsG`). Read as a
whole-state triple: from each start state of `Φ`, whose memory is `m₀` and which gives `P`, the
destination writable whatever it holds (`IntArrU`, not empty) and `Mem.Wf`, the result and the end
state meet `B`, the memory is written only in the destination (`Mem.WritesOnly`), and the
destination holds `ys` (`IntArrW`); these give `Ψ`. -/
theorem triple_of_out32_at {α : Type} {x : M α} {P : St → Prop} {B : α → St → Prop} {a : Ptr}
    {L : Nat} {ys : List (BitVec 32)} {D : DivPost Event} (m₀ : Mem)
    (h : ∀ f, LTriple stL x (fun _ s _ r => P s ∧ ownOutG m₀ 32 a 4 L f r)
      (fun v _ s _ r => (B v s ∧ (globOf s.mem).blocks = (globOf m₀).blocks) ∧
        ownIntsG m₀ 32 a Perm.full .write 4 ys r)
      (fun _ _ _ _ => False) D)
    (hL : 0 < L)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s.mem = m₀ ∧ P s ∧ IntArrU s.mem 32 4 4 a L ∧ s.mem.Wf) ∧
      ∀ v o s hi, B v s → Mem.WritesOnly [(a.blk, a.off.toNat, L * 4)] m₀ s.mem →
        IntArrW s.mem 32 4 4 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) := by
  refine triple_of_ltripleL_out (q := a) (n := L * 4) (f := fun l => m₀.contents[l]?)
    (bs' := intBytes 32 ys)
    (A := fun _ s _ => (s.mem = m₀ ∧ P s) ∧ IntsOK m₀ 32 a 4 L .write)
    (B := fun v _ s _ => (B v s ∧ (globOf s.mem).blocks = (globOf m₀).blocks) ∧
      IntsOK m₀ 32 a 4 ys.length .write)
    ((h fun l => m₀.contents[l]?).conseq (fun _ _ _ _ ⟨⟨⟨_, hp⟩, hok⟩, hr⟩ => ⟨hp, hok, hr⟩)
      (fun _ _ _ _ _ ⟨hB, hok, hr⟩ => ⟨⟨hB, hok⟩, hr⟩) (fun _ _ _ _ h => h)) ?_ ?_
  · intro o s hi hΦ
    obtain ⟨hm, hp, hU, hwf⟩ := hPQ.1 o s hi hΦ
    subst hm
    have ho := own_ownOutG_of_intArrU (wd := 32) (al := 4) hU hL
    exact ⟨hwf, ⟨⟨rfl, hp⟩, (own_elim ho fun _ h => h.1)⟩, own_mono (fun _ h => h.2) ho⟩
  · intro o s hi hΦ v o' s' hi' ⟨⟨hv, hb⟩, hok⟩
    obtain ⟨hm, -⟩ := hPQ.1 o s hi hΦ
    subst hm
    refine ⟨hb, fun hw' ho hwo => hPQ.2 v o' s' hi' hv hwo ?_⟩
    exact intArrW_of_own (wd := 32) (by decide) hw' ho (hok.kept (.of_blocks hb))
      (readsInts_intBytes (by decide) _ _ _ (by have := hok.lt; omega))

/-- **A writer's original statement over an `i32` out-parameter, from its native contract, at a
call** (`triple_of_out32_at` at the caller's memory, `B` the result `v₀` and `KeptG s₀`): the native
contract, at a caller state `s₀`, from its pure facts `P` owns the destination of `L` `i32`s at `a`
whatever it holds, with its write guards read off `s₀`'s memory (`ownOutG s₀.mem`), and gives it
back holding `ys` (`ownIntsG`), the caller its stack and records (`KeptG s₀`). Read as a
whole-state triple: from each start state of `Φ`, which is `s₀` and gives `P`, the destination
writable whatever it holds (`IntArrU`, not empty) and `Mem.Wf`, the call returns `v₀`, writes
nothing outside the destination (`St.WritesOnlyR`), and the destination holds `ys` (`IntArrW`);
these give `Ψ`. Nothing but `Mem.Wf` is asked beyond the original's precondition: the contract
owns the cells whatever they hold. -/
theorem triple_of_out32 {α : Type} {x : M α} {P : St → Prop} {a : Ptr} {L : Nat}
    {ys : List (BitVec 32)} {v₀ : α} {D : DivPost Event} (s₀ : St)
    (h : ∀ f, LTriple stL x (fun _ s _ r => P s ∧ ownOutG s₀.mem 32 a 4 L f r)
      (fun v _ s _ r => (v = v₀ ∧ KeptG s₀ s) ∧ ownIntsG s₀.mem 32 a Perm.full .write 4 ys r)
      (fun _ _ _ _ => False) D)
    (hL : 0 < L)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s = s₀ ∧ P s ∧ IntArrU s.mem 32 4 4 a L ∧ s.mem.Wf) ∧
      ∀ v o s hi, v = v₀ → St.WritesOnlyR [(a.blk, a.off.toNat, L * 4)] s₀ s →
        IntArrW s.mem 32 4 4 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) :=
  triple_of_out32_at (B := fun v s => v = v₀ ∧ KeptG s₀ s) s₀.mem
    (fun f => (h f).conseq (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ ⟨hB, hr⟩ => ⟨⟨hB, hB.2.blocks⟩, hr⟩) (fun _ _ _ _ h => h)) hL
    ⟨fun o s hi hΦ => by
        obtain ⟨rfl, hp, hU, hwf⟩ := hPQ.1 o s hi hΦ
        exact ⟨rfl, hp, hU, hwf⟩,
      fun v o s hi ⟨hv, hk⟩ hwo hW => hPQ.2 v o s hi hv ⟨hwo, hk.toStackKept⟩ hW⟩

end

/-! ## The exit -/

section
variable {w : Who}

/-- **`initializes` at a normal return that writes nothing** (`llvm_lvcgen`'s form, passed in
`specs […]`): from a fact `Φ` on the state under which the return is quiet (`FinalizeQuiet`: the
marks covering the ranges, `OutInv.finalizeQuiet`; a freed block, `ParamShadow.QuietIn.of_freed`; no
shadow, no activation), it judges nothing
(`checkFinalize`) and the finalisation is the identity: the state is unchanged, `Φ` and any owned
frame pass; never UB. -/
theorem ltripleL_finalizeInit_kept (i : Nat) {x : Option Val} (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → FinalizeQuiet i s) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (finalizeInit i x : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => Φ s ∧ F r) QE D := by
  have hfix : ∀ s, Φ s → s.setMem (finalizeMem i s) = s := fun s h => by
    rw [(hΦ s h).finalizeMem]; exact stL.set_get s
  refine (ltripleL_of_eq (L := stL) (EΦ := fun _ _ _ => False) (D := D)
    (Φ := fun _ s _ => Φ s) (Ψ := fun _ _ s _ => Φ s)
    ⟨fun o s h hs => (Spec.finalizeInit i x (fun _ _ s _ => Φ s) (fun _ _ _ => False, D)).le_wp
      o s h ⟨hΦ s hs, by show Φ (s.setMem (finalizeMem i s)); rw [hfix s hs]; exact hs⟩⟩
    (fun m₀ => ⟨fun o s h ⟨hs, hm⟩ =>
      (Spec.finalizeInit i x (fun _ _ s _ => stL.get s = m₀) (fun _ s _ => stL.get s = m₀,
        fun _ => True)).le_wp o s h
        ⟨hΦ s hs, by show stL.get (s.setMem (finalizeMem i s)) = m₀; rw [hfix s hs]; exact hm⟩⟩)
    F).conseq
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1.elim)

/-- **The parameters' exit, none left** (`exitParams` on the empty list): nothing. -/
@[lspec_pres] theorem Spec.exitParams_nil (fin unwind : Bool) (arg : Nat → Option Val) (i : Nat)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (exitParams fin unwind arg [] i : M Unit) (Q ()) Q E :=
  ⟨fun o s h hq => by simp only [exitParams]; rw [M.wp_pure]; exact hq⟩

/-- **The parameters' exit, one more** (`exitParams` on a literal parameter list): the parameter's
`dead_on_*` memory poisoned, then, at a return, its `initializes` shadow finalized, then the rest.
The tests are on the attribute record's fields, which the walk decides on a literal record. -/
@[lspec_pres] theorem Spec.exitParams_cons (fin unwind : Bool) (arg : Nat → Option Val)
    (a : ParamAttrs) (as : List ParamAttrs) (i : Nat) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (exitParams fin unwind arg (a :: as) i : M Unit)
      (wp ((if a.deadOnReturn || a.deadOnUnwind then
          (if fin then poisonRecorded i a unwind (arg i) else poisonParam a unwind (arg i))
        else pure ()) >>=
        fun _ => (if fin && !unwind && !a.initializes.isEmpty then finalizeInit i (arg i)
          else pure ()) >>=
        fun _ => (exitParams fin unwind arg as (i + 1) : M Unit)) Q E) Q E := by
  refine ⟨fun o s h hq => ?_⟩
  simp only [exitParams]
  revert hq
  cases fin <;> (repeat' split) <;> simp_all

end

end LLVM2Lean.IR.Own
