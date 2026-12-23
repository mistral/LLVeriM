import FVM.Core.Memory.BodyCall
import LLVM2Lean.IR.Own.BodySpecs
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.Pop
import LLVM2Lean.IR.Own.Initializes
import LLVM2Lean.IR.Own.Policy
import LLVM2Lean.IR.Spec.Modifies
import FVM.Core.Choice.Partial
import FVM.Core.Memory.ProgTotal
import FVM.Core.Trace.Step

/-!
# `alloca` slots in the body view

An `alloca` inside a body makes a new atom, a **slot**: the block's cells owned in full and its
record, at offset 0 (the fact the atom carries, so that a load or store on it needs no other fact on
the pointer). Two atoms, the slot kit:

* `slotU q n`: allocated, not written (its `n` cells hold no byte);
* `slotI w q x`: holding the `iw` integer `x` (a `store`'s result, what a `load` answers).

The steps, each the body form of an `IR/Own` local spec by `.conseq`:

* the `alloca` (`allocaStep`: an oracle draw, the stack charge, the placement): `body_chooseInt`
  (`LTriple.bodySpec0V`), `body_stackCharge` (`bodySpec0`), `body_allocaSlot`
  (`LTriple.bodySpecNew`: the new slot `slotU p size` in front of the atoms, or `oom`), from
  `ltripleL_chooseInt`, `ltripleL_stackCharge`, `ltripleL_allocaReq`;
* `body_storeInt_slotU`, `body_storeInt_slot` (`bodySpecAt`): a store of an `iw` integer into a slot,
  from `ltripleL_store_ownOut`, `ltripleL_storeInt_ownInts`; `body_loadInt_slot`: its load, from
  `ltripleL_loadInt_ownInts`;
* `body_popFrame_slot` (`LTriple.bodySpecDrop`): the `ret`'s pop of a frame that owns exactly
  the slot's block, from `lspec_popFrame_own`: the slot's record made dead, the slot dropped;
  `body_popFrame_slots`: any number of slots (`SlotRec`, `sepL_slots_recsPt`, `recsPt_perm`);
* `initializes` out-parameters (`ownOutG`, the destination's guarded cells, as an unwritten
  slot): `body_checkStore_polTo` (a store's effect check, which marks the stored range),
  `body_store_ownOutAt` (the store into the destination), `body_storeInt32_ownOutG` (an `i32`
  store that fills a destination of one element), `body_finalizeInit_kept` (the exit's
  finalisation), from `ltripleL_checkStore_polTo`, `ltripleL_store_ownOutAt`,
  `ltripleL_storeInt32_ownOutG`, `ltripleL_finalizeInit_kept`.

The access guards and the frame's blocks are facts `Φ` of the body (what the `alloca` gives,
`AllocaG.accessOK_new`), as for `lvcgen`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-- **An `alloca`'s slot, not written**: its `n` cells owned in full holding no byte, its record,
at offset 0. -/
def slotU (q : Ptr) (n : Nat) : LProp := fun r => q.off.toNat = 0 ∧ ownOut q n (fun _ => none) r

/-- **An `alloca`'s slot holding the `iw` integer `x`**, at offset 0. -/
def slotI (w : Nat) (q : Ptr) (x : BitVec w) : LProp :=
  fun r => q.off.toNat = 0 ∧ ownInts w q Perm.full [x] r

theorem sep_slot {φ : Prop} {A F : LProp} {r : Memory.Res BlockId (BlockId × Nat) (Option Byte) Live} :
    ((fun r => φ ∧ A r) ∗ F) r ↔ φ ∧ (A ∗ F) r :=
  ⟨fun ⟨a, b, hj, ⟨hφ, ha⟩, hF⟩ => ⟨hφ, a, b, hj, ha, hF⟩,
    fun ⟨hφ, a, b, hj, ha, hF⟩ => ⟨a, b, hj, ⟨hφ, ha⟩, hF⟩⟩

/-- A new block, alive, is an unwritten slot at its start. -/
theorem newBlockPt_eq_slotU (b n : Nat) :
    newBlockPt b n .alive = slotU ⟨b, 0, []⟩ n := by
  funext r; apply propext
  rw [newBlockPt_eq_blockPt]
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

theorem intBytes_single (w : Nat) (x : BitVec w) :
    intBytes w [x] = encode (.int w) (.int w (.val x)) := by
  simp [intBytes]

section
variable {w : Who}

/-- **The `alloca`'s oracle draw** in the body view's shape: no atom, the facts kept. -/
theorem body_chooseInt (Φ : St → Prop) (hΦ : ∀ s, Φ s → Φ (HasTicks.bump s ChoiceKind.int))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (chooseInt : M Nat) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun _ _ s _ r => Φ s ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_chooseInt Φ hΦ F _ D).pre fun _ _ _ _ ⟨⟨h, _⟩, hF⟩ => ⟨h, hF⟩

/-- **An environment answer** (`chooseEnv`, the oracle's draw of a `ChoiceKind.env` value) in the
body view's shape: no atom, the facts kept by the counter's tick. -/
theorem body_chooseEnv (Φ : St → Prop) (hΦ : ∀ s, Φ s → Φ (HasTicks.bump s ChoiceKind.env))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (chooseEnv : M Nat) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun _ _ s _ r => Φ s ∧ F r) (fun _ _ _ _ => False) D :=
  (LTriple.decode stL_setTicks ChoiceKind.env id).pre fun _ s _ _ ⟨⟨h, _⟩, hF⟩ => ⟨hΦ s h, hF⟩

/-- **The `alloca`'s stack charge** in the body view's shape: no atom, `Φ` becoming `Ψ`. -/
theorem body_stackCharge {B : Option Nat} {n : Nat} (Φ Ψ : St → Prop)
    (hB : ∀ s, Φ s → ∀ b, B = some b → s.mem.used + n ≤ b)
    (hΨ : ∀ s m', Φ s → glob m' = chargedG (glob (stL.get s)) n → Ψ (stL.set m' s))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (stackWrite (Stack.charge B n) : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ Ψ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_stackCharge Φ Ψ hB hΨ F _ D).conseq (fun _ _ _ _ ⟨⟨h, _⟩, hF⟩ => ⟨h, hF⟩)
    (fun _ _ _ _ _ ⟨h, hF⟩ => ⟨⟨rfl, h⟩, hF⟩) (fun _ _ _ _ h => h)

/-- **The `alloca`'s placement** in the body view's shape (`LTriple.bodySpecNew`): the new
block's slot `slotU p size` (not written) beside the frame `F`, the facts `Ψ p` after it (from
`AllocaG`, `hΨ`); or `oom`. -/
theorem body_allocaSlot {size align c : Nat} (hs : size < Mem.maxAlloc) (Φ : St → Prop)
    (Ψ : Ptr → St → Prop) (hfr : ∀ s, Φ s → s.mem.frames ≠ [])
    (hΨ : ∀ p s m', Φ s → AllocaG size align .alive p (glob (stL.get s)) (glob m') →
      Ψ p (stL.set m' s))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (LHeap.access (H := Mem) w (.alloca size align false c) : M Ptr)
      (fun _ s _ r => (Φ s ∧ True) ∧ F r) (fun p _ s _ r => Ψ p s ∧ (slotU p size ∗ F) r)
      (fun e _ _ r => e = .oom ∧ F r) D :=
  (ltripleL_allocaReq (d := false) hs Φ Ψ hfr hΨ F (fun e _ _ r => e = .oom ∧ F r)
    (fun _ _ _ _ hF => ⟨rfl, hF⟩) D).conseq (fun _ _ _ _ ⟨⟨h, _⟩, hF⟩ => ⟨h, hF⟩)
    (fun _ _ _ _ _ ⟨b, hp, hΨ', hr⟩ => by
      subst hp; exact ⟨hΨ', by rwa [← newBlockPt_eq_slotU]⟩)
    (fun _ _ _ _ h => h)

/-- **The first store into a slot**: an `iw` integer `x` into the unwritten slot `slotU q n`
(`n` its store size), which then holds `x` (`ltripleL_store_ownOut`). -/
theorem body_storeInt_slotU {wd : Nat} (hw : 0 < wd) {q : Ptr} {n a : Nat} (x : BitVec wd)
    (hn : n = (Ty.int wd).storeSize) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) q (Ty.int wd).storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int wd) (.val q) (.int wd (.val x)) a) : M Unit)
      (fun _ s _ r => (Φ s ∧ True) ∧ (slotU q n ∗ F) r)
      (fun u _ s _ r => (u = () ∧ Φ s) ∧ (slotI wd q x ∗ F) r) (fun _ _ _ _ => False) D := by
  subst hn
  by_cases hq : q.off.toNat = 0
  · refine (ltripleL_store_ownOut (t := .int wd) (v := .int wd (.val x)) (f := fun _ => none)
      (by simp [Ty.storable, hw]) (by simp [Ty.admits]) Φ hG hkeep F (fun _ _ _ _ => False)
      D).conseq ?_ ?_ ?_
    · rintro _ _ _ r ⟨⟨h, -⟩, hr⟩; exact ⟨h, (sep_slot.1 hr).2⟩
    · rintro _ _ _ _ r ⟨h, hr⟩
      refine ⟨⟨rfl, h⟩, sep_slot.2 ⟨hq, ?_⟩⟩
      show (ownArr q Perm.full (intBytes wd [x]) ∗ F) r
      rwa [intBytes_single]
    · rintro _ _ _ _ h; exact h
  · exact LTriple.of_false fun _ _ _ r ⟨_, hr⟩ => hq (sep_slot.1 hr).1

/-- **A store into a slot holding an integer**: it then holds `x` (`ltripleL_storeInt_ownInts`). -/
theorem body_storeInt_slot {wd : Nat} (hw : 0 < wd) {q : Ptr} {a : Nat} (y x : BitVec wd)
    (hsz : (Ty.int wd).storeSize < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (glob (stL.get s)) q (Ty.int wd).storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int wd) (.val q) (.int wd (.val x)) a) : M Unit)
      (fun _ s _ r => (Φ s ∧ True) ∧ (slotI wd q y ∗ F) r)
      (fun u _ s _ r => (u = () ∧ Φ s) ∧ (slotI wd q x ∗ F) r) (fun _ _ _ _ => False) D := by
  by_cases hq : q.off.toNat = 0
  · have h := ltripleL_storeInt_ownInts (q := q) (xs := [y]) (i := 0) (a := a)
      (v := .int wd (.val x)) (x := x) hw (by simp) (by rw [hq]; simpa using hsz) rfl Φ
      (fun s h => by rw [Nat.zero_mul, Ptr.add_zero]; exact hG s h) hkeep F
      (fun _ _ _ _ => False) D
    rw [Nat.zero_mul, Ptr.add_zero] at h
    refine h.conseq ?_ ?_ ?_
    · rintro _ _ _ r ⟨⟨h, -⟩, hr⟩; exact ⟨h, (sep_slot.1 hr).2⟩
    · rintro _ _ _ _ r ⟨h, hr⟩; exact ⟨⟨rfl, h⟩, sep_slot.2 ⟨hq, hr⟩⟩
    · rintro _ _ _ _ h; exact h
  · exact LTriple.of_false fun _ _ _ r ⟨_, hr⟩ => hq (sep_slot.1 hr).1

/-- **A load from a slot holding an integer**: it answers it (`ltripleL_loadInt_ownInts`). -/
theorem body_loadInt_slot {wd : Nat} (hw : 0 < wd) {q : Ptr} {a : Nat} (x : BitVec wd)
    (hsz : (Ty.int wd).storeSize < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) q (Ty.int wd).storeSize a .read)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt wd (.val q) a)
      (fun _ s _ r => (Φ s ∧ True) ∧ (slotI wd q x ∗ F) r)
      (fun v _ s _ r => (v = .int wd (.val x) ∧ Φ s) ∧ (slotI wd q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q.off.toNat = 0
  · have h := ltripleL_loadInt_ownInts (q := q) (π := Perm.full) (xs := [x]) (i := 0) (a := a)
      hw (by simp) (by rw [hq]; simpa using hsz) Φ
      (fun s h => by rw [Nat.zero_mul, Ptr.add_zero]; exact hG s h) F (fun _ _ _ _ => False) D
    rw [Nat.zero_mul, Ptr.add_zero] at h
    refine h.conseq ?_ ?_ ?_
    · rintro _ _ _ r ⟨⟨h, -⟩, hr⟩; exact ⟨h, (sep_slot.1 hr).2⟩
    · rintro v _ _ _ r ⟨hv, h, hr⟩; exact ⟨⟨hv, h⟩, sep_slot.2 ⟨hq, hr⟩⟩
    · rintro _ _ _ _ h; exact h
  · exact LTriple.of_false fun _ _ _ r ⟨_, hr⟩ => hq (sep_slot.1 hr).1

/-- **The `ret`'s pop of a frame that owns exactly a slot's block** in the body view's shape
(`LTriple.bodySpecDrop`): the slot's record made dead, what is left of it given back to be dropped;
`Φ` names the frame's block, `Ψ` holds after the pop (`lspec_popFrame_own`). -/
theorem body_popFrame_slot {wd : Nat} {q : Ptr} {x : BitVec wd} (Φ Ψ : St → Prop)
    (hG : ∀ s, Φ s → ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = [q.blk])
    (hΨ : ∀ s m', Φ s → m'.frames = s.mem.frames.tail → MemInst.GRel (globOf s.mem) (globOf m') →
      Ψ (popAct (stL.set m' s)))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ r => (Φ s ∧ True) ∧ (sepList [slotI wd q x] ∗ F) r)
      (fun _ _ s _ r => Ψ s ∧ ((fun _ => True) ∗ F) r) (fun _ _ _ _ => False) D := by
  refine (lspec_popFrame_own [q.blk] (fun _ => .alive) Φ Ψ hG hΨ
    (ownPt (cellsIn q.blk q.off.toNat (intBytes wd [x]).length) (fun _ => Perm.full)
      (arrCells q (intBytes wd [x])) ∗ F) (fun _ _ _ _ => False) D).conseq ?_ ?_ ?_
  · rintro _ _ _ r ⟨⟨h, -⟩, hr⟩
    rw [sepList_one] at hr
    have hr' : ((ownPt (cellsIn q.blk q.off.toNat (intBytes wd [x]).length) (fun _ => Perm.full)
        (arrCells q (intBytes wd [x])) ∗ recPt q.blk Perm.full .alive) ∗ F) r := by
      have := (sep_slot.1 hr).2
      unfold ownInts ownArr at this
      rwa [blockPt_eq_sep] at this
    refine ⟨h, ?_⟩
    rw [recsPt_single, ← sep_assoc, sep_comm (recPt _ _ _)]
    exact hr'
  · rintro _ _ _ _ r ⟨h, hr⟩
    refine ⟨h, ?_⟩
    rw [← sep_assoc, sep_comm] at hr
    rw [sep_comm]
    exact sep_mono (fun _ _ => trivial) r hr
  · rintro _ _ _ _ h; exact h


/-! ## `initializes` out-parameters

An out-parameter's destination is owned as `ownOut` (cells whatever they hold), as an unwritten
slot: its store and the exit's finalisation in the body view's shape, each by one `.conseq`. -/

/-- **A store inside a guarded destination**, in the body view's shape (`LTriple.bodySpecAt`): the
destination's atom `ownOutG m₀ w q al L f`, its cells at the stored pointer `r` then holding the
store's bytes (`storeCells`), from `ltripleL_store_ownOutAt` (one instance per stored pointer). -/
theorem body_store_ownOutAt {m₀ : Mem} {w : Nat} {q r : Ptr} {al L : Nat}
    {f : BlockId × Nat → Option Byte} {t : Ty} {a : Nat} {v : Val} (ht : t.storable = true)
    (Φ : St → Prop)
    (hG : ∀ s, Φ s → IntsOK m₀ w q al L .write → AccessOK (glob (stL.get s)) r t.storeSize a .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (hv : t.admits v = true) (hr : r.blk = q.blk)
    (hin : q.off.toNat ≤ r.off.toNat ∧
      r.off.toNat + t.storeSize ≤ q.off.toNat + L * (Ty.int w).storeSize)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store t (.val r) v a) : M Unit)
      (fun _ s _ res => (Φ s ∧ True) ∧ (ownOutG m₀ w q al L f ∗ F) res)
      (fun u _ s _ res => (u = () ∧ Φ s) ∧ (ownOutG m₀ w q al L (storeCells r t v f) ∗ F) res)
      (fun _ _ _ _ => False) D :=
  (ltripleL_store_ownOutAt (n := L * (Ty.int w).storeSize) ht Φ hG hkeep F _ D hv hr hin).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, hres⟩ => let ⟨hok, hres⟩ := sep_slot.1 hres; ⟨hΦ, hok, hres⟩)
    (fun _ _ _ _ _ ⟨hΦ, hok, hres⟩ => ⟨⟨rfl, hΦ⟩, sep_slot.2 ⟨hok, hres⟩⟩) (fun _ _ _ _ h => h)

/-- **A store's effect check whose verdict moves the facts** (an `initializes` out-parameter: `Φ`
with the bytes unmarked to `Ψ` with them marked), in the body view's shape
(`LTriple.bodySpec0`): the verdict through the pointer local `lvl` its side condition, from
`ltripleL_checkStore_polTo`, at a non-volatile store as it is (a volatile one to an unmarked byte
is UB). Keyed on `lvl`: one instance per store. -/
theorem body_checkStore_polTo {ρ : Env} {t : Ty} {v : Opd} (lvl : Nat) {al : Nat}
    {sp : AccSpace} (Φ Ψ : St → Prop) (D : DivPost Event) (F : LProp) :
    LTriple stL (checkInstEffect ρ (.store t v (.loc lvl) al false none sp) :
        M (List Nat × Option InitPz))
      (fun _ s _ r =>
        (Φ s ∧ ∃ q, ρ[lvl]? = some (.ptr (.val q)) ∧ PolPass Ψ s q t.storeSize true) ∧ F r)
      (fun d _ s _ r => (d = ([], none) ∧ Ψ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_checkStore_polTo ρ t v lvl al sp Φ Ψ F _ D).conseq (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hd, hΨ, hF⟩ => ⟨⟨hd, hΨ⟩, hF⟩) (fun _ _ _ _ h => h)

/-- **The store of an `i32` that fills a guarded destination of one element** (an `initializes`
out-parameter owned as `ownOutG`, cells whatever they hold), in the body view's shape: the
destination's atom becomes the stored `int` with its guards (`ltripleL_storeInt32_ownOutG`). -/
theorem body_storeInt32_ownOutG {m₀ : Mem} {q : Ptr} {f : BlockId × Nat → Option Byte}
    (Φ : St → Prop) (hK : ∀ s, Φ s → GuardsKept m₀ s.mem)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s))
    (v : Val) (hv : v = .int 32 (.val (i32D v))) (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) v 4) : M Unit)
      (fun _ s _ r => (Φ s ∧ True) ∧ (ownOutG m₀ 32 q 4 1 f ∗ F) r)
      (fun u _ s _ r => (u = () ∧ Φ s) ∧ (ownIntsG m₀ 32 q Perm.full .write 4 [i32D v] ∗ F) r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_storeInt32_ownOutG (L := 1) Φ hK hkeep v F _ D rfl rfl hv).conseq
    (fun _ _ _ _ ⟨⟨hΦ, _⟩, a, b, hj, ⟨hok, ha⟩, hF⟩ => ⟨hΦ, hok, a, b, hj, ha, hF⟩)
    (fun _ _ _ _ _ ⟨hΦ, hok, a, b, hj, ha, hF⟩ => ⟨⟨rfl, hΦ⟩, a, b, hj, ⟨hok, ha⟩, hF⟩)
    (fun _ _ _ _ h => h)

/-- **`initializes` at a normal return that writes nothing**, in the body view's shape
(`LTriple.bodySpec0`): no atom touched, the facts kept (`ltripleL_finalizeInit_kept`). -/
theorem body_finalizeInit_kept (i : Nat) {x : Option Val} (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → FinalizeQuiet i s) (D : DivPost Event) (F : LProp) :
    LTriple stL (finalizeInit i x : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun u _ s _ r => (u = () ∧ Φ s) ∧ F r) (fun _ _ _ _ => False) D :=
  (ltripleL_finalizeInit_kept i (x := x) Φ hΦ F _ D).conseq (fun _ _ _ _ ⟨⟨h, _⟩, hF⟩ => ⟨h, hF⟩)
    (fun _ _ _ _ _ ⟨h, hF⟩ => ⟨⟨rfl, h⟩, hF⟩) (fun _ _ _ _ h => h)


/-! ## The pop of a frame that owns any number of slots -/

/-- Two owned parts, each weakened. -/
theorem sep_mono2 {P P' Q Q' : LProp} (hP : ∀ r, P r → P' r) (hQ : ∀ r, Q r → Q' r) :
    ∀ r, (P ∗ Q) r → (P' ∗ Q') r :=
  fun _ ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, hP a ha, hQ b hb⟩

/-- **An atom that holds block `b`'s record**, in full and alive, beside anything else: what a
frame pop asks of a slot. -/
def SlotRec (A : LProp) (b : BlockId) : Prop :=
  ∀ r, A r → (recPt b Perm.full .alive ∗ fun _ => True) r

theorem slotU_rec (q : Ptr) (n : Nat) : SlotRec (slotU q n) q.blk := fun r ⟨_, h⟩ => by
  unfold ownOut at h
  rw [blockPt_eq_sep, sep_comm] at h
  exact sep_mono (fun _ _ => trivial) r h

theorem slotI_rec (w : Nat) (q : Ptr) (x : BitVec w) : SlotRec (slotI w q x) q.blk :=
  fun r ⟨_, h⟩ => by
    unfold ownInts ownArr at h
    rw [blockPt_eq_sep, sep_comm] at h
    exact sep_mono (fun _ _ => trivial) r h

/-- `recsPt` reads its blocks as a set: any order. -/
theorem recsPt_perm {bs bs' : List BlockId} (h : ∀ b, b ∈ bs ↔ b ∈ bs') (lv : BlockId → Live) :
    recsPt bs lv = recsPt bs' lv := by
  funext r; simp only [recsPt, h]

/-- Atoms paired with blocks, each holding its block's record (`SlotRec`). -/
def SlotsRec : List LProp → List BlockId → Prop
  | [], [] => True
  | A :: Ds, b :: bs => SlotRec A b ∧ SlotsRec Ds bs
  | _, _ => False

/-- **The slots' records**: atoms that each hold the record of their block (`SlotsRec`, in the
order of the blocks `bs`, which are distinct) hold the records of `bs`, beside anything else. -/
theorem sepL_slots_recsPt : ∀ {Ds : List LProp} {bs : List BlockId}, SlotsRec Ds bs →
    bs.Nodup → ∀ r, sepList Ds r → (recsPt bs (fun _ => .alive) ∗ fun _ => True) r
  | [], [], _, _, r, _ => by rw [recsPt_nil, emp_sep]; trivial
  | A :: Ds, b :: bs, ⟨hA, h⟩, hnd, r, hr => by
    obtain ⟨hb, hnd'⟩ := List.nodup_cons.1 hnd
    have h2 := sep_mono2 hA (sepL_slots_recsPt h hnd') r hr
    rw [sep_assoc, ← sep_assoc (fun _ => True), sep_comm (fun _ => True), sep_assoc,
      ← sep_assoc] at h2
    rw [recsPt_cons hb]
    exact sep_mono (fun _ _ => trivial) r h2
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- **The `ret`'s pop of a frame that owns the slots `Ds`** (block list `bs`, the frame's) in the
body view's shape (`LTriple.bodySpecDrop`): their records made dead, what is left of them dropped.
`hD` reads the records off the slots under the facts (`sepL_slots_recsPt`, with `recsPt_perm` when
the slots' order is not the frame's); `Φ` names the frame's blocks, `Ψ` holds after the pop
(`lspec_popFrame_own`). -/
theorem body_popFrame_slots (Ds : List LProp) (bs : List BlockId) (Φ Ψ : St → Prop)
    (hD : ∀ s, Φ s → ∀ r, sepList Ds r → (recsPt bs (fun _ => .alive) ∗ fun _ => True) r)
    (hG : ∀ s, Φ s → ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = bs)
    (hΨ : ∀ s m', Φ s → m'.frames = s.mem.frames.tail → MemInst.GRel (globOf s.mem) (globOf m') →
      Ψ (popAct (stL.set m' s)))
    (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (Φ s ∧ True) ∧ (sepList Ds ∗ F) r)
      (fun _ _ s _ r => Ψ s ∧ ((fun _ => True) ∗ F) r) (fun _ _ _ _ => False) D := by
  refine (lspec_popFrame_own bs (fun _ => .alive) Φ Ψ hG hΨ ((fun _ => True) ∗ F)
    (fun _ _ _ _ => False) D).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨⟨h, -⟩, hr⟩
    refine ⟨h, ?_⟩
    rw [← sep_assoc]
    exact sep_mono2 (hD s h) (fun _ h => h) r hr
  · rintro _ _ _ _ r ⟨h, hr⟩
    refine ⟨h, ?_⟩
    rw [← sep_assoc] at hr
    exact sep_mono2 (fun _ _ => trivial) (fun _ h => h) r hr
  · rintro _ _ _ _ h; exact h

end

/-! ## The facts of a body's `i32` slots

`SlotsΦ ps`: the facts every slot step needs, for the `i32` slots `ps` (newest first, the frame's
order): one predicate for the whole function, so that one instance of each slot spec serves every
`alloca`, store and load (the walk takes the first spec whose program matches). -/

section
variable [Who]

/-- The innermost frame owns exactly the blocks `bs`, in the frame's order. -/
def FrameOwns (bs : List BlockId) (s : St) : Prop :=
  ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = bs

/-- **The facts of the `i32` slots `ps`** (newest first): the fast path (`accessFree`), the
innermost frame owning exactly their blocks, distinct, and their access guards. -/
def SlotsΦ (ps : List Ptr) (s : St) : Prop :=
  s.accessFree = true ∧ FrameOwns (ps.map (·.blk)) s ∧ (ps.map (·.blk)).Nodup ∧
    ∀ p ∈ ps, AccessOK (glob (stL.get s)) p 4 4 .write ∧ AccessOK (glob (stL.get s)) p 4 4 .read

end

section
variable {w : Who}

theorem SlotsΦ.frames {ps : List Ptr} {s : St} (h : SlotsΦ ps s) : s.mem.frames ≠ [] := by
  obtain ⟨-, ⟨fr, frs, hf, -⟩, -⟩ := h; rw [hf]; exact List.cons_ne_nil _ _

theorem SlotsΦ.keepG {ps : List Ptr} {s : St} {m : Mem} (h : SlotsΦ ps s)
    (hf : m.frames = s.mem.frames) (hb : (glob m).blocks = (glob (stL.get s)).blocks) :
    SlotsΦ ps (stL.set m s) := by
  obtain ⟨ha, ⟨fr, frs, h1, h2⟩, hnd, hacc⟩ := h
  exact ⟨ha, ⟨fr, frs, hf.trans h1, h2⟩, hnd,
    fun p hp => ⟨AccessOK.congr (hacc p hp).1 hb, AccessOK.congr (hacc p hp).2 hb⟩⟩

theorem SlotsΦ.keep {ps : List Ptr} {s : St} {m : Mem} (h : SlotsΦ ps s)
    (hg : glob m = glob (stL.get s)) : SlotsΦ ps (stL.set m s) :=
  h.keepG (congrArg Glob.frames hg) (congrArg Glob.blocks hg)

theorem SlotsΦ.charge {ps : List Ptr} {s : St} {m : Mem} {n : Nat} (h : SlotsΦ ps s)
    (hg : glob m = chargedG (glob (stL.get s)) n) : SlotsΦ ps (stL.set m s) := by
  have hf : m.frames = s.mem.frames := congrArg Glob.frames hg
  have hb : (glob m).blocks = (glob (stL.get s)).blocks := by rw [hg]; rfl
  exact h.keepG hf hb

/-- **An `alloca` adds its slot** in front: its block new (so distinct), its guards from `AllocaG`,
the old guards kept. -/
theorem SlotsΦ.alloca {ps : List Ptr} {size align : Nat} (hsz : 4 ≤ size) (ha : 0 < align)
    (ha4 : align % 4 = 0) (p : Ptr) (s : St) (m' : Mem) (h : SlotsΦ ps s)
    (hA : AllocaG size align .alive p (glob (stL.get s)) (glob m')) :
    SlotsΦ (p :: ps) (stL.set m' s) := by
  have hw := hA.accessOK_new .write hsz ha ha4
  have hr := hA.accessOK_new .read hsz ha ha4
  obtain ⟨hf, ⟨fr', frs', h1, h2⟩, hnd, hacc⟩ := h
  have hold : ∀ q ∈ ps, q.blk < (glob (stL.get s)).blocks.size := fun q hq => by
    obtain ⟨-, k, hk, -⟩ := (hacc q hq).1
    obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.1 hk
    exact hlt
  have hacc' : ∀ q ∈ ps, AccessOK (glob m') q 4 4 .write ∧ AccessOK (glob m') q 4 4 .read :=
    fun q hq => ⟨hA.accessOK_old (hacc q hq).1, hA.accessOK_old (hacc q hq).2⟩
  obtain ⟨rfl, -, x, fr, frs, hfr, hg⟩ := hA
  have hfr' : s.mem.frames = fr :: frs := hfr
  rw [h1] at hfr'
  cases hfr'
  refine ⟨hf, ⟨_, frs', congrArg Glob.frames hg, by rw [h2]; rfl⟩, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩
    obtain ⟨q, hq, hqb⟩ := List.mem_map.1 hm
    have := hold q hq
    rw [hqb] at this
    exact Nat.lt_irrefl _ this
  · exact List.forall_mem_cons.2 ⟨⟨hw, hr⟩, hacc'⟩

/-- `chooseInt` under the slots' facts. -/
theorem body_chooseInt_k (ps : List Ptr) (D : DivPost Event) (F : LProp) :
    LTriple stL (chooseInt : M Nat) (fun _ s _ r => (SlotsΦ ps s ∧ True) ∧ F r)
      (fun _ _ s _ r => SlotsΦ ps s ∧ F r) (fun _ _ _ _ => False) D :=
  body_chooseInt (SlotsΦ ps) (fun _ h => h) D F

/-- The stack charge (no budget) under the slots' facts. -/
theorem body_stackCharge_k (ps : List Ptr) {n : Nat} (D : DivPost Event) (F : LProp) :
    LTriple stL (stackWrite (Stack.charge none n) : M Unit)
      (fun _ s _ r => (SlotsΦ ps s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ SlotsΦ ps s) ∧ F r) (fun _ _ _ _ => False) D :=
  body_stackCharge (B := none) (SlotsΦ ps) (SlotsΦ ps) (fun _ _ _ h => nomatch h)
    (fun _ _ h hg => h.charge hg) D F

/-- **An `i32` slot's `alloca`** under the slots' facts: the new slot in front, `SlotsΦ (p :: ps)`
after (`LTriple.bodySpecNew`). -/
theorem body_allocaSlot_k (ps : List Ptr) {c : Nat} (D : DivPost Event) (F : LProp) :
    LTriple stL (LHeap.access (H := Mem) w (.alloca ((1#32).toNat * (Ty.int 32).allocSize)
        (alignOr (Ty.int 32) 4) false c) : M Ptr)
      (fun _ s _ r => (SlotsΦ ps s ∧ True) ∧ F r)
      (fun p _ s _ r => SlotsΦ (p :: ps) s ∧ (slotU p ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun e _ _ r => e = .oom ∧ F r) D :=
  body_allocaSlot (by decide) (SlotsΦ ps) (fun p => SlotsΦ (p :: ps)) (fun _ h => h.frames)
    (fun p s m' h hA => h.alloca (by decide) (by decide) (by decide) p s m' hA) D F

/-- **The first store into an `i32` slot** under the slots' facts, the slot one of them (`q ∈ ps`,
the step's side condition). -/
theorem body_storeInt32_slotU_k {ps : List Ptr} {q : Ptr} (x : BitVec 32) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SlotsΦ ps s ∧ q ∈ ps) ∧
        (slotU q ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SlotsΦ ps s) ∧ (slotI 32 q x ∗ F) r) (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotsΦ ps)
      (fun _ h => (h.2.2.2 q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A store into an `i32` slot holding `y`** under the slots' facts (`q ∈ ps`). -/
theorem body_storeInt32_slot_k {ps : List Ptr} {q : Ptr} (y x : BitVec 32) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SlotsΦ ps s ∧ q ∈ ps) ∧ (slotI 32 q y ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SlotsΦ ps s) ∧ (slotI 32 q x ∗ F) r) (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slot (wd := 32) (by decide) y x (by decide) (SlotsΦ ps)
      (fun _ h => (h.2.2.2 q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A load from an `i32` slot holding `x`** under the slots' facts (`q ∈ ps`). -/
theorem body_loadInt32_slot_k {ps : List Ptr} {q : Ptr} (x : BitVec 32) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (loadInt 32 (.val q) 4)
      (fun _ s _ r => (SlotsΦ ps s ∧ q ∈ ps) ∧ (slotI 32 q x ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val x) ∧ SlotsΦ ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_loadInt_slot (wd := 32) (by decide) x (by decide) (SlotsΦ ps)
      (fun _ h => (h.2.2.2 q hq).2) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **The `ret`'s pop of the slots `ps`** (their atoms `Ds`, in the same order), under their
facts: the records made dead, the slots dropped (`LTriple.bodySpecDrop`). -/
theorem body_popFrame_slots_k (ps : List Ptr) (Ds : List LProp)
    (hD : SlotsRec Ds (ps.map Ptr.blk)) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (SlotsΦ ps s ∧ True) ∧ (sepList Ds ∗ F) r)
      (fun _ _ _ _ r => True ∧ ((fun _ => True) ∗ F) r) (fun _ _ _ _ => False) D :=
  body_popFrame_slots Ds (ps.map Ptr.blk) (SlotsΦ ps) (fun _ => True)
    (fun _ h => sepL_slots_recsPt hD h.2.2.1) (fun _ h => h.2.1) (fun _ _ _ _ _ => trivial) D F

end

/-! ## The entry of a body with an `initializes` out-parameter -/

section
variable {w : Who}

/-- **`OutInv` at the entry of a body with an `initializes` out-parameter `i`**, entered with
roots from `s₀` (`EnteredR`, `EnteredR.enter`): the body's pointer `p` is the caller's `q` with
parameter `i`'s root on top (`hpt`, `hpb`: `rfl` for the pointer `rootVals` gives), the entered
activation's shadow of `i` on `p`'s block with the ranges `R` and nothing marked (`hsh`: `root_simp`
on a literal function), the blocks the caller's (`hb`). -/
theorem OutInv.ofEntered {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) (hb : s.mem.blocks = s₀.mem.blocks)
    {q : Ptr} (hc : s₀.CallerPasses q true) {acts : List Act} (hacts : ∀ c ∈ s₀.acts, c ∈ acts)
    {i : Nat} {keep : Keep} {p : Ptr}
    (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags) (hpb : p.blk = q.blk)
    (hpa : (rootAct cfg fn site args s₀).marksArg i = true) {R : List (Nat × Nat)}
    (hsh : ∀ pr ∈ (rootAct cfg fn site args s₀).params, pr.idx = i →
      pr.blk = p.blk ∧ pr.inits = R ∧ pr.marked = []) :
    OutInv f s₀ i p R [] s := by
  refine ⟨InCallG.enter he hb, ArgMarked.ofArgMark (ArgMark.ofEntered he hc hacts hpt hpb hpa) ?_⟩
  rw [he.acts]
  intro a ha pr hpr hi
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
  subst ha
  exact hsh pr hpr hi

end

/-! ## Casts without flags, in the walk's form

The walk carries a flagless cast as `CastOp.zext.eval { } v (PVal.val x)`. `Logic.cast_zext` alone
leaves `PVal.poisonIf (false && x.msb) …`, which needs `Bool.false_and` and `PVal.poisonIf_false`
too; `cast_zext_none` states the flagless `zext` in one rewrite, by `rfl`. -/

theorem cast_zext_none {w : Nat} (v : Nat) (x : BitVec w) :
    CastOp.eval .zext {} v (.val x) = .val (x.setWidth v) := rfl

/-! ## The return of a function that allocated

`St.KeptR s₀` cannot hold after a callee that ran an `alloca`: the block table grows (the slot's
block stays, dead), so `KeptR.blocks` is false. The relation such a callee keeps is the modifies
clause of its writes, `St.WritesOnlyR W s₀` (the caller's stack, every block of `s₀` kept up to the
escape flag, its bytes outside `W`); inside the body, `InCallWR f W s₀` (no `TopFrameEmpty`).
`InCallWR.exit_fresh` below is only the whole-state exit, for a frame whose blocks are all new since
`s₀`. That an `alloca` keeps `InCallWR` is not proved (`InCallWR.setMem` needs the frames
unchanged, and an `alloca` adds a block to the innermost frame), so no body reaches this exit: the
slots' pop (`body_popFrame_slots`) ends with no fact on the caller's state. The relation without
contents that a body does reach, the caller's stack and the guards of its blocks
(`St.StackKept s₀ ∧ GuardsKept s₀.mem`), is `IR/Own/BodySlots.lean`'s (`body_popFrame_slots_u`). -/

section
variable {w : Who}

/-- **The `ret` of a call that allocated**: popping a frame whose blocks are all new since the
call's entry `s₀` ends them (dead) and gives the caller its stack back, its memory changed only inside
`W` (`St.WritesOnlyR W`): `InCallWR.exit` without `TopFrameEmpty`. -/
theorem InCallWR.exit_fresh {f : FnId} {W : WSet} {s₀ s : St} (h : InCallWR f W s₀ s) {m : Mem}
    (hp : s.mem.popFrame = .ok m)
    (hfresh : ∀ fr frs, s.mem.frames = fr :: frs → ∀ b ∈ fr.blks, s₀.mem.meta? b = none) :
    St.WritesOnlyR W s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) := by
  refine ⟨⟨fun b k hk => ?_, fun b o hb hc => ?_⟩, h.toInCallR.exit hp⟩
  · obtain ⟨fr, frs, hf, rfl⟩ := popFrame_ok hp
    obtain ⟨k', hk', hkk⟩ := h.cells.blocks b k hk
    have hb : b ∉ fr.blks := fun hm => by rw [hfresh fr frs hf b hm] at hk; cases hk
    refine ⟨k', ?_, hkk⟩
    show (s.mem.endAll fr.blks).meta? b = some k'
    rw [Mem.meta?_endAll, hk']; simp [hb]
  · obtain ⟨fr, frs, hf, rfl⟩ := popFrame_ok hp
    rw [← h.cells.bytes b o hb hc]
    simp [Mem.byteAt]

end

end LLVM2Lean.IR.Own
