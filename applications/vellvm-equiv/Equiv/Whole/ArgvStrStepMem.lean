import Equiv.Whole.ArgvStrStepKit
import Equiv.Whole.ArgvStrLock

/-!
# The `.mem` piece of `StepStrSimStmt`: memory accesses off the string block

`MemStrEq sb m m'` (`ArgvStrEq`) relates the `"todo"` run's memory `m` to the `file` run's `m'`:
equal but for the size of the argv string block `sb` (and its bytes). This file shows that every
memory operation of the `.mem` kind (`ArgvStrStepKind`: `load`, `store`, `memcpy`, `memmove`,
`memset`) whose accessed block is off `sb` answers alike on both sides, and keeps `MemStrEq` and
`StrBound` when it writes. These are the `Mem`-level premises of the kit's `SS.memRead_mem` and
`SS.memWrite_mem` (`ArgvStrStepKit`).

**What the two sides can differ in.** Only `sb`'s size. An access off `sb` therefore reads:
* its own block's metadata and bytes, which are equal (`meta_ne`, `readBytes_ne`);
* the fixed fields of the blocks its bytes' fragments point to (`Fixed.resolveByte`). These read
  only an address, `unnamed` and `label`, never a size, so they are equal even for fragments into
  `sb` (`MemStrEq.resolveByte`);
* `Mem.reused` of a dead accessed block, which asks whether an alive block's range overlaps it.
  That would see `sb`'s size, so `SbAbove sb m b` (a dead block at `b` ends at or below `sb`'s
  address) is the one extra premise (`MemStrEq.reused`). F6's blocks other than the argv pair lie
  below `argvLow`, which is `sb`'s address, so the lock facts supply it.

**Statements.** `MemStrEq.check`, `loadUB`, `loadViaUB`, `loadReq` (the `memAccess` load arm,
`maskUnread` included) give equal answers; `WriteStr sb f m m'` (success matched with `MemStrEq` and
`StrBound` after, the same error otherwise) holds for `store`, `storeVia`, `memset`, `memmove` and
`memcpy` (`copySrc` included).
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
variable {sb : Nat} {m m' : Mem}

/-- `sb`'s fixed fields differ only in size. -/
theorem MemStrEq.fixedOf (h : MemStrEq sb m m') (b : Nat) :
    ∃ n : Nat → Nat, m'.fixedOf b = (m.fixedOf b).map fun k => { k with size := n (k.size) } := by
  by_cases hb : b = sb
  · obtain ⟨k, k', hk, hk', he⟩ := h.meta_sb
    refine ⟨fun _ => k'.size, ?_⟩
    simp only [Mem.fixedOf, hb, hk, hk', Option.map_some]
    rw [he]
  · refine ⟨id, ?_⟩
    simp only [Mem.fixedOf, h.meta_ne _ hb]
    cases m.meta? b <;> simp

/-- **Bytes resolve alike** on both sides: `resolveByte` reads only the address, `unnamed` and
`label` of a fragment's block, never its size. -/
theorem MemStrEq.resolveByte (h : MemStrEq sb m m') :
    Fixed.resolveByte m'.fixedOf = Fixed.resolveByte m.fixedOf := by
  funext x
  cases x with
  | bits | unspec => rfl
  | frag p i as =>
    obtain ⟨n, hn⟩ := h.fixedOf p.blk
    simp only [Fixed.resolveByte, Fixed.unnamedOf, Fixed.labelOf, hn]
    cases m.fixedOf p.blk <;> rfl

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
variable {sb : Nat} {m m' : Mem}

/-- **A dead accessed block lies below `sb`**: a dead block at `b` of positive size ends at or
below the string block's address (a zero-size block is never reused). Then whether an alive
block has reused it (`Mem.reused`) cannot depend on `sb`'s size, the one field the two sides
differ in. -/
def SbAbove (sb : BlockId) (m : Mem) (b : BlockId) : Prop :=
  ∀ k ks, m.meta? b = some k → m.meta? sb = some ks → k.live = .dead → 0 < k.size →
    k.addr.toNat + k.size ≤ ks.addr.toNat

theorem occupied_any_iff (m : Mem) (f : Layout.Range → Bool) :
    m.occupied.any f = true ↔ ∃ i k, m.meta? i = some k ∧ k.live = .alive ∧ f k.range = true := by
  simp only [Mem.occupied, List.any_map, List.any_filter, List.any_eq_true, Array.mem_toList_iff,
    Array.mem_iff_getElem?, Function.comp, Bool.and_eq_true, decide_eq_true_eq, Mem.meta?]
  constructor
  · rintro ⟨k, ⟨i, hi⟩, hl, hf⟩; exact ⟨i, k, hi, hl, hf⟩
  · rintro ⟨i, k, hi, hl, hf⟩; exact ⟨k, ⟨i, hi⟩, hl, hf⟩

theorem MemStrEq.reused (h : MemStrEq sb m m') {b : BlockId} {k : BlockMeta}
    (hk : m.meta? b = some k) (hlow : SbAbove sb m b) : m'.reused k = m.reused k := by
  by_cases hd : k.live = .dead
  · unfold Mem.reused
    simp only [hd, beq_self_eq_true, Bool.true_and]
    rcases Nat.eq_zero_or_pos k.size with h0 | hpos
    · have hz : ∀ mm : Mem, (mm.occupied.any fun r =>
          !decide (Layout.Disjoint k.addr.toNat k.size r)) = false := by
        intro mm
        simp [Layout.Disjoint, h0]
      rw [hz, hz]
    obtain ⟨ks, ks', hks, hks', he⟩ := h.meta_sb
    have hlo := hlow k ks hk hks hd hpos
    have hsb : ∀ n, Layout.Disjoint k.addr.toNat k.size ⟨ks.addr.toNat, n⟩ := by
      intro n; simp only [Layout.Disjoint]; omega
    apply Bool.eq_iff_iff.mpr
    rw [occupied_any_iff, occupied_any_iff]
    constructor
    · rintro ⟨i, k1, h1, hl, hf⟩
      by_cases hi : i = sb
      · subst hi; rw [hks'] at h1; cases h1
        rw [he] at hf; simp only [BlockMeta.range, hsb, decide_true, Bool.not_true] at hf; cases hf
      · exact ⟨i, k1, by rw [← h.meta_ne i hi]; exact h1, hl, hf⟩
    · rintro ⟨i, k1, h1, hl, hf⟩
      by_cases hi : i = sb
      · subst hi; rw [hks] at h1; cases h1
        simp only [BlockMeta.range, hsb, decide_true, Bool.not_true] at hf; cases hf
      · exact ⟨i, k1, by rw [h.meta_ne i hi]; exact h1, hl, hf⟩
  · rw [Mem.reused_of_live_ne hd, Mem.reused_of_live_ne hd]

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
variable {sb : Nat} {m m' : Mem}

/-- **An access check off `sb`** answers alike on both sides (given `SbAbove` for the reuse test). -/
theorem MemStrEq.check (h : MemStrEq sb m m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (n a : Nat) (acc : Mem.Access) :
    m'.check r n a acc = m.check r n a acc := by
  unfold Mem.check
  rw [h.meta_ne _ hb]
  cases hk : m.meta? r.blk with
  | none => rfl
  | some k => simp only [h.reused hk hlow]

/-- The bytes an access off `sb` reads are the same. -/
theorem MemStrEq.bytesOf (h : MemStrEq sb m m') (k : BlockMeta) {r : Ptr} (hb : r.blk ≠ sb)
    (n : Nat) : m'.bytesOf k r n = m.bytesOf k r n := by
  unfold Mem.bytesOf
  rw [h.readBytes_ne hb]

theorem MemStrEq.loadBytes (h : MemStrEq sb m m') (t : Ty) (bs : List Byte) :
    m'.loadBytes t bs = m.loadBytes t bs := by
  unfold Mem.loadBytes Mem.resolveByte
  rw [h.resolveByte]

theorem MemStrEq.loadRefusal (h : MemStrEq sb m m') (t : Ty) (bs : List Byte) :
    Fixed.loadRefusal m'.fixedOf t bs = Fixed.loadRefusal m.fixedOf t bs := by
  unfold Fixed.loadRefusal Fixed.loadHidesAddr Fixed.leafHidesAddr Fixed.ptrHidesAddr
  simp only [h.resolveByte]

/-- **A load off `sb`** answers alike. -/
theorem MemStrEq.loadUB (h : MemStrEq sb m m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (bar : List (Nat × Nat)) (t : Ty) (a : Nat) :
    m'.loadUB bar t (.val r) a = m.loadUB bar t (.val r) a := by
  have hd : Mem.deref (.val r) t.storeSize a = .ok r := rfl
  unfold Mem.loadUB
  simp only [hd, h.check hb hlow, h.bytesOf _ hb, h.loadRefusal, h.loadBytes, bind, Except.bind]

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
variable {sb : Nat} {m m' : Mem}

theorem MemStrEq.spaceCheck (h : MemStrEq sb m m') {r : Ptr} (hb : r.blk ≠ sb) (sp : AccSpace) :
    m'.spaceCheck sp (.val r) = m.spaceCheck sp (.val r) := by
  simp only [Mem.spaceCheck, h.meta_ne _ hb]

theorem MemStrEq.loadViaUB (h : MemStrEq sb m m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (a : Nat) :
    m'.loadViaUB bar sp t (.val r) a = m.loadViaUB bar sp t (.val r) a := by
  unfold Mem.loadViaUB
  split <;> simp only [h.loadUB hb hlow, h.spaceCheck hb]

theorem MemStrEq.foldl_write (h : MemStrEq sb m m') (b : BlockId) (ur : List Nat) :
    MemStrEq sb (ur.foldl (fun mm y => mm.writeBytes b y [Byte.poison]) m)
      (ur.foldl (fun mm y => mm.writeBytes b y [Byte.poison]) m') := by
  induction ur generalizing m m' with
  | nil => exact h
  | cons y ys ih => exact ih (h.writeBytes _ _ _)

theorem meta?_foldl_write (m : Mem) (b : BlockId) (ur : List Nat) (c : BlockId) :
    (ur.foldl (fun mm y => mm.writeBytes b y [Byte.poison]) m).meta? c = m.meta? c := by
  induction ur generalizing m with
  | nil => rfl
  | cons y ys ih => exact ih _

/-- `maskUnread` writes poison bytes into one block, and keeps `MemStrEq`. -/
theorem MemStrEq.maskUnread (h : MemStrEq sb m m') (p : PPtr) (ur : List Nat) :
    MemStrEq sb (m.maskUnread p ur) (m'.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact h
  · split
    · exact h.foldl_write _ _
    · exact h

@[simp] theorem meta?_maskUnread (m : Mem) (p : PPtr) (ur : List Nat) (b : BlockId) :
    (m.maskUnread p ur).meta? b = m.meta? b := by
  unfold Mem.maskUnread
  split
  · rfl
  · split
    · exact meta?_foldl_write _ _ _ _
    · rfl

theorem SbAbove.maskUnread {b : BlockId} (hl : SbAbove sb m b) (p : PPtr) (ur : List Nat) :
    SbAbove sb (m.maskUnread p ur) b := by
  intro k ks hk hks; simp only [meta?_maskUnread] at hk hks; exact hl k ks hk hks

/-- **The load request off `sb`** (`memAccess`'s `.load` arm: `maskUnread` then `loadViaUB`)
answers alike. -/
theorem MemStrEq.loadReq (h : MemStrEq sb m m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (ur : List Nat) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty)
    (a : Nat) :
    (m'.maskUnread (.val r) ur).loadViaUB bar sp t (.val r) a =
      (m.maskUnread (.val r) ur).loadViaUB bar sp t (.val r) a :=
  (h.maskUnread (.val r) ur).loadViaUB hb (hlow.maskUnread _ _) bar sp t a

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
variable {sb : Nat} {m m' : Mem}

/-- **A memory write related across the two sides** (the premise form of `SS.memWrite_mem`): success
on the `"todo"` side gives success on the `file` side at `MemStrEq`, `StrBound` memories; the same
outcome otherwise. -/
def WriteStr (sb : BlockId) (f : Mem → Except Outcome Mem) (m m' : Mem) : Prop :=
  (∀ m1, f m = .ok m1 → ∃ m1', f m' = .ok m1' ∧ MemStrEq sb m1 m1' ∧ StrBound sb m1') ∧
    (∀ e, f m = .error e → f m' = .error e)

theorem StrBound.writeBytes' {m : Mem} (h : StrBound sb m) (b o : Nat) (bs : List Byte) :
    StrBound sb (m.writeBytes b o bs) := h

/-- **A store off `sb`.** -/
theorem MemStrEq.store (h : MemStrEq sb m m') (hB : StrBound sb m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (t : Ty) (v : Val) (a : Nat) :
    WriteStr sb (fun x => x.store t (.val r) v a) m m' := by
  have hd : Mem.deref (.val r) t.storeSize a = .ok r := rfl
  have hc' := h.check hb hlow t.storeSize a .write
  unfold WriteStr Mem.store
  simp only [hd]
  cases hc : m.check r t.storeSize a .write with
  | error e =>
    by_cases h1 : t.storable <;> by_cases h2 : t.admits v <;>
      simp [h1, h2, bind, Except.bind, hc, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw, hc']
  | ok k =>
    by_cases h1 : t.storable <;> by_cases h2 : t.admits v <;>
      simp [h1, h2, bind, Except.bind, pure, Except.pure, hc, throw, throwThe, MonadExcept.throw,
        MonadExceptOf.throw, hc']
    all_goals exact ⟨h.writeBytes _ _ _, hB⟩

/-- **A store through a space off `sb`.** -/
theorem MemStrEq.storeVia (h : MemStrEq sb m m') (hB : StrBound sb m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (sp : AccSpace) (t : Ty) (v : Val) (a : Nat) :
    WriteStr sb (fun x => x.storeVia sp t (.val r) v a) m m' := by
  have hs := h.store hB hb hlow t v a
  unfold WriteStr at hs
  unfold WriteStr Mem.storeVia
  split
  · exact hs
  · simp only [h.spaceCheck hb]
    cases m.spaceCheck sp (.val r) with
    | error e => simp [bind, Except.bind]
    | ok u => simpa [bind, Except.bind] using hs

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
variable {sb : Nat} {m m' : Mem}

/-- **`memset` off `sb`.** -/
theorem MemStrEq.memset (h : MemStrEq sb m m') (hB : StrBound sb m') {r : Ptr} (hb : r.blk ≠ sb)
    (hlow : SbAbove sb m r.blk) (v : PVal 8) (len : Nat) :
    WriteStr sb (fun x => x.memset (.val r) v len) m m' := by
  have hd : Mem.deref (.val r) len 1 = .ok r := rfl
  have hc' := h.check hb hlow len 1 .write
  unfold WriteStr Mem.memset
  by_cases h0 : len = 0
  · simp [h0, pure, Except.pure]; exact ⟨h, hB⟩
  · simp only [h0, hd, hc', bind, Except.bind]
    cases m.check r len 1 .write with
    | error e => simp
    | ok k => simp [pure, Except.pure]; exact ⟨h.writeBytes _ _ _, hB⟩

/-- **`memmove` off `sb`** (both operands). -/
theorem MemStrEq.memmove (h : MemStrEq sb m m') (hB : StrBound sb m') {d s : Ptr}
    (hd : d.blk ≠ sb) (hs : s.blk ≠ sb) (hld : SbAbove sb m d.blk) (hls : SbAbove sb m s.blk)
    (len : Nat) : WriteStr sb (fun x => x.memmove (.val d) (.val s) len) m m' := by
  have e1 : Mem.deref (.val d) len 1 = .ok d := rfl
  have e2 : Mem.deref (.val s) len 1 = .ok s := rfl
  unfold WriteStr Mem.memmove
  by_cases h0 : len = 0
  · simp [h0]; exact ⟨h, hB⟩
  · simp only [h0, e1, e2, h.check hd hld, h.check hs hls, bind, Except.bind]
    cases m.check d len 1 .write with
    | error e => simp
    | ok kd =>
      cases m.check s len 1 .read with
      | error e => simp
      | ok ks =>
        simp only [pure, Except.pure, h.bytesOf ks hs]
        simp; exact ⟨h.writeBytes _ _ _, hB⟩

theorem MemStrEq.copySrc (h : MemStrEq sb m m') {s : Ptr} (hs : s.blk ≠ sb)
    (hls : SbAbove sb m s.blk) (kd : BlockMeta) (d : Ptr) (len : Nat) :
    m'.copySrc kd d s len = m.copySrc kd d s len := by
  unfold Mem.copySrc
  rw [h.check hs hls, h.meta_ne _ hs]
  cases m.check s len 1 .read with
  | ok ks => rfl
  | error e =>
    cases hk : m.meta? s.blk with
    | none => rfl
    | some ks => simp only [h.reused hk hls]

/-- **`memcpy` off `sb`** (both operands). -/
theorem MemStrEq.memcpy (h : MemStrEq sb m m') (hB : StrBound sb m') {d s : Ptr}
    (hd : d.blk ≠ sb) (hs : s.blk ≠ sb) (hld : SbAbove sb m d.blk) (hls : SbAbove sb m s.blk)
    (len : Nat) : WriteStr sb (fun x => x.memcpy (.val d) (.val s) len) m m' := by
  have e1 : Mem.deref (.val d) len 1 = .ok d := rfl
  have e2 : Mem.deref (.val s) len 1 = .ok s := rfl
  unfold WriteStr Mem.memcpy
  by_cases h0 : len = 0
  · simp [h0]; exact ⟨h, hB⟩
  · simp only [h0, e1, e2, h.check hd hld, bind, Except.bind]
    cases m.check d len 1 .write with
    | error e => simp
    | ok kd =>
      simp only [h.copySrc hs hls]
      cases m.copySrc kd d s len with
      | error e => simp
      | ok ks =>
        simp only [h.bytesOf ks hs]
        by_cases h1 : d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
            s.off.toNat < d.off.toNat + len
        · simp [h1]
        · by_cases h2 : Mem.addrOverlap ks kd d s len
          · simp [h1, h2]
          · simp only [h1, h2, ite_false]
            simp [pure, Except.pure]; exact ⟨h.writeBytes _ _ _, hB⟩

end Equiv.Whole.ArgvStrEq

/-! ## The `.mem` bundle and the piece's statement -/

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **The `.mem` bundle** at the `"todo"` configuration `x` (module docstring).
* `acc`: at a function frame, every access operand of the head instruction (`accOpds`: a load's or
  a store's pointer, `memcpy`'s and `memmove`'s two pointers, `memset`'s pointer) that evaluates
  gives a pointer with provenance off `sb`, whose block, if dead, ends at or below `sb`'s address
  (`SbAbove`), or poison (UB on both sides, before any memory is read). The first are the
  premises of `MemStrEq.check`, `loadReq`, `storeVia`, `memset`, `memmove` and `memcpy`. From the
  lock facts: `memAcc_of_facts` (F3 `acc.inst`'s `AccOffP`, F5 `low`).
* `free`: the state is on the effect checks' fast path (`StG.accessFree`: no activation narrows the
  memory rights, no tagged block), so `checkInstEffect`, `checkRead` and `checkEffect` read nothing.
  `ArgvStrEq` keeps every field but the memory, so the `file` side is on it too.

The operands' plainness (`OpdPlain`, so that they evaluate alike) is not here: it is static,
`CorrP`'s (`InstRel.load`/`.store`'s `OpdRel`, `CallRel`'s arguments). -/
structure MemStrHyp (m : Module) (sb : BlockId) (o : Orc) (x : MCfg) : Prop where
  acc : ∀ (fr : FnFrame) (st : List CallFrame) (i : Inst),
    x.1 = .exec (.fn fr) st → headInst m fr = some i →
    ∀ op ∈ accOpds i, ∀ v, OpdVal o x.2 fr.env op v →
      (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb x.2.mem r.blk) ∨ v = .ptr .poison
  free : x.2.accessFree = true

/-- **The `.mem` piece from its bundle** (the statement `stepStrOn_mem_of` proves): if every
reached `.mem` configuration of the `"todo"` run satisfies `MemStrHyp`, then `StepStrOn .mem`. -/
def MemStrOfStmt : Prop :=
  (∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x → strKind m x.1 = .mem →
        MemStrHyp m s1.mem.blocks.size (oracleOf6 p m "todo") x) →
  StepStrOn .mem

end Equiv.Whole.ArgvStrEq
