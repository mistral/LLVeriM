import LLVM2Lean.Tests.CaseStudies.F3.RingBufferIR
import LLVM2Lean.IR.Own.Struct
import LLVM2Lean.IR.Own.ListSeg
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.PolicyCall
import LLVM2Lean.IR.Own.Policy
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.WriterPair

/-!
# F3 `ring_buffer`, ported: `ring_push` and `ring_pop` over owned memory

The module `ringMod` and the definitions of the card's statements (`Rep`, `PostP`, `PostQ`, …) are
in `LLVM2Lean/Tests/CaseStudies/F3/RingBufferIR.lean`; the card (`LLVM2Lean/Tests/CaseStudies/F3/RingBuffer.lean`) reads its
statements from here.

**The ring owned** (`ownOut`, `IR/Own/Bytes.lean`; its fields' lemmas in `IR/Own/Struct.lean`):
the struct's first 20 bytes (`buf`, `head`, `count`, `cap`; the 4 bytes of padding are not read)
with the values `fs`, and the buffer's `cap` slots with the values `fb`, both whatever they hold,
in two blocks. Each field is a fact on the owned values over a snapshot of the global part
(`RingO`: the `buf` field reads as the buffer's pointer, `head`, `count = |q|` and `cap` as
integers, the queue's slots as its elements); the guards are facts on the caller's memory
(`RingG`).

**The walk**: each block by `llvm_lvcgen` over the owned cells, one specification per field it
reads or writes (`ltripleL_loadInt_ownOut`, `ltripleL_loadPtr_ownOut_base`,
`ltripleL_storeCells_ownOut`) with the field's guard and bounds given, the effect checks by the
access policy (`ltripleL_checkInstEffect_pol`): the reads through `%r` pass, its writes are noted
(`memory(write, argmem: readwrite)` and `writeonly %out` make the activation track its writes,
`polPass_noted`), and so is the store through the buffer pointer read from the struct
(`admitsWritePtr_foreign`). The walks close every goal themselves: the measure by label
(`μP_0`, …), the `urem`'s divisor not zero (`RingO.cap_ne`), the room of each `getelementptr`
(`PushInv.room`, `PopInv.room`) and the branches' ends (`PushEnd.room`, `PopEnd.cons`, …). The
loads and stores are irreducible in the walks, so a specification for another field fails at once.

**The original statements** (`ring_push_spec`, `ring_pop_spec`, `ring_inv`, `ring_fifo` and the
push sides) from the native contracts, with `Mem.Wf` at the call: the ring as loads see it (`Rep`)
gives its cells owned with what the memory holds (`own_ring_of_rep`); the call writes only the
struct and the buffer, and `*out` for `ring_pop` (`triple_of_ltripleL_writerP`), and outside the
fields it stores the struct keeps its values (`KeepsOut`), so it writes only `wpush` or `wpop`;
the ring owned at the return is the ring as loads see it (`rep_of_own`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel BenchProofs.B2

namespace CaseStudies.Ported.F3.RingBuffer

open CaseStudies.F3.RingBuffer

/-! ## The ring owned -/

/-- **No fragment of a pointer based on a parameter** (`argFragByte`) in the cells
`[q + lo, q + hi)` of `f`: an integer load of them reads no address a live `captures` keeps. -/
def NoArgIn (f : BlockId × Nat → Option Byte) (q : Ptr) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ c, f (q.blk, q.off.toNat + i) = some c → argFragByte c = false

section
variable [Who]

/-- **The ring's facts over owned values** (`fs` the struct's, `fb` the buffer's), read over the
global part `g`: the `buf` field holds `b`, `head`, `count = |q|` and `cap` as given, the `i`-th
element of the queue in slot `(head + i) % cap`; `head < cap`, `|q| ≤ cap < 2³¹`. -/
structure RingO (g : Glob) (p b : Ptr) (head cap : BitVec 32) (q : List (BitVec 32))
    (fs fb : BlockId × Nat → Option Byte) : Prop where
  bufp : ptrAns g p fs = .val b
  hd : loadAns g (.int 32) (p.add 8) fs .alive = .int 32 (.val head)
  cnt : loadAns g (.int 32) (p.add 12) fs .alive = .int 32 (.val (BitVec.ofNat 32 q.length))
  cp : loadAns g (.int 32) (p.add 16) fs .alive = .int 32 (.val cap)
  slots : ∀ i (h : i < q.length), loadAns g (.int 32)
    (b.add ((head.toNat + i) % cap.toNat * 4)) fb .alive = .int 32 (.val q[i])
  hlt : head.toNat < cap.toNat
  qle : q.length ≤ cap.toNat
  capb : cap.toNat < 2 ^ 31
  /-- The bytes of `head`, `count` and `cap` hold no argument-pointer fragment (loads ask it). -/
  nfs : NoArgIn fs p 8 20
  /-- Nor do the buffer's slots (the load of the front slot asks it). -/
  nfb : NoArgIn fb b 0 (cap.toNat * 4)

/-- **The ring's guards in the memory `m₀`**: room for the struct, the `buf` field readable, the
integer fields and the buffer's slots writable, the buffer in another block. -/
structure RingG (m₀ : Mem) (p b : Ptr) (cap : BitVec 32) : Prop where
  room : Room m₀ p 24
  bufG : AccessOK (globOf m₀) p 8 8 .read
  hdG : AccessOK (globOf m₀) (p.add 8) 4 8 .write
  cntG : AccessOK (globOf m₀) (p.add 12) 4 4 .write
  cpG : AccessOK (globOf m₀) (p.add 16) 4 8 .write
  slotsG : IntsOK m₀ 32 b 4 cap.toNat .write
  disj : b.blk ≠ p.blk

/-- **The ring owned**: the struct's 20 bytes and the buffer's `cap` slots, whatever they hold. -/
def ownRing (p b : Ptr) (cap : BitVec 32) (fs fb : BlockId × Nat → Option Byte) : LProp :=
  ownOut p 20 fs ∗ ownOut b (cap.toNat * 4) fb

end

section
variable {w : Who}
variable {g : Glob} {m₀ : Mem} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
  {fs fb : BlockId × Nat → Option Byte}

theorem RingO.retag (h : RingO g p b head cap q fs fb) (T : List Root) :
    RingO g { p with tags := T } b head cap q fs fb :=
  ⟨h.bufp, h.hd, h.cnt, h.cp, h.slots, h.hlt, h.qle, h.capb, h.nfs, h.nfb⟩

theorem RingG.retag (h : RingG m₀ p b cap) (T : List Root) (hT : p.MasksKept { p with tags := T }) :
    RingG m₀ { p with tags := T } b cap :=
  ⟨h.room, h.bufG.retag_kept rfl rfl hT, h.hdG.retag_kept rfl rfl hT, h.cntG.retag_kept rfl rfl hT,
    h.cpG.retag_kept rfl rfl hT, h.slotsG, h.disj⟩

theorem RingG.pnw (h : RingG m₀ p b cap) : p.off.toNat + 24 < 2 ^ 64 := by
  obtain ⟨-, k, -, -, h2⟩ := h.room; omega

theorem RingG.bnw (h : RingG m₀ p b cap) : b.off.toNat + cap.toNat * 4 < 2 ^ 64 := by
  have := h.slotsG.lt; simp only [Ty.storeSize_int] at this; omega

theorem RingG.off (h : RingG m₀ p b cap) {d : Nat} (hd : d ≤ 24) :
    (p.add d).off.toNat = p.off.toNat + d :=
  Ptr.add_off_toNat p (by have := h.pnw; omega)

theorem s4 : (Ty.int 32).storeSize = 4 := rfl

/-- **An `i32` field of cells with no argument-pointer fragment** (`ltripleL_loadInt_ownOut`'s
`hb`). -/
theorem NoArgIn.at {f : BlockId × Nat → Option Byte} {q : Ptr} {lo hi d : Nat}
    (h : NoArgIn f q lo hi) (hlo : lo ≤ d) (hhi : d + (Ty.int 32).storeSize ≤ hi)
    (hnw : q.off.toNat + hi < 2 ^ 64) :
    ∀ i < (Ty.int 32).storeSize, ∀ c, f ((q.add d).blk, (q.add d).off.toNat + i) = some c →
      argFragByte c = false := by
  rw [s4] at hhi
  intro i hi c hc
  rw [s4] at hi
  rw [Ptr.add_blk, Ptr.add_off_toNat q (d := d) (by omega), Nat.add_assoc] at hc
  exact h (d + i) (by omega) (by omega) c hc

/-- **An `i32` store keeps cells free of argument-pointer fragments**: its bytes are data. -/
theorem NoArgIn.store {f : BlockId × Nat → Option Byte} {q : Ptr} {lo hi : Nat}
    (h : NoArgIn f q lo hi) (r : Ptr) (x : BitVec 32) :
    NoArgIn (storeCells r (.int 32) (.int 32 (.val x)) f) q lo hi := by
  intro i h1 h2 c hc
  simp only [storeCells] at hc
  split at hc
  · exact argFragByte_of_frag (intBytes_noFrag 32 [x] c
      (by simpa [intBytes] using List.mem_of_getElem? hc))
  · exact h i h1 h2 c hc

/-- **Stored bytes with no argument-pointer fragment, as cells** (`own_ring_of_rep`). -/
theorem NoArgIn.of_stored {m : Mem} {q q' : Ptr} {lo hi n : Nat} (hb : q'.blk = q.blk)
    (ho : q'.off.toNat = q.off.toNat + lo) (hhi : hi ≤ lo + n)
    (h : NoArgFrag (storedBytes m q' n)) : NoArgIn (fun l => m.contents[l]?) q lo hi := by
  intro i h1 h2 c hc
  apply h c
  simp only [storedBytes, List.mem_map, List.mem_range]
  refine ⟨i - lo, by omega, ?_⟩
  rw [hb, ho, show q.off.toNat + lo + (i - lo) = q.off.toNat + i by omega]
  simp only at hc
  simp [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, hc]

/-- `a % c` for `a < 2c`, without `%`. -/
theorem mod_two {a c : Nat} (h : a < 2 * c) : a % c = if a < c then a else a - c := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The slot `ring_push` fills**: `zext ((head + count) urem cap)`, without wrapping. -/
theorem idx_eq {head cap : BitVec 32} {L : Nat} (hh : head.toNat < cap.toNat) (hL : L ≤ cap.toNat)
    (hc : cap.toNat < 2 ^ 31) :
    (BitVec.setWidth 64 ((head + BitVec.ofNat 32 L).umod cap)).toNat =
      (head.toNat + L) % cap.toNat := by
  have h1 : (head + BitVec.ofNat 32 L).toNat = head.toNat + L := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := L) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_setWidth]
  change ((head + BitVec.ofNat 32 L) % cap).toNat % 2 ^ 64 = _
  rw [BitVec.toNat_umod, h1]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega))

theorem ofNat_succ (L : Nat) : BitVec.ofNat 32 L + 1#32 = BitVec.ofNat 32 (L + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

/-- Two different slots of the buffer are disjoint. -/
theorem slot_disj {b : Ptr} {i j N : Nat} (hi : i < N) (hj : j < N) (hne : i ≠ j)
    (hnw : b.off.toNat + N * 4 < 2 ^ 64) :
    (b.add (i * 4)).blk ≠ (b.add (j * 4)).blk ∨
      (b.add (i * 4)).off.toNat + (Ty.int 32).storeSize ≤ (b.add (j * 4)).off.toNat ∨
      (b.add (j * 4)).off.toNat + (Ty.int 32).storeSize ≤ (b.add (i * 4)).off.toNat := by
  have hi4 := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hi)
  have hj4 := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hi4 hj4
  rw [Ptr.add_off_toNat b (by omega), Ptr.add_off_toNat b (by omega), s4]
  right
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left
    have := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  · right
    have := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

/-- **A push's two stores keep the ring's facts**, with `x` at the back: the slot
`(head + |q|) % cap`, which holds no element of `q` (`|q| < cap`), then the count. -/
theorem RingO.push (h : RingO g p b head cap q fs fb) (hG : RingG m₀ p b cap)
    (hlt : q.length < cap.toNat) (x : BitVec 32) :
    RingO g p b head cap (q ++ [x])
      (storeCells (p.add 12) (.int 32) (.int 32 (.val (BitVec.ofNat 32 q.length + 1#32))) fs)
      (storeCells (b.add ((head.toNat + q.length) % cap.toNat * 4)) (.int 32) (.int 32 (.val x))
        fb) := by
  have o0 : p.off.toNat + 0 = p.off.toNat := rfl
  have o8 := hG.off (d := 8) (by decide)
  have o12 := hG.off (d := 12) (by decide)
  have o16 := hG.off (d := 16) (by decide)
  have hcap : 0 < cap.toNat := by have := h.hlt; omega
  have hbn := hG.bnw
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, h.hlt, by simp; omega, h.capb, h.nfs.store _ _,
    h.nfb.store _ _⟩
  · rw [← h.bufp]
    exact ptrAns_storeCells_disj (Or.inr (Or.inl (by rw [o12]; omega)))
  · rw [← h.hd, loadAns_storeCells_disj (Or.inr (Or.inl (by rw [o8, o12, s4]; omega)))]
  · rw [loadAns_storeCells_same rfl rfl, ofNat_succ]; simp
  · rw [← h.cp, loadAns_storeCells_disj (Or.inr (Or.inr (by rw [o12, o16, s4]; omega)))]
  · simp only [List.length_append, List.length_singleton] at hi
    have hk := Nat.mod_lt (head.toNat + i) hcap
    have hj := Nat.mod_lt (head.toNat + q.length) hcap
    by_cases hiL : i < q.length
    · rw [List.getElem_append_left hiL, ← h.slots i hiL]
      have hne : (head.toNat + i) % cap.toNat ≠ (head.toNat + q.length) % cap.toNat := by
        have := h.hlt
        rw [mod_two (a := head.toNat + i) (by omega), mod_two (a := head.toNat + q.length) (by omega)]
        split <;> split <;> omega
      exact loadAns_storeCells_disj (slot_disj hk hj hne hbn)
    · obtain rfl : i = q.length := by omega
      simp only [List.getElem_concat_length]
      exact loadAns_storeCells_same rfl rfl

end

/-! ## `ring_push` -/

section
variable [Who]

/-- **The state inside a call of `ring_push`** (function `g`) from `s₀`, an unattributed caller,
`p` the pointer it received: inside the call with the caller's blocks kept (`InCallG`), the loads
through `p` passing (`ArgPass`), its stores noted (`ArgNote`: `memory(write, …)` makes the
activation track its writes), and the top activation admitting a write based on no parameter (the
store through `b`, without root). -/
structure PushInv (g : FnId) (s₀ : St) (p b : Ptr) (s : St) : Prop where
  inG : InCallG g s₀ s
  passR : ArgPass 0 false p s
  noteR : ArgNote 0 p s
  u : s₀.untaggedFree = true
  top : ∃ a, s.acts = a :: s₀.acts ∧ a.admitsWrite [] = true
  bt : b.tags = []
  /-- The caller's state has no `errno` object (`Addrs.errno`), so neither has the call's
  (`PushInv.errno`). -/
  errno₀ : s₀.addrs.errno = none

/-- **What the ring holds after a push**: the facts of `pushQ` over the end values, the struct's
values kept outside the `count` field. -/
def PushEnd (g : Glob) (p b : Ptr) (head cap x : BitVec 32) (q : List (BitVec 32))
    (fs fs' fb' : BlockId × Nat → Option Byte) : Prop :=
  RingO g p b head cap (pushQ cap x q) fs' fb' ∧ KeepsOut p 20 12 4 fs fs'

/-- The cut map of `ring_push`; labels 0 `%entry`, 1 `%if.end`, 2 `%return`. -/
def cutP (g : FnId) (s₀ : St) (p b : Ptr) (head cap x : BitVec 32) (q : List (BitVec 32))
    (fs fb : BlockId × Nat → Option Byte) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val p), .int 32 (.val x)] ∧ PushInv g s₀ p b s ∧
      (ownOut p 20 fs ∗ ownOut b (cap.toNat * 4) fb) r
  | (1, ρ), _, s, _, r => ((∃ c, ρ = #[.ptr (.val p), .int 32 (.val x), .ptr (.val (p.add 12)),
      .int 32 (.val (BitVec.ofNat 32 q.length)), .ptr (.val (p.add 16)), .int 32 (.val cap), c]) ∧
      q.length < cap.toNat) ∧ PushInv g s₀ p b s ∧ (ownOut p 20 fs ∗ ownOut b (cap.toNat * 4) fb) r
  | (2, ρ), _, s, _, r => ∃ c v fs' fb', ρ = #[.ptr (.val p), .int 32 (.val x),
      .ptr (.val (p.add 12)), .int 32 (.val (BitVec.ofNat 32 q.length)), .ptr (.val (p.add 16)),
      .int 32 (.val cap), c, .int 32 (.val v)] ∧ v = pushV cap q ∧
      PushEnd (globOf s₀.mem) p b head cap x q fs fs' fb' ∧ PushInv g s₀ p b s ∧
      (ownOut p 20 fs' ∗ ownOut b (cap.toNat * 4) fb') r
  | _, _, _, _, _ => False

/-- The measure of both functions (labels 0 `%entry`, 1 `%if.end`, 2 `%return`). -/
def μP : Label × Env → Nat
  | (0, _) => 2
  | (1, _) => 1
  | _ => 0

end

/-! The measure by label, for the walk's normal form: each decrease is then a numeral's. -/
theorem μP_0 (ρ : Env) : μP (0, ρ) = 2 := rfl
theorem μP_1 (ρ : Env) : μP (1, ρ) = 1 := rfl
theorem μP_2 (ρ : Env) : μP (2, ρ) = 0 := rfl

attribute [local irreducible] μP

section
variable {w : Who}
variable {g : FnId} {s₀ s : St} {p b : Ptr}

theorem PushInv.top' (h : PushInv g s₀ p b s) : TopFrameEmpty s.mem := h.inG.frame

theorem PushInv.kept (h : PushInv g s₀ p b s) : GuardsKept s₀.mem s.mem :=
  .of_blocks h.inG.blocks

/-- The call's state has no `errno` object (`PushInv.errno₀`, `InCallR`'s `errno`). -/
theorem PushInv.errno (h : PushInv g s₀ p b s) : s.addrs.errno = none :=
  h.inG.inCall.errno.trans h.errno₀

/-- A noted write keeps the state inside the call: only the top activation's record changes. -/
theorem PushInv.note (h : PushInv g s₀ p b s) (q : Ptr) (n : Nat) :
    PushInv g s₀ p b (s.noteWriteAt q n) := by
  obtain ⟨a, hs, ha⟩ := h.top
  have hρ := noteWriteVia_single s q n
  obtain ⟨w', hw'⟩ := St.noteWriteVia_acts (a := a) (w := a.written) (rest := s₀.acts)
    (hs.trans (by cases a; rfl)) h.u #[.ptr (.val q)] 0 n
  rw [hρ] at hw'
  obtain ⟨hm, hact, ht, hnx⟩ := noteWriteAt_fields s q n
  refine ⟨h.inG.of_acts_tail hm hact ht hnx (by rw [hw', hs]; rfl), ?_, ?_, h.u, ⟨_, hw', ha⟩,
    h.bt, h.errno₀⟩
  · rw [← hρ]; exact h.passR.noteWriteVia _ _ _
  · rw [← hρ]; exact h.noteR.noteWriteVia _ _ _

/-- An owned store keeps the state inside the call: it keeps the global part. -/
theorem PushInv.keep (g : FnId) (s₀ : St) (p b : Ptr) :
    ∀ s m, PushInv g s₀ p b s → glob m = glob (stL.get s) → PushInv g s₀ p b (stL.set m s) :=
  fun _ _ h hg => ⟨h.inG.of_glob hg, h.passR.of_acts rfl, h.noteR.of_acts rfl rfl, h.u, h.top,
    h.bt, h.errno₀⟩

/-- The loads through `p` pass the policy with the state unchanged. -/
theorem PushInv.polR (h : PushInv g s₀ p b s) (k n : Nat) :
    PolPass (PushInv g s₀ p b) s (p.add k) n false :=
  polPass_of_passesPtr h n ((h.passR.toR (StG.errnoAt_of_none h.errno)).passesPtr
      (Ptr.add_tags p k) rfl)

theorem PushInv.polR0 (h : PushInv g s₀ p b s) (n : Nat) :
    PolPass (PushInv g s₀ p b) s p n false :=
  polPass_of_passesPtr h n ((h.passR.toR (StG.errnoAt_of_none h.errno)).passesPtr rfl rfl)

/-- The stores through `p` pass the policy, noted. -/
theorem PushInv.polW (h : PushInv g s₀ p b s) (k n : Nat) :
    PolPass (PushInv g s₀ p b) s (p.add k) n true := by
  obtain ⟨hA, q', hρ, hadm⟩ := h.noteR.effectNoted (ρ := #[.ptr (.val (p.add k))]) (lvl := 0) rfl
    (Ptr.add_tags p k) (StG.errnoAt_of_none h.errno)
  cases hρ
  exact polPass_noted n hA hadm (h.note _ n)

/-- The stores through the buffer pointer (no root) pass the policy, noted. -/
theorem PushInv.polB (h : PushInv g s₀ p b s) (j n : Nat) :
    PolPass (PushInv g s₀ p b) s (b.add j) n true := by
  have hA := (h.noteR.effectNoted (ρ := #[.ptr (.val p)]) (lvl := 0) rfl rfl
    (StG.errnoAt_of_none h.errno)).1
  obtain ⟨a, hs, ha⟩ := h.top
  exact polPass_noted n hA (admitsWritePtr_foreign hs h.u ha (by rw [Ptr.add_tags]; exact h.bt)
    (StG.errnoAt_of_none h.errno))
    (h.note _ n)

/-- Room the caller's memory gives, in the state (a `getelementptr`'s side condition). -/
theorem PushInv.room (h : PushInv g s₀ p b s) {q : Ptr} {n d : Nat} (hr : Room s₀.mem q n)
    (hd : d ≤ n) : Room s.mem q d :=
  Room.mono (h.kept.room hr) hd

/-- A pointer with room in the caller's memory has an address in the state. -/
theorem PushInv.addr (h : PushInv g s₀ p b s) {q : Ptr} {n : Nat} (hr : Room s₀.mem q n) :
    (PPtr.addr? s.mem (PPtr.val q)).isSome = true := by
  obtain ⟨-, k, hk, -⟩ := h.kept.room hr
  simp [Mem.addrOf, hk]

end

section
variable [Who]

/-- A block of `ring_push` from the cut map: to the cut map at a jump, the measure down, or to the
return. -/
abbrev BTP (mdl : Module) (g : FnId) (s₀ : St) (p b : Ptr) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (fs fb : BlockId × Nat → Option Byte) (call : CallTarget → M Ret)
    (l : Label) (ρ : Env) : Prop :=
  LTriple stL (fnBody {} mdl call g ringMod.f1 (l, ρ)).run (cutP g s₀ p b head cap x q fs fb (l, ρ))
    (fun r => match r with
      | .error j' => fun o s h r => μP j' < μP (l, ρ) ∧ cutP g s₀ p b head cap x q fs fb j' o s h r
      | .ok v => fun _ s _ r => (v = .ret (.int 32 (.val (pushV cap q))) ∧ KeptG s₀ s) ∧
          ∃ fs' fb', PushEnd (globOf s₀.mem) p b head cap x q fs fs' fb' ∧ ownRing p b cap fs' fb' r)
    (fun _ _ _ _ => False) DivPost.total

end

section Blocks
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (p b : Ptr) (head cap x : BitVec 32)
  (q : List (BitVec 32)) (fs fb : BlockId × Nat → Option Byte) (call : CallTarget → M Ret)

/-- The count field read as a number: equal to `cap`. -/
theorem len_eq_of {L : Nat} {cap : BitVec 32} (hL : L ≤ cap.toNat) (hc : cap.toNat < 2 ^ 31)
    (h : (BitVec.ofNat 32 L == cap) = true) : L = cap.toNat := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h); simp at this; omega

theorem len_zero_of {L : Nat} {cap : BitVec 32} (hL : L ≤ cap.toNat) (hc : cap.toNat < 2 ^ 31)
    (h : (BitVec.ofNat 32 L == 0#32) = true) : L = 0 := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h); simp at this; omega

theorem len_lt_of {L : Nat} {cap : BitVec 32} (hL : L ≤ cap.toNat)
    (h : ¬(BitVec.ofNat 32 L == cap) = true) : L < cap.toNat := by
  rcases Nat.lt_or_eq_of_le hL with h' | h'
  · exact h'
  · exact absurd (by rw [h']; simp) h

/-! The facts the walks of `ring_push`'s blocks close their goals with (`llvm_lvcgen … using`):
each from the ring's facts and the branch's test, as the walk leaves them. -/

theorem RingO.len_lt {g : Glob} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb)
    (h : ¬(BitVec.ofNat 32 q.length == cap) = true) : q.length < cap.toNat :=
  len_lt_of hO.qle h

theorem pushV_full {g : Glob} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb)
    (h : (BitVec.ofNat 32 q.length == cap) = true) : 0#32 = pushV cap q := by
  simp [pushV, len_eq_of hO.qle hO.capb h]

theorem pushV_room {cap : BitVec 32} {q : List (BitVec 32)} (h : q.length < cap.toNat) :
    1#32 = pushV cap q := by
  simp [pushV, h]

theorem PushEnd.full {g : Glob} {p b : Ptr} {head cap x : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb)
    (h : (BitVec.ofNat 32 q.length == cap) = true) : PushEnd g p b head cap x q fs fs fb := by
  have hq : pushQ cap x q = q := by simp [pushQ, len_eq_of hO.qle hO.capb h]
  exact ⟨by rw [hq]; exact hO, KeepsOut.refl _ _ _ _ _⟩

theorem PushEnd.room {g : Glob} {m₀ : Mem} {p b : Ptr} {head cap x : BitVec 32}
    {q : List (BitVec 32)} {fs fb : BlockId × Nat → Option Byte}
    (hO : RingO g p b head cap q fs fb) (hG : RingG m₀ p b cap) (hlt : q.length < cap.toNat) :
    PushEnd g p b head cap x q fs
      (storeCells (p.add 12) (.int 32) (.int 32 (.val (BitVec.ofNat 32 q.length + 1#32))) fs)
      (storeCells
        (b.add ((BitVec.setWidth 64 ((head + BitVec.ofNat 32 q.length).umod cap)).toNat * 4))
        (.int 32) (.int 32 (.val x)) fb) := by
  have hq : pushQ cap x q = q ++ [x] := by simp [pushQ, hlt]
  unfold PushEnd
  rw [hq, idx_eq hO.hlt hO.qle hO.capb]
  exact ⟨hO.push hG hlt x, KeepsOut.store (KeepsOut.refl _ _ _ _ _) (by decide) (by decide)
    (by have := hG.pnw; omega) (by decide)⟩

/-- `cap` is not zero (the `urem`'s divisor). -/
theorem RingO.cap_ne {g : Glob} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb) :
    (cap == 0#32) = false := by
  have := hO.hlt
  cases h : cap == 0#32
  · rfl
  · rw [beq_iff_eq.mp h] at this; simp at this

attribute [local irreducible] loadInt memRead pushV pushQ PushEnd in
theorem pushBlk0 (hO : RingO (globOf s₀.mem) p b head cap q fs fb) (hG : RingG s₀.mem p b cap)
    (ρ : Env) : BTP mdl g s₀ p b head cap x q fs fb call 0 ρ := by
  have hpn : p.off.toNat + 20 < 2 ^ 64 := by have := hG.pnw; omega
  have hRp : Room s₀.mem p 24 := hG.room
  llvm_lvcgen [cutP, μP_0, μP_1, μP_2, hO.cnt, hO.cp]
    specs [ltripleL_checkInstEffect_pol (Φ := PushInv g s₀ p b),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 12) (a := 4)
        (by decide) (PushInv g s₀ p b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.cntG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.cnt)
        (hb := hO.nfs.at (d := 12) (by decide) (by decide) hpn),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 16) (a := 8)
        (by decide) (PushInv g s₀ p b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.cpG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.cp)
        (hb := hO.nfs.at (d := 16) (by decide) (by decide) hpn)]
    using PushInv.polR, PushInv.room, RingO.len_lt, pushV_full, PushEnd.full

attribute [local irreducible] Ptr.add memWrite Mem.store loadInt loadPtr memRead pushV pushQ
  PushEnd in
theorem pushBlk1 (hO : RingO (globOf s₀.mem) p b head cap q fs fb) (hG : RingG s₀.mem p b cap)
    (ρ : Env) : BTP mdl g s₀ p b head cap x q fs fb call 1 ρ := by
  have hix := idx_eq hO.hlt hO.qle hO.capb
  have hjl := Nat.mod_lt (head.toNat + q.length) (show 0 < cap.toNat by have := hO.hlt; omega)
  have hd1 : (BitVec.setWidth 64 ((head + BitVec.ofNat 32 q.length).umod cap)).toNat * 4 +
      (Ty.int 32).storeSize ≤ cap.toNat * 4 := by
    rw [hix, s4]; have := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hjl)
    rw [Nat.succ_mul] at this; omega
  have hRd : (BitVec.setWidth 64 ((head + BitVec.ofNat 32 q.length).umod cap)).toNat * 4 ≤
      cap.toNat * (Ty.int 32).storeSize := by rw [s4] at hd1 ⊢; omega
  have hA : AccessOK (globOf s₀.mem)
      (b.add ((BitVec.setWidth 64 ((head + BitVec.ofNat 32 q.length).umod cap)).toNat * 4)) 4 4
      .write := by rw [hix]; exact hG.slotsG.2 _ hjl
  have hpn : p.off.toNat + 20 < 2 ^ 64 := by have := hG.pnw; omega
  have hRp : Room s₀.mem p 24 := hG.room
  have hRb := hG.slotsG.1
  clear hix hjl
  llvm_lvcgen [cutP, μP_0, μP_1, μP_2, hO.hd, hO.bufp, hO.cnt, hO.cap_ne]
    specs [ltripleL_checkInstEffect_pol (Φ := PushInv g s₀ p b),
      ltripleL_loadPtr_ownOut_base (n := 20) (f := fs) (a := 8) (PushInv g s₀ p b)
        (globOf s₀.mem) (fun _ h => h.kept.accessOK hG.bufG) (hd := by decide) (hnw := hpn)
        (hp := fun _ _ => ⟨_, hO.bufp⟩),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 8) (a := 8)
        (by decide) (PushInv g s₀ p b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.hdG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.hd)
        (hb := hO.nfs.at (d := 8) (by decide) (by decide) hpn),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 12) (a := 4)
        (by decide) (PushInv g s₀ p b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.cntG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.cnt)
        (hb := hO.nfs.at (d := 12) (by decide) (by decide) hpn),
      ltripleL_storeCells_ownOut (q := b) (n := cap.toNat * 4) (f := fb) (t := .int 32)
        (d := (BitVec.setWidth 64 ((head + BitVec.ofNat 32 q.length).umod cap)).toNat * 4)
        (a := 4) (by decide) (hd := hd1) (hnw := hG.bnw) (Φ := PushInv g s₀ p b)
        (hG := fun _ h => h.kept.accessOK hA) (hkeep := PushInv.keep g s₀ p b),
      ltripleL_storeCells_ownOut (q := p) (n := 20) (f := fs) (t := .int 32) (d := 12) (a := 4)
        (by decide) (hd := by decide) (hnw := hpn) (Φ := PushInv g s₀ p b)
        (hG := fun _ h => h.kept.accessOK hG.cntG) (hkeep := PushInv.keep g s₀ p b)]
    using PushInv.polR, PushInv.polR0, PushInv.polW, PushInv.polB, PushInv.room, PushInv.addr,
      pushV_room, PushEnd.room

attribute [local irreducible] pushV pushQ PushEnd in
theorem pushBlk2 (ρ : Env) : BTP mdl g s₀ p b head cap x q fs fb call 2 ρ := by
  have key : ∀ (c : Val) (fs' fb' : BlockId × Nat → Option Byte) (v : BitVec 32),
      (v = 0#32 ∨ v = 1#32) →
      LTriple stL (fnBody {} mdl call g ringMod.f1 (2, ρ)).run
        (fun _ s _ r => ρ = #[.ptr (.val p), .int 32 (.val x), .ptr (.val (p.add 12)),
          .int 32 (.val (BitVec.ofNat 32 q.length)), .ptr (.val (p.add 16)), .int 32 (.val cap), c,
          .int 32 (.val v)] ∧ PushInv g s₀ p b s ∧ ownRing p b cap fs' fb' r)
        (fun r => match r with
          | .error _ => fun _ _ _ _ => False
          | .ok v' => fun _ s _ r => (v' = .ret (.int 32 (.val v)) ∧ KeptG s₀ s) ∧
              ownRing p b cap fs' fb' r)
        (fun _ _ _ _ => False) DivPost.total := by
    intro c fs' fb' v hv
    llvm_lvcgen specs [ltripleL_popFrame_keptG s₀ (PushInv g s₀ p b) (fun _ h => h.inG)]
      using PushInv.top'
  refine (LTriple.exists
    (A := Val × BitVec 32 × (BlockId × Nat → Option Byte) × (BlockId × Nat → Option Byte))
    fun a => LTriple.pure_pre
      (φ := a.2.1 = pushV cap q ∧ PushEnd (globOf s₀.mem) p b head cap x q fs a.2.2.1 a.2.2.2)
      fun hE => (key a.1 a.2.2.1 a.2.2.2 a.2.1 (by rw [hE.1]; unfold pushV; split <;> simp)).post
        fun v o s hi r h => ?_).pre ?_
  · cases v with
    | error j' => exact False.elim h
    | ok v => exact ⟨⟨by rw [h.1.1, hE.1], h.1.2⟩, _, _, hE.2, h.2⟩
  · rintro o s hi r ⟨c, v, fs', fb', hρ, hv, hE, hI, hr⟩
    exact ⟨⟨c, v, fs', fb'⟩, ⟨hv, hE⟩, hρ, hI, hr⟩

end Blocks

section
variable {w : Who}

theorem RingO.untag {g : Glob} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} {T : List Root}
    (h : RingO g { p with tags := T } b head cap q fs fb) : RingO g p b head cap q fs fb :=
  ⟨h.bufp, h.hd, h.cnt, h.cp, h.slots, h.hlt, h.qle, h.capb, h.nfs, h.nfb⟩

/-- **The body of `ring_push`** over the ring owned, as function `g` of any module, called from
`s₀`, `p` the pointer it received: it returns `pushV`, the ring then holds `pushQ` with the
struct's values kept outside `count`, and the caller gets its stack and blocks' records back
(`KeptG`); no UB, no divergence. -/
theorem push_body (mdl : Module) (g : FnId) (s₀ : St) (p b : Ptr) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (fs fb : BlockId × Nat → Option Byte)
    (hO : RingO (globOf s₀.mem) p b head cap q fs fb) (hG : RingG s₀.mem p b cap) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g ringMod.f1)
        (0, #[.ptr (.val p), .int 32 (.val x)]))
      (fun _ s _ r => PushInv g s₀ p b s ∧ ownRing p b cap fs fb r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (pushV cap q))) ∧ KeptG s₀ s) ∧
        ∃ fs' fb', PushEnd (globOf s₀.mem) p b head cap x q fs fs' fb' ∧ ownRing p b cap fs' fb' r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutP g s₀ p b head cap x q fs fb) μP _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 => exact (pushBlk0 mdl g s₀ p b head cap x q fs fb _ hO hG ρ).conseq
          (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)
  | 1 => exact (pushBlk1 mdl g s₀ p b head cap x q fs fb _ hO hG ρ).conseq
          (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)
  | 2 => exact (pushBlk2 mdl g s₀ p b head cap x q fs fb _ ρ).conseq
          (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

end

section
variable [Who]

abbrev pushActs (s₀ : St) : List Act := (ringMod.f1.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `ring_push`'s body receives for the caller's `r` (`captures(none)`: root `.none`). -/
abbrev pushArg (r : Ptr) (s₀ : St) : Ptr :=
  { r.pruneRoots (pushActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (r.pruneRoots (pushActs s₀)).tags }

end

section
variable {w : Who}

theorem push_rootVals (r : Ptr) (hb : r.blk ≠ 0) (x : BitVec 32) (s₀ : St) :
    rootVals {} ringMod.f1 {} [.ptr (.val r), .int 32 (.val x)] s₀ =
      [.ptr (.val (pushArg r s₀)), .int 32 (.val x)] := by
  root_simp [hb, pushActs]

/-- **`ring_push` over the ring owned**, total correctness at `-O1`: in every module `mdl` whose
function `g` is `ring_push`, from an unattributed caller `s₀` where it is not active, with `r` and
the buffer `b` without roots, the ring's guards in the caller's memory (`RingG`) and its fields
read off the owned values (`RingO`), the struct's 20 bytes and the buffer owned in full whatever
they hold: the call returns `pushV`, the ring holds `pushQ` (the struct's values kept outside the
`count` field), and the caller gets its stack and blocks' records back (`KeptG`); no run has UB
or diverges. Any other owned memory passes the call (the frame rule).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_push_own (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (head cap x : BitVec 32) (q : List (BitVec 32))
    (fs fb : BlockId × Nat → Option Byte) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩)
      (fun _ s _ res => (s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧ r.tags = [] ∧ b.tags = [] ∧ RingG s₀.mem r b cap ∧
        RingO (globOf s₀.mem) r b head cap q fs fb) ∧ ownRing r b cap fs fb res)
      (fun v _ s _ res => (v = .ret (.int 32 (.val (pushV cap q))) ∧ KeptG s₀ s) ∧
        ∃ fs' fb', PushEnd (globOf s₀.mem) r b head cap x q fs fs' fb' ∧ ownRing r b cap fs' fb' res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2.2.2.2.2) fun ⟨hG, hO⟩ => ?_
  have hb0 : r.blk ≠ 0 := hG.room.1
  have hroot : rootsNeeded {} ringMod.f1 {} [.ptr (.val r), .int 32 (.val x)] = true := by
    root_simp [hb0]
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ res =>
      ρ = #[.ptr (.val (pushArg r s₀)), .int 32 (.val x)] ∧ PushInv g s₀ (pushArg r s₀) b s ∧
        ownRing r b cap fs fb res)
    ((ltripleL_enterFn {} mdl g [.ptr (.val r), .int 32 (.val x)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (pushArg r s₀)), .int 32 (.val x)] ∧
        PushInv g s₀ (pushArg r s₀) b s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownRing r b cap fs fb)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hr, hbt, _, _⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hG.room.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [push_rootVals r hb0 x s]
    · have he := EnteredR.enter (f := g) s hroot
      obtain ⟨hs', -, -, -⟩ := he.fresh hids
      have hpt : (pushArg r s).tags = [.arg s.nextAct 0 .none] := by simp [Ptr.pruneRoots, hr]
      exact ⟨InCallG.enter he (by rw [enterR_mem]; rfl),
        ArgPass.ofEntered he hu hids hpt (by root_simp [hb0]),
        ArgNote.ofEntered he hu hids hpt (by root_simp [hb0]), hu,
        ⟨_, hs', by root_simp [hb0, Act.admitsWrite, Act.basedOn, Act.right, ParamShadow.passes]⟩,
        hbt, hen⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine (push_body mdl g s₀ (pushArg r s₀) b head cap x q fs fb (hO.retag _)
      (hG.retag _ (Ptr.masksKept_argRoot r _ _ _ _))).conseq
      (fun _ _ _ _ ⟨hI, hr⟩ => ⟨hI, hr⟩)
      (fun _ _ _ _ _ h => by
        obtain ⟨hv, fs', fb', ⟨hE, hk⟩, hr⟩ := h
        exact ⟨hv, fs', fb', ⟨hE.untag.untag, hk⟩, hr⟩)
      (fun _ _ _ _ h => h)

end

/-! ## `ring_pop` -/

section
variable [Who]

/-- **The state inside a call of `ring_pop`** (function `g`) from `s₀`, an unattributed caller with
fresh ids, `p` and `o` the pointers it received: inside the call with the caller's blocks kept, the
loads through `p` passing, the stores through `p` and `o` noted (`writeonly %out` makes the
activation track its writes), and the top activation letting a read based on no parameter pass
(`memory(read, …)`: the load of the slot through the buffer pointer read from the struct). -/
structure PopInv (g : FnId) (s₀ : St) (p o b : Ptr) (s : St) : Prop where
  inG : InCallG g s₀ s
  passR : ArgPass 0 false p s
  noteR : ArgNote 0 p s
  noteO : ArgNote 1 o s
  u : s₀.untaggedFree = true
  ids : s₀.IdsBelow
  top : ∃ a, s.acts = a :: s₀.acts ∧ a.passes [] false = true
  bt : b.tags = []
  /-- The caller's state has no `errno` object (`Addrs.errno`), so neither has the call's
  (`PopInv.errno`). -/
  errno₀ : s₀.addrs.errno = none

/-- **What the ring holds after a pop**: the facts of `popQ` from `popH` over the end values (the
buffer's unchanged), the struct's values kept outside `head` and `count`, and `*out` holding the
front of the queue. -/
def PopEnd (g : Glob) (p b o : Ptr) (head cap : BitVec 32) (q : List (BitVec 32))
    (fs fb fs' fo' : BlockId × Nat → Option Byte) : Prop :=
  RingO g p b (popH head cap q) cap (popQ q) fs' fb ∧ KeepsOut p 20 8 8 fs fs' ∧
    ∀ v qs, q = v :: qs → loadAns g (.int 32) o fo' .alive = .int 32 (.val v)

/-- The cut map of `ring_pop`; labels 0 `%entry`, 1 `%if.end`, 2 `%return`. -/
def cutQ (g : FnId) (s₀ : St) (p o b : Ptr) (head cap : BitVec 32) (q : List (BitVec 32))
    (fs fb fo : BlockId × Nat → Option Byte) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val p), .ptr (.val o)] ∧ PopInv g s₀ p o b s ∧
      ((ownOut p 20 fs ∗ ownOut b (cap.toNat * 4) fb) ∗ ownOut o 4 fo) r
  | (1, ρ), _, s, _, r => ((∃ c, ρ = #[.ptr (.val p), .ptr (.val o), .ptr (.val (p.add 12)),
      .int 32 (.val (BitVec.ofNat 32 q.length)), c]) ∧ q ≠ []) ∧ PopInv g s₀ p o b s ∧
      ((ownOut p 20 fs ∗ ownOut b (cap.toNat * 4) fb) ∗ ownOut o 4 fo) r
  | (2, ρ), _, s, _, r => ∃ c v fs' fo', ρ = #[.ptr (.val p), .ptr (.val o),
      .ptr (.val (p.add 12)), .int 32 (.val (BitVec.ofNat 32 q.length)), c, .int 32 (.val v)] ∧
      v = popV q ∧ PopEnd (globOf s₀.mem) p b o head cap q fs fb fs' fo' ∧ PopInv g s₀ p o b s ∧
      ((ownOut p 20 fs' ∗ ownOut b (cap.toNat * 4) fb) ∗ ownOut o 4 fo') r
  | _, _, _, _, _ => False

/-- **The ring and `*out` owned**. -/
def ownPop (p b o : Ptr) (cap : BitVec 32) (fs fb fo : BlockId × Nat → Option Byte) : LProp :=
  (ownOut p 20 fs ∗ ownOut b (cap.toNat * 4) fb) ∗ ownOut o 4 fo

/-- A block of `ring_pop` from the cut map. -/
abbrev BTQ (mdl : Module) (g : FnId) (s₀ : St) (p o b : Ptr) (head cap : BitVec 32)
    (q : List (BitVec 32)) (fs fb fo : BlockId × Nat → Option Byte) (call : CallTarget → M Ret)
    (l : Label) (ρ : Env) : Prop :=
  LTriple stL (fnBody {} mdl call g ringMod.f2 (l, ρ)).run
    (cutQ g s₀ p o b head cap q fs fb fo (l, ρ))
    (fun r => match r with
      | .error j' => fun o' s h r => μP j' < μP (l, ρ) ∧ cutQ g s₀ p o b head cap q fs fb fo j' o' s h r
      | .ok v => fun _ s _ r => (v = .ret (.int 32 (.val (popV q))) ∧ KeptG s₀ s) ∧
          ∃ fs' fo', PopEnd (globOf s₀.mem) p b o head cap q fs fb fs' fo' ∧
            ownPop p b o cap fs' fb fo' r)
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}
variable {g : FnId} {s₀ s : St} {p o b : Ptr}

theorem PopInv.top' (h : PopInv g s₀ p o b s) : TopFrameEmpty s.mem := h.inG.frame

theorem PopInv.kept (h : PopInv g s₀ p o b s) : GuardsKept s₀.mem s.mem :=
  .of_blocks h.inG.blocks

/-- The call's state has no `errno` object (`PopInv.errno₀`, `InCallR`'s `errno`). -/
theorem PopInv.errno (h : PopInv g s₀ p o b s) : s.addrs.errno = none :=
  h.inG.inCall.errno.trans h.errno₀

theorem PopInv.note (h : PopInv g s₀ p o b s) (q : Ptr) (n : Nat) :
    PopInv g s₀ p o b (s.noteWriteAt q n) := by
  obtain ⟨a, hs, ha⟩ := h.top
  have hρ := noteWriteVia_single s q n
  obtain ⟨w', hw'⟩ := St.noteWriteVia_acts (a := a) (w := a.written) (rest := s₀.acts)
    (hs.trans (by cases a; rfl)) h.u #[.ptr (.val q)] 0 n
  rw [hρ] at hw'
  obtain ⟨hm, hact, ht, hnx⟩ := noteWriteAt_fields s q n
  refine ⟨h.inG.of_acts_tail hm hact ht hnx (by rw [hw', hs]; rfl), ?_, ?_, ?_, h.u, h.ids,
    ⟨_, hw', ha⟩, h.bt, h.errno₀⟩
  · rw [← hρ]; exact h.passR.noteWriteVia _ _ _
  · rw [← hρ]; exact h.noteR.noteWriteVia _ _ _
  · rw [← hρ]; exact h.noteO.noteWriteVia _ _ _

theorem PopInv.keep (g : FnId) (s₀ : St) (p o b : Ptr) :
    ∀ s m, PopInv g s₀ p o b s → glob m = glob (stL.get s) → PopInv g s₀ p o b (stL.set m s) :=
  fun _ _ h hg => ⟨h.inG.of_glob hg, h.passR.of_acts rfl, h.noteR.of_acts rfl rfl,
    h.noteO.of_acts rfl rfl, h.u, h.ids, h.top, h.bt, h.errno₀⟩

theorem PopInv.polR (h : PopInv g s₀ p o b s) (k n : Nat) :
    PolPass (PopInv g s₀ p o b) s (p.add k) n false :=
  polPass_of_passesPtr h n ((h.passR.toR (StG.errnoAt_of_none h.errno)).passesPtr
      (Ptr.add_tags p k) rfl)

theorem PopInv.polR0 (h : PopInv g s₀ p o b s) (n : Nat) :
    PolPass (PopInv g s₀ p o b) s p n false :=
  polPass_of_passesPtr h n ((h.passR.toR (StG.errnoAt_of_none h.errno)).passesPtr rfl rfl)

theorem PopInv.polW (h : PopInv g s₀ p o b s) (k n : Nat) :
    PolPass (PopInv g s₀ p o b) s (p.add k) n true := by
  obtain ⟨hA, q', hρ, hadm⟩ := h.noteR.effectNoted (ρ := #[.ptr (.val (p.add k))]) (lvl := 0) rfl
    (Ptr.add_tags p k) (StG.errnoAt_of_none h.errno)
  cases hρ
  exact polPass_noted n hA hadm (h.note _ n)

theorem PopInv.polO (h : PopInv g s₀ p o b s) (n : Nat) :
    PolPass (PopInv g s₀ p o b) s o n true := by
  obtain ⟨hA, q', hρ, hadm⟩ := h.noteO.effectNoted (ρ := #[.ptr (.val o)]) (lvl := 0) rfl rfl
    (StG.errnoAt_of_none h.errno)
  cases hρ
  exact polPass_noted n hA hadm (h.note _ n)

/-- The read of a slot through the buffer pointer (no root) passes: the caller lets it pass, and
the top activation (`memory(read, …)`) lets a read based on no parameter pass. -/
theorem PopInv.polB (h : PopInv g s₀ p o b s) (j n : Nat) :
    PolPass (PopInv g s₀ p o b) s (b.add j) n false := by
  obtain ⟨a, hs, ha⟩ := h.top
  refine polPass_of_passesPtr h n ?_
  rw [St.passesPtr_of_blk_tags _ (q := b) (q' := b.add j) rfl rfl]
  exact passesPtr_cons hs
    (StG.CallerPasses.of_untaggedFree h.u h.ids h.bt false (StG.errnoAt_of_none h.errno₀)).2.2
    (by rw [h.bt]; exact ha) (kind_of_globBlocks h.inG.blocks _) h.inG.inCall.errno

/-- Room the caller's memory gives, in the state (a `getelementptr`'s side condition). -/
theorem PopInv.room (h : PopInv g s₀ p o b s) {q : Ptr} {n d : Nat} (hr : Room s₀.mem q n)
    (hd : d ≤ n) : Room s.mem q d :=
  Room.mono (h.kept.room hr) hd

/-- A pointer with room in the caller's memory has an address in the state. -/
theorem PopInv.addr (h : PopInv g s₀ p o b s) {q : Ptr} {n : Nat} (hr : Room s₀.mem q n) :
    (PPtr.addr? s.mem (PPtr.val q)).isSome = true := by
  obtain ⟨-, k, hk, -⟩ := h.kept.room hr
  simp [Mem.addrOf, hk]

/-- `toNat` of the head after a pop. -/
theorem toNat_popH {head cap : BitVec 32} (hh : head.toNat < cap.toNat) (hc : cap.toNat < 2 ^ 31) :
    ((head + 1#32).umod cap).toNat = (head.toNat + 1) % cap.toNat := by
  have h1 : (head + 1#32).toNat = head.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  change ((head + 1#32) % cap).toNat = _
  rw [BitVec.toNat_umod, h1]

/-- The new `count`, `count - 1` in the form the walk leaves it (`add_m1_32`). -/
theorem dec_eq (L : Nat) : BitVec.ofNat 32 (L + 1) - 1#32 = BitVec.ofNat 32 L := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The front slot, as `ring_pop` addresses it (`zext head`). -/
theorem slot0_eq {head : BitVec 32} : (BitVec.setWidth 64 head).toNat = head.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := head.isLt; omega)

/-- **A pop's stores keep the ring's facts**, its front gone: the new `head`, then the new
`count`; the buffer is unchanged. -/
theorem RingO.pop {g : Glob} {m₀ : Mem} {head cap v : BitVec 32} {qs : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (h : RingO g p b head cap (v :: qs) fs fb)
    (hG : RingG m₀ p b cap) :
    RingO g p b ((head + 1#32).umod cap) cap qs
      (storeCells (p.add 12) (.int 32) (.int 32 (.val (BitVec.ofNat 32 (qs.length + 1) - 1#32)))
        (storeCells (p.add 8) (.int 32) (.int 32 (.val ((head + 1#32).umod cap))) fs)) fb := by
  have o8 := hG.off (d := 8) (by decide)
  have o12 := hG.off (d := 12) (by decide)
  have o16 := hG.off (d := 16) (by decide)
  have hL := h.qle
  have hhd := toNat_popH h.hlt h.capb
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, by rw [hhd]; exact Nat.mod_lt _ (by have := h.hlt; omega),
    by simp at hL; omega, h.capb, (h.nfs.store _ _).store _ _, h.nfb⟩
  · rw [ptrAns_storeCells_disj (Or.inr (Or.inl (by rw [o12]; omega))),
      ptrAns_storeCells_disj (Or.inr (Or.inl (by rw [o8]; omega)))]
    exact h.bufp
  · rw [loadAns_storeCells_disj (Or.inr (Or.inl (by rw [o8, o12, s4]; omega))),
      loadAns_storeCells_same rfl rfl]
  · rw [loadAns_storeCells_same rfl rfl, dec_eq]
  · rw [loadAns_storeCells_disj (Or.inr (Or.inr (by rw [o12, o16, s4]; omega))),
      loadAns_storeCells_disj (Or.inr (Or.inr (by rw [o8, o16, s4]; omega)))]
    exact h.cp
  · have := h.slots (i + 1) (by simp; omega)
    rw [hhd]
    rw [show (head.toNat + (i + 1)) % cap.toNat = ((head.toNat + 1) % cap.toNat + i) % cap.toNat by
      rw [Nat.mod_add_mod]; congr 1; omega] at this
    simpa using this

end

/-! The facts the walks of `ring_pop`'s blocks close their goals with (`llvm_lvcgen … using`). -/

theorem RingO.ne_nil {g : Glob} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb)
    (h : ¬(BitVec.ofNat 32 q.length == 0#32) = true) : q ≠ [] := by
  rintro rfl; exact h rfl

theorem popV_nil {g : Glob} {p b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb)
    (h : (BitVec.ofNat 32 q.length == 0#32) = true) : 0#32 = popV q := by
  rw [List.eq_nil_of_length_eq_zero (len_zero_of hO.qle hO.capb h)]; rfl

theorem PopEnd.nil {g : Glob} {p b o : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb fo : BlockId × Nat → Option Byte} (hO : RingO g p b head cap q fs fb)
    (h : (BitVec.ofNat 32 q.length == 0#32) = true) : PopEnd g p b o head cap q fs fb fs fo := by
  obtain rfl := List.eq_nil_of_length_eq_zero (len_zero_of hO.qle hO.capb h)
  exact ⟨hO, KeepsOut.refl _ _ _ _ _, fun _ _ h => nomatch h⟩

/-- **A pop's stores, as the walk leaves them**: the ring's facts of `popQ` from `popH`, the
struct's values kept outside `head` and `count`, `*out` the front. -/
theorem PopEnd.cons {g : Glob} {m₀ : Mem} {p b o : Ptr} {head cap v : BitVec 32}
    {qs : List (BitVec 32)}
    {fs fb fo : BlockId × Nat → Option Byte} (hO : RingO g p b head cap (v :: qs) fs fb)
    (hG : RingG m₀ p b cap) :
    PopEnd g p b o head cap (v :: qs) fs fb
      (storeCells (p.add 12) (.int 32) (.int 32 (.val (BitVec.ofNat 32 (qs.length + 1) - 1#32)))
        (storeCells (p.add 8) (.int 32) (.int 32 (.val ((head + 1#32).umod cap))) fs))
      (storeCells o (.int 32) (.int 32 (.val v)) fo) := by
  have hpn := hG.pnw
  have e1 : popH head cap (v :: qs) = (head + 1#32).umod cap := by simp [popH]
  have e2 : popQ (v :: qs) = qs := by simp [popQ]
  unfold PopEnd
  rw [e1, e2]
  refine ⟨hO.pop hG, KeepsOut.store (KeepsOut.store (KeepsOut.refl _ _ _ _ _) (by decide)
    (by decide) (by omega) (by decide)) (by decide) (by decide) (by omega) (by decide),
    fun _ _ h => ?_⟩
  injection h with h1 h2
  subst h1
  exact loadAns_storeCells_same rfl rfl

section Blocks
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (p o b : Ptr) (head cap : BitVec 32)
  (q : List (BitVec 32)) (fs fb fo : BlockId × Nat → Option Byte) (call : CallTarget → M Ret)

attribute [local irreducible] loadInt memRead popV popQ popH PopEnd in
theorem popBlk0 (hO : RingO (globOf s₀.mem) p b head cap q fs fb) (hG : RingG s₀.mem p b cap)
    (ρ : Env) : BTQ mdl g s₀ p o b head cap q fs fb fo call 0 ρ := by
  have hpn : p.off.toNat + 20 < 2 ^ 64 := by have := hG.pnw; omega
  have hRp : Room s₀.mem p 24 := hG.room
  llvm_lvcgen [cutQ, μP_0, μP_1, μP_2, hO.cnt]
    specs [ltripleL_checkInstEffect_pol (Φ := PopInv g s₀ p o b),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 12) (a := 4)
        (by decide) (PopInv g s₀ p o b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.cntG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.cnt)
        (hb := hO.nfs.at (d := 12) (by decide) (by decide) hpn)]
    using PopInv.polR, PopInv.room, RingO.ne_nil, popV_nil, PopEnd.nil

attribute [local irreducible] Ptr.add memWrite Mem.store loadInt loadPtr memRead popV popQ popH
  PopEnd in
theorem popBlk1 (v : BitVec 32) (qs : List (BitVec 32))
    (hO : RingO (globOf s₀.mem) p b head cap (v :: qs) fs fb) (hG : RingG s₀.mem p b cap)
    (hOA : AccessOK (globOf s₀.mem) o 4 4 .write) (ρ : Env) :
    BTQ mdl g s₀ p o b head cap (v :: qs) fs fb fo call 1 ρ := by
  have o8 := hG.off (d := 8) (by decide)
  have o12 := hG.off (d := 12) (by decide)
  have hs0 : loadAns (globOf s₀.mem) (.int 32) (b.add ((BitVec.setWidth 64 head).toNat * 4)) fb
      .alive = .int 32 (.val v) := by
    rw [slot0_eq]
    have := hO.slots 0 (by simp)
    simpa [Nat.mod_eq_of_lt hO.hlt] using this
  have hcnt' : ∀ v', loadAns (globOf s₀.mem) (.int 32) (p.add 12)
      (storeCells (p.add 8) (.int 32) v' fs) .alive = .int 32 (.val (BitVec.ofNat 32 (qs.length + 1))) := fun v' => by
    rw [loadAns_storeCells_disj (Or.inr (Or.inr (by rw [o8, o12, s4]; omega)))]
    simpa using hO.cnt
  have hnc' : ∀ (v' : Val), ∀ i < (Ty.int 32).storeSize, ∀ c,
      storeCells (p.add 8) (.int 32) v' fs ((p.add 12).blk, (p.add 12).off.toNat + i) = some c →
        argFragByte c = false := fun v' i hi c hc => by
    have hn := hO.nfs.at (d := 12) (by decide) (by decide) (by have := hG.pnw; omega) i hi c
    simp only [storeCells] at hc
    split at hc
    next hcell =>
      obtain ⟨-, -, h3⟩ := hcell
      have h3' : (p.add 12).off.toNat + i < (p.add 8).off.toNat + (Ty.int 32).storeSize := h3
      rw [o8, o12, s4] at h3'; omega
    next => exact hn hc
  have hj0 : (BitVec.setWidth 64 head).toNat < cap.toNat := by rw [slot0_eq]; exact hO.hlt
  have hd0 : (BitVec.setWidth 64 head).toNat * 4 + (Ty.int 32).storeSize ≤ cap.toNat * 4 := by
    rw [s4]; have := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hj0); rw [Nat.succ_mul] at this
    omega
  have hRd : (BitVec.setWidth 64 head).toNat * 4 ≤ cap.toNat * (Ty.int 32).storeSize := by
    rw [s4] at hd0 ⊢; omega
  have hpv : popV (v :: qs) = 1#32 := by simp [popV]
  have hpn : p.off.toNat + 20 < 2 ^ 64 := by have := hG.pnw; omega
  have hRp : Room s₀.mem p 24 := hG.room
  have hRb := hG.slotsG.1
  clear o8 o12
  llvm_lvcgen [cutQ, μP_0, μP_1, μP_2, hO.hd, hO.bufp, hO.cp, hs0, hcnt', hO.cap_ne, hpv]
    specs [ltripleL_checkInstEffect_pol (Φ := PopInv g s₀ p o b),
      ltripleL_loadPtr_ownOut_base (n := 20) (f := fs) (a := 8) (PopInv g s₀ p o b)
        (globOf s₀.mem) (fun _ h => h.kept.accessOK hG.bufG) (hd := by decide) (hnw := hpn)
        (hp := fun _ _ => ⟨_, hO.bufp⟩),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 8) (a := 8)
        (by decide) (PopInv g s₀ p o b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.hdG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.hd)
        (hb := hO.nfs.at (d := 8) (by decide) (by decide) hpn),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (d := 12) (a := 4) (by decide)
        (PopInv g s₀ p o b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.cntG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hcnt' _) (hb := hnc' _),
      ltripleL_loadInt_ownOut (wd := 32) (q := p) (n := 20) (f := fs) (d := 16) (a := 8)
        (by decide) (PopInv g s₀ p o b) (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK hG.cpG), h.inG.blocks⟩)
        (hd := by decide) (hnw := hpn) (hx := hO.cp)
        (hb := hO.nfs.at (d := 16) (by decide) (by decide) hpn),
      ltripleL_loadInt_ownOut (wd := 32) (q := b) (n := cap.toNat * 4) (f := fb)
        (d := (BitVec.setWidth 64 head).toNat * 4) (a := 4) (by decide) (PopInv g s₀ p o b)
        (globOf s₀.mem)
        (fun _ h => ⟨AccessOK.read_of_write (h.kept.accessOK (hG.slotsG.2 _ hj0)), h.inG.blocks⟩)
        (hd := hd0) (hnw := hG.bnw) (hx := hs0) (hb := hO.nfb.at (Nat.zero_le _) hd0 hG.bnw),
      ltripleL_storeCells_ownOut_base (q := o) (n := 4) (f := fo) (t := .int 32) (a := 4)
        (by decide) (hd := by decide) (Φ := PopInv g s₀ p o b) (hG := fun _ h => h.kept.accessOK hOA)
        (hkeep := PopInv.keep g s₀ p o b),
      ltripleL_storeCells_ownOut (q := p) (n := 20) (t := .int 32) (d := 8) (a := 8) (by decide)
        (hd := by decide) (hnw := hpn) (Φ := PopInv g s₀ p o b)
        (hG := fun _ h => h.kept.accessOK hG.hdG) (hkeep := PopInv.keep g s₀ p o b),
      ltripleL_storeCells_ownOut (q := p) (n := 20) (t := .int 32) (d := 12) (a := 4) (by decide)
        (hd := by decide) (hnw := hpn) (Φ := PopInv g s₀ p o b)
        (hG := fun _ h => h.kept.accessOK hG.cntG) (hkeep := PopInv.keep g s₀ p o b)]
    using PopInv.polR, PopInv.polR0, PopInv.polW, PopInv.polO, PopInv.polB, PopInv.room,
      PopInv.addr, PopEnd.cons

attribute [local irreducible] popV popQ popH PopEnd in
theorem popBlk2 (ρ : Env) : BTQ mdl g s₀ p o b head cap q fs fb fo call 2 ρ := by
  have key : ∀ (c : Val) (fs' fo' : BlockId × Nat → Option Byte) (v : BitVec 32),
      (v = 0#32 ∨ v = 1#32) →
      LTriple stL (fnBody {} mdl call g ringMod.f2 (2, ρ)).run
        (fun _ s _ r => ρ = #[.ptr (.val p), .ptr (.val o), .ptr (.val (p.add 12)),
          .int 32 (.val (BitVec.ofNat 32 q.length)), c, .int 32 (.val v)] ∧
          PopInv g s₀ p o b s ∧ ownPop p b o cap fs' fb fo' r)
        (fun r => match r with
          | .error _ => fun _ _ _ _ => False
          | .ok v' => fun _ s _ r => (v' = .ret (.int 32 (.val v)) ∧ KeptG s₀ s) ∧
              ownPop p b o cap fs' fb fo' r)
        (fun _ _ _ _ => False) DivPost.total := by
    intro c fs' fo' v hv
    llvm_lvcgen specs [ltripleL_popFrame_keptG s₀ (PopInv g s₀ p o b) (fun _ h => h.inG)]
      using PopInv.top'
  refine (LTriple.exists
    (A := Val × BitVec 32 × (BlockId × Nat → Option Byte) × (BlockId × Nat → Option Byte))
    fun a => LTriple.pure_pre
      (φ := a.2.1 = popV q ∧ PopEnd (globOf s₀.mem) p b o head cap q fs fb a.2.2.1 a.2.2.2)
      fun hE => (key a.1 a.2.2.1 a.2.2.2 a.2.1 (by rw [hE.1]; unfold popV; split <;> simp)).post
        fun v o s hi r h => ?_).pre ?_
  · cases v with
    | error j' => exact False.elim h
    | ok v => exact ⟨⟨by rw [h.1.1, hE.1], h.1.2⟩, _, _, hE.2, h.2⟩
  · rintro o s hi r ⟨c, v, fs', fo', hρ, hv, hE, hI, hr⟩
    exact ⟨⟨c, v, fs', fo'⟩, ⟨hv, hE⟩, hρ, hI, hr⟩

end Blocks

section
variable {w : Who}

theorem PopEnd.untag {g : Glob} {p b o : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    {fs fb fs' fo' : BlockId × Nat → Option Byte} {T T' : List Root}
    (h : PopEnd g { p with tags := T } b { o with tags := T' } head cap q fs fb fs' fo') :
    PopEnd g p b o head cap q fs fb fs' fo' :=
  ⟨h.1.untag, h.2.1, h.2.2⟩

/-- **The body of `ring_pop`** over the ring and `*out` owned, as function `g` of any module,
called from `s₀`, `p` and `o` the pointers it received: it returns `popV`, the ring then holds
`popQ` from `popH` with the struct's values kept outside `head` and `count`, `*out` the front of
the queue, and the caller gets its stack and blocks' records back (`KeptG`); no UB, no
divergence. -/
theorem pop_body (mdl : Module) (g : FnId) (s₀ : St) (p o b : Ptr) (head cap : BitVec 32)
    (q : List (BitVec 32)) (fs fb fo : BlockId × Nat → Option Byte)
    (hO : RingO (globOf s₀.mem) p b head cap q fs fb) (hG : RingG s₀.mem p b cap)
    (hOA : AccessOK (globOf s₀.mem) o 4 4 .write) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g ringMod.f2)
        (0, #[.ptr (.val p), .ptr (.val o)]))
      (fun _ s _ r => PopInv g s₀ p o b s ∧ ownPop p b o cap fs fb fo r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (popV q))) ∧ KeptG s₀ s) ∧
        ∃ fs' fo', PopEnd (globOf s₀.mem) p b o head cap q fs fb fs' fo' ∧
          ownPop p b o cap fs' fb fo' r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutQ g s₀ p o b head cap q fs fb fo) μP _ (fun ⟨l, ρ⟩ => ?_)
    _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 => exact (popBlk0 mdl g s₀ p o b head cap q fs fb fo _ hO hG ρ).conseq
          (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)
  | 1 =>
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hne => ?_
    obtain ⟨v, qs, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact (popBlk1 mdl g s₀ p o b head cap fs fb fo _ v qs hO hG hOA ρ).conseq
      (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)
  | 2 => exact (popBlk2 mdl g s₀ p o b head cap q fs fb fo _ ρ).conseq
          (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h) (fun _ _ _ _ h => h)
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h

end

section
variable [Who]

abbrev popActs (s₀ : St) : List Act := (ringMod.f2.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `ring_pop`'s body receives at parameter `i` (`captures(none)`: root `.none`). -/
abbrev popArg (p : Ptr) (s₀ : St) (i : Nat) : Ptr :=
  { p.pruneRoots (popActs s₀) with
    tags := .arg s₀.nextAct i .none :: (p.pruneRoots (popActs s₀)).tags }

end

section
variable {w : Who}

theorem pop_rootVals (r o : Ptr) (hr : r.blk ≠ 0) (ho : o.blk ≠ 0) (s₀ : St) :
    rootVals {} ringMod.f2 {} [.ptr (.val r), .ptr (.val o)] s₀ =
      [.ptr (.val (popArg r s₀ 0)), .ptr (.val (popArg o s₀ 1))] := by
  root_simp [hr, ho, popActs]

/-- **`ring_pop` over the ring and `*out` owned**, total correctness at `-O1`: in every module
whose function `g` is `ring_pop`, from an unattributed caller `s₀` with fresh ids where it is not
active, with `r`, `o` and the buffer `b` without roots, the ring's guards and facts (`RingG`,
`RingO`) and `*out` writable, the struct, the buffer and `*out` owned in full whatever they hold:
the call returns `popV`, the ring holds `popQ` from `popH` (the struct's values kept outside
`head` and `count`, the buffer's unchanged), `*out` the front of the queue, and the caller gets
its stack and blocks' records back (`KeptG`); no run has UB or diverges.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_pop_own (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f2)
    (r o b : Ptr) (head cap : BitVec 32) (q : List (BitVec 32))
    (fs fb fo : BlockId × Nat → Option Byte) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val r), .ptr (.val o)], tys, {}⟩)
      (fun _ s _ res => (s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧
        r.tags = [] ∧ o.tags = [] ∧ b.tags = [] ∧ (s.mem.meta? o.blk).isSome = true ∧ o.blk ≠ 0 ∧
        RingG s₀.mem r b cap ∧ RingO (globOf s₀.mem) r b head cap q fs fb ∧
        AccessOK (globOf s₀.mem) o 4 4 .write) ∧ ownPop r b o cap fs fb fo res)
      (fun v _ s _ res => (v = .ret (.int 32 (.val (popV q))) ∧ KeptG s₀ s) ∧
        ∃ fs' fo', PopEnd (globOf s₀.mem) r b o head cap q fs fb fs' fo' ∧
          ownPop r b o cap fs' fb fo' res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2.2.2.2.2.2.2.2) fun ⟨hG, hO, hOA⟩ => ?_
  have hr0 : r.blk ≠ 0 := hG.room.1
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2.2.2.2.2.2.2.1) fun ho0 => ?_
  have hroot : rootsNeeded {} ringMod.f2 {} [.ptr (.val r), .ptr (.val o)] = true := by
    root_simp [hr0, ho0]
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ res =>
      ρ = #[.ptr (.val (popArg r s₀ 0)), .ptr (.val (popArg o s₀ 1))] ∧
        PopInv g s₀ (popArg r s₀ 0) (popArg o s₀ 1) b s ∧ ownPop r b o cap fs fb fo res)
    ((ltripleL_enterFn {} mdl g [.ptr (.val r), .ptr (.val o)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (popArg r s₀ 0)), .ptr (.val (popArg o s₀ 1))] ∧
        PopInv g s₀ (popArg r s₀ 0) (popArg o s₀ 1) b s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownPop r b o cap fs fb fo)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o' s h ⟨hs, hna, ⟨hu, hids, hen⟩, hr, ho, hbt, hom, _, _, _, _⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hg rfl _ _).le_wp o' s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hG.room.blk_isSome rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hom rfl rfl rfl rfl)) (.nil _ _)), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [pop_rootVals r o hr0 ho0 s]
    · have he := EnteredR.enter (f := g) s hroot
      obtain ⟨hs', -, -, -⟩ := he.fresh hids
      have hpr : (popArg r s 0).tags = [.arg s.nextAct 0 .none] := by simp [Ptr.pruneRoots, hr]
      have hpo : (popArg o s 1).tags = [.arg s.nextAct 1 .none] := by simp [Ptr.pruneRoots, ho]
      have ha : (rootAct {} ringMod.f2 {} [.ptr (.val r), .ptr (.val o)] s).passes [] false =
          true := by
        rw [Act.passes_of_foreign (by simp) false]
        root_simp [hr0, ho0, Act.passesNone, Act.tracksWrites]
      exact ⟨InCallG.enter he (by rw [enterR_mem]; rfl),
        ArgPass.ofEntered he hu hids hpr (by root_simp [hr0, ho0]),
        ArgNote.ofEntered he hu hids hpr (by root_simp [hr0, ho0]),
        ArgNote.ofEntered he hu hids hpo (by root_simp [hr0, ho0]), hu, hids, ⟨_, hs', ha⟩, hbt,
        hen⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine (pop_body mdl g s₀ (popArg r s₀ 0) (popArg o s₀ 1) b head cap q fs fb fo (hO.retag _)
      (hG.retag _ (Ptr.masksKept_argRoot r _ _ _ _))
      (hOA.retag_kept rfl rfl (Ptr.masksKept_argRoot o _ _ _ _))).conseq
      (fun _ _ _ _ ⟨hI, hr⟩ => ⟨hI, hr⟩)
      (fun _ _ _ _ _ h => by
        obtain ⟨hv, fs', fo', hE, hr⟩ := h
        exact ⟨hv, fs', fo', hE.untag.untag, hr⟩)
      (fun _ _ _ _ h => h)

end

/-! ## The original statements, from the native contracts -/

section
variable {w : Who}
variable {m m₀ : Mem} {r b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
  {fs fb : BlockId × Nat → Option Byte}

/-- The blocks of a ring as loads see it: both alive, the struct's 24 bytes and the buffer's
`cap` slots inside them. -/
theorem Rep.blocks {m : Mem} {r b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    (h : Rep m r b head cap q) :
    (∃ k, m.meta? r.blk = some k ∧ k.live = .alive ∧ r.off.toNat + 24 ≤ k.size) ∧
      ∃ k, m.meta? b.blk = some k ∧ k.live = .alive ∧ b.off.toNat + cap.toNat * 4 ≤ k.size := by
  obtain ⟨k8, hc8⟩ := h.hd.2
  have hcap : 0 < cap.toNat := by have := h.hlt; omega
  obtain ⟨kb0, hcb⟩ := h.buf.2 0 hcap
  obtain ⟨-, kr, hkr, hsr, -⟩ := h.room
  obtain ⟨-, kb, hkb, hsb, -⟩ := h.buf.1
  exact ⟨⟨kr, hkr, alive_of_check_write hc8 kr (by rw [Ptr.add_blk]; exact hkr), hsr⟩,
    ⟨kb, hkb, alive_of_check_write hcb kb (by rw [Ptr.add_blk]; exact hkb), hsb⟩⟩

/-- **The ring as loads see it, owned** (the bridge's step, `IR/Own/Bridge.lean`): its guards, its
fields read off the memory's contents, and the struct's 20 bytes and the buffer owned in full with
what the memory holds. The bytes of `head`, `count`, `cap` and the slots hold no argument-pointer
fragment (`hf`, `hfb`: `RingO`'s `nfs` and `nfb`, which the integer loads ask). -/
theorem own_ring_of_rep (h : Rep m r b head cap q) (hf : NoArgFrag (storedBytes m (r.add 8) 12))
    (hfb : NoArgFrag (storedBytes m b (cap.toNat * 4))) :
    RingG m r b cap ∧
      RingO (globOf m) r b head cap q (fun l => m.contents[l]?) (fun l => m.contents[l]?) ∧
      own (ownRing r b cap (fun l => m.contents[l]?) (fun l => m.contents[l]?)) m := by
  obtain ⟨hacc, -, hbp⟩ := ptrAns_of_load h.bufp (fun h => by cases h)
  obtain ⟨k8, hc8⟩ := h.hd.2
  obtain ⟨k12, hc12⟩ := h.cnt.2
  obtain ⟨k16, hc16⟩ := h.cp.2
  have hcap : 0 < cap.toNat := by have := h.hlt; omega
  obtain ⟨⟨kr, hkr, hlr, hsr⟩, ⟨kb, hkb, hlb, hsb⟩⟩ := Rep.blocks h
  have hG : RingG m r b cap :=
    ⟨h.room, hacc, AccessOK.of_check_acc hc8, AccessOK.of_check_acc hc12,
      AccessOK.of_check_acc hc16, IntArrU.intsOK h.buf, h.disj⟩
  have hO : RingO (globOf m) r b head cap q (fun l => m.contents[l]?) (fun l => m.contents[l]?) :=
    ⟨hbp, loadAns_of_load h.hd.1 (alive_of_check_write hc8),
      loadAns_of_load h.cnt.1 (alive_of_check_write hc12),
      loadAns_of_load h.cp.1 (alive_of_check_write hc16),
      fun i hi => loadAns_of_load (h.slots i hi) (alive_of_check_write
        (h.buf.2 _ (Nat.mod_lt (head.toNat + i) hcap)).choose_spec),
      h.hlt, h.qle, h.capb,
      NoArgIn.of_stored (q := r) (q' := r.add 8) (lo := 8) rfl
        (Ptr.add_off_toNat r (d := 8) (by have := hG.pnw; omega)) (by decide) hf,
      NoArgIn.of_stored (q := b) (q' := b) (lo := 0) rfl rfl (by omega) hfb⟩
  have h1 : own (ownOut r 20 fun l => m.contents[l]?) m := own_ownOut hkr hlr (by omega)
  have h2 : own (ownOut b (cap.toNat * 4) fun l => m.contents[l]?) m :=
    own_ownOut hkb hlb (by omega)
  refine ⟨hG, hO, ?_⟩
  unfold ownRing
  exact own_sep_blockPt (Ne.symm h.disj)
    (fun l (c1 : cellsIn r.blk r.off.toNat 20 l) (c2 : cellsIn b.blk b.off.toNat (cap.toNat * 4) l) =>
      h.disj (c2.1.symm.trans c1.1)) h1 h2

/-- **The ring owned is the ring as loads see it** (the bridge's step back): in a well-formed memory
with the guards' memory's global records, the owned cells read as the fields' facts say. -/
theorem rep_of_own (hwf : m.Wf) (hB : (globOf m).blocks = (globOf m₀).blocks)
    (hG : RingG m₀ r b cap) (hO : RingO (globOf m₀) r b head cap q fs fb)
    (ho : own (ownRing r b cap fs fb) m) : Rep m r b head cap q := by
  have hK : GuardsKept m₀ m := .of_blocks hB
  have hos : own (ownOut r 20 fs) m := own_weaken ho
  have hob : own (ownOut b (cap.toNat * 4) fb) m := own_sep_right ho
  have hpn := hG.pnw
  have hbn := hG.bnw
  have hcap : 0 < cap.toNat := by have := hO.hlt; omega
  have ld : ∀ {d a : Nat} {v : BitVec 32}, d + 4 ≤ 20 → AccessOK (globOf m₀) (r.add d) 4 a .write →
      loadAns (globOf m₀) (.int 32) (r.add d) fs .alive = .int 32 (.val v) →
      Cell m (r.add d) a v := fun hd hacc hv =>
    ⟨by rw [load_of_cells (t := .int 32) rfl hwf hos hd (by omega)
        (hK.accessOK (AccessOK.read_of_write hacc)), loadAns_congr hB, hv],
      check_of_cells hos (hK.accessOK hacc) rfl⟩
  refine ⟨hK.room hG.room, ?_, ld (by decide) hG.hdG hO.hd, ld (by decide) hG.cntG hO.cnt,
    ld (by decide) hG.cpG hO.cp, ⟨hK.room hG.slotsG.1, fun i hi =>
      check_of_cells hob (hK.accessOK (hG.slotsG.2 i hi)) rfl⟩, fun i hi => ?_, hO.hlt, hO.qle,
    hO.capb, hG.disj⟩
  · have e := load_of_cells (t := .ptr) (d := 0) (a := 8) rfl hwf hos (by decide) (by omega)
      (by rw [Ptr.add_zero]; exact hK.accessOK hG.bufG)
    rw [Ptr.add_zero, loadAns_congr hB, loadAns_ptr, hO.bufp] at e
    exact e
  · have hj := Nat.mod_lt (head.toNat + i) hcap
    have hd : (head.toNat + i) % cap.toNat * 4 + (Ty.int 32).storeSize ≤ cap.toNat * 4 := by
      have := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this
      simp only [Ty.storeSize_int]; omega
    rw [load_of_cells (t := .int 32) rfl hwf hob hd (by omega)
      (hK.accessOK (AccessOK.read_of_write (hG.slotsG.2 _ hj))), loadAns_congr hB, hO.slots i hi]

theorem ownRing_parts {res : MemInst.LRes} (hd : b.blk ≠ r.blk) (h : ownRing r b cap fs fb res) :
    (∀ l, ¬ (cellsIn r.blk r.off.toNat 20 l ∨ cellsIn b.blk b.off.toNat (cap.toNat * 4) l) →
        res.cells l = none) ∧ (∀ k, ¬ (k = r.blk ∨ k = b.blk) → res.recs k = none) ∧
      ∀ k, (k = r.blk ∨ k = b.blk) → ∃ π, res.recs k = some (π, .alive) := by
  obtain ⟨h1, h2, h3, h4⟩ := blockPt_sep_parts (Ne.symm hd) h
  refine ⟨fun l hl => h1 l (fun h => hl (.inl h)) (fun h => hl (.inr h)),
    fun k hk => h2 k (fun h => hk (.inl h)) (fun h => hk (.inr h)), ?_⟩
  rintro k (rfl | rfl)
  · exact ⟨_, h3⟩
  · exact ⟨_, h4⟩

end

section
variable {w : Who}

/-- **`ring_push`, total correctness at `-O1`** (card `ring_buffer`, `ring_fifo` and `ring_inv`):
in every module `mdl` whose function `g` is `ring_push`, from any caller state `s₀` where it is not
active, whose activations restrict no access based on none of their parameters and whose ids are
fresh (an unattributed caller; not the linked program's `main`, whose state has the `errno` object
that the start link adds, which `s.addrs.errno = none` below excludes), with `r` (no root) a ring
whose buffer `b` (no root) holds the queue `q` (`Rep`), in a well-formed memory: the call returns 1
and appends `x` when `|q| < cap`, returns 0 and changes nothing otherwise, writes only the buffer
and the `count` field (`St.WritesOnlyR`), and the ring stays a ring (`Rep`, so `count ≤ cap`,
`head < cap`); no run has UB or diverges. The bytes of `head`, `count`, `cap` and the slots hold no
fragment of a pointer based on a parameter (`NoArgFrag`: an integer load of one reads an address
`captures(none)` keeps). From `ring_push_own`. The caller's state has no `errno` object
(`Addrs.errno`). -/
theorem ring_push_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (hr : r.tags = []) (hbt : b.tags = []) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ Rep s.mem r b head cap q ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃PostP s₀ r b head cap x q; ET⦄ := by
  by_cases hdj : b.blk = r.blk
  · exact ⟨fun _ _ _ hp => (hp.2.2.2.1.disj hdj).elim⟩
  let f₀ : BlockId × Nat → Option Byte := fun l => s₀.mem.contents[l]?
  refine triple_of_ltripleL_writerP (T := MProp.emp)
    (S := fun l => cellsIn r.blk r.off.toNat 20 l ∨ cellsIn b.blk b.off.toNat (cap.toNat * 4) l)
    (K := fun k => k = r.blk ∨ k = b.blk)
    (W := [(r.blk, r.off.toNat, 20), (b.blk, b.off.toNat, cap.toNat * 4)])
    (A := fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      r.tags = [] ∧ b.tags = [] ∧ RingG s₀.mem r b cap ∧ RingO (globOf s₀.mem) r b head cap q f₀ f₀)
    (B := fun v _ s _ => v = .ret (.int 32 (.val (pushV cap q))) ∧ KeptG s₀ s)
    (P := ownRing r b cap f₀ f₀)
    (R := fun res => ∃ fs' fb', PushEnd (globOf s₀.mem) r b head cap x q f₀ fs' fb' ∧
      ownRing r b cap fs' fb' res)
    ((ring_push_own mdl g hg r b head cap x q f₀ f₀ tys s₀).conseq
      (fun _ _ _ _ ⟨hA, hres⟩ => ⟨hA, by rwa [MProp.sep_emp] at hres⟩)
      (fun _ _ _ _ _ ⟨hB, hres⟩ => ⟨hB, by rwa [MProp.sep_emp]⟩) (fun _ _ _ _ h => h))
    (fun _ h => ownRing_parts hdj h) ?_ (fun _ _ h h' => h.trans h'.symm)
    (fun _ ⟨_, _, _, h⟩ => (ownRing_parts hdj h).2.2) ?_ ?_
  · rintro k o (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> simp only at h1 h2 h3 <;>
      simp [WSet.covers, h1, h2, h3]
  · rintro o s hi ⟨rfl, hna, hu, hrep, hwf, hf, hfb⟩
    obtain ⟨hG, hO, ho⟩ := own_ring_of_rep hrep hf hfb
    exact ⟨hwf, ⟨rfl, hna, hu, hr, hbt, hG, hO⟩, by rw [MProp.sep_emp]; exact ho⟩
  · rintro o s hi ⟨rfl, -, -, hrep, -, hf, hfb⟩ v o' s' hi' ⟨hv, hk⟩
    refine ⟨hk.blocks, fun hwf' ho hW => ?_⟩
    obtain ⟨b', c', hj', fs', fb', ⟨hE, hko⟩, hres⟩ := ho
    have ho' : own (ownRing r b cap fs' fb') s'.mem := ⟨b', c', hj', hres⟩
    obtain ⟨hG, -, ho₀⟩ := own_ring_of_rep hrep hf hfb
    have hn := Mem.WritesOnly.narrow_out (a := 12) (k := 4) hW (own_weaken ho₀)
      (own_weaken ho') hko
    refine ⟨hv, ⟨hn.mono fun bk o h => ?_, hk.toStackKept⟩, rep_of_own hwf' hk.blocks hG hE ho'⟩
    simp only [wpush, WSet.covers_cons, WSet.covers_nil, Bool.or_false, Bool.or_eq_true] at h ⊢
    exact h.symm

/-- **`ring_inv`, push side** (card `ring_buffer`, UB-freedom at `-O1`): `ring_push` keeps the
invariant and has no UB, from any ring in a well-formed memory (a corollary of `ring_push_spec`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_inv_push (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (hr : r.tags = []) (hbt : b.tags = []) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ Rep s.mem r b head cap q ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃fun _ _ s _ => RingInv s.mem r b cap; ET⦄ :=
  triple_post_mono (ring_push_spec mdl g hg r b hr hbt head cap x q tys s₀)
    (fun _ _ _ _ hp => ⟨_, _, hp.2.2⟩)

/-- **`ring_fifo`, push side** (card `ring_buffer`, functional at `-O1`): on the abstract queue `q`
of `Rep`, a push appends `x` at the back and returns 1 when `|q| < cap`, and returns 0 and changes
nothing when the ring is full. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_fifo_push (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f1)
    (r b : Ptr) (hr : r.tags = []) (hbt : b.tags = []) (head cap x : BitVec 32)
    (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ Rep s.mem r b head cap q ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃fun ret _ s _ => (q.length < cap.toNat → ret = .ret (.int 32 (.val 1#32)) ∧
        Rep s.mem r b head cap (q ++ [x])) ∧
      (¬q.length < cap.toNat → ret = .ret (.int 32 (.val 0#32)) ∧ Rep s.mem r b head cap q); ET⦄ :=
  triple_post_mono (ring_push_spec mdl g hg r b hr hbt head cap x q tys s₀)
    (fun _ _ _ _ ⟨hret, _, hrep⟩ =>
      ⟨(fun hl => by simp only [pushV, pushQ, hl, ite_true] at hret hrep; exact ⟨hret, hrep⟩),
       (fun hl => by simp only [pushV, pushQ, hl, ite_false] at hret hrep; exact ⟨hret, hrep⟩)⟩)

end

section
variable {w : Who}

/-- **The ring and `*out` as loads see them, owned** (the bridge's step for `ring_pop`): the
struct's 20 bytes, the buffer and `*out`, in three blocks, owned in full with what the memory holds.
-/
theorem own_pop_of_rep {m : Mem} {r o b : Ptr} {head cap : BitVec 32} {q : List (BitVec 32)}
    (hrep : Rep m r b head cap q) (hout : OutW m o) (hor : o.blk ≠ r.blk) (hob : o.blk ≠ b.blk) :
    own (ownPop r b o cap (fun l => m.contents[l]?) (fun l => m.contents[l]?)
      (fun l => m.contents[l]?)) m := by
  have hK1 : ∀ k, k = r.blk → ¬ k = b.blk := fun _ h1 h2 => hrep.disj (h2.symm.trans h1)
  have hK2 : ∀ k, (k = r.blk ∨ k = b.blk) → ¬ k = o.blk := by
    rintro k (h1 | h1) h2
    · exact hor (h2.symm.trans h1)
    · exact hob (h2.symm.trans h1)
  obtain ⟨ko, hck⟩ := hout
  obtain ⟨⟨kr, hkr, hlr, hsr⟩, ⟨kb, hkb, hlb, hsb⟩⟩ := Rep.blocks hrep
  obtain ⟨-, hko, -, -, hw, hso, -⟩ := Mem.check_eq_ok_iff.mp hck
  refine own_mono (fun res h => ?_) (own_ownCells
    (S := fun l => (cellsIn r.blk r.off.toNat 20 l ∨ cellsIn b.blk b.off.toNat (cap.toNat * 4) l) ∨
      cellsIn o.blk o.off.toNat 4 l)
    (B := fun k => (k = r.blk ∨ k = b.blk) ∨ k = o.blk) ?_ ?_)
  · obtain ⟨a, c, hJ, ha, hc⟩ := ownCells_split
      (fun l h h' => (hK2 l.1 (h.elim (fun h => .inl h.1) (fun h => .inr h.1))) h'.1) hK2 h
    obtain ⟨a1, a2, hJ', ha1, ha2⟩ := ownCells_split (fun l h h' => hK1 l.1 h.1 h'.1) hK1 ha
    unfold ownPop
    exact ⟨a, c, hJ, ⟨a1, a2, hJ', ownOut_of_ownCells ha1, ownOut_of_ownCells ha2⟩,
      ownOut_of_ownCells hc⟩
  · rintro ⟨k, x⟩ ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> simp only at h1 h2 h3 <;>
      subst h1
    · exact ⟨.inl (.inl rfl), kr, hkr, by omega⟩
    · exact ⟨.inl (.inr rfl), kb, hkb, by omega⟩
    · exact ⟨.inr rfl, ko, hko, by simp only [Ty.storeSize_int] at hso; omega⟩
  · rintro k ((rfl | rfl) | rfl)
    · exact ⟨kr, hkr, hlr⟩
    · exact ⟨kb, hkb, hlb⟩
    · exact ⟨ko, hko, (hw rfl).1⟩

/-- **`ring_pop`, total correctness at `-O1`** (card `ring_buffer`, `ring_fifo` and `ring_inv`):
in every module whose function `g` is `ring_pop`, from an unattributed caller `s₀` where it is not
active, with `r` a ring holding the queue `q` (`Rep`) and `out` a writable `int` in a third block
(all three without roots), in a well-formed memory: on an empty queue the call returns 0 and
changes nothing; otherwise it returns 1, leaves the front of `q` in `*out`, and the ring holds the
rest of `q` from `(head + 1) % cap`; it writes only `*out`, `head` and `count`; no run has UB or
diverges. The bytes of `head`, `count`, `cap` and the slots hold no fragment of a pointer based on a
parameter (`NoArgFrag`: an integer load of one reads an address `captures(none)` keeps). From
`ring_pop_own`. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_pop_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ringMod.f2)
    (r o b : Ptr) (hr : r.tags = []) (ho : o.tags = []) (hbt : b.tags = []) (ho0 : o.blk ≠ 0)
    (hor : o.blk ≠ r.blk) (hob : o.blk ≠ b.blk) (head cap : BitVec 32) (q : List (BitVec 32))
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      Rep s.mem r b head cap q ∧ OutW s.mem o ∧ (s.mem.meta? o.blk).isSome = true ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val r), .ptr (.val o)], tys, {}⟩
    ⦃PostQ s₀ r o b head cap q; ET⦄ := by
  by_cases hdj : b.blk = r.blk
  · exact ⟨fun _ _ _ hp => (hp.2.2.2.1.disj hdj).elim⟩
  let f₀ : BlockId × Nat → Option Byte := fun l => s₀.mem.contents[l]?
  have hK1 : ∀ k, k = r.blk → ¬ k = b.blk := fun _ h1 h2 => hdj (h2.symm.trans h1)
  have hK2 : ∀ k, (k = r.blk ∨ k = b.blk) → ¬ k = o.blk := by
    rintro k (h1 | h1) h2
    · exact hor (h2.symm.trans h1)
    · exact hob (h2.symm.trans h1)
  refine triple_of_ltripleL_writerP (T := MProp.emp)
    (S := fun l => (cellsIn r.blk r.off.toNat 20 l ∨ cellsIn b.blk b.off.toNat (cap.toNat * 4) l) ∨
      cellsIn o.blk o.off.toNat 4 l)
    (K := fun k => (k = r.blk ∨ k = b.blk) ∨ k = o.blk)
    (W := [(r.blk, r.off.toNat, 20), (b.blk, b.off.toNat, cap.toNat * 4), (o.blk, o.off.toNat, 4)])
    (A := fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      r.tags = [] ∧ o.tags = [] ∧ b.tags = [] ∧ (s.mem.meta? o.blk).isSome = true ∧ o.blk ≠ 0 ∧
      RingG s₀.mem r b cap ∧ RingO (globOf s₀.mem) r b head cap q f₀ f₀ ∧
      AccessOK (globOf s₀.mem) o 4 4 .write)
    (B := fun v _ s _ => v = .ret (.int 32 (.val (popV q))) ∧ KeptG s₀ s)
    (P := ownPop r b o cap f₀ f₀ f₀)
    (R := fun res => ∃ fs' fo', PopEnd (globOf s₀.mem) r b o head cap q f₀ f₀ fs' fo' ∧
      ownPop r b o cap fs' f₀ fo' res)
    ((ring_pop_own mdl g hg r o b head cap q f₀ f₀ f₀ tys s₀).conseq
      (fun _ _ _ _ ⟨hA, hres⟩ => ⟨hA, by rwa [MProp.sep_emp] at hres⟩)
      (fun _ _ _ _ _ ⟨hB, hres⟩ => ⟨hB, by rwa [MProp.sep_emp]⟩) (fun _ _ _ _ h => h))
    (fun _ h => OwnsIn.sep hK2 (fun _ h => OwnsIn.sep hK1 (fun _ h => OwnsIn.ownOut h)
      (fun _ h => OwnsIn.ownOut h) h) (fun _ h => OwnsIn.ownOut h) h) ?_
    (fun _ _ h h' => h.trans h'.symm)
    (fun _ ⟨_, _, _, h⟩ => (OwnsIn.sep hK2 (fun _ h => OwnsIn.sep hK1 (fun _ h => OwnsIn.ownOut h)
      (fun _ h => OwnsIn.ownOut h) h) (fun _ h => OwnsIn.ownOut h) h).2.2) ?_ ?_
  · rintro k x ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> simp only at h1 h2 h3 <;>
      simp [WSet.covers, h1, h2, h3]
  · rintro o' s hi ⟨rfl, hna, hu, hrep, ⟨ko, hck⟩, hom, hwf, hf, hfb⟩
    obtain ⟨hG, hO, -⟩ := own_ring_of_rep hrep hf hfb
    have hown := own_pop_of_rep hrep ⟨ko, hck⟩ hor hob
    exact ⟨hwf, ⟨rfl, hna, hu, hr, ho, hbt, hom, ho0, hG, hO, AccessOK.of_check_acc hck⟩,
      by rw [MProp.sep_emp]; exact hown⟩
  · rintro o' s hi ⟨rfl, -, -, hrep, ⟨ko, hck⟩, -, -, hf, hfb⟩ v o'' s' hi' ⟨hv, hk⟩
    refine ⟨hk.blocks, fun hwf' ho' hW => ?_⟩
    obtain ⟨b', c', hj', fs', fo', ⟨hE, hko, hfo⟩, hres⟩ := ho'
    have hend : own (ownPop r b o cap fs' f₀ fo') s'.mem := ⟨b', c', hj', hres⟩
    -- the guards, and the start's cells owned (as in the precondition's reading)
    obtain ⟨hG, -, hstart⟩ := own_ring_of_rep hrep hf hfb
    have hacc := AccessOK.of_check_acc hck
    have hK : GuardsKept s.mem s'.mem := .of_blocks hk.blocks
    have hring' : own (ownOut r 20 fs' ∗ ownOut b (cap.toNat * 4) f₀) s'.mem := own_weaken hend
    have hout' : own (ownOut o 4 fo') s'.mem := own_sep_right hend
    have hW1 := Mem.WritesOnly.narrow_out (a := 8) (k := 8) hW (own_weaken hstart)
      (own_weaken hring') hko
    have hW2 : Mem.WritesOnly ((b.blk, b.off.toNat, cap.toNat * 4) ::
        [(r.blk, r.off.toNat + 8, 8), (o.blk, o.off.toNat, 4)]) s.mem s'.mem := by
      refine hW1.mono fun bk x h => ?_
      simp only [WSet.covers_cons, WSet.covers_nil, Bool.or_false, Bool.or_eq_true] at h ⊢
      rcases h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hW3 := Mem.WritesOnly.narrow_out (a := 0) (k := 0) hW2 (own_sep_right hstart)
      (own_sep_right hring') (KeepsOut.refl _ _ _ _ _)
    refine ⟨hv, ⟨hW3.mono fun bk x h => ?_, hk.toStackKept⟩,
      rep_of_own hwf' hk.blocks hG hE hring', fun v qs hq => ?_⟩
    · simp only [wpop, WSet.covers_cons, WSet.covers_nil, Bool.or_false, Bool.or_eq_true] at h ⊢
      rcases h with h | h | h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
      · exact Or.inr h
      · exact Or.inl h
    · refine ⟨?_, check_of_cells hout' (hK.accessOK hacc) rfl⟩
      rw [load_of_cells_base (t := .int 32) rfl hwf' hout' (Nat.le_refl _)
        (hK.accessOK (AccessOK.read_of_write hacc)), loadAns_congr hk.blocks, hfo v qs hq]

/-- **`ring_inv` (card `ring_buffer`, UB-freedom at `-O1`)**: `ring_push` and `ring_pop` keep the
invariant and have no UB, from any ring in a well-formed memory (corollaries of `ring_push_spec`
and `ring_pop_spec`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_inv (mdl : Module) (gp gq : FnId) (hgp : mdl.funcs[gp]? = some ringMod.f1)
    (hgq : mdl.funcs[gq]? = some ringMod.f2) (r o b : Ptr) (hr : r.tags = []) (ho : o.tags = [])
    (hbt : b.tags = []) (ho0 : o.blk ≠ 0) (hor : o.blk ≠ r.blk) (hob : o.blk ≠ b.blk)
    (head cap x : BitVec 32) (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ gp ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ Rep s.mem r b head cap q ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn gp, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃fun _ _ s _ => RingInv s.mem r b cap; ET⦄ ∧
    ⦃fun _ s _ => s = s₀ ∧ gq ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      Rep s.mem r b head cap q ∧ OutW s.mem o ∧ (s.mem.meta? o.blk).isSome = true ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn gq, [.ptr (.val r), .ptr (.val o)], tys, {}⟩
    ⦃fun _ _ s _ => RingInv s.mem r b cap; ET⦄ :=
  ⟨triple_post_mono (ring_push_spec mdl gp hgp r b hr hbt head cap x q tys s₀)
      (fun _ _ _ _ hp => ⟨_, _, hp.2.2⟩),
    triple_post_mono (ring_pop_spec mdl gq hgq r o b hr ho hbt ho0 hor hob head cap q tys s₀)
      (fun _ _ _ _ hp => ⟨_, _, hp.2.2.1⟩)⟩

/-- **`ring_fifo` (card `ring_buffer`, functional at `-O1`)**: the abstract queue `q` of `Rep`
behaves as a FIFO queue of capacity `cap`: a push appends at the back when not full (returns 1)
and is refused when full (returns 0, nothing changes); a pop returns the front in `*out` and
removes it (returns 1), or returns 0 on an empty queue.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem ring_fifo (mdl : Module) (gp gq : FnId) (hgp : mdl.funcs[gp]? = some ringMod.f1)
    (hgq : mdl.funcs[gq]? = some ringMod.f2) (r o b : Ptr) (hr : r.tags = []) (ho : o.tags = [])
    (hbt : b.tags = []) (ho0 : o.blk ≠ 0) (hor : o.blk ≠ r.blk) (hob : o.blk ≠ b.blk)
    (head cap x : BitVec 32) (q : List (BitVec 32)) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ gp ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧ Rep s.mem r b head cap q ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn gp, [.ptr (.val r), .int 32 (.val x)], tys, {}⟩
    ⦃fun ret _ s _ => (q.length < cap.toNat → ret = .ret (.int 32 (.val 1#32)) ∧
        Rep s.mem r b head cap (q ++ [x])) ∧
      (¬q.length < cap.toNat → ret = .ret (.int 32 (.val 0#32)) ∧ Rep s.mem r b head cap q); ET⦄ ∧
    ⦃fun _ s _ => s = s₀ ∧ gq ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      Rep s.mem r b head cap q ∧ OutW s.mem o ∧ (s.mem.meta? o.blk).isSome = true ∧ s.mem.Wf ∧
      NoArgFrag (storedBytes s.mem (r.add 8) 12) ∧ NoArgFrag (storedBytes s.mem b (cap.toNat * 4))⦄
      Module.call {} mdl ⟨.fn gq, [.ptr (.val r), .ptr (.val o)], tys, {}⟩
    ⦃fun ret _ s _ => (q = [] → ret = .ret (.int 32 (.val 0#32)) ∧ Rep s.mem r b head cap q) ∧
      (∀ v qs, q = v :: qs → ret = .ret (.int 32 (.val 1#32)) ∧ Cell s.mem o 4 v ∧
        Rep s.mem r b ((head + 1#32).umod cap) cap qs); ET⦄ :=
  ⟨ring_fifo_push mdl gp hgp r b hr hbt head cap x q tys s₀,
    triple_post_mono (ring_pop_spec mdl gq hgq r o b hr ho hbt ho0 hor hob head cap q tys s₀)
      (fun _ _ _ _ ⟨hret, _, hrep, hc⟩ =>
        ⟨(fun he => by subst he; simpa [popV, popH, popQ] using ⟨hret, hrep⟩),
         (fun v qs he => by
          subst he; simp only [popV, popH, popQ, reduceCtorEq, ite_false, List.tail_cons] at hret hrep
          exact ⟨hret, hc v qs rfl, hrep⟩)⟩)⟩

end

end CaseStudies.Ported.F3.RingBuffer
