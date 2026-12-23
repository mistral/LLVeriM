import Equiv.Ops.MemLoad
import Equiv.Bridge.MemExamples

/-!
# Examples for `MemLoad`

Concrete loads from the initial states, decided by the kernel. Each one shows that the hypotheses
of `load_agree_scalar` or `load_agree_ptr` hold on a real memory, so the statements are not
vacuous. It also gives the results of both sides, and a mutation that the relation rejects.

* `i32 42`: `MemRel` holds, the load lemma applies, and both sides read 42. Mutation: LLVM2Lean
  storing 43 breaks `MemRel`.
* `double 3.0`: the same.
* `i64` of a stored `ptr`: `hnf` fails, because the bytes read are fragments. Both sides read the
  address of the pointer only at an oracle that reproduces Vellvm's layout: 4 at the oracle
  `(4, 8)`, 16 at the all-zero oracle, which `MemRel` accepts too. So `LoadAgreeScalarAddr`
  needs `AddrAgree`. The `ptr` load of the same bytes is `load_agree_ptr`'s case (`PtrRun`).
* An `i64` load past the end of a 4-byte slot is UB on both sides, and `load_agree_scalar`
  applies.
-/

namespace Equiv.Ops.LoadExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV read_byte_raw_mem)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store Load)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem Ptr Byte BlockMeta Ty)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## Boolean checks of the hypotheses -/

/-- `AccessOk` at a block with metadata `k`, by a Boolean check of `k`. -/
theorem accessOk_of (m : Mem) (q : Ptr) (n al vsize : Nat) (w : Bool) (k : BlockMeta)
    (hk : m.meta? q.blk = some k)
    (h : (decide (k.live ≠ .dead) && (k.live != .alive || k.hidden == false)
      && (k.live != .alive || decide (k.alignsAt q.off al))
      && (k.live != .alive || !w || k.readOnly == false)
      && decide (q.off.toNat + n ≤ k.size → q.off.toNat + n ≤ vsize)
      && decide (k.kind ≠ .func)) = true) :
    AccessOk m q n al vsize w := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k' hk' <;> rw [hk] at hk' <;> cases hk'
  · exact h1
  · intro ha; rcases h2 with h2 | h2 <;> simp_all
  · intro ha; rcases h3 with h3 | h3
    · exact absurd ha h3
    · exact h3
  · intro ha hw; rcases h4 with (h4 | h4) | h4 <;> simp_all
  · exact h5
  · exact h6

/-- `Strict` against an LLVM2Lean value: Vellvm returns a related one. -/
theorem strict_val {X Y : Type} {R : VState × X → Y × Mem → Prop} {r : Vellvm.Semantics.EOU.EOU (VState × X)}
    {b : Y × Mem} (h : MemResultRel.Strict R r (.ok b)) : ∃ a, r = .raise_ret a ∧ R a b := by
  cases h with | val a _ h => exact ⟨a, rfl, h⟩

/-- `Strict` against LLVM2Lean's UB: Vellvm's UB. -/
theorem strict_ub {X Y : Type} {R : VState × X → Y × Mem → Prop} {r : Vellvm.Semantics.EOU.EOU (VState × X)}
    {w : String} (h : MemResultRel.Strict R r (.error (.ub w))) : ∃ s, r = .raise_ub s := by
  cases h with | ub s _ => exact ⟨s, rfl⟩

/-- `AddrAgree` for a table, by a Boolean check of each entry. -/
theorem addrAgree_of (l : List (N × Nat × Z)) (m : Mem)
    (h : l.all (fun e => (m.meta? e.2.1).all fun k => k.addr == BitVec.ofInt 64 e.2.2.toInt) = true) :
    AddrAgree (PtrMap.ofList l) m := by
  intro aid b base k hb hk
  simp only [PtrMap.ofList, Option.map_eq_some_iff] at hb
  obtain ⟨⟨a, b', base'⟩, he, he2⟩ := hb
  cases he2
  have := List.all_eq_true.1 h _ (List.mem_of_find?_eq_some he)
  rw [hk] at this
  simpa using this

/-- The conclusion of the load lemmas: `load dt` at Vellvm's `(addr, [aid])` against `load t` at
LLVM2Lean's `blockPtr b addr base`. -/
abbrev LoadStrict (μ : MemMap) (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (s : VState)
    (m : Mem) (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (al : Nat) : Prop :=
  MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
    (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
    ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m))

/-- Whether a byte is a pointer fragment. -/
def isFrag : Byte → Bool
  | .frag .. => true
  | _ => false

/-- `hnf`, by a Boolean check. -/
theorem noFrag_of (bs : List Byte) (h : bs.all (fun b => !isFrag b) = true) :
    ∀ p i as, Byte.frag p i as ∉ bs := by
  intro p i as hm
  have := List.all_eq_true.1 h _ hm
  simp [isFrag] at this

private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def i64 : dtyp := .DTYPE_Base (.DTYPE_I 64)
private def dbl : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)
private def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer
private def iv32 (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 (Z.ofInt n)))

/-- The integer a Vellvm load returned, if it returned one. -/
def vInt : Vellvm.Semantics.EOU.EOU (VState × dvalue) → Option Int
  | .raise_ret (_, .DVALUE_Base (.DVALUE_I _ x)) => some (Vellvm.Numeric.Integers.unsigned _ x).toInt
  | _ => none

/-- The integer an LLVM2Lean load returned, if it returned one. -/
def lInt : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Val → Option Nat
  | .ok (.int _ (.val v)) => some v.toNat
  | _ => none

/-! ## `store i32 42, p; load i32 p`

Vellvm: `MemPush`, then `p = alloca i32`, which is allocation 1 at address 4. LLVM2Lean: the
frame, then `alloca 4 4`, which is block 1 at the all-zero oracle. -/

def st42V : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  handle_memoryM (Store i32 p (iv32 42))
  pure p

/-- LLVM2Lean's memory after `store i32 v, p`. -/
def st42L (v : Nat) : Mem := ok do
  let (p, m) ← Mem.empty.pushFrame.alloca 4 4 false 0
  m.store (.int 32) (.val p) (.int 32 (.val (BitVec.ofNat 32 v))) 4

def tab42 : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 4)]
def size42 : List (N × Nat) := [(N.ofNat 1, 4)]
abbrev μ42 : MemMap := MemMap.ofList tab42 size42 []

/-- The pointer: allocation 1 at address 4. -/
example : (runMem st42V initial_state).map (fun r => match r.2 with
    | .DVALUE_Base (.DVALUE_Pointer p) => some (p.1.toInt, (p.2 : Option (List N)).map (List.map N.toNat))
    | _ => none) = some (some (4, some [1])) := by
  decide +kernel

theorem st42_rel : MemRel μ42 (final st42V) (st42L 42) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- Mutation: LLVM2Lean stored 43. -/
example : memRel? tab42 size42 [] [] (final st42V) (st42L 43) = false := by decide +kernel

/-- **`load_agree_scalar` applies** to `load i32 p`: every hypothesis holds, by the kernel. -/
theorem ld42 : LoadStrict μ42 (.DTYPE_I 32) (.int 32) (final st42V) (st42L 42) (Z.ofInt 4) (N.ofNat 1) 1
    (Z.ofInt 4) 4 := load_agree_scalar μ42 (final st42V) (st42L 42) st42_rel (.DTYPE_I 32) (.int 32)
  (.int _) (.inl ⟨_, rfl, by decide⟩) (by decide) (by unfold StoreSizeAgree; decide +kernel)
  (by decide) (Z.ofInt 4) (N.ofNat 1) 1 (Z.ofInt 4) (by decide +kernel) (by decide +kernel) 4
  (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
  (noFrag_of _ (by decide +kernel))

/-- LLVM2Lean reads 42. -/
theorem ld42L : Mem.loadU (st42L 42) (.int 32) (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) 4
    = .ok (.int 32 (.val 42)) := by decide +kernel

/-- Vellvm therefore reads an `i32` related to 42 (the kernel does not unfold Vellvm's
`memory_bytes_to_dvalue`, defined by well-founded recursion, so Vellvm's side is obtained
from the lemma). -/
example : ∃ s' v, runMemE (handle_memoryM (Load i32 (vptr (Z.ofInt 4, some [N.ofNat 1])))) (final st42V)
      = .raise_ret (s', v) ∧ ValRel μ42.ι i32 v (.int 32 (.val 42)) := by
  have h := ld42; unfold LoadStrict at h; rw [ld42L] at h
  obtain ⟨⟨s', v⟩, hr, -, -, hv⟩ := strict_val h
  exact ⟨s', v, hr, hv⟩

/-! ## `store double 3.0, p; load double p` -/

/-- `3.0` as a Vellvm double. -/
def three : Vellvm.Semantics.DynamicValues.ll_double :=
  Vellvm.Numeric.Floats.Float.of_long (Vellvm.Numeric.Integers.repr 64 (Z.ofInt 3))

/-- Its bits, `0x4008000000000000`. -/
example : (Equiv.Bridge.Float.toBits64 three).toNat = 0x4008000000000000 := by decide +kernel

def dblV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca dbl (N.ofNat 1) none)
  handle_memoryM (Store dbl p (.DVALUE_Base (.DVALUE_Double three)))
  pure p

def dblL (v : Nat) : Mem := ok do
  let (p, m) ← Mem.empty.pushFrame.alloca 8 8 false 0
  m.store (.fp .double) (.val p) (.int 64 (.val (BitVec.ofNat 64 v))) 8

def tabD : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 8)]
def sizeD : List (N × Nat) := [(N.ofNat 1, 8)]
abbrev μD : MemMap := MemMap.ofList tabD sizeD []

theorem dbl_rel : MemRel μD (final dblV) (dblL 0x4008000000000000) :=
  (memRel?_sound (gs := []) (by decide +kernel)).1

/-- Mutation: LLVM2Lean stored `3.0000000000000004` (the last bit flipped). -/
example : memRel? tabD sizeD [] [] (final dblV) (dblL 0x4008000000000001) = false := by
  decide +kernel

theorem ldD : LoadStrict μD (.DTYPE_FP .FP_double) (.fp .double) (final dblV)
    (dblL 0x4008000000000000) (Z.ofInt 8) (N.ofNat 1) 1 (Z.ofInt 8) 8 := load_agree_scalar μD (final dblV) (dblL 0x4008000000000000) dbl_rel
  (.DTYPE_FP .FP_double) (.fp .double) (.fp _ _ rfl) (.inr (.inr (.inl rfl))) (by decide)
  (by unfold StoreSizeAgree; decide +kernel) (by decide) (Z.ofInt 8) (N.ofNat 1) 1 (Z.ofInt 8)
  (by decide +kernel) (by decide +kernel) 8 (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))
  (fun _ _ => rfl) (noFrag_of _ (by decide +kernel))

/-! ## `store ptr p, q; load i64 q` and `load ptr q`

Vellvm: `p = alloca i32` (allocation 1, address 4), `q = alloca ptr` (allocation 2, address 8).
LLVM2Lean: the same allocations as blocks 1 and 2, at the oracle's answers `c` and `c2`. -/

def ptrV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca i32 (N.ofNat 1) none)
  let q ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  handle_memoryM (Store ptrT q p)
  pure q

def ptrL (c c2 : Nat) : Mem := ok do
  let (p, m) ← Mem.empty.pushFrame.alloca 4 4 false c
  let (q, m) ← m.alloca 8 8 false c2
  m.store (.ptr 0) (.val q) (.ptr (.val p)) 8

def tabP : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 4), (N.ofNat 2, 2, Z.ofInt 8)]
def sizeP : List (N × Nat) := [(N.ofNat 1, 4), (N.ofNat 2, 8)]
abbrev μP : MemMap := MemMap.ofList tabP sizeP []

/-- `MemRel` holds at both oracles: at `(4, 8)`, which reproduces Vellvm's addresses, and at the
all-zero oracle, where LLVM2Lean's blocks are at 16 and 32 (F3: addresses are not related). -/
theorem ptr_rel : MemRel μP (final ptrV) (ptrL 4 8) := (memRel?_sound (gs := []) (by decide +kernel)).1
theorem ptr_rel0 : MemRel μP (final ptrV) (ptrL 0 0) := (memRel?_sound (gs := []) (by decide +kernel)).1

example : ((ptrL 4 8).meta? 1).map (·.addr.toNat) = some 4 ∧
    ((ptrL 4 8).meta? 2).map (·.addr.toNat) = some 8 ∧
    ((ptrL 0 0).meta? 1).map (·.addr.toNat) = some 16 := by
  decide +kernel

/-- The `i64` load: **`hnf` fails**, since the bytes read are `p`'s fragments. -/
example : ((ptrL 4 8).readBytes 2 0 8).all (fun b => !isFrag b) = false := by decide +kernel

/-- Vellvm's bytes are `p`'s fragments (`ptr_run` below), which an `i64` load reads as
`ptr_to_int p = 4`. LLVM2Lean reads 4 at the oracle `(4, 8)`, where `AddrAgree` holds. At the
all-zero oracle it reads 16: the mutation that `LoadAgreeScalarAddr`'s `haddr` excludes. -/
example : lInt (Mem.loadU (ptrL 4 8) (.int 64) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8) = some 4 ∧
    lInt (Mem.loadU (ptrL 0 0) (.int 64) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8) = some 16 := by
  decide +kernel

/-- `AddrAgree` at the oracle `(4, 8)`, and not at the all-zero oracle. -/
theorem ptr_addr : AddrAgree μP.ι (ptrL 4 8) := addrAgree_of _ _ (by decide +kernel)

/-- The shifted all-zero oracle breaks `AddrAgree` (block 1 at 16, Vellvm's allocation 1 at 4). -/
theorem ptr_not_addr : ¬ AddrAgree μP.ι (ptrL 0 0) := by
  intro h
  have hk : ((ptrL 0 0).meta? 1).map (·.addr) = some (BitVec.ofNat 64 16) := by decide +kernel
  obtain ⟨k, hk', hka⟩ : ∃ k, (ptrL 0 0).meta? 1 = some k ∧ k.addr = BitVec.ofNat 64 16 := by
    revert hk; cases (ptrL 0 0).meta? 1 <;> simp
  have := h (N.ofNat 1) 1 (Z.ofInt 4) k (by decide +kernel) hk'
  rw [hka] at this
  exact absurd this (by decide +kernel)

/-- Whether a Vellvm byte is the `j`-th fragment of a pointer at `a` with provenance `[aid]`. -/
def isPtrByte (a : Int) (aid j : Nat) : Vellvm.Semantics.MemoryBytes.memory_byte → Bool
  | .BYTE_Pointer (x, some [y]) i => x.toInt == a && y.toNat == aid && i.toNat == j
  | _ => false

theorem isPtrByte_eq {a : Int} {aid j : Nat} {mb : Vellvm.Semantics.MemoryBytes.memory_byte}
    (h : isPtrByte a aid j mb = true) : mb = .BYTE_Pointer (Z.ofInt a, some [N.ofNat aid]) (N.ofNat j) := by
  unfold isPtrByte at h
  split at h
  · rename_i x y i
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hx, hy⟩, hi⟩ := h
    rw [← hx, ← hy, ← hi, Equiv.Bridge.Num.Z_ofInt_toInt, Equiv.Bridge.Num.N_ofNat_toNat,
      Equiv.Bridge.Num.N_ofNat_toNat]
  · cases h

theorem ptr_run : PtrRun (memV (final ptrV)) (Z.ofInt 8) (Z.ofInt 4, some [N.ofNat 1]) := by
  have h : (List.range 8).all (fun j => (Vellvm.Utils.IntMaps.IM.elements (memV (final ptrV))).any
      (fun e => e.1 == Z.ofInt (8 + j) &&
        isPtrByte 4 1 j e.2.1)) = true := by
    decide +kernel
  intro j hj
  have := List.all_eq_true.1 h j (List.mem_range.2 hj)
  obtain ⟨⟨a, mb, o⟩, hm, he⟩ := List.any_eq_true.1 this
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, he⟩ := he
  rw [isPtrByte_eq he] at hm
  refine ⟨o, ?_⟩
  exact (Std.TreeMap.mem_toList_iff_getElem?_eq_some
    (t := ((memV (final ptrV)) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _ Vellvm.Utils.IntMaps.IM.cmp))).mp
    (by rw [show (Z.ofInt 8).toInt = 8 from rfl]; exact hm)

theorem ldP : LoadStrict μP .DTYPE_Pointer (.ptr 0) (final ptrV) (ptrL 0 0) (Z.ofInt 8) (N.ofNat 2) 2
    (Z.ofInt 8) 8 := load_agree_ptr μP (final ptrV) (ptrL 0 0) ptr_rel0 (by decide +kernel)
  (by unfold StoreSizeAgree; decide +kernel) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8)
  (by decide +kernel) (by decide +kernel) 8 (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))
  (fun _ _ => rfl) _ ptr_run (by decide +kernel)

/-! ## A mixed null run

The null pointer at address 16, `(16, some [])`, stored as Vellvm's eight `BYTE_Pointer` bytes;
LLVM2Lean holds fragment 0 of the null block's pointer followed by the address's bytes 1 to 7.
The run is related byte by byte, it is not one pointer's fragments, LLVM2Lean does not refuse it,
so `ptr_run_bytes` gives its third case (`MixedNullRun`), and the load decodes to `.noprov 16`
(`mixedNull_load`), which `PtrRel.noprovNil` relates to Vellvm's pointer. -/

/-- Vellvm's pointer. -/
def mixP : VPtr := (Z.ofInt 16, some [])

/-- Vellvm's bytes. -/
def mixV : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  (List.range 8).map fun k => .BYTE_Pointer mixP (N.ofNat k)

/-- LLVM2Lean's bytes: the null block's fragment 0, then address bytes 1 to 7. -/
def mixL : List Byte :=
  .frag ⟨0, BitVec.ofInt 64 16, []⟩ ⟨0, by decide⟩ 0 ::
    (List.range' 1 7).map fun k => .bits (addrByte (BitVec.ofInt 64 16) k) 0

theorem mix_rel : ∀ i (h1 : i < mixV.length) (h2 : i < mixL.length),
    ByteRel μP.ι mixV[i] mixL[i] := by
  intro i h1 h2
  apply byteRel?_sound
  have : i < 8 := by simpa [mixV] using h1
  revert h1 h2
  revert i
  decide +kernel

theorem mix_run : ∀ k (hk : k < mixV.length), mixV[k] = .BYTE_Pointer mixP (N.ofNat k) := by
  intro k hk; simp [mixV]

theorem mix_null : MixedNullRun mixP mixL :=
  ⟨.inl rfl, rfl, by decide +kernel, 1, _, rfl⟩

theorem mix_notFrags : ∀ q : Ptr, mixL ≠ q.frags 0 := by
  intro q h
  have := congrArg (·[1]?) h
  simp [mixL, Ptr.frags] at this

theorem mix_noHide : LLVM2Lean.IR.Fixed.loadHidesAddr (ptrL 0 0).fixedOf (.ptr 0) mixL = false := by
  decide +kernel

/-- `ptr_run_bytes` on these bytes lands in its third case and only there. -/
theorem mix_case : (¬ ∃ q, PtrRel μP.ι mixP (.val q) ∧ mixL = q.frags 0) ∧
    LLVM2Lean.IR.Fixed.loadHidesAddr (ptrL 0 0).fixedOf (.ptr 0) mixL = false ∧ MixedNullRun mixP mixL :=
  ⟨fun ⟨q, _, h⟩ => mix_notFrags q h, mix_noHide, mix_null⟩

/-- The same case through `ptr_run_bytes` itself, from the byte relation (`mix_rel`). -/
theorem mix_via_run_bytes : MixedNullRun mixP mixL := by
  rcases ptr_run_bytes (ι := μP.ι) (ptrL 0 0).fixedOf rfl rfl mix_rel mix_run
      ⟨_, _, _, List.mem_cons_self ..⟩ with ⟨q, -, h⟩ | h | h
  · exact absurd h (mix_notFrags q)
  · rw [mix_noHide] at h; cases h
  · exact h

/-- At `ptrL 0 0` (null block at address 0), LLVM2Lean reads these bytes as the address 16 without
provenance, and that value is related to Vellvm's `(16, some [])`. -/
theorem mix_load : LLVM2Lean.IR.Fixed.loadRefusal (ptrL 0 0).fixedOf (.ptr 0) mixL = none ∧
    ValRel μP.ι (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer mixP))
      (LLVM2Lean.IR.decode (.ptr 0) ((ptrL 0 0).loadBytes (.ptr 0) mixL)) := by
  obtain ⟨h1, h2⟩ := mixedNull_load (ptrL 0 0) (by decide +kernel) mix_null mix_noHide
  exact ⟨h1, by rw [h2]; exact .ptr _ _ (.noprovNil _ _ _)⟩

/-! ## Past the end: `load i64` from the 4-byte slot of `i32 42` -/

/-- Both sides: UB. -/
example : (match runMemE (handle_memoryM (Load i64 (vptr (Z.ofInt 4, some [N.ofNat 1])))) (final st42V) with
      | .raise_ub _ => true | _ => false) = true ∧
    (match Mem.loadU (st42L 42) (.int 64) (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) 8 with
      | .error (.ub _) => true | _ => false) = true := by
  decide +kernel

/-- `load_agree_scalar` applies there too: `AccessOk`'s size clause is vacuous past the end. -/
theorem ldPast : LoadStrict μ42 (.DTYPE_I 64) (.int 64) (final st42V) (st42L 42) (Z.ofInt 4) (N.ofNat 1) 1
    (Z.ofInt 4) 4 := load_agree_scalar μ42 (final st42V) (st42L 42) st42_rel (.DTYPE_I 64) (.int 64)
  (.int _) (.inl ⟨_, rfl, by decide⟩) (by decide) (by unfold StoreSizeAgree; decide +kernel)
  (by decide) (Z.ofInt 4) (N.ofNat 1) 1 (Z.ofInt 4) (by decide +kernel) (by decide +kernel) 4
  (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
  (noFrag_of _ (by decide +kernel))

end Equiv.Ops.LoadExamples
