import FVM.Libraries.Memory.Binding.Bytes.Rule
import FVM.Libraries.Memory.Binding.Bytes.Race
import FVM.Libraries.Memory.WeakModels.C11Ord

/-!
# The byte binding at a second instance

The byte binding (`FVM.Libraries.Memory.Binding.Bytes`) names no language: here it runs at an
instance with C11's modes and plain accesses (`Option C11Ord`,
`FVM.Libraries.Memory.WeakModels.C11Ord`), blocks numbered by `Nat`, bytes as `Nat` and `0` as the
initial value, as a byte-addressed language whose unwritten memory is zero would have it.

* **Locations from a pointer and a type** (`AccLoc.of`): at a pointer of a block and an offset
  and a type of a byte or a word, `.of q t` is found by dot notation where a location is expected,
  with the type written as a constructor, and has the pointer's block and offset and the type's
  size.
* **Byte labels** (`ILab.expand`): a two-byte write gives two byte events at consecutive offsets; a
  list shorter than the location is padded with the initial value.
* **Apart byte modes**: a two-byte access inside a four-byte one is apart from it; two accesses of
  one extent are not.
* **Fences order as their access modes say**: at this instance, which keeps the default fence
  classifier, a byte's is the one read from release, acquire and sequential consistency, by `rfl`;
  at modes whose fence orders reads with reads only (`RR`), a byte fence orders that pair and no
  other.
* **The two memories**: the sequential memory reads the initial value where nothing was written,
  and the guessing memory's accesses have one key per atomic request.
* **Lawfulness at this instance**: SC's binding is lawful in order (`byteBind_lawful`), and the
  binding of every fit index under the race rule is lawful as a whole (`byteBind_lawfulW`), with a
  condition on the whole run beside the rule too (`BRace.ruleW`) when every well-formed one-thread
  graph the model accepts meets it (`BRace.Ok`); an index with no tearing in coherence and every
  source joint is fit.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.Bytes.Toy

open FVM.Concurrency

/-- Unwritten memory is zero. -/
instance : ByteInit Nat := ⟨0⟩

/-- Every byte starts zero. -/
instance : ByteInitAt Nat Nat := ⟨fun _ => 0⟩

/-- The instance's modes: plain (`none`) or atomic at a C11 ordering. -/
abbrev Md := Option C11Ord

/-- A location of four bytes at offset `8` of block `3`. -/
def w4 : AccLoc Nat := { blk := 3, off := 8, size := 4 }

/-- A location of two bytes inside `w4`. -/
def w2 : AccLoc Nat := { blk := 3, off := 10, size := 2 }

/-! ## Locations from a pointer and a type -/

/-- A pointer of the instance: a block and a byte offset in it. -/
structure Ptr where
  /-- the block -/
  blk : Nat
  /-- the byte offset -/
  off : Nat

/-- A type of the instance's accesses: a byte, or a word of four bytes. -/
inductive Ty where
  /-- one byte -/
  | byte
  /-- four bytes -/
  | word

/-- A pointer names its block and offset; a byte takes one byte, a word four. -/
instance : AccessPointer Ptr Ty Nat where
  blk q := q.blk
  off q := q.off
  size
    | .byte => 1
    | .word => 4

/-- A word access through `q`, written as a language writes it: dot notation where a location is
expected, the type a constructor. -/
def wordAt (q : Ptr) : AccLoc Nat := .of q .word

#guard wordAt ⟨3, 8⟩ == w4
#guard AccLoc.of (⟨3, 10⟩ : Ptr) Ty.byte == { blk := 3, off := 10, size := 1 }

example : wordAt ⟨3, 8⟩ = w4 := rfl

example (q : Ptr) : (AccLoc.of q Ty.word).byte 3 = (q.blk, q.off + 3) := rfl

/-! ## Byte labels -/

#guard (ILab.expand (O := Empty) 7 (.wr (some .release : Md) w2 [5, 6])).map Lab.loc? ==
  [some (3, 10), some (3, 11)]
#guard (ILab.expand (O := Empty) 7 (.wr (some .release : Md) w2 [5])).map Lab.wval? ==
  [some 5, some 0]
#guard (ILab.expand (O := Empty) 7 (.fence (some .seqCst : Md) : ILab Md Nat Nat Empty)).length == 1

/-! ## Apart byte modes -/

#guard ModeClass.apart (⟨some .release, 1, w4, 2⟩ : ByteMode Md Nat) ⟨some .acquire, 2, w2, 0⟩
#guard !ModeClass.apart (⟨some .release, 1, w4, 2⟩ : ByteMode Md Nat) ⟨some .acquire, 2, w4, 2⟩
#guard ModeClass.atomic (⟨some .relaxed, 1, w4, 0⟩ : ByteMode Md Nat)
#guard !ModeClass.atomic (⟨none, 1, w4, 0⟩ : ByteMode Md Nat)

/-- With no apart access modes, apart is mixed extents. -/
example (m m' : ByteMode Md Nat) : ModeClass.apart m m' = m.acc.mixed m'.acc :=
  ByteMode.apart_eq_of_noApart (fun _ _ => rfl) m m'

/-! ## Fences -/

/-- **At this instance a byte fence orders as the default reads it** off release, acquire and
sequential consistency, the access mode keeping the default fence classifier. -/
example (m : ByteMode Md Nat) (k k' : AccKind) :
    ModeClass.orders m k k' = (k.isMemory && k'.isMemory && (ModeClass.sc m ||
      (decide (k = .read) && ModeClass.acq m) || (decide (k' = .write) && ModeClass.rel m))) :=
  rfl

/-- Modes with one fence, which orders the reads before it with the reads after it and nothing
else, though it neither releases nor acquires. -/
inductive RR where
  | rr
  deriving DecidableEq

instance : ModeClass RR where
  atomic _ := true
  rel _ := false
  acq _ := false
  sc _ := false
  orders _ k k' := k == .read && k' == .read

#guard ModeClass.orders (⟨.rr, 0, w4, 0⟩ : ByteMode RR Nat) .read .read
#guard !ModeClass.orders (⟨.rr, 0, w4, 0⟩ : ByteMode RR Nat) .write .write
#guard !ModeClass.orders (⟨.rr, 0, w4, 0⟩ : ByteMode RR Nat) .read .write

/-! ## The two memories -/

/-- The sequential memory after a two-byte write inside a four-byte location. -/
def s₁ : SMem Nat Nat := (SMem.init : SMem Nat Nat).write w2 [5, 6]

#guard s₁.read w4 == [0, 0, 5, 6]

-- An atomic two-byte write keyed `[4, 9]` takes the first key at both bytes.
#guard ((BReq.write (some .release : Md) 1 w2 [5, 6] : BReq Md Nat Nat Unit).accs [4, 9]).map
  BAcc.akey == [some 4, some 4]
-- A plain one takes a key per byte.
#guard ((BReq.write (none : Md) 1 w2 [5, 6] : BReq Md Nat Nat Unit).accs [4, 9]).map
  (fun a : BAcc Md Nat Nat => a.wk) == [4, 9]

example (q : BReq Md Nat Nat Unit) (c : q.Ch) : OneKey (q.accs c) := oneKey_accs q c

/-! ## Lawfulness at this instance -/

variable {E O : Type}

/-- SC's binding at this instance is lawful, whatever the kinds of the pool's faults. -/
example (π : PoolKinds) (obs : E → Option O) :
    (byteBind (BIx.sc : BIx Md Nat Nat O) .model π obs).Lawful :=
  byteBind_lawful BIx.sc_ok obs

/-- **The presets are fit**: SC, and RC11 and coherence-only over the C++20 release sequence. -/
example : (BIx.sc : BIx Md Nat Nat O).Ok := BIx.sc_ok

/-- RC11 over the C++20 release sequence. -/
example : (BIx.rc11 RC11.rs20 : BIx Md Nat Nat O).Ok := BIx.rc11_ok RC11.rs20_loops

/-- Coherence-only over the C++20 release sequence. -/
example : (BIx.coh RC11.rs20 : BIx Md Nat Nat O).Ok := BIx.coh_ok RC11.rs20_loops

/-- A preset under another tearing rule, not on groups, stays fit. -/
example : ({ BIx.sc with tear := .ntc } : BIx Md Nat Nat O).Ok := BIx.sc_ok.withTear BTear.ntc_ne

/-- And under another update atomicity, a fit one. -/
example : ({ BIx.rc11 RC11.rs20 with upd := .joint .any } : BIx Md Nat Nat O).Ok :=
  (BIx.rc11_ok RC11.rs20_loops).withUpd JointRel.any_bounded

/-- **A byte binding built with explicit kinds of the pool's faults reads them.** -/
example (π : PoolKinds) (obs : E → Option O) :
    (byteBind (BIx.sc : BIx Md Nat Nat O) .model π obs).poolKinds = π :=
  rfl

/-- Also under the race rule. -/
example (π : PoolKinds) (obs : E → Option O) :
    (byteBind (BIx.sc : BIx Md Nat Nat O) (.rule RC11.rs20) π obs).poolKinds = π :=
  rfl

/-- The binding of every fit index under the race rule (a racing read measured with RC11's
happens-before over the C++20 release sequence) is lawful as a whole at this instance. -/
example (obs : E → Option O) (ix : BIx Md Nat Nat O) (h : ix.Ok) :
    (byteBind ix (.rule RC11.rs20) PoolKinds.default obs).LawfulW :=
  byteBind_lawfulW h _ obs

/-- An index with no tearing in coherence and every source joint is fit, whatever the base. -/
example (b : BBase Md Nat Nat O) (hb : b.Ok) : (⟨b, .joint .any, .ntc⟩ : BIx Md Nat Nat O).Ok :=
  ⟨hb, JointRel.any_bounded, BTear.ntc_ne⟩

/-- Its model is truncation-exact over SC or RC11. -/
example (rs : RE (ByteMode Md Nat) (ByteLoc Nat) Nat O) :
    (byteModel (⟨.rc11 rs, .joint .any, .ntc⟩ : BIx Md Nat Nat O)).TruncExact :=
  byteModel_truncExact _

/-- The binding of every fit index under the race rule with a condition on the whole run is lawful
as a whole when the condition holds of every well-formed one-thread graph the model accepts
(`BRace.Ok`). -/
example (obs : E → Option O) (ix : BIx Md Nat Nat O) (h : ix.Ok)
    (W : Graph (ByteMode Md Nat) (ByteLoc Nat) Nat O → Prop)
    (hW : (BRace.ruleW RC11.rs20 W).Ok (byteModel ix)) :
    (byteBind ix (.ruleW RC11.rs20 W) PoolKinds.default obs).LawfulW :=
  byteBind_lawfulW h _ obs hW

/-- A condition every graph meets needs nothing. -/
example (obs : E → Option O) (ix : BIx Md Nat Nat O) (h : ix.Ok) :
    (byteBind ix (.ruleW RC11.rs20 fun _ => True) PoolKinds.default obs).LawfulW :=
  byteBind_lawfulW h _ obs fun _ _ _ _ _ => trivial

/-- The byte modes of one extent are not apart (`ByteMode.apart_of_ofExt`, the access modes' test
by `rfl`). -/
example {m m' : ByteMode Md Nat} (h : m.OfExt w4) (h' : m'.OfExt w4) :
    ModeClass.apart m m' = false :=
  ByteMode.apart_of_ofExt h h'

end FVM.Tests.Memory.Binding.Bytes.Toy
