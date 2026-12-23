import Equiv.Ops.MemLoadAddr
import Equiv.Ops.CmpConv
import Equiv.Ops.PtrInj

/-!
# `ptrtoint` and pointer `icmp` under `AddrAgreeAt`

`FragmentX.opF6` adds `ptrtoint` and `icmp` on pointers. Both read a pointer's address:

* Vellvm: `ptrtoint` is `convert_impure Ptrtoint` (`Implementations/Memory.lean:166`),
  `coerce_integer_to_int (some sz) (ptr_to_int p)`, that is `repr sz p.1`. A pointer `icmp` is
  `eval_icmp_base` on `ptr_to_addr` of both sides (`Operations/Compare.lean:83`), the `i64` of
  `repr 64 p.1` (`ptr_to_addr_eq`), so the integer comparison at 64 bits (`eval_icmp_ptr`).
* LLVM2Lean: `castVal .ptrtoint` (`Sem/Operand.lean:375`) gives `PPtr.toInt`, the address
  `addr?` cut or zero-extended to the width. It refuses an `unnamed_addr` block, a label
  block or an address the `captures` of a live parameter forbids (`unsupported`), and exposes the
  block (`St.expose`). `icmpVal .ptr` is `ptrIcmp` (`Sem/Inst.lean:249`), which compares the two
  addresses, after the label and `unnamed_addr` refusals.

## Statements

* `addr?_of_ptrRel`: under `AddrAgreeAt ι m p` (`AddrAgree` at the operand's allocation: F6's
  `MemF6.addr` is `AddrAgreeNoArgv`, which leaves out `argv`'s), with every mapped block present
  (`MemRel.mapped`) and the null block at 0 (`NullBlk`), LLVM2Lean's address of a pointer related
  to Vellvm's `p` is Vellvm's address modulo `2^64`, `BitVec.ofInt 64 p.1.toInt`. Every related
  pointer has no roots (`PlainP`, `plainP_of_ptrRel`).
* `ptrtoint_agree`: LLVM2Lean either refuses (`unsupported`, no claim) or returns the value
  related to Vellvm's, at a width `≤ 64` or for an address in `[0, 2^64)` (`InRange64`): Vellvm's
  `repr sz p.1` is not reduced modulo `2^64` first, LLVM2Lean's is.
* `icmp_ptr_agree`: the same for `icmp` on two pointers, every predicate, with and without
  `samesign`, poison operands included, when no mapped block is a label address (`hlab`; label
  blocks come only from `blockaddress`, outside F6). No width hypothesis: both sides compare 64-bit
  addresses.

The no-claim cases are LLVM2Lean's refusals: an `unnamed_addr` block (excluded by F6's
`NoUnnamedAddrObs`, `F6.BadUnnamedObs`) and a parameter's `captures` (F6 programs have no
`captures` attribute). The op steps (`Sim/InstrF6Ptr.lean`) consume these lemmas with `R_F6`'s
`MemF6.addr` and an operand outside `argv`.
-/

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.LLVMAst (icmp Ptrtoint)
open Vellvm.Numeric
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

namespace Equiv.Ops.PtrIntAgree

open Equiv.Bridge Equiv.Ops
open LLVM2Lean.IR FVM

/-! ## Vellvm's side -/

theorem bit_sizeof_ptr :
    Vellvm.Semantics.Implementations.Sizeof.Bit_sizeof_dtyp (DTYPE_Base DTYPE_Pointer) = 64 := by
  rw [Vellvm.Semantics.Implementations.Sizeof.Bit_sizeof_dtyp]; rfl

/-- `ptr_to_addr` is the `i64` of the address. -/
theorem ptr_to_addr_eq (p : VPtr) :
    Vellvm.Semantics.Operations.Compare.ptr_to_addr (Pa := ParamsV) p
      = pure (DVALUE_I 64 (Integers.repr 64 p.1)) := by
  unfold Vellvm.Semantics.Operations.Compare.ptr_to_addr
  simp only [Vellvm.Semantics.Interfaces.Sizeof.bit_sizeof_dtyp, bit_sizeof_ptr]
  rfl

/-- **Vellvm's pointer `icmp`** is LLVM2Lean's `evalBits` on the two addresses modulo `2^64`. -/
theorem eval_icmp_ptr (ss : Bool) (c : icmp) (p1 p2 : VPtr) :
    Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base (DVALUE_Pointer p1)) (DVALUE_Base (DVALUE_Pointer p2)) =
      pure (DVALUE_Base (toDvb 1 ((icmpPred c).evalBits ss (BitVec.ofInt 64 p1.1.toInt)
        (BitVec.ofInt 64 p2.1.toInt)))) := by
  simp only [Vellvm.Semantics.Operations.Compare.eval_icmp,
    Vellvm.Semantics.Operations.Compare.eval_icmp_base, ptr_to_addr_eq]
  have h := eval_int_icmp_bits ss c 64 (Integers.repr 64 p1.1) (Integers.repr 64 p2.1)
  rw [Equiv.Bridge.Int.toBV_repr, Equiv.Bridge.Int.toBV_repr] at h
  show (DVALUE_Base <$> Vellvm.Semantics.Operations.Compare.eval_icmp_int_base ss c _ _) = _
  simp only [Vellvm.Semantics.Operations.Compare.eval_icmp_int_base]
  split
  · rename_i e _
    have : e = rfl := rfl
    subst this
    rw [h]; rfl
  · rename_i hne _
    exact absurd rfl hne

theorem eval_icmp_ptr_poisonL (ss : Bool) (c : icmp) (p2 : VPtr) :
    Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base DVALUE_Poison) (DVALUE_Base (DVALUE_Pointer p2)) =
      pure (DVALUE_Base DVALUE_Poison) := rfl

theorem eval_icmp_ptr_poisonR (ss : Bool) (c : icmp) (p1 : VPtr) :
    Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base (DVALUE_Pointer p1)) (DVALUE_Base DVALUE_Poison) =
      pure (DVALUE_Base DVALUE_Poison) := rfl

theorem eval_icmp_ptr_poisonLR (ss : Bool) (c : icmp) :
    Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer)
      (DVALUE_Base DVALUE_Poison) (DVALUE_Base DVALUE_Poison) =
      pure (DVALUE_Base DVALUE_Poison) := rfl

/-- **Vellvm's `ptrtoint`** to `iN`: `repr sz` of the address. -/
theorem conv_ptrtoint (sz : positive) (p : VPtr) :
    convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer p))
      (DTYPE_Base (DTYPE_I sz)) = pure (DVALUE_Base (DVALUE_I sz (Integers.repr sz p.1))) := rfl

theorem conv_ptrtoint_poison (sz : positive) :
    convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) (DVALUE_Base DVALUE_Poison)
      (DTYPE_Base (DTYPE_I sz)) = pure (DVALUE_Base DVALUE_Poison) := rfl

/-! ## Addresses -/

/-- A pointer without roots (`Ptr.tags`): every pointer `PtrRel` relates. -/
def PlainP : PPtr → Prop
  | .val q => q.tags = []
  | _ => True

theorem plainP_of_ptrRel {ι : PtrMap} {p : VPtr} {pp : PPtr} (hp : PtrRel ι p pp) : PlainP pp := by
  cases hp <;> trivial

/-- **`AddrAgree` at one pointer**: if `p` belongs to one allocation and it is mapped, the block sits
at Vellvm's address (modulo `2^64`). It is all that `ptrtoint`/`icmp` read of the address invariant,
so F6's `AddrAgreeNoArgv` (which excludes `argv`'s allocations) gives it for an operand outside
`argv` (`InstrF6Ptr`). -/
def AddrAgreeAt (ι : PtrMap) (m : Mem) (p : VPtr) : Prop :=
  ∀ aid b base k, p.2 = some [aid] → ι.blockOf aid = some (b, base) → m.meta? b = some k →
    k.addr = BitVec.ofInt 64 base.toInt

/-- `AddrAgree` holds at every pointer. -/
theorem AddrAgree.addrAt {ι : PtrMap} {m : Mem} (h : AddrAgree ι m) (p : VPtr) : AddrAgreeAt ι m p :=
  fun aid b base k _ hb hk => h aid b base k hb hk

/-- **LLVM2Lean's address of a related pointer** under `AddrAgreeAt`: Vellvm's address modulo
`2^64`, for a pointer into a mapped block (`hmap`, `MemRel.mapped`), the null block (`NullBlk`) or
without provenance. -/
theorem addr?_of_ptrRel {ι : PtrMap} {m : Mem} {p : VPtr} (hA : AddrAgreeAt ι m p) (hN : NullBlk m)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    {pp : PPtr} (hp : PtrRel ι p pp) :
    pp.addr? m = some (BitVec.ofInt 64 p.1.toInt) := by
  obtain ⟨k0, hk0, hk0a, -, -⟩ := hN
  cases hp with
  | alloc a aid b base hι =>
    obtain ⟨k, hk⟩ := hmap aid b base hι
    have := hA aid b base k rfl hι hk
    simp only [PPtr.addr?_val, Mem.addrOf, hk, Option.map_some, this, ← BitVec.ofInt_add]
    congr 2; omega
  | nullBlock a =>
    simp only [PPtr.addr?_val, Mem.addrOf, hk0, Option.map_some, hk0a]
    exact congrArg some (BitVec.zero_add _)
  | nullBlockWild a =>
    simp only [PPtr.addr?_val, Mem.addrOf, hk0, Option.map_some, hk0a]
    exact congrArg some (BitVec.zero_add _)
  | noprovNil a => rfl
  | noprovWild a => rfl

/-- No related pointer points into a label block, when no mapped block is one (`hlab`). -/
theorem labelOff?_of_ptrRel {ι : PtrMap} {m : Mem} (hN : NullBlk m)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → m.labelAt b = false)
    {p : VPtr} {pp : PPtr} (hp : PtrRel ι p pp) : pp.labelOff? m = none := by
  obtain ⟨k0, hk0, -, -, hk0l⟩ := hN
  have h0 : m.labelAt 0 = false := by simp [Mem.labelAt, hk0, hk0l]
  cases hp with
  | alloc a aid b base hι => simp [PPtr.labelOff?, hlab aid b base hι]
  | nullBlock a => simp [PPtr.labelOff?, h0]
  | nullBlockWild a => simp [PPtr.labelOff?, h0]
  | noprovNil => rfl
  | noprovWild => rfl

/-- `ofInt 64` cut or zero-extended to `n` bits is `ofInt n`, for `n ≤ 64` or an address in
`[0, 2^64)`. -/
theorem setWidth_ofInt64 (a : Int) (n : Nat) (h : n ≤ 64 ∨ (0 ≤ a ∧ a < 2 ^ 64)) :
    (BitVec.ofInt 64 a).setWidth n = BitVec.ofInt n a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  apply Int.ofNat_inj.1
  simp only [Int.natCast_emod, BitVec.toNat_ofInt, Int.natCast_pow, Int.cast_ofNat_Int]
  have h2 : (0:Int) < 2 ^ n := Int.pow_pos (by decide)
  rcases h with h | ⟨h0, h1⟩
  · have : (2:Int) ^ n ∣ 2 ^ 64 := ⟨2 ^ (64 - n), by rw [← Int.pow_add]; congr 1; omega⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_emod_of_dvd a this
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_eq_of_lt h0 h1]

/-! ## LLVM2Lean's side -/

section
variable [Who]

/-- `ptrtoint` of a pointer into a block: the three refusals, then the address, exposing the
block. -/
theorem castVal_ptrtoint_val_run (fl : CastFlags) (b : Nat) (q : Ptr) (o : Orc) (s : St) :
    (castVal .ptrtoint fl .ptr (.int b) (.ptr (.val q)) : M Val).run o s =
      if s.mem.unnamedAt q.blk then
        .ret [] (.error (.unsupported "ptrtoint/ptrtoaddr of an unnamed_addr constant or function"), s)
      else if s.mem.labelAt q.blk then
        .ret [] (.error (.unsupported "ptrtoint/ptrtoaddr of a label address: LangRef makes \
          inspecting its bits UB, and the semantics does not follow them"), s)
      else if s.addrCaptureBarred q then .ret [] (.error (.unsupported addrCaptureMsg), s)
      else .ret [] (.ok (.int b ((PPtr.val q).toInt s.mem b)), s.expose q) := by
  have hm : ∀ s : St, (exposeR q : M Unit).run o s = .ret [] (.ok (), s.expose q) := fun _ => rfl
  have hg : ∀ s : St, (get : M St).run o s = .ret [] (.ok s, s) := fun _ => rfl
  cases hu : s.mem.unnamedAt q.blk <;> cases hl : s.mem.labelAt q.blk <;>
    cases hb : s.addrCaptureBarred q <;>
  simp only [castVal, Val.asPtr, SemM.run_bind, hm, hg, hu, hl, hb, Bool.false_eq_true,
      ↓reduceIte, pure_bind, T.ret_bind, PPtr.toIntR_run, run_access_fixedOf,
      Mem.unnamedOf_fixedOf, Mem.labelOf_fixedOf, StG.ptrAddrRefused, StG.addrUnseen_mem,
      Bool.or_false, capBreach_eq] <;> first | rfl | skip
  simp only [T.prepend_nil, T.ret_bind]
  show T.ret [] (Except.ok (Val.int b ((PPtr.val q).toInt (s.mem.escape q.blk) b)), s.expose q) = _
  rw [PPtr.toInt_escape]

/-- `ptrtoint` of a pointer without provenance or poison: no refusal, no exposure. -/
theorem castVal_ptrtoint_np_run (fl : CastFlags) (b : Nat) (pp : PPtr) (o : Orc) (s : St)
    (hp : ∀ q, pp ≠ .val q) :
    (castVal .ptrtoint fl .ptr (.int b) (.ptr pp) : M Val).run o s =
      .ret [] (.ok (.int b (pp.toInt s.mem b)), s) := by
  cases pp with
  | val q => exact absurd rfl (hp q)
  | noprov a r so =>
    simp only [castVal, Val.asPtr, SemM.run_bind, pure_bind, T.ret_bind, PPtr.toIntR_run]
    rfl
  | poison =>
    simp only [castVal, Val.asPtr, SemM.run_bind, pure_bind, T.ret_bind, PPtr.toIntR_run]
    rfl

/-- `ptrIcmp` of two pointers without roots and outside label blocks: the `unnamed_addr`
refusal, then the comparison of the addresses (poison if one is missing). -/
theorem ptrIcmp_run_plain (p : ICmpPred) (ss : Bool) (a b : PPtr) (o : Orc) (s : St)
    (ha : PlainP a) (hb : PlainP b) (hla : a.labelOff? s.mem = none)
    (hlb : b.labelOff? s.mem = none) :
    (ptrIcmp p ss a b : M (PVal 1)).run o s =
      if ((a.unnamedF (s.mem.fixedP a) && !(b.addr? s.mem == some 0)) ||
          (b.unnamedF (s.mem.fixedP b) && !(a.addr? s.mem == some 0))) then
        .ret [] (.error (.unsupported "icmp on the address of an unnamed_addr constant or function"), s)
      else .ret [] (.ok (match a.addr? s.mem, b.addr? s.mem with
        | some x, some y => p.eval ss (.val x) (.val y)
        | _, _ => .poison), s) := by
  have hg : ∀ s : St, (get : M St).run o s = .ret [] (.ok s, s) := fun _ => rfl
  have hub : labelCmpUBF (s.mem.fixedP a) (s.mem.fixedP b) a b = false := by
    rw [labelCmpUBF_fixedP]; simp [labelCmpUB, hla, hlb]
  have hinr : inrCmpOK a b = true := by
    have h1 : a.inrFree = true := by cases a <;> simp_all [PlainP, PPtr.inrFree, Ptr.inrFree]
    have h2 : b.inrFree = true := by cases b <;> simp_all [PlainP, PPtr.inrFree, Ptr.inrFree]
    simp [inrCmpOK, h1, h2]
  have hcap : ∀ ka kb, s.cmpRefused p ss ka kb a b = false := by
    intro ka kb
    simp only [StG.cmpRefused, StG.cmpUnseen_mem, Bool.or_eq_false_iff]
    cases a <;> cases b <;>
      simp_all [PlainP, StG.cmpCaptureBarred, StG.addrCaptureBarredAt, StG.cmpEnded, StG.addrEnded]
  simp only [ptrIcmp, SemM.run_bind, PPtr.fixedR_run, T.ret_bind, hub,
    Bool.false_eq_true, ↓reduceIte, PPtr.addrF_fixedP]
  split
  · simp only [unsupported, SemM.run_bind]; rfl
  · cases hxa : a.addr? s.mem <;> cases hxb : b.addr? s.mem <;>
      simp only [hcap, ↓reduceIte, Bool.false_eq_true, SemM.run_bind, hg, T.ret_bind] <;> rfl

end

/-! ## Agreement -/

/-- What LLVM2Lean's step gives, against Vellvm's value `v` at `dt`: a related value, or a
refusal (`unsupported`/`illFormed`, no claim). -/
def OkOrNoClaim (ι : PtrMap) (dt : dtyp) (v : dvalue) : Except Outcome Val → Prop
  | .ok w => ValRel ι dt v w
  | .error e => Outcome.NoClaim e

section
variable [Who]

/-- **`ptrtoint` agrees** under `AddrAgreeAt` at the operand, at a width `≤ 64` or for an address in
`[0, 2^64)`: Vellvm's `ptrtoint` returns `vres`, and LLVM2Lean either refuses or returns a value
related to `vres`, leaving the state or exposing the block (`St.expose`). -/
theorem ptrtoint_agree {ι : PtrMap} (sz : positive) (fl : CastFlags) {v : dvalue} {pp : PPtr}
    (o : Orc) (s : St)
    (hA : ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt ι s.mem p) (hN : NullBlk s.mem)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, s.mem.meta? b = some k)
    (hv : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp))
    (hw : sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → InRange64 p) :
    ∃ vres, convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) =
        pure vres ∧
      ∃ x s', (castVal .ptrtoint fl .ptr (.int sz.toNat) (.ptr pp) : M Val).run o s =
          .ret [] (x, s') ∧ OkOrNoClaim ι (DTYPE_Base (DTYPE_I sz)) vres x ∧
        (s' = s ∨ ∃ q, pp = .val q ∧ s' = s.expose q) := by
  generalize hV : Val.ptr pp = V at hv
  cases hv with
  | ptr p pp' hp =>
    cases hV
    refine ⟨_, conv_ptrtoint sz p, ?_⟩
    have hadr := addr?_of_ptrRel (hA p rfl) hN hmap hp
    have hpl := plainP_of_ptrRel hp
    have hval : pp.toInt s.mem sz.toNat = .val (BitVec.ofInt sz.toNat p.1.toInt) := by
      have hi : pp.inrFree = true := by
        cases pp <;> simp_all [PlainP, PPtr.inrFree, Ptr.inrFree]
      simp only [PPtr.toInt, hadr, hi, ↓reduceIte]
      congr 1
      apply setWidth_ofInt64
      rcases hw with hw | hw
      · exact .inl hw
      · exact .inr (hw p rfl)
    have hrel : ValRel ι (DTYPE_Base (DTYPE_I sz)) (DVALUE_Base (DVALUE_I sz (Integers.repr sz p.1)))
        (.int sz.toNat (pp.toInt s.mem sz.toNat)) := by
      rw [hval, ← Equiv.Bridge.Int.toBV_repr]; exact .int sz _
    cases pp with
    | val q =>
      rw [castVal_ptrtoint_val_run]
      split
      · exact ⟨_, _, rfl, trivial, .inl rfl⟩
      split
      · exact ⟨_, _, rfl, trivial, .inl rfl⟩
      split
      · exact ⟨_, _, rfl, trivial, .inl rfl⟩
      · refine ⟨_, _, rfl, ?_, .inr ⟨q, rfl, rfl⟩⟩
        exact hrel
    | noprov a r so =>
      rw [castVal_ptrtoint_np_run _ _ _ _ _ (fun _ h => by cases h)]
      exact ⟨_, _, rfl, hrel, .inl rfl⟩
    | poison => cases hp
  | poison dt t ht =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have hP : Val.poisonOf (.ptr 0) = .ptr .poison := rfl
    refine ⟨_, conv_ptrtoint_poison sz, ?_⟩
    rw [hP, castVal_ptrtoint_np_run _ _ _ _ _ (fun _ h => PPtr.noConfusion h)]
    exact ⟨_, _, rfl, .poison _ (.int sz.toNat) rfl, .inl rfl⟩

omit [Who] in
/-- A related pointer value: a related pointer, or poison. -/
theorem ptrVal_cases {ι : PtrMap} {v : dvalue} {pp : PPtr}
    (hv : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp)) :
    (∃ p, v = DVALUE_Base (DVALUE_Pointer p) ∧ PtrRel ι p pp) ∨
      (v = DVALUE_Base DVALUE_Poison ∧ pp = .poison) := by
  generalize hV : Val.ptr pp = V at hv
  cases hv with
  | ptr p pp' hp => cases hV; exact .inl ⟨p, rfl, hp⟩
  | poison dt t ht =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have hP : Val.poisonOf (.ptr 0) = .ptr .poison := rfl
    rw [hP] at hV; cases hV
    exact .inr ⟨rfl, rfl⟩

/-- **Pointer `icmp` agrees** under `AddrAgreeAt` at both operands, every predicate, with and without `samesign`,
poison operands included, when no mapped block is a label address (`hlab`): Vellvm's `icmp`
returns `vres`, and LLVM2Lean either refuses (`unnamed_addr`) or returns a value related to
`vres`, leaving the state. -/
theorem icmp_ptr_agree {ι : PtrMap} (c : icmp) (ss : Bool) {v₁ v₂ : dvalue} {a b : PPtr}
    (o : Orc) (s : St)
    (hA₁ : ∀ p, v₁ = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt ι s.mem p)
    (hA₂ : ∀ p, v₂ = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt ι s.mem p) (hN : NullBlk s.mem)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, s.mem.meta? b = some k)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (h₁ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₁ (.ptr a))
    (h₂ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₂ (.ptr b)) :
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ∃ x, (icmpVal (icmpPred c) ss .ptr (.ptr a) (.ptr b) : M Val).run o s = .ret [] (x, s) ∧
        OkOrNoClaim ι (DTYPE_Base (DTYPE_I 1)) vres x := by
  have hg : ∀ s : St, (get : M St).run o s = .ret [] (.ok s, s) := fun _ => rfl
  have hpl : ∀ {v pp}, ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp) →
      PlainP pp ∧ pp.labelOff? s.mem = none := by
    intro v pp h
    rcases ptrVal_cases h with ⟨p, -, hp⟩ | ⟨-, rfl⟩
    · exact ⟨plainP_of_ptrRel hp, labelOff?_of_ptrRel hN hlab hp⟩
    · exact ⟨trivial, rfl⟩
  obtain ⟨hpa, hla⟩ := hpl h₁
  obtain ⟨hpb, hlb⟩ := hpl h₂
  -- Vellvm's value and LLVM2Lean's comparison
  have hres : ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c
      (DTYPE_Base DTYPE_Pointer) v₁ v₂ = pure vres ∧
      ValRel ι (DTYPE_Base (DTYPE_I 1)) vres (.int 1 (match a.addr? s.mem, b.addr? s.mem with
        | some x, some y => (icmpPred c).eval ss (.val x) (.val y)
        | _, _ => .poison)) := by
    rcases ptrVal_cases h₁ with ⟨p1, rfl, hp1⟩ | ⟨rfl, rfl⟩ <;>
      rcases ptrVal_cases h₂ with ⟨p2, rfl, hp2⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, eval_icmp_ptr ss c p1 p2, ?_⟩
      rw [addr?_of_ptrRel (hA₁ p1 rfl) hN hmap hp1, addr?_of_ptrRel (hA₂ p2 rfl) hN hmap hp2]
      exact toDvb_rel ι 1 _
    · refine ⟨_, eval_icmp_ptr_poisonR ss c p1, ?_⟩
      rw [addr?_of_ptrRel (hA₁ p1 rfl) hN hmap hp1]
      exact .poison _ (.int 1) rfl
    · refine ⟨_, eval_icmp_ptr_poisonL ss c p2, ?_⟩
      exact .poison _ (.int 1) rfl
    · exact ⟨_, eval_icmp_ptr_poisonLR ss c, .poison _ (.int 1) rfl⟩
  obtain ⟨vres, hv, hrel⟩ := hres
  refine ⟨vres, hv, ?_⟩
  have hP := ptrIcmp_run_plain (icmpPred c) ss a b o s hpa hpb hla hlb
  have hpu : ∀ (x : PPtr) (s : St), (pure x : M PPtr).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpv : ∀ (x : Val) (s : St), (pure x : M Val).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  split at hP
  · refine ⟨.error (.unsupported "icmp on the address of an unnamed_addr constant or function"),
      ?_, trivial⟩
    simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
    rfl
  · refine ⟨.ok (.int 1 _), ?_, hrel⟩
    simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
    rfl

end

end Equiv.Ops.PtrIntAgree
