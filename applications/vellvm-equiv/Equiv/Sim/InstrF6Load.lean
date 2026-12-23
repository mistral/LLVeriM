import Equiv.Ops.MemLoadAddr
import Equiv.Ops.MemAggLoad

/-!
# Memory-level lemmas for F6's `load`

The pieces of `InstrF6Mem.load_core6` that do not depend on F6's types (`memTyD6`):

* `ByteRel.restrict`: a byte relation survives a change of pointer map that keeps the
  allocation of each fragment's block. `load_core6` uses it to restrict `μ.ι` to the allocations
  outside `argv` (where `MemF6.addr`, `AddrAgreeNoArgv`, gives `AddrAgree`).
* `load_unread`: a `load` whose window has a byte Vellvm cannot read is strictly related (Vellvm's
  `read_bytes` fails or LLVM2Lean's check fails; `read_core` reads every byte when both succeed).
* `load_refused`: a `load` that LLVM2Lean refuses (`Fixed.loadRefusal`) is `MemResultRel`-related
  (`.noClaimL`, `loadRefusal_noClaim`).
* `load_scalar_frag`: `MemLoadAddr.load_agree_scalar_addr` with `AddrAgree` on a pointer map `ι'`
  that covers the fragments of the window only (`hsub`), instead of on `μ.ι`, and the null block's
  address from `hnull` instead of `Mem.Wf`.
* `load_scalar_frag_or`: `load_scalar_frag`, or `load_refused` when LLVM2Lean refuses.
* `mapM_some_of`: an `Option` `mapM` with no `none` returns.

Duplication: `load_unread`, `load_refused` and `load_scalar_frag` repeat the opening of
`load_agree_scalar_addr` (`load_run`, `loadU_val`, `read_core`). `load_scalar_frag` is
`load_agree_scalar_addr`'s proof with the byte relation moved to `ι'`.
-/

open Vellvm.Semantics.MemoryBytes
open Vellvm.Utils.ListUtil
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.InstrF6Load
open Equiv.Bridge Equiv.Ops

open LLVM2Lean.IR in
/-- **The byte relation under another pointer map** that keeps the allocation of each fragment's
block (`ByteRel.mono` asks it of every allocation). -/
theorem ByteRel.restrict {ι ι' : PtrMap} {mb : memory_byte} {lb : Byte} (h : ByteRel ι mb lb)
    (hf : ∀ q i as, lb = .frag q i as → ∀ aid base, ι.blockOf aid = some (q.blk, base) →
      ι'.blockOf aid = some (q.blk, base)) : ByteRel ι' mb lb := by
  cases h with
  | int x => exact .int x
  | frag p q i hi hp =>
    refine .frag p q i hi ?_
    cases hp with
    | alloc a aid b base hb => exact .alloc a aid b base (hf _ _ _ rfl aid base hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  | noprov p a res sole i hi hp =>
    refine .noprov p a res sole i hi ?_
    cases hp with
    | noprovNil => exact .noprovNil _ _ _
    | noprovWild => exact .noprovWild _ _ _
  | mixed bits v pm hl hb => exact .mixed bits v pm hl hb

/-- **An `Option` `mapM` with no `none` returns**, element by element. -/
theorem mapM_some_of {α β : Type} (g : α → Option β) : ∀ (l : List α), (∀ a ∈ l, ∃ y, g a = some y) →
    ∃ bs, l.mapM g = some bs ∧ bs.length = l.length ∧
      ∀ i (h1 : i < l.length) (h2 : i < bs.length), g l[i] = some bs[i]
  | [], _ => ⟨[], rfl, rfl, fun i h1 => by simp at h1⟩
  | a :: l, h => by
    obtain ⟨y, hy⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs, hl, hi⟩ := mapM_some_of g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨y :: bs, by simp [List.mapM_cons, hy, hbs], by simp [hl], ?_⟩
    intro i h1 h2
    cases i with
    | zero => simpa using hy
    | succ i => simpa using hi i (by simp at h1; omega) (by simp at h2; omega)

/-! ### The window of a load after its check (`pre` inside `load_sim6A`) -/

/-- **Every byte of a load's window is `ByteRel`-related** once LLVM2Lean's read check succeeds:
the block is alive, the window is inside it and inside the Vellvm allocation (`hsz`, `AccessOk.size`),
and no offset is initialiser padding (`hnopad`), so `MemRel.bytesL`/`bytesV'` give a `CellRel` that is
a `ByteRel`. -/
theorem window_byteRel {μ : MemMap} {s : VState} {m : LLVM2Lean.IR.Mem} (hmem : MemRel μ s m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base addr : Z} {k k' : LLVM2Lean.IR.BlockMeta} {n al : Nat}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hnd : k.live ≠ .dead)
    (hsz : (blockPtr b addr base).off.toNat + n ≤ k.size →
      (blockPtr b addr base).off.toNat + n ≤ μ.size aid)
    (hnopad : ∀ o, μ.pad b o = false)
    (hc : m.check (blockPtr b addr base) n al .read = .ok k') :
    ∀ i < n, ∃ mb, ByteRel μ.ι mb (m.byteAt b ((blockPtr b addr base).off.toNat + i)) := by
  intro i hi
  obtain ⟨-, hk', hfr, -, -, hle, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hc
  have hb : (blockPtr b addr base).blk = b := rfl
  rw [hb, hk] at hk'; cases hk'
  have hal : k.live = .alive := by
    cases h : k.live
    · rfl
    · exact absurd h hnd
    · exact absurd h hfr
  generalize ho : (blockPtr b addr base).off.toNat = o at hle hsz ⊢
  obtain ⟨mb, hmb⟩ := hmem.bytesL aid b base k (o + i) hι hk hal (by have := hsz hle; omega)
  obtain ⟨aid', b', base', k', haid, hb', hk'', -, -, hcell, -, -⟩ :=
    hmem.bytesV' _ _ _ hmb (VOnly.not_mapped hι)
  cases haid
  rw [hι] at hb'; cases hb'
  rw [hk] at hk''; cases hk''
  have hoff : ((Z.ofInt (base.toInt + (o + i : Nat))).toInt - base.toInt).toNat = o + i := by
    rw [Z.toInt_ofInt]; omega
  have hcell := hcell hal
  simp only [hoff, show o + i < k.size from by omega, ↓reduceIte] at hcell
  rcases hcell with h | ⟨hp, -⟩
  · exact ⟨mb, h⟩
  · rw [hnopad] at hp; cases hp

open LLVM2Lean.IR in
/-- **A fragment `ByteRel` relates** is stored at space 0, of an untagged pointer (no `captures`
root, no `inrange` window), whose block is a mapped allocation's or the null block. -/
theorem byteRel_frag_tags {ι : PtrMap} {mb : memory_byte} {q : Ptr} {j : Fin 8} {as : AddrSpace}
    (h : ByteRel ι mb (.frag q j as)) :
    as = 0 ∧ q.tags = [] ∧
      ((∃ aid base, ι.blockOf aid = some (q.blk, base)) ∨ q.blk = 0) := by
  cases h with
  | frag p q i hi hp =>
    refine ⟨rfl, ?_⟩
    cases hp with
    | alloc a aid b base hb => exact ⟨rfl, .inl ⟨aid, base, hb⟩⟩
    | nullBlock a => exact ⟨rfl, .inr rfl⟩
    | nullBlockWild a => exact ⟨rfl, .inr rfl⟩

/-- `ByteRel` relates no unspecified byte. -/
theorem byteRel_not_unspec {ι : PtrMap} {mb : memory_byte} {lb : LLVM2Lean.IR.Byte}
    (h : ByteRel ι mb lb) : lb.isUnspec = false := by
  cases h <;> rfl

open LLVM2Lean.IR in
/-- A byte of `readBytes` is one of the window's. -/
theorem mem_readBytes {m : Mem} {b o n : Nat} {x : Byte} (h : x ∈ m.readBytes b o n) :
    ∃ i < n, x = m.byteAt b (o + i) := by
  simp only [Mem.readBytes, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, rfl⟩

open LLVM2Lean.IR in
/-- **No refusal at an integer or floating-point type** when no byte is unspecified and no
fragment resolves to poison (`Fixed.loadRefusal`: `Bytes.unspecHit`, `Fixed.leafHidesAddr`). -/
theorem refusal_none_intfp (fx : BlockId → Option Fixed) (t : Ty)
    (ht : (∃ w, t = .int w) ∨ ∃ f, t = .fp f) (lbs : List Byte)
    (hu : ∀ b ∈ lbs, b.isUnspec = false)
    (hl : ∀ b ∈ lbs, ∀ q i as, b = .frag q i as → Fixed.resolveByte fx b ≠ Byte.poison) :
    Fixed.loadRefusal fx t lbs = none := by
  have hsub : ∀ b ∈ (lbs.drop 0).take t.storeSize, b ∈ lbs := fun b hb => by
    simp only [List.drop_zero] at hb; exact List.mem_of_mem_take hb
  have hU : (((lbs.drop 0).take t.storeSize).any Byte.isUnspec) = false := by
    rw [List.any_eq_false]; intro b hb; simp [hu b (hsub b hb)]
  have hL : ((lbs.drop 0).take t.storeSize).any (fun b => match b with
      | .frag .. => Fixed.resolveByte fx b == Byte.poison
      | .bits .. | .unspec => false) = false := by
    rw [List.any_eq_false]; intro b hb
    cases b with
    | frag q i as => simpa using hl _ (hsub _ hb) q i as rfl
    | bits => simp
    | unspec => simp
  have h1 : Bytes.unspecHit t lbs = false := by
    rcases ht with ⟨w, rfl⟩ | ⟨f, rfl⟩ <;>
      simp only [Bytes.unspecHit, Ty.leaves, List.any_cons, List.any_nil, Bool.or_false,
        Bytes.leafUnspec, hU, Bool.false_and]
  have h2 : Fixed.loadHidesAddr fx t lbs = false := by
    rcases ht with ⟨w, rfl⟩ | ⟨f, rfl⟩ <;>
    · simp only [Fixed.loadHidesAddr, Ty.leaves, List.any_cons, List.any_nil, Bool.or_false]
      unfold Fixed.leafHidesAddr
      dsimp only
      split
      · rfl
      · first
          | exact Bool.and_eq_false_iff.mpr (.inl hL)
          | exact hL
  simp [Fixed.loadRefusal, h1, h2]

open LLVM2Lean.IR in
/-- **No refusal of an integer or floating-point load of related bytes** (`refusal_none_intfp`): a
fragment `ByteRel` relates is untagged at space 0 and names a mapped block (no label, `hlab`) or the
null block (`NullBlk`); with its block not `unnamed_addr` (`hun`), `Mem.resolveByte_frag` gives its
address byte, not poison. -/
theorem refusal_none_window {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hN : NullBlk m)
    (hlab : ∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → m.labelAt b' = false)
    {t : Ty} (ht : (∃ w, t = .int w) ∨ ∃ f, t = .fp f) {b o : Nat}
    (hw : ∀ i < t.storeSize, ∃ mb, ByteRel μ.ι mb (m.byteAt b (o + i)))
    (hun : ∀ i < t.storeSize, ∀ q j as, m.byteAt b (o + i) = .frag q j as → m.unnamedAt q.blk = false) :
    Fixed.loadRefusal m.fixedOf t (m.readBytes b o t.storeSize) = none := by
  refine refusal_none_intfp _ t ht _ (fun x hx => ?_) (fun x hx q j as hxe => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_readBytes hx
    obtain ⟨mb, hr⟩ := hw i hi
    exact byteRel_not_unspec hr
  · obtain ⟨i, hi, rfl⟩ := mem_readBytes hx
    obtain ⟨mb, hr⟩ := hw i hi
    have hu := hun i hi q j as hxe
    rw [hxe] at hr
    obtain ⟨rfl, htg, hmap⟩ := byteRel_frag_tags hr
    obtain ⟨k, hk, hlb⟩ : ∃ k, m.meta? q.blk = some k ∧ m.labelAt q.blk = false := by
      rcases hmap with ⟨aid, base, hb⟩ | h0
      · obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hb
        exact ⟨k, hk, hlab _ _ _ hb⟩
      · obtain ⟨k, hk, -, -, hl0⟩ := hN
        rw [h0]; exact ⟨k, hk, by simp [Mem.labelAt, hk, hl0]⟩
    rw [hxe]
    show m.resolveByte (.frag q j 0) ≠ Byte.poison
    rw [Mem.resolveByte_frag]
    have hif : Ptr.inrFree q = true := by simp [Ptr.inrFree, htg]
    simp only [hu, hlb, hif, Mem.addrOf, hk]
    simp [Byte.poison]


open LLVM2Lean.IR in
/-- **No address-capture refusal on an F6 window** (`IntReadOK`): the window's bytes are related
(`window_byteRel`), so every fragment in it has no tags (`byteRel_frag_tags`) and no barred byte
hides it. The premises of `load_core6`'s caller: no `hpre` premise is needed. -/
theorem intReadOK_window {μ : MemMap} {σ : VState} {st : St} (hmem : MemRel μ σ st.mem)
    {aid : N} {b : BlockId} {base addr : Z} {k : BlockMeta} {t : Ty} {a : Nat}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : st.mem.meta? b = some k) (hnd : k.live ≠ .dead)
    (hsz : (blockPtr b addr base).off.toNat + t.storeSize ≤ k.size →
      (blockPtr b addr base).off.toNat + t.storeSize ≤ μ.size aid)
    (hnopad : ∀ o, μ.pad b o = false) :
    IntReadOK st t (.val (blockPtr b addr base)) a :=
  IntReadOK.of_unbarred fun r k' hd hc => by
    cases hd
    have hw := window_byteRel hmem hι hk hnd hsz hnopad hc
    have hbo := bytesOf_of_check' hc (fun k'' hk'' => by
      have hb : (blockPtr b addr base).blk = b := rfl
      rw [hb, hk] at hk''; cases hk''; exact hnd)
    rw [hbo]
    refine Own.loadAddrBarred_of_unbarred _ _ fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_readBytes hx
    obtain ⟨mb, hr⟩ := hw i hi
    generalize hx' : st.mem.byteAt (blockPtr b addr base).blk
      ((blockPtr b addr base).off.toNat + i) = x at hr ⊢
    cases x with
    | frag q j as =>
      obtain ⟨-, ht, -⟩ := byteRel_frag_tags hr
      simp [Own.barredByte, Ptr.barredBy, ht]
    | bits => rfl
    | unspec => rfl

section
variable (μ : MemMap) (s : VState) (m : LLVM2Lean.IR.Mem) (hmem : MemRel μ s m)
  (R : VState × dvalue → LLVM2Lean.IR.Val × LLVM2Lean.IR.Mem → Prop)
  (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : LLVM2Lean.IR.Ty) (hst : t.storable = true)
  (hss : StoreSizeAgree dt t) (hpos : 0 < t.storeSize)
  (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
  (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
  (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
  (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
include hmem hst hss hpos hι hoff hacc hnopad

open Vellvm.Semantics.LLVMEvents (Load) in
/-- **A `load` over a byte Vellvm cannot read** is strictly related: `read_core` reads every byte
of the window when Vellvm's `read_bytes` and LLVM2Lean's check both succeed. -/
theorem load_unread
    (hj : ∃ j < t.storeSize, read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + j)) = none) :
    MemResultRel.Strict R (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt = N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rcases m.check (blockPtr b addr base) t.storeSize al .read with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨-, -, hlv, -, -, hraw⟩ := h
    obtain ⟨j, hj, hnone⟩ := hj
    have := hraw j (by omega)
    rw [hnone] at this
    cases this

open Vellvm.Semantics.LLVMEvents (Load) in
/-- **A `load` whose read check fails** is strictly related: `read_core` relates the check's error to
Vellvm's (UB or out of memory). -/
theorem load_check_err {e : LLVM2Lean.IR.Outcome}
    (hc : m.check (blockPtr b addr base) t.storeSize al .read = .error e) :
    MemResultRel.Strict R (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt = N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rw [hc]
  intro hr
  cases hr with
  | ub s why => exact .ub s why
  | oom s => exact .oom s

open Vellvm.Semantics.LLVMEvents (Load) in
/-- **A `load` LLVM2Lean refuses** (`Fixed.loadRefusal`) is `MemResultRel`-related: the same UB
when a check fails, else a no-claim (`loadRefusal_noClaim`). -/
theorem load_refused
    (href : LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) ≠ none) :
    MemResultRel R (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt = N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rcases hc : m.check (blockPtr b addr base) t.storeSize al .read with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    have hbo := bytesOf_of_check' hc hacc.notDead
    have hblk : (blockPtr b addr base).blk = b := rfl
    rw [hblk] at hbo
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp href
    simp only [Except.bind, Except.map, hbo]
    rw [he]
    exact .noClaimL _ _ (loadRefusal_noClaim he)

end

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load_agree_scalar_addr` with `AddrAgree` on `ι'`**: an integer (whole bytes), `float` or
`double` load whose window may hold pointer fragments, when every allocation of a fragment's block
is in `ι'` (`hsub`) and `ι'`'s blocks sit at Vellvm's addresses (`hA`). The null block sits at
address 0 (`hnull`). -/
theorem load_scalar_frag (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) {ι' : PtrMap}
    (hA : AddrAgree ι' m) (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hsc : (∃ sz : positive, dtb = .DTYPE_I sz ∧ sz.toNat % 8 = 0) ∨
      dtb = .DTYPE_FP .FP_float ∨ dtb = .DTYPE_FP .FP_double)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t) (hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hsub : ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ι'.blockOf aid' = some (q.blk, base'))
    (href : Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb) =
      N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rcases hc : m.check (blockPtr b addr base) t.storeSize al .read with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨rfl, -, hlv, hll, hrel, -⟩ := h
    have hbo := bytesOf_of_check' hc hacc.notDead
    have hblk : (blockPtr b addr base).blk = b := rfl
    rw [hblk] at hbo
    rw [hbo] at hll hrel
    have hrel' : ∀ i (h1 : i < vbs.length)
        (h2 : i < (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).length),
        ByteRel ι' vbs[i] (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize)[i] := by
      intro i h1 h2
      refine ByteRel.restrict (hrel i h1 h2) ?_
      intro q j as he
      have hi : i < t.storeSize := by omega
      simp only [Mem.readBytes, List.getElem_map, List.getElem_range] at he
      exact hsub i hi q j as he
    dsimp only [Except.bind]
    rw [hbo, href]
    have ht : (∃ w, t = .int w ∧ w % 8 = 0) ∨ ∃ f, t = .fp f := by
      rcases hsc with ⟨sz, rfl, hw8⟩ | rfl | rfl <;> cases hty
      · exact .inl ⟨_, rfl, hw8⟩
      · rename_i f hf; exact .inr ⟨_, rfl⟩
      · rename_i f hf; exact .inr ⟨_, rfl⟩
    have hlen : vbs.length = (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).length := by
      omega
    have hbv := bytes_val_addr hA hnull t ht hlen hll hrel' href
    have hlb : m.loadBytes t (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) =
        (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).map m.resolveByte := by
      rcases ht with ⟨w, rfl, -⟩ | ⟨f, rfl⟩ <;> rfl
    rw [hlb]
    have htk : take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
        (Vellvm.Syntax.DynamicTypes.DTYPE_Base dtb)) vbs = vbs := by
      apply take_all; rw [store_size_base, hn, Equiv.Bridge.Num.N_toNat_ofNat]; omega
    have hdec : ∃ dv, memory_bytes_to_dvalue_base vbs dtb = raise_ret dv ∧
        ValRel μ.ι (.DTYPE_Base dtb) (.DVALUE_Base dv)
          (decode t ((m.readBytes b (blockPtr b addr base).off.toNat t.storeSize).map
            m.resolveByte)) := by
      rcases hsc with ⟨sz, rfl, hw8⟩ | rfl | rfl
      · cases hty
        exact int_decode_of sz hw8 (by simp only [List.length_map]; rw [hll]; show (sz.toNat + 7) / 8 = _; omega) hbv
      · cases hty with | fp _ f hf => cases hf
                                      exact float_decode_of (by simp only [List.length_map]; rw [hll]; rfl) hbv
      · cases hty with | fp _ f hf => cases hf
                                      exact double_decode_of (by simp only [List.length_map]; rw [hll]; rfl) hbv
    obtain ⟨dv, hdv, hv⟩ := hdec
    have hv' : memory_bytes_to_dvalue vbs (.DTYPE_Base dtb) = raise_ret (DVALUE_Base dv) := by
      unfold memory_bytes_to_dvalue; rw [htk, hdv]; rfl
    show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _) _
    rw [hv']
    exact .val _ _ ⟨rfl, rfl, hv⟩

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load_scalar_frag`, or LLVM2Lean refuses** (`load_refused`): `load_core6`'s conclusion at an
integer (whole bytes), `float` or `double` type. -/
theorem load_scalar_frag_or (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) {ι' : PtrMap}
    (hA : AddrAgree ι' m) (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hsc : (∃ sz : positive, dtb = .DTYPE_I sz ∧ sz.toNat % 8 = 0) ∨
      dtb = .DTYPE_FP .FP_float ∨ dtb = .DTYPE_FP .FP_double)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t) (hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hsub : ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ι'.blockOf aid' = some (q.blk, base')) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) ∨
    Fixed.loadRefusal m.fixedOf t (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) ≠ none ∧
    MemResultRel (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  by_cases href : Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none
  · exact .inl (load_scalar_frag μ s m hmem hA hnull dtb t hty hsc hst hss hpos addr aid b base hι
      hoff al hacc hnopad hsub href)
  · exact .inr ⟨href, load_refused μ s m hmem _ _ t hst hss hpos addr aid b base hι hoff al hacc
      hnopad href⟩

open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **`load_scalar_frag` without `href`**: under `NullBlk`, with no label block mapped (`hlab`) and
the window's fragments outside `unnamed_addr` blocks (`hun`), LLVM2Lean does not refuse a load whose
check succeeds (`window_byteRel`, `refusal_none_window`), and a failed check is strict
(`load_check_err`). -/
theorem load_scalar_frag_strict (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) {ι' : PtrMap}
    (hA : AddrAgree ι' m) (hN : NullBlk m)
    (hlab : ∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → m.labelAt b' = false)
    (dtb : Vellvm.Syntax.DynamicTypes.dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hsc : (∃ sz : positive, dtb = .DTYPE_I sz ∧ sz.toNat % 8 = 0) ∨
      dtb = .DTYPE_FP .FP_float ∨ dtb = .DTYPE_FP .FP_double)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t) (hpos : 0 < t.storeSize)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) {k : BlockMeta}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ o, μ.pad b o = false)
    (hsub : ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ι'.blockOf aid' = some (q.blk, base'))
    (hun : ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as → m.unnamedAt q.blk = false) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι (.DTYPE_Base dtb) v w)
      (runMemE (handle_memoryM (Load (.DTYPE_Base dtb) (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  have hnull : ∀ k, m.meta? 0 = some k → k.addr = 0 := by
    obtain ⟨k0, hk0, ha0, -⟩ := hN
    intro k' hk'; rw [hk0] at hk'; cases hk'; exact ha0
  rcases hc : m.check (blockPtr b addr base) t.storeSize al .read with e | k'
  · exact load_check_err μ s m hmem _ _ t hst hss hpos addr aid b base hι hoff al hacc
      (fun _ _ => hnopad _) hc
  · have ht : (∃ w, t = .int w) ∨ ∃ f, t = .fp f := by
      rcases hsc with ⟨sz, rfl, -⟩ | rfl | rfl <;> cases hty
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    have hw := window_byteRel hmem hι hk (hacc.notDead k hk) (hacc.size k hk) hnopad hc
    exact load_scalar_frag μ s m hmem hA hnull dtb t hty hsc hst hss hpos addr aid b base hι hoff al
      hacc (fun _ _ => hnopad _) hsub (refusal_none_window hmem hN hlab ht hw hun)

end Equiv.Sim.InstrF6Load
