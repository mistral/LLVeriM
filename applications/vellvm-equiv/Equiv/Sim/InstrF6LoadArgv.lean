import Equiv.Sim.InstrF6LoadPre
import Equiv.Whole.LogClosedAt

/-!
# The `argv` half of `loadSim6`'s `frag` premise

`InstrF6Mem.load_core6` takes `hfrag`: for a non-`ptr` load, every fragment `.frag q j as` of the
window lies in a block that is neither `unnamed` nor `argv`'s. `InstrF6LoadPre.load_frag_named6`
proves the first half (item (b)). This file proves the second half (item (c)): no allocation mapped to
the fragment's block is `argv`'s (`RelF6.ArgvAid`).

* `ArgvSealedMem p F`: the named program premise. At a `Reach6` position, a byte owned by an
  allocation that an operand of the head instruction points to carries no `argv` aid. Its discharge
  is `ArgvSealedF6`: `argvSealed_reach6` gives `ArgvSealed`; `argvSealed_eval` at the operand
  (as in `argvSealed_opd`) gives `¬ ArgvHolder x k` for the operand's aid `k`; `ArgvSealed`'s memory
  clause at owner `some k` then gives `¬ ArgvHolder x k'`, so `¬ ArgvAid k'`, for each `k'` the byte
  carries.
* `load_frag_notArgv6`: at a `load` through an allocation's pointer `aid`, inside an alive block and
  inside Vellvm's allocation (`hfit`), a fragment of LLVM2Lean's window is `MemRel`-related to a
  Vellvm `BYTE_Pointer` byte of a pointer `pp`, owned by `aid` (`MemRel.bytesL`, `bytesV'`,
  `CellRel`, `FragsIn`). `pp`'s block is the null block, which no allocation maps to (`PtrMap.Injective`),
  or an allocation `aid''`'s (`PtrRel.alloc`). Then any `aid'` mapped to that block is `aid''`
  (`PtrMap.Injective`), which the byte carries, so `hsealed` (the premise at `aid`) applies.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.InstrF6LoadArgv
open Equiv.Bridge Equiv.Ops

/-- **A byte owned by an allocation that a head operand points to carries no `argv` aid** (module
docstring): the named program premise of `loadSim6`'s item (c), discharged by `ArgvSealedF6`. -/
def ArgvSealedMem (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ (x : Equiv.Whole.RunHypF3.VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
    (op : dtyp × exp dtyp) (v : dvalue),
    Equiv.Whole.F6.Reach6 p F x → x.top.code = i :: c → op ∈ Equiv.Corr.instrOpdsD i.1.2 →
    Equiv.Whole.RunHypF3.EvalTo F (some op.1) op.2 x.st v →
    ∀ k ∈ Equiv.Whole.RelF3.dvAids v, ∀ (a : Z) (mb : memory_byte),
      read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) a = some (mb, some k) →
      ∀ k' ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ Equiv.Whole.RelF6.ArgvAid k'

/-- **The load-fragment premise at an exemption `E`, head-local**
at a reached non-`ptr` `load` head through a
one-allocation pointer `(addr, [aid])`, a `BYTE_Pointer` byte of the access window (Vellvm's memory at
`addr + j`, `j` below the store size, owned by `aid`) points to no allocation in `E`. It reads only the
bytes the load reads, at the load's own head: a `ptr`-typed load, and every other instruction, is
unconstrained, so it does not forbid storing or loading `E` pointers (unlike `ArgvSealedMem`'s
whole-memory form with `¬ E`, which at `E ∋ R` would). The binders are
`AARelocSink.notReloc_loadByte`'s, with the byte's owner `some aid`. It is asked only at
heads where the log guard `AALogClosed.LogClosedAt (lower p) x` holds; the load site supplies it
from `Mid6`'s `LocalsInLogG`/`MemInLogG`. At the default it
follows from `ArgvSealedMem` (`loadFragHead_of_argvSealedMem`, which ignores the guard). -/
def LoadFragHead (E : N → Prop) (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ (x : Equiv.Whole.RunHypF3.VPos) (id : raw_id) (t du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (cc : code dtyp) (addr : Z) (aid : N),
    Equiv.Whole.F6.Reach6 p F x →
    Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
    x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc →
    t ≠ DTYPE_Base DTYPE_Pointer →
    Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])) →
    ∀ (j : Nat), j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat →
    ∀ (pp : Equiv.Bridge.VPtr) (idx : N),
      read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (addr.toInt + j)) =
        some (BYTE_Pointer pp idx, some aid) →
      ∀ a, pp.2 = some [a] → ¬ E a

/-- **`LoadFragHead` is closed under union** of exemptions (the AA exemption `ArgvAid ∨ R` from its
`argv` half and its `R` half). -/
theorem LoadFragHead.or {E₁ E₂ : N → Prop} {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    (h₁ : LoadFragHead E₁ p F) (h₂ : LoadFragHead E₂ p F) :
    LoadFragHead (fun a => E₁ a ∨ E₂ a) p F :=
  fun x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa h =>
    h.elim (h₁ x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa)
      (h₂ x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa)

/-- **The default discharge**: `ArgvSealedMem` gives `LoadFragHead ArgvAid` (its clause at the load's
address operand, the byte's owner `aid` and the byte's pointer). -/
theorem loadFragHead_of_argvSealedMem {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    (h : ArgvSealedMem p F) : LoadFragHead Equiv.Whole.RelF6.ArgvAid p F := by
  intro x id t du e anns md cc addr aid hx _ hc _ hv j _ pp idx hrd a hpa
  refine h x _ cc (du, e) _ hx hc (by simp [Equiv.Corr.instrOpdsD]) hv aid
    (by simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]) _ _ hrd a ?_
  obtain ⟨a0, pr⟩ := pp
  simp only at hpa; subst hpa
  simp [Equiv.Whole.GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]

/-- **(c) at an exemption `E`: the fragments of a load's window are in no `E` block**
(`load_frag_notArgv6`'s proof, which never
reads `ArgvAid`, with `¬ E` in its place). `off` is
LLVM2Lean's offset `(blockPtr b addr base).off.toNat`; `n` is the window's size. `hsealed` is
`ArgvSealedMem` at the load's address operand. -/
theorem load_frag_except6 {E : N → Prop} {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {n : Nat}
    (hR : MemRel μ σ m) (hfs : FragsIn m)
    (hsealed : ∀ (a : Z) (mb : memory_byte),
      read_byte_raw_mem (Equiv.Whole.F6.vmem σ) a = some (mb, some aid) →
      ∀ k' ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ E k')
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfit : (blockPtr b addr base).off.toNat + n ≤ μ.size aid) :
    ∀ i < n, ∀ qf j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag qf j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (qf.blk, base') → ¬ E aid' := by
  intro i hi qf j as hby aid' base' hb'
  have hoffN := blockPtr_off_toNat b addr base hoff.1 hoff.2
  generalize ho : (blockPtr b addr base).off.toNat = o at hby hfit hoffN
  -- Vellvm's byte at LLVM2Lean's place (`bytesL`), and the `CellRel` between them (`bytesV'`)
  obtain ⟨mb, hmb⟩ := hR.bytesL aid b base k (o + i) hι hk hal (by omega)
  obtain ⟨aid0, b0, base0, k0, haid, hb0, hk0, -, -, hcell, -, -⟩ :=
    hR.bytesV' _ _ _ hmb (VOnly.not_mapped hι)
  cases haid
  rw [hι] at hb0; cases hb0
  rw [hk] at hk0; cases hk0
  have hoi : ((Z.ofInt (base.toInt + (o + i : Nat))).toInt - base.toInt).toNat = o + i := by
    rw [Z.toInt_ofInt]; omega
  have hlt : o + i < k.size := hfs b k (o + i) qf j as hk hby
  have hcell := hcell hal
  simp only [hoi, hlt, ↓reduceIte] at hcell
  rcases hcell with hbr | ⟨-, -, -, hbits⟩
  rotate_left
  · rw [hby] at hbits; cases hbits
  rw [hby] at hbr
  cases hbr with
  | frag pp _ idx hidx hp =>
    cases hp with
    | nullBlock a => exact absurd rfl (hR.inj.1 aid' _ base' hb')
    | nullBlockWild a => exact absurd rfl (hR.inj.1 aid' _ base' hb')
    | alloc a aid'' b'' base'' hb'' =>
      have he : aid' = aid'' := hR.inj.2 aid' aid'' _ base' base'' hb' hb''
      subst he
      exact hsealed _ _ hmb aid' (by simp [Equiv.Whole.GlueF4.mbAids, VPtr.aid?])

/-- **(c) at an exemption `E`, head-local**: the fragments of a non-`ptr` load's window are in no `E`
block, from `LoadFragHead E` at the load's head (`load_frag_except6`'s proof; the Vellvm byte is
read at the head's address `addr + i`, as in `AARelocSink.load_frag_notReloc6`). `n` is the store
size of `t` (`hss`). -/
theorem load_frag_head6 {E : N → Prop} {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    (hFH : LoadFragHead E p F) {x : Equiv.Whole.RunHypF3.VPos} (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x)
    {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId}
    {base : Z} {k : LLVM2Lean.IR.BlockMeta} {n : Nat}
    (hR : MemRel μ x.st.1 m) (hfs : FragsIn m)
    (hcode : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (hnp : t ≠ DTYPE_Base DTYPE_Pointer)
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = n)
    (hfit : (blockPtr b addr base).off.toNat + n ≤ μ.size aid) :
    ∀ i < n, ∀ qf j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag qf j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (qf.blk, base') → ¬ E aid' := by
  intro i hi qf j as hby aid' base' hb'
  have hoffN := blockPtr_off_toNat b addr base hoff.1 hoff.2
  generalize ho : (blockPtr b addr base).off.toNat = o at hby hfit hoffN
  obtain ⟨mb, hmb⟩ := hR.bytesL aid b base k (o + i) hι hk hal (by omega)
  obtain ⟨aid0, b0, base0, k0, haid, hb0, hk0, -, -, hcell, -, -⟩ :=
    hR.bytesV' _ _ _ hmb (VOnly.not_mapped hι)
  cases haid
  rw [hι] at hb0; cases hb0
  rw [hk] at hk0; cases hk0
  have hoi : ((Z.ofInt (base.toInt + (o + i : Nat))).toInt - base.toInt).toNat = o + i := by
    rw [Z.toInt_ofInt]; omega
  have hlt : o + i < k.size := hfs b k (o + i) qf j as hk hby
  have hcell := hcell hal
  simp only [hoi, hlt, ↓reduceIte] at hcell
  rcases hcell with hbr | ⟨-, -, -, hbits⟩
  rotate_left
  · rw [hby] at hbits; cases hbits
  rw [hby] at hbr
  cases hbr with
  | frag pp _ idx hidx hp =>
    cases hp with
    | nullBlock a => exact absurd rfl (hR.inj.1 aid' _ base' hb')
    | nullBlockWild a => exact absurd rfl (hR.inj.1 aid' _ base' hb')
    | alloc a aid'' b'' base'' hb'' =>
      have he : aid' = aid'' := hR.inj.2 aid' aid'' _ base' base'' hb' hb''
      subst he
      have hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (addr.toInt + (i : Nat))) =
          some (BYTE_Pointer (a, some [aid']) idx, some aid) := by
        have : Z.ofInt (addr.toInt + (i : Int)) = Z.ofInt (base.toInt + ((o + i : Nat) : Int)) := by
          congr 1; push_cast; omega
        rw [this]; exact hmb
      exact hFH x id t du e anns md cc addr aid hx hLC hcode hnp hv i (by omega) _ _ hrd aid' rfl

/-- **(c) The fragments of a load's window are in no `argv` block** (module docstring). `off` is
LLVM2Lean's offset `(blockPtr b addr base).off.toNat`; `n` is the window's size. `hsealed` is
`ArgvSealedMem` at the load's address operand. -/
theorem load_frag_notArgv6 {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {n : Nat}
    (hR : MemRel μ σ m) (hfs : FragsIn m)
    (hsealed : ∀ (a : Z) (mb : memory_byte),
      read_byte_raw_mem (Equiv.Whole.F6.vmem σ) a = some (mb, some aid) →
      ∀ k' ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ Equiv.Whole.RelF6.ArgvAid k')
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfit : (blockPtr b addr base).off.toNat + n ≤ μ.size aid) :
    ∀ i < n, ∀ qf j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag qf j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (qf.blk, base') → ¬ Equiv.Whole.RelF6.ArgvAid aid' :=
  load_frag_except6 (E := Equiv.Whole.RelF6.ArgvAid) hR hfs hsealed hι hk hal hoff hfit

end Equiv.Sim.InstrF6LoadArgv
