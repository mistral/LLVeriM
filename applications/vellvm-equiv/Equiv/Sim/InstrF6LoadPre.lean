import Equiv.Whole.RelF6
import Equiv.Ops.MemWrite

/-!
# The `unnamed` half of `loadSim6`'s `frag` premise

`InstrF6Mem.load_core6` takes `hfrag`: for a non-`ptr` load, every fragment `.frag q j as` of the
window lies in a block that is neither `unnamed` nor `argv`'s. This file proves the first half,
`m.unnamedAt q.blk = false` (item (b) of the split; (a) `NullBlk`/labels, (c) `argv` and
(d) no refusal are the other items).

* `load_frag_named6`: at a `load` head through an allocation's pointer, inside an alive block and
  inside Vellvm's allocation (`hfit`), a fragment of LLVM2Lean's window is `MemRel`-related to a
  Vellvm `BYTE_Pointer` byte of a pointer `pp` (`MemRel.bytesL`, `bytesV'`, `CellRel`, `FragsIn`).
  `pp`'s block is the null block (`hN`: not `unnamed`) or an allocation's (`PtrRel.alloc`). In the
  second case an `unnamed` block would make the allocation an `UnnamedAid` (`UnnamedOk6`), and the
  load would be `F6.BadUnnamedObs`' second arm at byte `i`.
* `load_frag_named6_fit`: the same with `hfit` in `Ops.AccessOk.size`'s form (what
  `¬ BlockExcused` gives), under LLVM2Lean's check condition `off + n ≤ k.size`. When that fails,
  LLVM2Lean's `load` fails its check, so `load_core6` does not need `hfrag`.
* `load_alive6`: the block is alive, from `¬ F6.BadDangling` and `MemF6.live` (`LiveAgree`).

Named memory premises: `hN : NullBlk m` (item (a), `MemF6.glue`).
`hfs : FragsIn m` is `MemF6.lock.2`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.InstrF6LoadPre
open Equiv.Bridge Equiv.Ops

/-- **(b) The fragments of a non-`ptr` load's window are in no `unnamed` block** (module docstring).
`off` is LLVM2Lean's offset `(blockPtr b addr base).off.toNat`; `n` is `T.storeSize`, Vellvm's store
size of `t` (`hss`). -/
theorem load_frag_named6 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : Equiv.Whole.RunHypF3.VPos} {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {cc : code dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {k : LLVM2Lean.IR.BlockMeta} {T : LLVM2Lean.IR.Ty}
    (hR : MemRel μ x.st.1 m) (hfs : FragsIn m) (hN : LLVM2Lean.IR.NullBlk m)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 q μ x.st m)
    (hU : ¬ Equiv.Whole.F6.BadUnnamedObs q F x)
    (hcode : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (hnp : t ≠ DTYPE_Base DTYPE_Pointer)
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = T.storeSize)
    (hfit : (blockPtr b addr base).off.toNat + T.storeSize ≤ μ.size aid) :
    ∀ i < T.storeSize, ∀ qf j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag qf j as → m.unnamedAt qf.blk = false := by
  intro i hi qf j as hby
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
    | nullBlock a =>
      obtain ⟨k0, hk0, -, hun, -⟩ := hN
      simp [LLVM2Lean.IR.Mem.unnamedAt, hk0, hun]
    | nullBlockWild a =>
      obtain ⟨k0, hk0, -, hun, -⟩ := hN
      simp [LLVM2Lean.IR.Mem.unnamedAt, hk0, hun]
    | alloc a aid' b' base' hb' =>
      show m.unnamedAt b' = false
      cases hna : m.unnamedAt b'
      · rfl
      exfalso
      refine hU (.inr (.inl ⟨t, Equiv.Whole.RunHypF3.accAlign t anns, du, e, vptr (addr, some [aid]), addr, i, _, some aid,
        (a, some [aid']), idx, a, aid', ?_, ⟨id, anns, md, cc, hcode⟩, hnp, hv,
        ⟨_, rfl, rfl⟩, by omega, ?_, rfl, rfl, hUO aid' b' base' hb' hna⟩))
      · simp [Equiv.Whole.RunHypF3.headAccess, hcode]
      · have : Z.ofInt (addr.toInt + (i : Int)) = Z.ofInt (base.toInt + ((o + i : Nat) : Int)) := by
          congr 1; push_cast; omega
        rw [this]; exact hmb

/-- **(b) in `AccessOk.size`'s form**: `hsz` is what `¬ BlockExcused` gives
(`InstrF3.accessOk_of_not_blockExcused`); the conclusion holds where LLVM2Lean's check passes
(`off + n ≤ k.size`, `Mem.check_eq_ok_iff`). -/
theorem load_frag_named6_fit {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab}
    {x : Equiv.Whole.RunHypF3.VPos} {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {cc : code dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {k : LLVM2Lean.IR.BlockMeta} {T : LLVM2Lean.IR.Ty}
    (hR : MemRel μ x.st.1 m) (hfs : FragsIn m) (hN : LLVM2Lean.IR.NullBlk m)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 q μ x.st m)
    (hU : ¬ Equiv.Whole.F6.BadUnnamedObs q F x)
    (hcode : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (hnp : t ≠ DTYPE_Base DTYPE_Pointer)
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hss : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = T.storeSize)
    (hsz : (blockPtr b addr base).off.toNat + T.storeSize ≤ k.size →
      (blockPtr b addr base).off.toNat + T.storeSize ≤ μ.size aid) :
    (blockPtr b addr base).off.toNat + T.storeSize ≤ k.size →
    ∀ i < T.storeSize, ∀ qf j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag qf j as → m.unnamedAt qf.blk = false :=
  fun hle => load_frag_named6 hR hfs hN hUO hU hcode hnp hv hι hk hal hoff hss (hsz hle)

/-- **The accessed block is alive** where `F6.BadDangling` fails: the load's address operand is in
`headAccessOps`, so its allocation is live in Vellvm (`VLiveAid`), and `LiveAgree` (`MemF6.live`)
makes its block `alive`. -/
theorem load_alive6 {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos} {μ : MemMap}
    {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {cc : code dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {k : LLVM2Lean.IR.BlockMeta}
    (hLA : Equiv.Whole.RelF6.LiveAgree μ.ι x.st.1 m) (hD : ¬ Equiv.Whole.F6.BadDangling F x)
    (hcode : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) : k.live = .alive := by
  have hlv : Equiv.Whole.F6.VLiveAid x.st.1 aid := by
    refine Classical.byContradiction fun hn => hD ⟨(du, e), _, addr, aid, ?_, hv, rfl, hn⟩
    simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hcode]
  obtain ⟨k', hk', hal⟩ := (hLA aid b base hι).1 hlv
  rw [hk] at hk'; cases hk'; exact hal

end Equiv.Sim.InstrF6LoadPre
