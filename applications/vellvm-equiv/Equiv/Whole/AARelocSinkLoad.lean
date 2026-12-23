import Equiv.Whole.AARelocSink
import Equiv.Sim.InstrF6LoadPre

/-!
# The `load` arm in `load_core6_except`'s `hfrag` form

`AARelocSink.notReloc_loadByte` is stated on Vellvm's memory: a pointer byte that a non-`ptr`
`load` reads carries no relocated provenance. `load_core6_except` asks it on
LLVM2Lean's window instead (`hfrag`'s second half, the `¬ R` part of `E := ArgvAid ∨ R`): for each
fragment `.frag q j as` of the window, no allocation mapped to `q.blk` is in `R`.

`load_frag_notReloc6` moves between the two, as `InstrF6LoadArgv.load_frag_notArgv6` does for
`argv`: the fragment is `MemRel`-related (`bytesL`, `bytesV'`, `CellRel`, `FragsIn`) to a Vellvm
`BYTE_Pointer` byte of a pointer `pp` at the same place. `pp`'s block is the null block, which no
allocation maps to (`PtrMap.Injective`), or an allocation `aid''`'s (`PtrRel.alloc`); then the
allocation mapped to `q.blk` is `aid''` (`PtrMap.Injective`), which `notReloc_loadByte` excludes
from `R` at the reached `load` head.

All proofs use the three standard axioms.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.AARelocSink
open Equiv.Bridge Equiv.Ops

/-- **No fragment of a non-`ptr` load's window points into `R`** at a `load` head that is not the sink (module
docstring; `NoRelocObs` gives `hB` along the run): `load_core6_except`'s `hfrag`, the `¬ R` half. `off` is LLVM2Lean's offset
`(blockPtr b addr base).off.toNat`; `n` is the store size of `t` (`hss`).

A per-position adapter: `hRL` is the unguarded link at `x`, so instantiate `R` with a set that is
relocated at `x` (`RelocAid x`, or `fun a => R a ∧ RelocAid x a`). The run-level, head-local load link
for a run-fixed `R` is `RelF6.ReadersAALift.LoadLinkHead`, with the guarded
`AARelocSink.RelocLogged`. -/
theorem load_frag_notReloc6 {F : Equiv.Whole.RunHypF3.FTab}
    {x : Equiv.Whole.RunHypF3.VPos} {R : N → Prop} {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    {id : raw_id} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId}
    {base : Z} {k : LLVM2Lean.IR.BlockMeta} {n : Nat}
    (hB : ¬ Equiv.Whole.F6FullAA.BadAddrObsAA (Equiv.Whole.F6FullAA.RelocAid x) F x)
    (hRL : ∀ aid, R aid → Equiv.Whole.F6FullAA.RelocAid x aid)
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
      ∀ aid' base', μ.ι.blockOf aid' = some (qf.blk, base') → ¬ R aid' := by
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
      have hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1)
          (Z.ofInt ((addr, (some [aid] : Option (List N))).1.toInt + (i : Nat))) =
          some (BYTE_Pointer (a, some [aid']) idx, some aid) := by
        have : Z.ofInt (addr.toInt + (i : Int)) = Z.ofInt (base.toInt + ((o + i : Nat) : Int)) := by
          congr 1; push_cast; omega
        simp only
        rw [this]; exact hmb
      exact notReloc_loadByte hB hRL hcode hnp hv (by omega) hrd rfl

end Equiv.Whole.AARelocSink
