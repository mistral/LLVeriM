import Equiv.Whole.ArgvSealedCleanF6

/-!
# `ArgvSealedMem` from `ArgvSealed`

`loadSim6`'s item (c) (`InstrF6Mem`) takes a named program premise,
`Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F`, defined in
`Equiv/Sim/InstrF6LoadArgv.lean`. This branch is on the argv-sealed stack, which
cannot import that file. So `argvSealed_mem`'s conclusion is that body verbatim, with the same full
names, and the glue sets `hASM := argvSealed_mem hc hp hS0 hW` once both stacks reach it.

The proof:
* `ArgvSealed` holds along the run (`argvSealed_reach6F6`).
* An operand of the head evaluates to a value with no `ArgvHolder` deep id (`argvSealed_eval`, with
  the atom and mention facts of `argvSealed_opd`).
* So a byte owned by one of its `dvAids` (`dvAids_sub_deep`) is owned outside `ArgvHolder` blocks, and
  `ArgvSealed`'s clause 2 gives that the byte carries no `ArgvHolder` id. `ArgvAid` is the first
  disjunct of `ArgvHolder`.

Its premises are exactly `argvSealed_opdF6`'s: `argvSealed_opd`'s
`hOD : OpDeepAids p` and `hPG : ProvGe2 p F` are discharged inside, by `opDeepAids hp` and
`ProvGe2F6.provGe2_reach6 p F` (`argvSealed_reach6F6`, `ArgvSealedCleanF6`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.ArgvSealedMemF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Corr (lower)
open Equiv.Whole.F6 (NoWildAccess)
open Equiv.Whole.ArgvSealedF6
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
set_option autoImplicit false

/-- **Operands of the head carry no `ArgvHolder` deep id** at a `Reach6` position: the deep form of
`argvSealed_opdF6` (same premises, same proof up to the `ArgvAid` weakening). -/
theorem argvSealed_opd_holder {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp} {v : dvalue}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    (he : Equiv.Whole.RunHypF3.EvalTo F (some o.1) o.2 x.st v) :
    ∀ k ∈ Equiv.Whole.AidsDeep.dvAidsDeep v, ¬ ArgvHolder x k := by
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    PrefixLockDefBmap.Reach4.head_in_def (Equiv.Whole.F6.reach4_of_reach6 hx) hcode
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  have hi0 : ((iid, ins), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  refine argvSealed_eval (argvSealed_reach6F6 (F := F) hc hp hS0 hW hx)
    (atomD5_of_opd hp hd0 (Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0) hi0 ho) ?_ he
  rintro y ⟨d, hd, hbm, hy⟩
  obtain ⟨b, pre, hb, hbc⟩ :=
    (PrefixLockCodeSuffix.Reach4.codeSuffix (Equiv.Whole.F6.reach4_of_reach6 hx)).1
  rw [hbm] at hb
  have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hi : ((iid, ins), md) ∈ b.blk_code := by
    rw [hbc, hcode]; exact List.mem_append_right _ List.mem_cons_self
  exact mentionsD_of_instrOpdsD ho
    (Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hd) hy hbd hi)

/-- **`ArgvSealedMem` holds** for an F6 program in correspondence without wild accesses (module
docstring). The conclusion is `Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F`'s body verbatim. -/
theorem argvSealed_mem {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : Equiv.Whole.RunHypF3.FTab}
    (hc : Equiv.Corr.CorrWith ws (lower p) m) (hp : Equiv.Fragment.InF6 p) (hS0 : EntrySealedP p)
    (hW : NoWildAccess p) :
    ∀ (x : Equiv.Whole.RunHypF3.VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
      (op : dtyp × exp dtyp) (v : dvalue),
      Equiv.Whole.F6.Reach6 p F x → x.top.code = i :: c → op ∈ Equiv.Corr.instrOpdsD i.1.2 →
      Equiv.Whole.RunHypF3.EvalTo F (some op.1) op.2 x.st v →
      ∀ k ∈ Equiv.Whole.RelF3.dvAids v, ∀ (a : Z) (mb : memory_byte),
        read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) a = some (mb, some k) →
        ∀ k' ∈ Equiv.Whole.GlueF4.mbAids mb, ¬ Equiv.Whole.RelF6.ArgvAid k' := by
  intro x i c op v hx hcode hop he k hk a mb hrd k' hk' hA
  have hH := argvSealed_opd_holder hc hp hS0 hW hx hcode hop he
  have hkH : ¬ ArgvHolder x k := hH k (Equiv.Whole.AidsDeep.dvAids_sub_deep v k hk)
  exact (argvSealed_reach6F6 (F := F) hc hp hS0 hW hx).2.1 a mb (some k) hrd
    (fun k0 hk0 => by cases hk0; exact hkH) k' hk' (.inl hA)

end Equiv.Whole.ArgvSealedMemF6
