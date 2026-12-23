import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts
import Equiv.Sim.VDenoteLibNe

/-!
# `PutsArgSingle` is a lemma

`AARelocObsLogged.PutsArgSingle p F` asks, at a reached direct call `call @puts(e)` (`hf0`) whose
callee `F` binds to `puts`' denotation, that the pointer argument has one provenance
`some [aid]`. At `InF6` it holds at every `F` (`putsArgSingle`):

* the head is an instruction of a definition `d` of `lower p` (`Reach4.head_in_def`), so it passes
  `callOkD5` (`CallStepF6.callOkD5_of_inF6`): `@puts` is a name of `lower p`, and its arguments
  pass `libArgsOkD`;
* `@puts` is not a definition: `FunTable` binds a definition's address to `denote_function dg`, and
  the callee's value is `@puts`' address in the global environment, which is the entry's
  (`Reach4.genv_eq`); `hput` would make `denote_function dg = puts_denotation`, which
  `VDenoteLibNe.denote_function_ne_puts` refutes. So `@puts` is a declaration;
* `libArgsOkD` at a declared `@puts` makes the argument a global `@g` of the module
  (`RelF4.puts_arg_global`); its value at `x` is its entry value, which `GenvPin` gives as
  `vptr (a, some [aid])`.

**`hf0` drops no reached head of an `InF6` program.** Every reached call head passes `callOkD5`
(`CallStepF6.callOkD5_of_inF6`), whose only accepting arm is
`INSTR_Call (t, EXP_Ident (ID_Global f))` with `f` a name of `lower p` (`FragmentF5.callOkD5`); so no
reached head has a local or indirect callee. The one consumer, `CallLibF6.callPuts6_scan`, supplies
`hf0` by `rfl`: every head where `PutsScanOk`/`RelocLinkPuts`/`PutsArgSingle` is used is a direct
`call @puts`. The only heads the binder excludes are direct `@f`, `f ≠ puts`, whose value `F` binds
to `puts_denotation`; none is consumed.

All proofs use the three standard axioms.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim.VInstr

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.PutsArgSingleF6

open Equiv.Whole.RunHypF3 (VPos FTab EvalTo)

/-- A global identifier's `EvalTo` value is its binding in the global environment. -/
theorem global_of_evalTo {F : FTab} {t : Option dtyp} {g : raw_id} {s : FusedS} {v : dvalue}
    (h : EvalTo F t (EXP_Ident (ID_Global g)) s v) : Maps.lookup g (globals s) = some v := by
  have h' := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  rw [Equiv.Sim.Call.denote_exp'_global] at h'
  exact Equiv.Whole.RelF4.vrun_gread_ret h'

/-- **`PutsArgSingle` is a lemma at `InF6`.** -/
theorem putsArgSingle {p : Equiv.Fragment.Prog} {F : FTab} (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.AARelocObsLogged.PutsArgSingle p F := by
  intro x hx _ iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he
  subst hf0
  obtain ⟨d, hd, b, pre, hb, hbc⟩ :=
    Equiv.Whole.PrefixLockDefBmap.Reach4.head_in_def (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  obtain ⟨fv0, a0, s0, x0, -, hent, hs, -, hgp, -, hP⟩ := hx
  have hgenv : x.st.2.2 = s0.2.2 :=
    hs.vsteps4.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq hent)
  have hbm := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hci : ((iid, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [((t, e), pa)]
      anns obs), md) ∈ b.blk_code := by
    rw [hbc]; exact List.mem_append_right _ List.mem_cons_self
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts
    (Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hd hbm hci ⟨_, _, _, _, rfl⟩)
  -- the callee's value is `@puts`' entry binding
  have hfv : Maps.lookup (Equiv.FragX.nm "puts") s0.2.2 = some fv := by
    rw [← hgenv]; exact global_of_evalTo hf
  have hname := hparts.name
  rw [List.contains_iff_mem, List.mem_append] at hname
  rcases hname with hdef | hdecl
  · -- a defined `@puts` is bound to `denote_function dg`, never `puts_denotation`
    exfalso
    obtain ⟨dg, hdg, hnm⟩ := List.mem_map.1 hdef
    obtain ⟨fv', hfind, hdef'⟩ := hP.2.1.2 dg hdg
    have hfv' : Maps.lookup (Equiv.FragX.nm "puts") s0.2.2 = some fv' := by
      rw [← hnm]; exact hfind
    rw [hfv] at hfv'
    cases Option.some.inj hfv'
    rw [hdef'] at hput
    exact Equiv.Sim.VDenoteLibNe.denote_function_ne_puts dg (Option.some.inj hput)
  · -- a declared `@puts`: its argument is a global, pinned at the entry
    obtain ⟨g, rfl, hgn⟩ := Equiv.Whole.RelF4.puts_arg_global hdecl (by simpa using hparts.libArgs)
    have hl : Maps.lookup g s0.2.2 = some (DVALUE_Base (DVALUE_Pointer sp)) := by
      rw [← hgenv]; exact global_of_evalTo he
    obtain ⟨gl, hgl, rfl⟩ := List.mem_map.1 hgn
    obtain ⟨a, aid, hla, -⟩ := hgp gl hgl
    rw [hl] at hla
    cases hla
    exact ⟨aid, rfl⟩

/-- **`PutsByteOwned` at `InF6`**, with no named premise. -/
theorem putsByteOwned {p : Equiv.Fragment.Prog} {F : FTab} (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.AARelocObsLogged.PutsByteOwned p F :=
  Equiv.Whole.AARelocObsLogged.putsByteOwned_of_single hp (putsArgSingle hp)

/-- **`RelocLinkPuts` from the guarded link at `InF6`**: `relocLinkPuts_of_closed` with
`PutsArgSingle` discharged by `putsArgSingle`. -/
theorem relocLinkPuts_of_closedF6 {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hRLg : ∀ x, Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hNG : ∀ x, Equiv.Whole.F6.Reach6 p F x →
      Equiv.Whole.AARelocObsLogged.RNotGlobal (Equiv.Corr.lower p) R x)
    (hp : Equiv.Fragment.InF6 p) : Equiv.Whole.PutsScanAA.RelocLinkPuts R p F :=
  Equiv.Whole.AARelocObsLogged.relocLinkPuts_of_closed hRLg hNG hp (putsArgSingle hp)

end Equiv.Whole.PutsArgSingleF6
