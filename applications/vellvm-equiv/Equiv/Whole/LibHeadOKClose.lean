import Equiv.Whole.GlueF4
import Equiv.Sim.VDenoteLibNe

/-!
# `LibHeadOK` faithfulness

**No `LibCallStep` out of a `Reach4`
position is dropped by `VStep4`'s `LibHeadOK` guard.**

`libHeadOK_of_pin` uses the call-target pin (`libIO_target_pin`, in lookup form) as a
premise:

* `LibCallStep.intr`: `LibHeadOK.of_intr`.
* `LibCallStep.io`: the pin gives either `libIO? = true` (`LibHeadOK.of_io`) or a definition `dg`
  whose genv value `gv` has `lookup_defn fv F = lookup_defn gv F`. `PinF4`'s `FunTable` at the entry
  (`Reach4.genv_eq`) gives `lookup_defn gv F = some (denote_function dg)`, so the library
  denotation `ld` of `.io` is `denote_function dg`, which `denote_function_ne_lib` refutes.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.LibHeadOKClose

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT)
open Equiv.Whole.GlueF4 (Reach4 LibCallStep LibHeadOK libIO? libIntr?)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The conclusion of the call-target pin (`libIO_target_pin`) at `x`, for the
callee `fv` of a `LibCallStep.io` at the head `i`. -/
def PinConcl (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) (i : VInstrT) (fv : dvalue) : Prop :=
  libIO? (Equiv.Corr.lower p) i = true ∨
    ∃ dg ∈ (Equiv.Corr.lower p).m_definitions, ∃ gv,
      Maps.lookup (dc_name (df_prototype dg)) x.st.2.2 = some gv ∧
      lookup_defn fv F = lookup_defn gv F

/-- **The closing step, from the pin.** `hpin` is `libIO_target_pin` for the `.io` step's
head and callee: its premises are the head, `hli`, the first conjunct of `.io`'s runner premise
(`hprem`) and `.io`'s library binding; it is used only on `LibCallStep.io` steps. -/
theorem libHeadOK_of_pin {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hx : Reach4 p F x)
    (hpin : ∀ (i : VInstrT) (c : code dtyp) (dt : dtyp) (cc : cconv) (fv : dvalue)
      (args : List (dtyp × dvalue)) (kV : exc ⊕ dvalue → CFGtop Unit) (s1 : FusedS),
      x.top.code = i :: c → libIntr? i = none →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        LibCallLaw r → ∀ k : Unit → CFGtop T,
        TauTo (r.run (ITree.bind (denote_instr i x.top.va) k) x.st)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)) →
      (∃ ld, lookup_defn fv F = some ld ∧ (ld = Vellvm.Semantics.Libraries.puts_denotation ∨
        ld = Vellvm.Semantics.Libraries.putchar_denotation)) → PinConcl p F x i fv)
    (hl : LibCallStep F x y) : LibHeadOK (Equiv.Corr.lower p) x := by
  cases hl with
  | intr fr i c cs s s' log log' n hc hn _ _ => exact LibHeadOK.of_intr hc hn
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hli hld hput =>
    rcases hpin i c dt cc fv args kV s1 hc hli (fun r hr hL k => (hrun r hr hL k).1)
        ⟨ld, hld, hput⟩ with hio | ⟨dg, hdg, gv, hgv, hlk⟩
    · exact LibHeadOK.of_io hc hio
    · exfalso
      obtain ⟨fv0, a, s0, x0, -, he, hs, -, -, -, hP⟩ := hx
      have hg : (VPos.mk fr cs s log).st.2.2 = s0.2.2 :=
        hs.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)
      obtain ⟨fv', hfind, hdef⟩ := hP.2.1.2 dg hdg
      have hgs : Maps.lookup (dc_name (df_prototype dg)) s0.2.2 = some gv := by
        rw [← hg]; exact hgv
      have : gv = fv' := by
        rw [show Maps.lookup (dc_name (df_prototype dg)) s0.2.2 =
          RM.find (dc_name (df_prototype dg)) s0.2.2 from rfl, hfind] at hgs
        exact (Option.some.inj hgs).symm
      subst this
      rw [hlk, hdef] at hld
      cases Option.some.inj hld
      have hne := Equiv.Sim.VDenoteLibNe.denote_function_ne_lib dg
      rcases hput with h | h
      · exact hne.1 h
      · exact hne.2 h

end Equiv.Whole.LibHeadOKClose
