import Equiv.Whole.FreeSiteF6
import Equiv.Whole.AARelocSinkLoad
import Equiv.Sim.InstrF6LoadArgv
import Equiv.Whole.AARelocSinkHead

/-!
# The readers' premises at the route's exemption

The relocation route reads addresses at `E := ArgvAid ∨ R` (`RelF6.AdAA R K`). Each class step
that reads an address takes its operand fact as a program premise at an exemption `E`; this file
produces those premises at `ArgvAid ∨ R` from the default (`ArgvAid`) one and `NoRelocObs`.

* **`free` at address `0`** (`FreeSiteF6.freeZeroProv_sim6E`'s `hZ`): `freeZeroOk_AA`. The
  `ArgvAid` half is `FreeSiteF6.freeZeroOk_of_sealed` (`hAS`); the `R` half is
  `AARelocSink.notReloc_free0_run` (`NoRelocObs`' free arm: a relocated allocation's base is
  `8 mod 16`, so a pointer at address `0` with its provenance is a free off its base).

* **non-`ptr` `load`** (`LdStStepW6.loadStep6W_X`'s `hFO`, the head-local
  `InstrF6LoadArgv.LoadFragHead`): `loadFragHead_AA`. The `ArgvAid` half is `ArgvSealedMem`
  (`loadFragHead_of_argvSealedMem`); the `R` half is `loadFragHead_R`, from
  `AARelocSink.notReloc_loadByte` (`NoRelocObs`' load arm).

**The link `R` → `RelocAid x` is head-local.** Each producer asks it only at the allocation id its
reader observes, at a reached head of that reader: `FreeLinkHead` (the freed local's provenance at a
`free` of address `0`) and `LoadLinkHead` (the provenance of a pointer byte a non-`ptr` `load` reads).
The pointwise link `∀ x, Reach6 p F x → ∀ aid, R aid → RelocAid x aid` is not satisfiable for a
run-fixed non-empty `R`: `Reach6` includes `@main`'s entry, whose log is empty, so `RelocAid` fails
there. The pointwise forms survive as `_pt` corollaries (`freeLinkHead_of`, `loadLinkHead_of`). The
guarded link (`R aid → (∃ le, x.log aid = some le) → RelocAid x aid`) gives the head-local ones once
the observed id is logged (`freeLinkHead_of_logged`, `loadLinkHead_of_logged`).

Rule 6 is in `RelF6ReadersAALiftExamples`.

**Status:** proved. All declarations use only `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Sim.VInstr
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Bridge Equiv.Ops

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelF6.ReadersAALift

open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.RelF6 (ArgvAid)

/-! ## `free` at address `0` -/

/-- **The link at a `free` of address `0`**: at a reached `free` head whose operand is a local
holding `(addr, some [aid])` with `addr.toInt = 0`, an `aid` in `R` is `RelocAid x`. -/
def FreeLinkHead (R : N → Prop) (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ (x : VPos) (t : dtyp) (y : raw_id) (addr : Z) (aid : N), Reach6 p F x →
    Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
    Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)) →
    Maps.lookup y (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) →
    addr.toInt = 0 → R aid → Equiv.Whole.F6FullAA.RelocAid x aid

/-- `FreeLinkHead` from the pointwise link (only for a position's own set; see the module doc). -/
theorem freeLinkHead_of {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hRL : ∀ x, Reach6 p F x → ∀ aid, R aid → Equiv.Whole.F6FullAA.RelocAid x aid) :
    FreeLinkHead R p F :=
  fun x _ _ _ aid hx _ _ _ _ hr => hRL x hx aid hr

/-- `FreeLinkHead` from the **guarded** link, given that the freed operand's id is logged. -/
theorem freeLinkHead_of_logged {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hRLg : ∀ x, Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hlog : ∀ (x : VPos) (t : dtyp) (y : raw_id) (addr : Z) (aid : N), Reach6 p F x →
      Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
      Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)) →
      Maps.lookup y (locals x.st) =
        some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) →
      addr.toInt = 0 → R aid → ∃ le, x.log aid = some le) :
    FreeLinkHead R p F :=
  fun x t y addr aid hx hLC hh hly hz hr => hRLg x hx aid hr (by
    obtain ⟨le, hl⟩ := hlog x t y addr aid hx hLC hh hly hz hr
    rw [hl]; rfl)

/-- **`FreeZeroOk` at the route's exemption `ArgvAid ∨ R`**, for every `Bx`: the `ArgvAid` half by
`freeZeroOk_of_sealed` (`hAS`), the `R` half by `notReloc_free0_run` at the position's own set
`R ∧ RelocAid x` (`hNR`), into which the head-local link `hRL` puts the freed id. `¬ Bx x` is not
read. -/
theorem freeZeroOk_AA {p : Equiv.Fragment.Prog} {F : FTab}
    {R : N → Prop} (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F)
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p)
    (hRL : FreeLinkHead R p F)
    {Bx : VPos → Prop} :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a) Bx := by
  intro x t y addr aid hR hLC hBx hhf hly hz
  have hv : Equiv.Whole.RunHypF3.EvalTo F (some t) (.EXP_Ident (.ID_Local y)) x.st
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    Equiv.Whole.RelF4.evalTo_atom4 (by
      simp [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
        atomVal, hly])
  rintro (ha | hr)
  · exact Equiv.Whole.FreeSiteF6.freeZeroOk_of_sealed p F hAS Bx x t y addr aid hR hLC hBx hhf hly hz ha
  · exact Equiv.Whole.AARelocSink.notReloc_free0_run (x := x)
      (R := fun b => R b ∧ Equiv.Whole.F6FullAA.RelocAid x b) hR hNR (fun _ h => h.2) hhf hv hz rfl
      ⟨hr, hRL x t y addr aid hR hLC hhf hly hz hr⟩

/-- `freeZeroOk_AA` at the pointwise link. -/
theorem freeZeroOk_AA_pt {p : Equiv.Fragment.Prog} {F : FTab}
    {R : N → Prop} (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F)
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p)
    (hRL : ∀ x, Reach6 p F x → ∀ aid, R aid → Equiv.Whole.F6FullAA.RelocAid x aid)
    {Bx : VPos → Prop} :
    Equiv.Whole.FreeSiteF6.FreeZeroOk p F (fun a => ArgvAid a ∨ R a) Bx :=
  freeZeroOk_AA hAS hNR (freeLinkHead_of hRL)

/-! ## `load`: the window's pointer bytes -/

/-- **The link at a non-`ptr` `load`'s window**: at a reached `load` head whose operand is
`(addr, some [aid])`, an id in `R` named by a pointer byte the window reads (owned by `aid`) is
`RelocAid x`. The binders are `LoadFragHead`'s. -/
def LoadLinkHead (R : N → Prop) (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ (x : VPos) (id : raw_id) (t du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (cc : code dtyp) (addr : Z) (aid : N),
    Reach6 p F x →
    Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
    x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc →
    t ≠ DTYPE_Base DTYPE_Pointer →
    Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])) →
    ∀ (j : Nat), j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat →
    ∀ (pp : Equiv.Bridge.VPtr) (idx : N),
      read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (addr.toInt + j)) =
        some (BYTE_Pointer pp idx, some aid) →
      ∀ a, pp.2 = some [a] → R a → Equiv.Whole.F6FullAA.RelocAid x a

/-- `LoadLinkHead` from the pointwise link (only for a position's own set; see the module doc). -/
theorem loadLinkHead_of {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hRL : ∀ x, Reach6 p F x → ∀ aid, R aid → Equiv.Whole.F6FullAA.RelocAid x aid) :
    LoadLinkHead R p F :=
  fun x _ _ _ _ _ _ _ _ _ hx _ _ _ _ _ _ _ _ _ a _ hr => hRL x hx a hr

/-- `LoadLinkHead` from the **guarded** link, given that the ids the window's pointer bytes name
are logged. -/
theorem loadLinkHead_of_logged {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hRLg : ∀ x, Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hlog : ∀ (x : VPos) (id : raw_id) (t du : dtyp) (e : exp dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (cc : code dtyp) (addr : Z) (aid : N),
      Reach6 p F x →
      Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
      x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc →
      t ≠ DTYPE_Base DTYPE_Pointer →
      Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st (vptr (addr, some [aid])) →
      ∀ (j : Nat), j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat →
      ∀ (pp : Equiv.Bridge.VPtr) (idx : N),
        read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (addr.toInt + j)) =
          some (BYTE_Pointer pp idx, some aid) →
        ∀ a, pp.2 = some [a] → R a → ∃ le, x.log a = some le) :
    LoadLinkHead R p F :=
  fun x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa hr =>
    hRLg x hx a hr (by
      obtain ⟨le, hl⟩ := hlog x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa hr
      rw [hl]; rfl)

/-- **`LoadFragHead R`** (the ldst class step's head-local fragment premise) **from
`NoRelocObs`' load arm** (`AARelocSink.notReloc_loadByte` at the position's own set
`R ∧ RelocAid x`) and the head-local link `hRL`. -/
theorem loadFragHead_R {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p)
    (hRL : LoadLinkHead R p F) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F :=
  fun x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa hr =>
    Equiv.Whole.AARelocSink.notReloc_loadByte
      (R := fun b => R b ∧ Equiv.Whole.F6FullAA.RelocAid x b) (hNR F x hx) (fun _ h => h.2)
      hc ht hv hj hrd hpa
      ⟨hr, hRL x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa hr⟩

/-- **`LoadFragHead` at the route's exemption `ArgvAid ∨ R`**: the `argv` half from `ArgvSealedMem`
(`loadFragHead_of_argvSealedMem`), the `R` half `loadFragHead_R`, joined by `LoadFragHead.or`. This
is `LdStStepW6.loadStep6W_X`'s `hFO` at `Ad := AdAA R K`. -/
theorem loadFragHead_AA {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hAS : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hNR : Equiv.Whole.F6FullAA.NoRelocObs p)
    (hRL : LoadLinkHead R p F) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (fun a => ArgvAid a ∨ R a) p F :=
  Equiv.Sim.InstrF6LoadArgv.LoadFragHead.or
    (Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem hAS) (loadFragHead_R hNR hRL)

end Equiv.Whole.RelF6.ReadersAALift
