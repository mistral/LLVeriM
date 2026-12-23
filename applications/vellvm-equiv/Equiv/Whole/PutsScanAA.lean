import Equiv.Whole.PutsStrF6
import Equiv.Whole.AARelocSink
import Equiv.Whole.AARelocSinkHead

/-!
# `PutsScanOk R` from `NoRelocObs`

`CallLibF6.callPuts6_scan` takes `puts`' relocation exemption in site form,
`PutsStrF6.PutsScanOk R p F`: the pointer byte `puts`' scan reads (after a non-zero `i8` prefix)
names no allocation in `R`. NoRelocObs' puts arm (`AASink.BadAddrObsPuts`) forbids exactly that
byte to name a `RelocAid` allocation (`AARelocSink.notReloc_putsByte_mbAids`). This file joins
the two through a link from `R` to `RelocAid` at the bytes the scan reads:

* `RelocLinkPuts R p F`: at a reached `puts` call, an allocation id in `R` carried by the scanned
  pointer byte is `RelocAid x` there. It is `AARelocSinkOpd.RelocLinkHead`'s analogue for the
  puts arm. It is asked only at the bytes the scan reads, not at every id: the pointwise link
  `∀ aid, R aid → RelocAid x aid` is false at the run's `R` (an allocation relocated later in the
  run is in `R` before its `malloc`, where `x.log aid = none`).
* `relocLinkPuts_of_logged`: the link from the guarded one (`AARelocSink.RelocLogged R x` at every
  reached `x`) and the fact that the scanned byte's ids are logged at a head where `LogClosedAt`
  holds.
* `putsScanOk_R (hNR) (hRL : RelocLinkPuts R p F) : PutsScanOk R p F`.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.PutsScanAA
open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6FullAA Equiv.Whole.PutsStrF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **The link at `puts`' scanned byte**: at a reached `puts` call whose string is `sp`, an
allocation id in `R` carried by the pointer byte read after a non-zero `i8` prefix of length `k`
is `RelocAid x` there. It is asked only where the head's log is closed (`LogClosedAt`, hLC, after
`Reach6`), and only when Vellvm's `i8` load at byte `k`
runs (`hk`, after the prefix) and has an owner (`hown`, after `hk`), and only at a direct `@puts`
call (`hf0`, after the `puts_denotation` lookup), as in `PutsScanOk`. -/
def RelocLinkPuts (R : N → Prop) (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x : VPos, Reach6 p F x → Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
  ∀ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
    (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
    (md : List (metadata dtyp)) (cc : code dtyp),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc →
  ∀ fv : dvalue, EvalTo F none f x.st fv →
    lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation →
    f = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) →
  ∀ sp : ptr, EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) →
  ∀ k : Nat, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
  (∃ d, RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat k)) x.st d x.st) →
  (∀ mb aid', read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
      some (mb, aid') → aid'.isSome) →
  ∀ (pp : ptr) (idx : N) (aid' : Option N),
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid') →
  ∀ a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), R a → RelocAid x a

/-- The link from the pointwise one (true for a position's own relocated set, e.g. `RelocSet` at
the current state; not for a set fixed along the run). -/
theorem relocLinkPuts_of {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (h : ∀ x, Reach6 p F x → ∀ aid, R aid → RelocAid x aid) : RelocLinkPuts R p F :=
  fun x hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a _ hr => h x hx a hr

/-- The link from the **guarded** one (`AARelocSink.RelocLogged R x` at every reached `x`: an `R` id
that is logged at `x` is `RelocAid x`), given that the scanned byte's ids are logged at a guarded
head (`hlog`, which may read `LogClosedAt`). -/
theorem relocLinkPuts_of_logged {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hRLg : ∀ x, Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hlog : ∀ x : VPos, Reach6 p F x → Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
      ∀ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
        (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
        (md : List (metadata dtyp)) (cc : code dtyp),
        x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc →
      ∀ fv : dvalue, EvalTo F none f x.st fv →
        lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation →
        f = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) →
      ∀ sp : ptr, EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) →
      ∀ k : Nat, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
          RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat j)) x.st
            (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
          Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
      (∃ d, RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat k)) x.st d x.st) →
      (∀ mb aid', read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
          some (mb, aid') → aid'.isSome) →
      ∀ (pp : ptr) (idx : N) (aid' : Option N),
        read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
          some (BYTE_Pointer pp idx, aid') →
      ∀ a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), R a → ∃ le, x.log a = some le) :
    RelocLinkPuts R p F :=
  fun x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown pp idx aid' hrd a ha hr =>
    hRLg x hx a hr (by
      obtain ⟨le, hl⟩ := hlog x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown
        pp idx aid' hrd a ha hr
      rw [hl]; rfl)

/-- **`puts`' scan exemption at `R` from `NoRelocObs`**: the premise `callStep6W_AdAA` takes as
`hscan`. Per position, `notReloc_putsByte_mbAids` at the position's own set
`fun a => R a ∧ RelocAid x a` (whose pointwise link is its second conjunct); the link puts an
`R` id of the scanned byte in that set. -/
theorem putsScanOk_R {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hNR : NoRelocObs p) (hRL : RelocLinkPuts R p F) : PutsScanOk R p F := by
  intro x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown pp idx aid' hrd a ha hr
  exact Equiv.Whole.AARelocSink.notReloc_putsByte_mbAids (R := fun b => R b ∧ RelocAid x b)
    (hNR F x hx) (fun _ h => h.2) hc hf hput he hpre hrd a ha
    ⟨hr, hRL x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown pp idx aid' hrd a ha hr⟩

end Equiv.Whole.PutsScanAA
