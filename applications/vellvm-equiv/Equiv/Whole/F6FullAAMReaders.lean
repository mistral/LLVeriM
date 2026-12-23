import Equiv.Whole.F6FullAAMReloc
import Equiv.Whole.AARelocObsLogged
import Equiv.Whole.PutsArgSingleF6
import Equiv.Whole.RelocLoggedF0
import Equiv.Whole.RelocNotGlobalAA

/-!
# The `load` and `puts` readers at `NoRelocObsM`

`F6FullAAMReloc` moved the op class's head premise (`exemptHeadOpd_AAM`) from `NoRelocObs` to
`NoRelocObsM`. This file does the same for two more readers that consume `NoRelocObs` at an `R` id
that is `RelocAid` at the position. The third reader, `free`
(`OtherIntrFreeAA`), is in `F6FullAAMFree`.

* **non-`ptr` `load`** (`InstrF6LoadArgv.LoadFragHead`, `LdStStepW6.loadStep6W_X`'s `hFO`):
  `loadFragHead_RM` is `RelF6.ReadersAALift.loadFragHead_R` with `NoRelocObsM` for `NoRelocObs`,
  at a set `R ⊆ MallocMade p F` with the head-local link `LoadLinkHead R p F` (into `RelocAid x`).
  The link and `R ⊆ MallocMade` put the observed id in `MallocAid p F x`, the set `NoRelocObsM`
  speaks of. `loadFragHead_AAM` joins the `ArgvAid` half (`loadFragHead_of_argvSealedMem`), as
  `loadFragHead_AA` does.
* **`puts`' scanned byte** (`PutsStrF6.PutsScanOk`, `callStep6W_AdAA`'s `hscan`, with `hf0`):
  `putsScanOk_RM` is `PutsScanAA.putsScanOk_R` with `NoRelocObsM` for `NoRelocObs`, at the same
  kind of `R`, with the link `PutsScanAA.RelocLinkPuts R p F`.
* **At the glue's `R := relocR p (F0 p)`, `F := F0 p`** (`loadFragHead_RM_F0`, `loadFragHead_AAM_F0`,
  `putsScanOk_RM_F0`): `relocR ⊆ MallocMade` is `relocR_mallocMade`, and the links are
  `AARelocObsLogged.loadLinkHead_of_closed` / `relocLinkPuts_of_closed` from
  `RelocMappedRun.relocLogged_F0`, `RelocTestAA.relocR_notGlobal_F0` and
  `PutsArgSingleF6.putsArgSingle`: the same producers the `NoRelocObs` forms use. So the readers
  need no new link at `NoRelocObsM`; only `NoRelocObs` changes to `NoRelocObsM`.

The sink lemmas `AARelocSink.notReloc_loadByte` / `notReloc_putsByte_mbAids` take their `hB` at
`RelocAid x`. Their proofs only build the sink's arm, so `notIn_loadByte` / `notIn_putsByte_mbAids`
restate them at any set `S` (here `S := fun b => R b ∧ MallocAid p F x b`).

Rule 6 is in `F6FullAAMReadersExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.AASink
open Equiv.Whole.F6FullAA (RelocAid BadAddrObsAA)
open Equiv.Whole.RelocTestAA (relocR F0)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAM

/-! ## The sink's `load` and `puts` arms at any set -/

/-- **A pointer byte read by a non-`ptr` `load` names no id of `S`** where `x` is not the sink over
`S` (`AARelocSink.notReloc_loadByte`'s body at `S`). -/
theorem notIn_loadByte {S : N → Prop} {F : FTab} {x : VPos} (hB : ¬ BadAddrObsAA S F x)
    {id : raw_id} {t du : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (ht : t ≠ DTYPE_Base DTYPE_Pointer) {b : ptr}
    (hv : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer b)))
    {j : Nat} (hj : j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (b.1.toInt + j)) = some (BYTE_Pointer pp idx, aid'))
    {aid : N} (hpa : pp.2 = some [aid]) : ¬ S aid := fun hs =>
  hB (.inr (.inl ⟨t, accAlign t anns, du, e, _, b.1, j, _, aid', pp, idx, pp.1, aid,
    by simp [headAccess, hc], ⟨id, anns, md, cc, hc⟩, ht, hv, ⟨b, rfl, rfl⟩, hj, hrd, rfl,
    AARelocSink.ptrOf_one hpa, hs⟩))

/-- **`puts`' first pointer byte after a non-zero prefix names no id of `S`** where `x` is not the
sink over `S` (`AARelocSink.notReloc_putsByte_mbAids` at `S`). -/
theorem notIn_putsByte_mbAids {S : N → Prop} {F : FTab} {x : VPos} (hB : ¬ BadAddrObsAA S F x)
    {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp}
    {e : exp dtyp} {pa : List param_attr} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc)
    {fv : dvalue} (hf : EvalTo F none f x.st fv)
    (hput : lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation)
    {sp : ptr} (he : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp))) {k : Nat}
    (hpre : ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (GlueF4.strByteLoad sp (Z.of_nat j)) x.st (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid')) :
    ∀ a ∈ GlueF4.mbAids (BYTE_Pointer pp idx), ¬ S a := by
  intro a ha hs
  obtain ⟨z, pr⟩ := pp
  simp only [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?] at ha
  split at ha
  · rename_i aid0 heq
    simp only [Option.toList_some, List.mem_singleton] at ha
    subst ha
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hB (.inr (.inr (.inl ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, sp, k, aid',
      _, idx, _, _, hc, hf, hput, he, hpre, hrd, AARelocSink.ptrOf_one rfl, hs⟩)))
  · simp at ha

/-! ## `load` -/

/-- **`LoadFragHead R` from `NoRelocObsM`** (`RelF6.ReadersAALift.loadFragHead_R` at `MallocAid`):
for a set `R` of ids the run produced at a `malloc` (`hR`), with the head-local link `hRL`. -/
theorem loadFragHead_RM {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hNR : NoRelocObsM p) (hR : ∀ aid, R aid → MallocMade p F aid)
    (hRL : RelF6.ReadersAALift.LoadLinkHead R p F) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead R p F :=
  fun x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa hr =>
    notIn_loadByte (S := fun b => R b ∧ MallocAid p F x b)
      (not_bad_sub hNR hx fun _ h => h.2) hc ht hv hj hrd hpa
      ⟨hr, mallocAid_of_sub hR hr (hRL x id t du e anns md cc addr aid hx hLC hc ht hv j hj pp idx hrd a hpa hr)⟩

/-- **`LoadFragHead` at the route's exemption `ArgvAid ∨ R` from `NoRelocObsM`**
(`RelF6.ReadersAALift.loadFragHead_AA` at `MallocAid`). -/
theorem loadFragHead_AAM {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hAS : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hNR : NoRelocObsM p) (hR : ∀ aid, R aid → MallocMade p F aid)
    (hRL : RelF6.ReadersAALift.LoadLinkHead R p F) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (fun a => RelF6.ArgvAid a ∨ R a) p F :=
  Equiv.Sim.InstrF6LoadArgv.LoadFragHead.or
    (Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem hAS) (loadFragHead_RM hNR hR hRL)

/-- **The `load` link at the glue's `R := relocR p (F0 p)`, `F := F0 p`** (the producers of the
`NoRelocObs` route, unchanged). -/
theorem loadLinkHead_relocR_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    RelF6.ReadersAALift.LoadLinkHead (relocR p (F0 p)) p (F0 p) :=
  AARelocObsLogged.loadLinkHead_of_closed hp (RelocMappedRun.relocLogged_F0 hp)
    fun x hx => RelocTestAA.relocR_notGlobal_F0 hp x hx

/-- **`LoadFragHead` at the glue's set from `NoRelocObsM`**, no premise beyond `InF6`. -/
theorem loadFragHead_RM_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hNR : NoRelocObsM p) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (relocR p (F0 p)) p (F0 p) :=
  loadFragHead_RM hNR (fun _ => relocR_mallocMade) (loadLinkHead_relocR_F0 hp)

/-- **`LoadFragHead` at `ArgvAid ∨ relocR p (F0 p)` from `ArgvSealedMem` and `NoRelocObsM`.** -/
theorem loadFragHead_AAM_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hAS : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p (F0 p)) (hNR : NoRelocObsM p) :
    Equiv.Sim.InstrF6LoadArgv.LoadFragHead (fun a => RelF6.ArgvAid a ∨ relocR p (F0 p) a) p (F0 p) :=
  loadFragHead_AAM hAS hNR (fun _ => relocR_mallocMade) (loadLinkHead_relocR_F0 hp)

/-! ## `puts` -/

/-- **`PutsScanOk R` from `NoRelocObsM`** (`PutsScanAA.putsScanOk_R` at `MallocAid`): for a set `R`
of ids the run produced at a `malloc` (`hR`), with the link `hRL` at `puts`' scanned byte. -/
theorem putsScanOk_RM {p : Equiv.Fragment.Prog} {F : FTab} {R : N → Prop}
    (hNR : NoRelocObsM p) (hR : ∀ aid, R aid → MallocMade p F aid)
    (hRL : PutsScanAA.RelocLinkPuts R p F) : PutsStrF6.PutsScanOk R p F := by
  intro x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown pp idx aid' hrd a ha hr
  exact notIn_putsByte_mbAids (S := fun b => R b ∧ MallocAid p F x b)
    (not_bad_sub hNR hx fun _ h => h.2) hc hf hput he hpre hrd a ha
    ⟨hr, mallocAid_of_sub hR hr
      (hRL x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown pp idx aid' hrd a ha hr)⟩

/-- **The `puts` link at the glue's set** (the `NoRelocObs` route's producers, unchanged). -/
theorem relocLinkPuts_relocR_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    PutsScanAA.RelocLinkPuts (relocR p (F0 p)) p (F0 p) :=
  AARelocObsLogged.relocLinkPuts_of_closed (RelocMappedRun.relocLogged_F0 hp)
    (fun x hx => RelocTestAA.relocR_notGlobal_F0 hp x hx) hp (PutsArgSingleF6.putsArgSingle hp)

/-- **`PutsScanOk` at the glue's set from `NoRelocObsM`**, no premise beyond `InF6`. -/
theorem putsScanOk_RM_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hNR : NoRelocObsM p) : PutsStrF6.PutsScanOk (relocR p (F0 p)) p (F0 p) :=
  putsScanOk_RM hNR (fun _ => relocR_mallocMade) (relocLinkPuts_relocR_F0 hp)

end Equiv.Whole.F6FullAAM
