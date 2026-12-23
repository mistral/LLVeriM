import Equiv.Whole.F6FullAAM
import Equiv.Whole.AARelocLinkHeadRelocR

/-!
# The relocation route at `MallocAid`

`F6FullAAM` narrows `NoRelocObs` to `NoRelocObsM`, at the set
`MallocAid p F x aid := RelocAid x aid ∧ MallocMade p F aid`. The proof
side's relocated set `relocR p F` (`RelocTestAA`, the glue's `R p := relocR p (F0 p)`) lies inside
`MallocMade p F`, so every link the relocation route proves into `RelocAid` is a link into
`MallocAid`, and `NoRelocObsM` gives the same reader premises as `NoRelocObs` at `R := relocR`.

**(a) `relocR ⊆ MallocMade`** (`relocR_mallocMade`): `relocR p F aid` is `MallocMade p F aid` with
one more conjunct (the address test `nextAddr 8 % 16 = 8`), so this is a projection.

**(b) The link into `MallocAid`**: `MallocMade`'s id is the id whose log entry
`RelocAid x` reads at `x`. The run produces it at a reached `malloc` head (`MallocMade`), and
`RelocMappedRun.relocLogged_relocR` says that whenever that id is a `relocR` id logged at a
reached `x`, its entry `x.log aid` is the relocated `malloc` entry (`mallocAlign`, base `8 mod 16`):
`RelocAid x aid`. With (a), the same id is in `MallocMade`. So
* `mallocAid_of_relocLogged`: `RelocLogged (relocR p F) x → (x.log aid).isSome → relocR p F aid →
  MallocAid p F x aid` (the guarded form; `F6FullAAM.mallocAid_of_sub` at `R := relocR p F`);
* `mallocAid_relocR (hp)`: the same at every reached `x` of an `InF6` program, no premise left;
* `mallocLinkHead_relocR (hp) (he : Entry6 p e)` / `mallocLinkHead_relocR_F0 (hp)`: the op-head link
  (`AARelocSink.RelocLinkHead`'s shape) with `MallocAid` for `RelocAid`.

**The readers at `NoRelocObsM`**: `not_bad_relocR` says that under `NoRelocObsM p`, a reached `x` is not
the sink for any set `S` of ids that are `relocR p F` ids and `RelocAid x` there (the readers'
`hRL`-at-`x` premise, `AARelocSink.not_bad_of`'s use). `exemptHeadOpd_relocM` / `exemptHeadOpd_AAM` are
`AARelocSink.exemptHeadOpd_reloc` / `exemptHeadOpd_AA` with `NoRelocObsM` for `NoRelocObs`, at any
`R ⊆ MallocMade p F` with the head link; `exemptHeadOpd_AAM_F0 (hp)` is the op class's premise at the
glue's `R := relocR p (F0 p)`, `F := F0 p`, from `ArgvSealedOpd` and `NoRelocObsM` alone. Only the op
class has `NoRelocObsM` forms here. The other readers (load, puts, free: `RelF6ReadersAALift`,
`PutsScanAA`, `OtherIntrFreeAA`) still take `NoRelocObs`. For their `M` adapters, each consumes
`NoRelocObs` at an `R` id that is `RelocAid` at the position, so `not_bad_relocR` with
`R := relocR p (F0 p)` unchanged gives the `NoRelocObsM` form.

**(c) No reached `alloca`, or call of a defined function, takes a `MallocMade` id**
(`mallocMade_not_alloca`, `mallocMade_not_call`). This is
`RelocTestAA.not_relocR_of_next`'s argument at `MallocMade`, which it never used `relocR`'s address
conjunct for (`not_mallocMade_of_next`): all reached positions of one table `F` of an `InF6` program
lie on one run from the unique entry position (`RelocTestAA.reach6_cmp`), so `MallocMade p F` is a
union over one run, not over several. A `malloc` head `y` with
`np y = np x` is either before `x` (`RelocTestAA.malloc_np_ne`) or after it. In the second case the
step out of `x` has already raised the counter to `np x`, no later position goes below it
(`ProvGe2F6.vsteps6_mono`), and `np y > pv y ≥ np x`. So no conjunct saying that the `malloc` at
`y` completes is needed: `y` is only a reached head.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Equiv.Whole.RunHypF3 (VPos FTab EvalTo)
open Equiv.Whole.F6 (Reach6 VStep6 Entry6 headAddrObs)
open Equiv.Whole.F6FullAA (RelocAid BadAddrObsAA)
open Equiv.Whole.RelocTestAA (relocR F0)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAM

/-! ## (a) `relocR ⊆ MallocMade` -/

/-- **(a) A relocated id is one the run produced at a `malloc`**: `relocR` is `MallocMade` and the
address test. -/
theorem relocR_mallocMade {p : Equiv.Fragment.Prog} {F : FTab} {aid : N} (h : relocR p F aid) :
    MallocMade p F aid :=
  let ⟨y, hy, hm, he, _⟩ := h
  ⟨y, hy, hm, he⟩

/-! ## (b) The link into `MallocAid` -/

/-- **(b) The guarded link at `MallocAid`**: a `relocR` id that is logged at `x`, where `RelocLogged`
holds, is `MallocAid` at `x`. -/
theorem mallocAid_of_relocLogged {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {aid : N}
    (hRL : AARelocSink.RelocLogged (relocR p F) x) (hl : (x.log aid).isSome = true)
    (hr : relocR p F aid) : MallocAid p F x aid :=
  mallocAid_of_sub (fun _ => relocR_mallocMade) hr (hRL aid hr hl)

/-- **(b) along the run**: on an `InF6` program, a `relocR p F` id logged at a reached `x` is
`MallocAid` there (`RelocMappedRun.relocLogged_relocR`). -/
theorem mallocAid_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x : VPos} (hx : Reach6 p F x) {aid : N} (hr : relocR p F aid)
    (hl : (x.log aid).isSome = true) : MallocAid p F x aid :=
  mallocAid_of_relocLogged (RelocMappedRun.relocLogged_relocR hp x hx) hl hr

/-- **The head link into `MallocAid`**: `AARelocSink.RelocLinkHead`'s text with `MallocAid p F x`
for `RelocAid x`. An `R` id that a reached head with the log guard `LogClosedAt` observes is
`MallocAid` there. -/
def MallocLinkHead (R : N → Prop) (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x, Reach6 p F x → AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
    ∀ o ∈ headAddrObs x, ∀ v, EvalTo F (some o.1) o.2 x.st v →
    ∀ q aid, v = DVALUE_Base (DVALUE_Pointer q) → q.2 = some [aid] → R aid → MallocAid p F x aid

/-- `RelocLinkHead` at a set inside `MallocMade` is `MallocLinkHead`. -/
theorem mallocLinkHead_of {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hR : ∀ aid, R aid → MallocMade p F aid) (h : AARelocSink.RelocLinkHead R p F) :
    MallocLinkHead R p F :=
  fun x hx hLC o ho v hv q aid hq hqa hr =>
    mallocAid_of_sub hR hr (h x hx hLC o ho v hv q aid hq hqa hr)

/-- `MallocLinkHead` gives `RelocLinkHead` (`MallocAid ⊆ RelocAid`). -/
theorem relocLinkHead_of_malloc {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (h : MallocLinkHead R p F) : AARelocSink.RelocLinkHead R p F :=
  fun x hx hLC o ho v hv q aid hq hqa hr => (h x hx hLC o ho v hv q aid hq hqa hr).1

/-- **The head link into `MallocAid` at an entry table** (`relocLinkHead_relocR` and (a)). -/
theorem mallocLinkHead_relocR {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    {e} (he : Entry6 p e) :
    MallocLinkHead (relocR p e.1) p e.1 :=
  mallocLinkHead_of (fun _ => relocR_mallocMade) (AARelocSink.relocLinkHead_relocR hp he)

/-- **The head link into `MallocAid` at the glue's `R := relocR p (F0 p)`, `F := F0 p`** (no premise
beyond `InF6`). -/
theorem mallocLinkHead_relocR_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    MallocLinkHead (relocR p (F0 p)) p (F0 p) :=
  mallocLinkHead_of (fun _ => relocR_mallocMade) (AARelocSink.relocLinkHead_relocR_F0 hp)

/-! ## The readers' premises from `NoRelocObsM` -/

/-- **`NoRelocObsM` at a set of relocated ids**: a reached `x` is not the sink for any set of ids that
are in `relocR p F` and `RelocAid` at `x`. -/
theorem not_bad_relocR {p : Equiv.Fragment.Prog} (h : NoRelocObsM p) {F : FTab} {x : VPos}
    (hx : Reach6 p F x) {S : N → Prop} (hS : ∀ aid, S aid → relocR p F aid ∧ RelocAid x aid) :
    ¬ BadAddrObsAA S F x :=
  not_bad_sub h hx fun aid ha => mallocAid_of_sub (fun _ => relocR_mallocMade) (hS aid ha).1 (hS aid ha).2

/-- **The op class's head premise from `NoRelocObsM`**: `AARelocSink.exemptHeadOpd_reloc` with
`NoRelocObsM` for `NoRelocObs`, at a set `R` with the head link into `MallocAid`. -/
theorem exemptHeadOpd_relocM {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hNR : NoRelocObsM p) (hRL : MallocLinkHead R p F) : AARelocSink.ExemptHeadOpd R p F := by
  intro x hx hLC hs o ho v hv q aid hq hqa hr
  subst hq
  exact hNR F x hx (.inl ⟨o, _, q.1, aid, ho, hv, AARelocSink.ptrOf_one hqa,
    hRL x hx hLC o ho _ hv q aid rfl hqa hr, hs⟩)

/-- **The relocation route's head premise at `ArgvAid ∨ R` from `NoRelocObsM`**
(`AARelocSink.exemptHeadOpd_AA` at `RunHypF6AAM`'s conjunct). -/
theorem exemptHeadOpd_AAM {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F) (hNR : NoRelocObsM p) (hRL : MallocLinkHead R p F) :
    AARelocSink.ExemptHeadOpd (fun a => RelF6.ArgvAid a ∨ R a) p F :=
  AARelocSink.exemptHeadOpd_or (AARelocSink.exemptHeadOpd_of_sealed hAS) (exemptHeadOpd_relocM hNR hRL)

/-- **The head premise at the glue's `R := relocR p (F0 p)`, `F := F0 p`**, from `ArgvSealedOpd` and
`NoRelocObsM`. -/
theorem exemptHeadOpd_AAM_F0 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p (F0 p)) (hNR : NoRelocObsM p) :
    AARelocSink.ExemptHeadOpd (fun a => RelF6.ArgvAid a ∨ relocR p (F0 p) a) p (F0 p) :=
  exemptHeadOpd_AAM hAS hNR (mallocLinkHead_relocR_F0 hp)

/-! ## (c) No reached `alloca` or defined-function call takes a `MallocMade` id -/

/-- **A reached non-`malloc` position whose steps take the next id does not take a `MallocMade`
id** (`RelocTestAA.not_relocR_of_next` at `MallocMade`). -/
theorem not_mallocMade_of_next {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab}
    {x : VPos} (hR : Reach6 p F x) (hnm : ¬ (Equiv.Whole.GlueF4.headMalloc x).isSome = true)
    (hst : ∀ y, VStep6 (Equiv.Corr.lower p) F x y →
      y.st.1.state_provenance =
        Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) :
    ¬ MallocMade p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  rintro ⟨x', hx', hm', he⟩
  rcases RelocTestAA.reach6_cmp hp hx' hR with h | h
  · cases h with
    | refl => exact hnm hm'
    | step hxy hyz => exact RelocTestAA.malloc_np_ne hp hx' hm' hxy hyz he
  · cases h with
    | refl => exact hnm hm'
    | step hxy hyz =>
      have h1 : Equiv.Whole.ProvGe2F6.pv _ ≤ Equiv.Whole.ProvGe2F6.pv x'.st :=
        Equiv.Whole.ProvGe2F6.vsteps6_mono (Equiv.Whole.ProvMonoF6.runProvMono F) hyz
      have h2 := hst _ hxy
      have h3 := Equiv.Ops.next_provenance_toNat_gt x'.st.1.state_provenance
      unfold Equiv.Whole.ProvGe2F6.pv at h1
      rw [h2, ← he] at h1
      omega

/-- **(c) No reached `alloca` takes a `MallocMade` id.** -/
theorem mallocMade_not_alloca {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} :
    ∀ (x : VPos) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      Reach6 p F x → x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ MallocMade p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  intro x id dt anns md c hR hc
  refine not_mallocMade_of_next hp hR (fun hm => ?_)
    (fun y h => RelocTestAA.vstep6_alloca_prov hp hR hc h)
  obtain ⟨i, c', hc', hli⟩ := RelocTestAA.libIntr_of_headMalloc hm
  rw [hc] at hc'; cases hc'
  simp [Equiv.Whole.GlueF4.libIntr?] at hli

/-- **(c) No reached call of a defined function takes a `MallocMade` id** (its varargs block). -/
theorem mallocMade_not_call {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {F : FTab} :
    ∀ (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp),
      Reach6 p F x → x.top.code = i :: c → Equiv.Whole.RunHypF3.isCall i = true →
      Equiv.Whole.GlueF4.libIntr? i = none →
      Equiv.Whole.GlueF4.libIO? (Equiv.Corr.lower p) i = false →
      ¬ MallocMade p F (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  intro x i c hR hc hcall hnl hio
  refine not_mallocMade_of_next hp hR (fun hm => ?_)
    (fun y h => RelocTestAA.vstep6_call_prov hc hcall hnl hio h)
  obtain ⟨i', c', hc', hli⟩ := RelocTestAA.libIntr_of_headMalloc hm
  rw [hc] at hc'; cases hc'
  rw [hnl] at hli; cases hli

end Equiv.Whole.F6FullAAM
