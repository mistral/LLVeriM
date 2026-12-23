import Equiv.Whole.AARelocSinkOpd

/-!
# head-local links for the `AARelocSink` arms

The pointwise lemmas of `AARelocSink` take `hRL : ∀ aid, R aid → RelocAid x aid`. For the run's fixed
relocated set (`AdAA`'s `R`) that is false at a position `x` before one of `R`'s blocks is allocated:
`RelocAid x` reads `x.log`, which has no entry for it yet. This file gives the forms that ask the
link only where it holds:

* **Pointwise, at the observed id** (`notReloc_head_at`, `notRelocVal_ptrtoint_at`,
  `notRelocVal_icmp_at`, `notReloc_loadByte_at`, `notReloc_putsByte_at`, `notReloc_free0_at`): the
  link is `R aid → RelocAid x aid` for the one id the conclusion is about. Each is the
  corresponding `AARelocSink` lemma at `R := RelocAid x`, so it adds no assumption.
* **Program level, head-local** (`RelocLinkHead`'s shape, the link asked only
  for an id a reached head observes): the head's `RelocLinkHead` (`AARelocSinkOpd`), with
  `relocLinkHead_of_logged`. The other readers' head-local links are in
  `RelF6ReadersAALift` (`LoadLinkHead`/`loadFragHead_R`/`loadFragHead_AA`, `FreeLinkHead`) and
  `PutsScanAA.RelocLinkPuts`; there is one copy of each.
* **The guarded link** `RelocLogged R x` (delivered at every reached position): an `R` id that is
  logged at `x` is `RelocAid x`. It holds
  for the run's fixed `R` (a logged relocated `malloc` has its entry from then on). The `_of_logged`
  bridges turn it into the head-local links, given that the observed id is logged (`hlog`, which the
  run supplies: a pointer's allocation exists). The unguarded pointwise link gives the guarded one
  (`relocLogged_of`).

Rule 6 is in `AARelocSinkHeadExamples`, on Vellvm's run of `heap_gap.ll`. The mutation
`not_notReloc_ptrtoint_at` is a reached `ptrtoint` of the relocated block where the link at the
observed id holds and the sink fires, so the `_at` form's premise `hB` is what fails. The instance
`notReloc_ptrtoint_at_inst` is the 16-aligned block's `ptrtoint`, where `notRelocVal_ptrtoint_at`
excludes the observed id.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AARelocSink
open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.MemoryBytes
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.AASink Equiv.Whole.F6FullAA
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Ops (vptr)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## Pointwise, the link at the observed id -/

section At
variable {F : FTab} {x : VPos} {R : N → Prop}

/-- **The head arm, link at the observed id.** -/
theorem notReloc_head_at (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    {o : dtyp × exp dtyp} (ho : o ∈ headAddrObs x) {v : dvalue}
    (hv : EvalTo F (some o.1) o.2 x.st v) (hns : ¬ HeadICmpSelf x) {q : ptr} {aid : N}
    (hq : v = DVALUE_Base (DVALUE_Pointer q)) (hqa : q.2 = some [aid])
    (hRL : R aid → RelocAid x aid) : ¬ R aid :=
  fun hr => notReloc_head (R := RelocAid x) hB (fun _ h => h) ho hv hns q aid hq hqa (hRL hr)

/-- **`ptrtoint`, link at the observed id.** -/
theorem notRelocVal_ptrtoint_at (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    {iid : instr_id} {t : dtyp} {e : exp dtyp} {dt' : dtyp} {md : List (metadata dtyp)}
    {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e dt')), md) :: c)
    {v : dvalue} (hv : atomVal5 (locals x.st) (globals x.st) (some t) e = some v) {q : ptr}
    {aid : N} (hq : v = DVALUE_Base (DVALUE_Pointer q)) (hqa : q.2 = some [aid])
    (hRL : R aid → RelocAid x aid) : ¬ R aid :=
  fun hr => notRelocVal_ptrtoint (R := RelocAid x) hB (fun _ h => h) hc v hv q aid hq hqa (hRL hr)

/-- **Pointer `icmp a, b` (`a ≠ b`), link at the observed id**, for either operand. -/
theorem notRelocVal_icmp_at (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    {iid : instr_id} {ss : Bool} {cc : icmp} {t : dtyp} {e₁ e₂ : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_ICmp ss cc t e₁ e₂)), md) :: c) (hab : e₁ ≠ e₂)
    {e : exp dtyp} (he : e = e₁ ∨ e = e₂)
    {v : dvalue} (hv : atomVal5 (locals x.st) (globals x.st) (some t) e = some v) {q : ptr}
    {aid : N} (hq : v = DVALUE_Base (DVALUE_Pointer q)) (hqa : q.2 = some [aid])
    (hRL : R aid → RelocAid x aid) : ¬ R aid := fun hr => by
  have h := notRelocVal_icmp (R := RelocAid x) hB (fun _ h => h) hc hab
  rcases he with rfl | rfl
  · exact h.1 v hv q aid hq hqa (hRL hr)
  · exact h.2 v hv q aid hq hqa (hRL hr)

/-- **A pointer byte read by a non-`ptr` `load`, link at the byte's id.** -/
theorem notReloc_loadByte_at (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    {id : raw_id} {t du : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (ht : t ≠ DTYPE_Base DTYPE_Pointer) {b : ptr}
    (hv : EvalTo F (some du) e x.st (DVALUE_Base (DVALUE_Pointer b)))
    {j : Nat} (hj : j < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat)
    {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (b.1.toInt + j)) = some (BYTE_Pointer pp idx, aid'))
    {aid : N} (hpa : pp.2 = some [aid]) (hRL : R aid → RelocAid x aid) : ¬ R aid :=
  fun hr => notReloc_loadByte (R := RelocAid x) hB (fun _ h => h) hc ht hv hj hrd hpa (hRL hr)

/-- **`puts`' first pointer byte after a non-zero prefix, link at the byte's id.** -/
theorem notReloc_putsByte_at (hB : ¬ BadAddrObsAA (RelocAid x) F x)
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
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid'))
    {aid : N} (hpa : pp.2 = some [aid]) (hRL : R aid → RelocAid x aid) : ¬ R aid :=
  fun hr => notReloc_putsByte (R := RelocAid x) hB (fun _ h => h) hc hf hput he hpre hrd hpa (hRL hr)

/-- **A `free` at Vellvm address `0`, link at the freed id.** -/
theorem notReloc_free0_at (hB : ¬ BadAddrObsAA (RelocAid x) F x)
    {t : dtyp} {e : exp dtyp} (hh : GlueF4.headFree x = some (t, e)) {a : ptr}
    (hv : EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer a))) (hz : a.1.toInt = 0) {aid : N}
    (hpa : a.2 = some [aid]) (hRL : R aid → RelocAid x aid) : ¬ R aid :=
  fun hr => notReloc_free0 (R := RelocAid x) hB (fun _ h => h) hh hv hz hpa (hRL hr)

end At

/-! ## The guarded link -/

/-- **The guarded link at a position** (`RelocLogged`, stated here once): an `R` id that is logged
at `x` is `RelocAid` at `x`. Unlike the unguarded
`∀ aid, R aid → RelocAid x aid`, it holds for the run's fixed relocated set at positions before one
of its blocks is allocated. -/
def RelocLogged (R : N → Prop) (x : VPos) : Prop :=
  ∀ aid, R aid → (x.log aid).isSome → RelocAid x aid

/-- The unguarded pointwise link gives the guarded one. -/
theorem relocLogged_of {R : N → Prop} {x : VPos} (h : ∀ aid, R aid → RelocAid x aid) :
    RelocLogged R x :=
  fun aid hr _ => h aid hr

/-- `RelocAid x` is guarded already: a `RelocAid` id is logged. -/
theorem relocAid_logged {x : VPos} {aid : N} (h : RelocAid x aid) : ∃ le, x.log aid = some le :=
  let ⟨le, hl, _⟩ := h; ⟨le, hl⟩

/-! ## Head -/

/-- **`RelocLinkHead` from the guarded link**, given that an observed `R` operand id is logged. -/
theorem relocLinkHead_of_logged {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hRLg : ∀ x, Reach6 p F x → RelocLogged R x)
    (hlog : ∀ x, Reach6 p F x → AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
      ∀ o ∈ headAddrObs x, ∀ v, EvalTo F (some o.1) o.2 x.st v →
      ∀ q aid, v = DVALUE_Base (DVALUE_Pointer q) → q.2 = some [aid] → R aid →
        ∃ le, x.log aid = some le) :
    RelocLinkHead R p F :=
  fun x hx hLC o ho v hv q aid hq hqa hr =>
    let ⟨le, hl⟩ := hlog x hx hLC o ho v hv q aid hq hqa hr
    hRLg x hx aid hr (by rw [hl]; rfl)

/-! ## `NotRelocVal` is `InstrF6Ptr.NotExemptVal` -/

example : NotRelocVal = Equiv.Sim.InstrF6Ptr.NotExemptVal := rfl

end Equiv.Whole.AARelocSink
