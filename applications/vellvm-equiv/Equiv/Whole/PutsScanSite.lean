import Equiv.Whole.PutsScanAA

/-!
# `puts`' scan site, shared

The binder block of `puts`' scanned byte (a reached,
log-closed direct `@puts` call, its string pointer `sp`, a non-zero `i8` prefix of length `k`, the
`i8` load at `k` runs and the byte at `sp + k` has an owner) is spelled out three times, in
`PutsStrF6.PutsScanOk`, `PutsScanAA.RelocLinkPuts` and `PutsScanAA.relocLinkPuts_of_logged`'s
`hlog`. This file names it once, `PutsScanSite p F x sp k`, and restates the three over it:

* `putsScanOk_iff_site : PutsScanOk E p F ↔ ∀ x sp k, PutsScanSite p F x sp k → PutsScanByte E x.st sp k`;
* `relocLinkPuts_iff_site : RelocLinkPuts R p F ↔ ∀ x sp k, PutsScanSite p F x sp k → PutsScanLink R x sp k`;
* `relocLinkPuts_of_logged_site`: `relocLinkPuts_of_logged` with its `hlog` over the site.

The three definitions keep their text, so their consumers (`callPuts6_scan`, `AARelocObsLogged`,
the AA producers) are unchanged; further statements (a `RelocLinkPuts` discharge, the reached
`PutsScanOk` mutation) can be stated over `PutsScanSite` and moved across by the `iff`s.
`PutsScanSite` is a conjunction of the binders in the same order: `Reach6`, `LogClosedAt` (hLC), the
call head with `fv`, the `puts_denotation` lookup and `hf0 : f = @puts`, `sp`, the prefix, `hk` and
`hown`.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.PutsScanSite
open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6FullAA Equiv.Whole.PutsStrF6
open Equiv.Whole.PutsScanAA
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **A reached `@puts` call's string argument `sp`**: the head of `x` is a one-argument call
`call f(e)`, `f` is the global `@puts` and evaluates to `fv`, which `F` binds to `puts`'
denotation, and `e` evaluates to the pointer `sp`. -/
def PutsCallArg (F : FTab) (x : VPos) (sp : ptr) : Prop :=
  ∃ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
      (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
      (md : List (metadata dtyp)) (cc : code dtyp) (fv : dvalue),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc ∧
    EvalTo F none f x.st fv ∧
    lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation ∧
    f = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) ∧
    EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp))

/-- **`puts`' scan site at byte `k`**: `x` is reached and its head's log is closed
(hLC), the head is a direct `@puts` call with string `sp` (`PutsCallArg`), Vellvm's `i8` loads at
`sp + j`, `j < k`, give non-zero bytes, the `i8` load at `sp + k` runs (`hk`), and the byte at
`sp + k` has an owner (`hown`). These are the binders `PutsScanOk`, `RelocLinkPuts` and
`relocLinkPuts_of_logged`'s `hlog` share, in their order. -/
def PutsScanSite (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) (sp : ptr) (k : Nat) : Prop :=
  Reach6 p F x ∧ Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x ∧
  PutsCallArg F x sp ∧
  (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) ∧
  (∃ d, RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat k)) x.st d x.st) ∧
  (∀ mb aid', read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
      some (mb, aid') → aid'.isSome)

/-- **The link at the scanned byte** (`RelocLinkPuts`' conclusion): an id in `R` carried by the
pointer byte at `sp + k` is `RelocAid x`. -/
def PutsScanLink (R : N → Prop) (x : VPos) (sp : ptr) (k : Nat) : Prop :=
  ∀ (pp : ptr) (idx : N) (aid' : Option N),
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid') →
  ∀ a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), R a → RelocAid x a

/-- **The scanned byte's `R` ids are logged** (`relocLinkPuts_of_logged`'s `hlog` conclusion). -/
def PutsScanLogged (R : N → Prop) (x : VPos) (sp : ptr) (k : Nat) : Prop :=
  ∀ (pp : ptr) (idx : N) (aid' : Option N),
    read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid') →
  ∀ a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), R a → ∃ le, x.log a = some le

/-- `PutsScanOk` over the site. -/
theorem putsScanOk_iff_site {E : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab} :
    PutsScanOk E p F ↔ ∀ x sp k, PutsScanSite p F x sp k → PutsScanByte E x.st sp k := by
  constructor
  · rintro h x sp k ⟨hx, hLC, ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, hc, hf, hput, hf0, he⟩,
      hpre, hk, hown⟩
    exact h x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown
  · intro h x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown
    exact h x sp k ⟨hx, hLC, ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, hc, hf, hput, hf0, he⟩,
      hpre, hk, hown⟩

/-- `RelocLinkPuts` over the site. -/
theorem relocLinkPuts_iff_site {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab} :
    RelocLinkPuts R p F ↔ ∀ x sp k, PutsScanSite p F x sp k → PutsScanLink R x sp k := by
  constructor
  · rintro h x sp k ⟨hx, hLC, ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, hc, hf, hput, hf0, he⟩,
      hpre, hk, hown⟩
    exact h x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown
  · intro h x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown
    exact h x sp k ⟨hx, hLC, ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, hc, hf, hput, hf0, he⟩,
      hpre, hk, hown⟩

/-- **`relocLinkPuts_of_logged` over the site**: the guarded link `RelocLogged` at every reached
position, and the scanned byte's `R` ids logged at every scan site, give `RelocLinkPuts`. -/
theorem relocLinkPuts_of_logged_site {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hRLg : ∀ x, Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hlog : ∀ x sp k, PutsScanSite p F x sp k → PutsScanLogged R x sp k) :
    RelocLinkPuts R p F :=
  relocLinkPuts_of_logged hRLg
    fun x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown =>
      hlog x sp k ⟨hx, hLC, ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, hc, hf, hput, hf0, he⟩,
        hpre, hk, hown⟩

/-- **The site-level `putsScanOk_R`**: `NoRelocObs` and the link at every site give `PutsScanOk R`. -/
theorem putsScanOk_R_site {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hNR : NoRelocObs p)
    (hRL : ∀ x sp k, PutsScanSite p F x sp k → PutsScanLink R x sp k) : PutsScanOk R p F :=
  putsScanOk_R hNR (relocLinkPuts_iff_site.2 hRL)

/-- **A site with a scanned `R` byte refutes `PutsScanOk R`**: the site form of the mutation (no
reached instance is given here). -/
theorem not_putsScanOk_of_site {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    {sp : ptr} {k : Nat} (hs : PutsScanSite p F x sp k) {pp : ptr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) = some (BYTE_Pointer pp idx, aid'))
    {a : N} (ha : a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx)) (hr : R a) :
    ¬ PutsScanOk R p F :=
  fun h => putsScanOk_iff_site.1 h x sp k hs pp idx aid' hrd a ha hr

end Equiv.Whole.PutsScanSite
