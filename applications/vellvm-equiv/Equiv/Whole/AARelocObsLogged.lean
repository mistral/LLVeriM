import Equiv.Whole.PutsByteOwnerF6
import Equiv.Whole.LogClosedAt
import Equiv.Whole.ArgvSealedStepF6
import Equiv.Whole.WalkLibTransferF5
import Equiv.Whole.AARelocSinkOpd
import Equiv.Whole.RelF6ReadersAALift
import Equiv.Whole.PutsScanAA

/-!
# The observed id is logged, per head

The `hlog` premises of the `_of_logged` bridges (`relocLinkHead_of_logged`,
`freeLinkHead_of_logged`, `loadLinkHead_of_logged`, `relocLinkPuts_of_logged`) ask that the
allocation id of the pointer a reached head observes is in Vellvm's own log `x.log`. Per head `x`,
this comes from two facts at `x`:

* `AALogClosed.LogClosedAt (lower p) x`, the per-head guard, which class proofs supply from `Mid6`:
  every id carried by an operand local of the head, and by a pointer byte of a logged block, is in
  `GlueF4.logG`, the log overlaid with the globals' genv entries;
* `RNotGlobal (lower p) R x`: no id of `R` is a global's (`GlueF4.globalLogE … = none`), so for ids
  of `R` the overlay `logG` is `x.log` itself.

`RNotGlobal` is a named premise here; its proof at `R := relocR p (F0 p)` follows from relocated ids
being fresh after the entry and globals being allocated before it.

All proofs use the three standard axioms.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim.VInstr

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.AARelocObsLogged

open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.AALogClosed (LogClosedAt)

/-- **No id of `R` is a global's at `x`**: the globals' overlay `GlueF4.globalLogE` has no entry at
an id of `R`. Proved per position at the run's relocated set. -/
def RNotGlobal (q : mcfg dtyp) (R : N → Prop) (x : VPos) : Prop :=
  ∀ aid, R aid → Equiv.Whole.GlueF4.globalLogE q x aid = none

/-- At an id with no global entry, `logG` is the log itself. -/
theorem logged_of_logG {q : mcfg dtyp} {x : VPos} {aid : N}
    (hg : (Equiv.Whole.GlueF4.logG q x aid).isSome = true)
    (hn : Equiv.Whole.GlueF4.globalLogE q x aid = none) : ∃ le, x.log aid = some le := by
  unfold Equiv.Whole.GlueF4.logG at hg
  rw [hn] at hg
  cases h : x.log aid with
  | none => rw [h] at hg; cases hg
  | some le => exact ⟨le, rfl⟩

/-- **An operand local of the head is covered**: under the guard, a local `y` the head instruction
mentions holds only ids in `logG`. -/
theorem local_logG {q : mcfg dtyp} {x : VPos} (hLC : LogClosedAt q x)
    {i : (instr_id × instr dtyp) × List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = i :: c) {y : local_id} (hm : Equiv.Corr.instrMentionsD y i.1.2 = true)
    {v : dvalue} (hly : Maps.lookup y (locals x.st) = some v) {aid : N}
    (ha : aid ∈ Equiv.Whole.RelF3.dvAids v) :
    (Equiv.Whole.GlueF4.logG q x aid).isSome = true := by
  obtain ⟨ex, hxa, hLG, -⟩ := hLC
  refine hLG y v hly ?_ aid ha
  intro hy
  have := hxa y hy i c hcode
  rw [hm] at this
  cases this

/-- **(b) The freed pointer is logged**: at a `free` head of a local `y` holding `(addr, some [aid])`
with `aid ∈ R`, under the guard and `RNotGlobal`, `aid` is in `x.log`. This is the `hlog` of
`freeLinkHead_of_logged` at `x` (its `addr.toInt = 0` binder is not needed). -/
theorem freeObs_logged {q : mcfg dtyp} {R : N → Prop} {x : VPos} (hLC : LogClosedAt q x)
    (hNG : RNotGlobal q R x) {t : dtyp} {y : local_id} {addr : Z} {aid : N}
    (hhf : Equiv.Whole.GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)))
    (hly : Maps.lookup y (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hr : R aid) : ∃ le, x.log aid = some le := by
  refine logged_of_logG ?_ (hNG aid hr)
  unfold Equiv.Whole.GlueF4.headFree at hhf
  split at hhf
  · rename_i id0 dt0 f0 t0 e0 pa0 anns0 obs0 md0 c0 hcode
    split at hhf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hhf
      obtain ⟨rfl, rfl⟩ := hhf
      refine local_logG hLC hcode ?_ hly ?_
      · simp [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD]
      · simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]
    · cases hhf
  · cases hhf

/-- **An operand of a reached head evaluating to a pointer has its id in `logG`** (no `R`, no
`RNotGlobal`): the operand is an F5 atom (`ArgvSealedStepF6.opd_atom_mentions`), so its pointer is
`some []`, a pointer of an operand local (which the head mentions, so it is not the guard's `ex`:
`LocalsInLogG`), or a global's (`globalLogE`). -/
theorem opd_logG {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : LogClosedAt (Equiv.Corr.lower p) x)
    {i : (instr_id × instr dtyp) × List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = i :: c) {o : dtyp × exp dtyp} (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    {sp : Equiv.Bridge.VPtr} {aid : N}
    (he : Equiv.Whole.RunHypF3.EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer sp)))
    (hsa : sp.2 = some [aid]) :
    (Equiv.Whole.GlueF4.logG (Equiv.Corr.lower p) x aid).isSome = true := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  have hat := (Equiv.Whole.ArgvSealedStepF6.opd_atom_mentions hp hx hcode ho).1
  rcases Equiv.Whole.WalkLibTransferF5.atomRun_ptr_origin5 hat
      (Equiv.Whole.RunHypF3Reach.RunsTo.vrun he) with h | ⟨y, v', hm, hl, hpv⟩ | ⟨g, hg, hl⟩
  · rw [hsa] at h; cases h
  · obtain ⟨ex, hxa, hLG, -⟩ := hLC
    have hey : ex ≠ some y := by
      intro hy
      have := Equiv.Whole.ArgvSealedF6.mentionsD_of_instrOpdsD ho (hxa y hy _ c hcode)
      rw [hm] at this; cases this
    exact hLG y v' hl hey aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hsa hpv)
  · have hgn : g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p) := by
      rw [hg] at hat; simpa [Equiv.Corr.atomD5] using hat
    exact Equiv.Whole.RelF4.logG_of_globalLogE (Equiv.Whole.RelF4.globalLogE_of_ptr hgn hl hsa)

/-- **An `R` operand pointer of a reached head is logged**: `opd_logG` with `RNotGlobal`. -/
theorem opdObs_logged {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab} {R : N → Prop}
    {x : VPos} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : LogClosedAt (Equiv.Corr.lower p) x) (hNG : RNotGlobal (Equiv.Corr.lower p) R x)
    {i : (instr_id × instr dtyp) × List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = i :: c) {o : dtyp × exp dtyp} (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    {sp : Equiv.Bridge.VPtr} {aid : N}
    (he : Equiv.Whole.RunHypF3.EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer sp)))
    (hsa : sp.2 = some [aid]) (hr : R aid) : ∃ le, x.log aid = some le :=
  logged_of_logG (opd_logG hp hx hLC hcode ho he hsa) (hNG aid hr)

/-- **(a) The `ptrtoint`/`icmp` operand is logged**: the `hlog` of
`AARelocSink.relocLinkHead_of_logged` at `x` (`headAddrObs` operands are head operands,
`AARelocSink.headAddrObs_sub`). -/
theorem headObs_logged {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab} {R : N → Prop}
    {x : VPos} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : LogClosedAt (Equiv.Corr.lower p) x) (hNG : RNotGlobal (Equiv.Corr.lower p) R x) :
    ∀ o ∈ Equiv.Whole.F6.headAddrObs x, ∀ v,
      Equiv.Whole.RunHypF3.EvalTo F (some o.1) o.2 x.st v →
      ∀ q aid, v = DVALUE_Base (DVALUE_Pointer q) → q.2 = some [aid] → R aid →
        ∃ le, x.log aid = some le := by
  intro o ho v hv q aid hq hqa hr
  subst hq
  cases hc : x.top.code with
  | nil => simp [Equiv.Whole.F6.headAddrObs, hc] at ho
  | cons i c =>
    exact opdObs_logged hp hx hLC hNG hc (Equiv.Whole.AARelocSink.headAddrObs_sub hc ho) hv hqa hr

/-- **(c) A pointer byte a non-`ptr` `load` reads has its id logged**: the load's address operand's
id `aid` is in `logG` (`opd_logG`); the byte read at the window is owned by `aid`, so
`MemInLogG` puts its pointer's id `a` in `logG`, and `RNotGlobal` at `a ∈ R` gives `x.log`. This is
the `hlog` of `ReadersAALift.loadLinkHead_of_logged` at `x` (`t ≠ ptr` and the window bound are not
needed). -/
theorem loadObs_logged {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab} {R : N → Prop}
    {x : VPos} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : LogClosedAt (Equiv.Corr.lower p) x) (hNG : RNotGlobal (Equiv.Corr.lower p) R x)
    {id : raw_id} {t du : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp} {addr : Z} {aid : N}
    (hc : x.top.code = ((IId id, INSTR_Load t (du, e) anns), md) :: cc)
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st
      (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    {z : Z} {pp : Equiv.Bridge.VPtr} {idx : N}
    (hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) z = some (BYTE_Pointer pp idx, some aid))
    {a : N} (hpa : pp.2 = some [a]) (hr : R a) : ∃ le, x.log a = some le := by
  have hA := opd_logG hp hx hLC hc (o := (du, e)) (by simp [Equiv.Corr.instrOpdsD]) hv rfl
  obtain ⟨_, _, _, hMIL⟩ := hLC
  refine logged_of_logG (hMIL z _ aid hrd hA a ?_) (hNG a hr)
  obtain ⟨p1, p2⟩ := pp
  simp only at hpa; subst hpa
  simp [Equiv.Whole.GlueF4.mbAids, Equiv.Bridge.VPtr.aid?]

/-- **(d) A pointer byte `puts` scans has its id logged, given that the byte's owner is in `logG`**
(`hown`): `MemInLogG` and `RNotGlobal`. `hown` is not a consequence of `LogClosedAt`: `MemInLogG`
only covers bytes of `logG` blocks, and the scanned byte `k` is read raw at `sp + k`, so its owner
need not be `sp`'s block. `putsObs_logged_own` discharges `hown` when the byte is `sp`'s block's. -/
theorem putsObs_logged {q : mcfg dtyp} {R : N → Prop} {x : VPos} (hLC : LogClosedAt q x)
    (hNG : RNotGlobal q R x) {z : Z} {pp : Equiv.Bridge.VPtr} {idx : N} {aid' : Option N}
    (hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) z = some (BYTE_Pointer pp idx, aid'))
    (hown : ∃ a0, aid' = some a0 ∧ (Equiv.Whole.GlueF4.logG q x a0).isSome = true)
    {a : N} (ha : a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx)) (hr : R a) :
    ∃ le, x.log a = some le := by
  obtain ⟨a0, rfl, hA⟩ := hown
  obtain ⟨_, _, _, hMIL⟩ := hLC
  exact logged_of_logG (hMIL z _ a0 hrd hA a ha) (hNG a hr)

/-- `putsObs_logged` when the scanned byte belongs to `sp`'s own block (`aid' = some aid` with
`sp.2 = some [aid]`): its owner is in `logG` by `opd_logG` at `puts`' operand. -/
theorem putsObs_logged_own {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {R : N → Prop} {x : VPos} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : LogClosedAt (Equiv.Corr.lower p) x) (hNG : RNotGlobal (Equiv.Corr.lower p) R x)
    {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp} {e : exp dtyp}
    {pa : List param_attr} {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc)
    {sp : Equiv.Bridge.VPtr} {aid : N}
    (he : Equiv.Whole.RunHypF3.EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)))
    (hsa : sp.2 = some [aid]) {z : Z} {pp : Equiv.Bridge.VPtr} {idx : N}
    (hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) z = some (BYTE_Pointer pp idx, some aid))
    {a : N} (ha : a ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx)) (hr : R a) :
    ∃ le, x.log a = some le :=
  putsObs_logged hLC hNG hrd
    ⟨aid, rfl, opd_logG hp hx hLC hc (o := (t, e)) (by simp [Equiv.Corr.instrOpdsD]) he hsa⟩ ha hr

/-! ## The head-local links from the guarded link (`_of_closed`)

Each composes an `_of_logged` bridge (whose `hRLg` is `RelocLogged` at every reached position,
`RelocMappedRun.relocLogged_reach6`) with the per-head lemma above. `RNotGlobal` is asked at every
reached position (`RelocTestAA.relocR_notGlobal_F0`). -/

/-- **`RelocLinkHead` from the guarded link** (`headObs_logged`).
`relocLinkHead_of_logged`'s `hlog` takes the guard. -/
theorem relocLinkHead_of_closed {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {R : N → Prop} (hp : Equiv.Fragment.InF6 p)
    (hRLg : ∀ x, Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hNG : ∀ x, Equiv.Whole.F6.Reach6 p F x → RNotGlobal (Equiv.Corr.lower p) R x) :
    Equiv.Whole.AARelocSink.RelocLinkHead R p F :=
  Equiv.Whole.AARelocSink.relocLinkHead_of_logged hRLg
    fun x hx hLC => headObs_logged hp hx hLC (hNG x hx)

/-- **`FreeLinkHead` from the guarded link** (`freeObs_logged`). -/
theorem freeLinkHead_of_closed {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {R : N → Prop}
    (hRLg : ∀ x, Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hNG : ∀ x, Equiv.Whole.F6.Reach6 p F x → RNotGlobal (Equiv.Corr.lower p) R x) :
    Equiv.Whole.RelF6.ReadersAALift.FreeLinkHead R p F :=
  Equiv.Whole.RelF6.ReadersAALift.freeLinkHead_of_logged hRLg
    fun x _ _ _ _ hx hLC hh hly _ hr => freeObs_logged hLC (hNG x hx) hh hly hr

/-- **`LoadLinkHead` from the guarded link** (`loadObs_logged`). -/
theorem loadLinkHead_of_closed {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {R : N → Prop} (hp : Equiv.Fragment.InF6 p)
    (hRLg : ∀ x, Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hNG : ∀ x, Equiv.Whole.F6.Reach6 p F x → RNotGlobal (Equiv.Corr.lower p) R x) :
    Equiv.Whole.RelF6.ReadersAALift.LoadLinkHead R p F :=
  Equiv.Whole.RelF6.ReadersAALift.loadLinkHead_of_logged hRLg
    fun x _ _ _ _ _ _ _ _ _ hx hLC hc _ hv _ _ _ _ hrd _ hpa hr =>
      loadObs_logged hp hx hLC (hNG x hx) hc hv hrd hpa hr

/-- **`puts`' argument has one provenance**: at a reached direct call `call @puts(e)` (`hf0`, the
binder in `PutsScanOk`/`RelocLinkPuts`) that `F` binds to `puts`' denotation, the pointer argument is
`(a, some [aid])`. A lemma at `InF6` (`PutsArgSingleF6.putsArgSingle`): `libArgsOkD` makes the
argument a global `@g` (`RelF4.puts_arg_global`) and `GenvPin` gives `@g` the value
`vptr (a, some [aid])`. -/
def PutsArgSingle (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ x : VPos, Equiv.Whole.F6.Reach6 p F x → LogClosedAt (Equiv.Corr.lower p) x →
  ∀ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
    (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
    (md : List (metadata dtyp)) (cc : code dtyp),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc →
  ∀ fv : dvalue, Equiv.Whole.RunHypF3.EvalTo F none f x.st fv →
    Vellvm.Semantics.Denotation.lookup_defn fv F =
      some Vellvm.Semantics.Libraries.puts_denotation →
    f = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) →
  ∀ sp : Equiv.Bridge.VPtr,
    Equiv.Whole.RunHypF3.EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) →
    ∃ aid, sp.2 = some [aid]

/-- **The byte `puts` scans has a logged owner**: at a reached `puts` head under the guard, the
pointer byte at `sp + k` past a non-zero prefix, whose `i8` load runs (`hk`) and whose owner is not the
wildcard (`hown`), belongs to an allocation in `logG`. A lemma (`putsByteOwned_of_single`) from
`PutsArgSingle`. -/
def PutsByteOwned (p : Equiv.Fragment.Prog) (F : Equiv.Whole.RunHypF3.FTab) : Prop :=
  ∀ x : VPos, Equiv.Whole.F6.Reach6 p F x → LogClosedAt (Equiv.Corr.lower p) x →
  ∀ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
    (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
    (md : List (metadata dtyp)) (cc : code dtyp),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc →
  ∀ fv : dvalue, Equiv.Whole.RunHypF3.EvalTo F none f x.st fv →
    Vellvm.Semantics.Denotation.lookup_defn fv F =
      some Vellvm.Semantics.Libraries.puts_denotation →
    f = EXP_Ident (ID_Global (Equiv.FragX.nm "puts")) →
  ∀ sp : Equiv.Bridge.VPtr,
    Equiv.Whole.RunHypF3.EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)) →
  ∀ k : Nat, (∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 b)) x.st ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
  (∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat k)) x.st d
    x.st) →
  (∀ mb aid', read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
    some (mb, aid') → aid'.isSome) →
  ∀ (pp : Equiv.Bridge.VPtr) (idx : N) (aid' : Option N),
    read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
      some (BYTE_Pointer pp idx, aid') →
    ∃ a0, aid' = some a0 ∧ (Equiv.Whole.GlueF4.logG (Equiv.Corr.lower p) x a0).isSome = true

/-- **The byte `puts` scans has a logged owner, when the argument has one provenance**
(`PutsByteOwned`'s body at `sp.2 = some [aid]`): the `i8` load at `sp + k` runs (`hk`), so the byte's
owner is `none` or `some aid` (`PutsByteOwnerF6.strByteLoad_owner`); `hown` excludes
`none`; and `aid` is in `logG` (`opd_logG` at `puts`' operand). -/
theorem putsByte_owned_single {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {x : VPos} (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hLC : LogClosedAt (Equiv.Corr.lower p) x)
    {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp} {e : exp dtyp}
    {pa : List param_attr} {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc)
    {sp : Equiv.Bridge.VPtr} {aid : N}
    (he : Equiv.Whole.RunHypF3.EvalTo F (some t) e x.st (DVALUE_Base (DVALUE_Pointer sp)))
    (hsa : sp.2 = some [aid]) {k : Nat}
    (hk : ∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad sp (Z.of_nat k)) x.st d
      x.st)
    (hown : ∀ mb aid', read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1)
      (Z.ofInt (sp.1.toInt + k)) = some (mb, aid') → aid'.isSome)
    {mb : Vellvm.Semantics.MemoryBytes.memory_byte} {aid' : Option N}
    (hrd : read_byte_raw_mem (Equiv.Whole.F6.vmem x.st.1) (Z.ofInt (sp.1.toInt + k)) =
      some (mb, aid')) :
    ∃ a0, aid' = some a0 ∧ (Equiv.Whole.GlueF4.logG (Equiv.Corr.lower p) x a0).isSome = true := by
  have hA := opd_logG hp hx hLC hc (o := (t, e)) (by simp [Equiv.Corr.instrOpdsD]) he hsa
  obtain ⟨d, hrun⟩ := hk
  obtain ⟨a, pr⟩ := sp
  simp only at hsa; subst hsa
  rcases (Equiv.Whole.PutsByteOwnerF6.strByteLoad_owner hrun).2 mb aid' hrd with rfl | rfl
  · simpa using hown _ _ hrd
  · exact ⟨aid, rfl, hA⟩

/-- **`PutsByteOwned` is a lemma** from `PutsArgSingle` (`putsByte_owned_single`). -/
theorem putsByteOwned_of_single {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    (hp : Equiv.Fragment.InF6 p) (hsg : PutsArgSingle p F) : PutsByteOwned p F :=
  fun x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he _k _hpre hk hown _pp _idx _aid' hrd =>
    let ⟨_aid, hsa⟩ := hsg x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he
    putsByte_owned_single hp hx hLC hc he hsa hk hown hrd

/-- **`RelocLinkPuts` from the guarded link** (`putsObs_logged`, with `PutsByteOwned` as the lemma
`putsByteOwned_of_single`). -/
theorem relocLinkPuts_of_closed {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {R : N → Prop}
    (hRLg : ∀ x, Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.AARelocSink.RelocLogged R x)
    (hNG : ∀ x, Equiv.Whole.F6.Reach6 p F x → RNotGlobal (Equiv.Corr.lower p) R x)
    (hp : Equiv.Fragment.InF6 p) (hsg : PutsArgSingle p F) :
    Equiv.Whole.PutsScanAA.RelocLinkPuts R p F :=
  Equiv.Whole.PutsScanAA.relocLinkPuts_of_logged hRLg
    fun x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k hpre hk hown' pp idx aid' hrd _a ha hr =>
      putsObs_logged hLC (hNG x hx) hrd
        (putsByteOwned_of_single hp hsg x hx hLC iid dt f t e pa anns obs md cc hc fv hf hput hf0 sp he k
          hpre hk hown' pp idx aid' hrd)
          ha hr

end Equiv.Whole.AARelocObsLogged
