import Equiv.Whole.AARelocSinkF6
import Equiv.Whole.AARelocWitnessF6More

/-!
# The cascade pair (heap-only `S`)

Vellvm's run of the cascade programs: `%a = alloca [9 x i8]`,
`%m = malloc(8)`, `%b = alloca i8`, then two `ptrtoint`s.

- `cascade_obs_reach_addrObs` (mutation, arm 1 `BadAddrObsHead`): `cascade_obs.ll` reaches
  `%im = ptrtoint ptr %m` (after `%ia = ptrtoint ptr %a`). It reads the `malloc` block's address, so
  the sink fires at every `S` that holds that block.
- `cascade_reach_noAddrObs` (control): `cascade.ll` reaches both of its `ptrtoint`s (`%a`, then
  `%b`). Each reads an `alloca` block, whose allocation id differs from the `malloc` block's. So the
  sink does **not** fire at either position for any `S` that leaves the two `alloca` blocks out, in
  particular for a heap-only `S` such as `{%m's block}`. Vellvm returns `20`, and LLVM2Lean returns
  `20` at the relocation oracle (`36` at the current `oracleOf6`: the cascade). The statement also
  exports the two `alloca` log entries (`aLog`, logged at `declAlign _ [align 1]`), and
  `aLog_align_ne` says their alignment is not `mallocAlign`. So `RelocAid` (`align = mallocAlign`)
  holds of neither alloca block, and `¬ BadAddrObsAA (RelocAid x) F x` at both positions follows from
  the statement through `badAddrObs_of_AA`.

The control is the Lean evidence that a heap-only relocated set (`RelocAid`) admits `cascade.ll`,
while `Mis16Aid` need not (its `alloca` blocks may sit at 8 mod 16). The `alloca` step lemma
`vstep6_alloca1` is generic (`align 1`, no element count). No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocSinkF6Cascade
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8
  p2i aId bId p2i_addrObs)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6More
open Equiv.Whole.RunHypF3Reach (alloca_step alloca_al)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev mId : raw_id := Name (string% "m")
abbrev iaId : raw_id := Name (string% "ia")
abbrev ibId : raw_id := Name (string% "ib")
abbrev imId : raw_id := Name (string% "im")
abbrev al1 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
/-- `[9 x i8]`. -/
abbrev arr9 : dtyp := DTYPE_Array false 9 (DTYPE_Base (DTYPE_I 8))
abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
/-- `%y = alloca t, align 1`. -/
abbrev allocaI (y : raw_id) (t : dtyp) (m : List (metadata dtyp)) : VInstrT :=
  ((IId y, INSTR_Alloca t [al1]), m)

/-- The log entry of an `alloca t, align 1` block at `base`. -/
abbrev aLog (t : dtyp) (base : Z) : LogE :=
  ⟨base, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t [al1]⟩

/-- **An `alloca t, align 1` step** of the F6 machine: the new block gets allocation id `np8 x.st`
and is logged; the other locals and the provenance counter's successor are as stated. -/
theorem vstep6_alloca1 (q : mcfg dtyp) (F : FTab) (x : VPos) (y : raw_id) (t : dtyp)
    (m : List (metadata dtyp)) (c : code dtyp) (hxc : x.top.code = allocaI y t m :: c)
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false) :
    ∃ (s' : FusedS) (base : Z), VStep6 q F x ⟨{ x.top with code := c }, x.callers, s',
        fun a => if a = np8 x.st then some (aLog t base) else x.log a⟩ ∧
      Maps.lookup y (locals s') = some (DVALUE_Base (DVALUE_Pointer (base, some [np8 x.st]))) ∧
      (∀ z, z ≠ y → Maps.lookup z (locals s') = Maps.lookup z (locals x.st)) ∧
      s'.1.state_provenance = np8 x.st := by
  obtain ⟨top, cs, s, log⟩ := x
  have hAl := alloca_al t 1 s.1 hv
  exact ⟨_, _, vstep6_instr top _ c cs s _ log _ hxc rfl
      (alloca_step F y t [al1] m top.va rfl s _ _ hAl)
      ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl,
    Equiv.Sim.RMLaw.lookup_add_eq _ _ _, fun z hz => Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hz), rfl⟩

/-- **An `alloca t, align 1` log entry is not at `malloc`'s alignment**, so `RelocAid` (whose entries
have `align = mallocAlign`) never holds of it. -/
theorem aLog_align_ne (t : dtyp) (base : Z) : (aLog t base).align ≠ GlueF4.mallocAlign := by
  show declAlign t [al1] ≠ 8
  have e : declAlign t [al1] = 1 := rfl
  rw [e]; decide

theorem next_ne (p : N) : Vellvm.Semantics.Interfaces.Provenance.next_provenance p ≠ p := by
  intro h
  have := Equiv.Ops.next_provenance_toNat_gt p
  rw [h] at this; omega

/-- **A `ptrtoint` of a local pointer into an allocation outside `S` is not the sink at `S`**
(`AASinkExamples.p2i_not_addrObs`, over any `S`). -/
theorem p2i_not_addrObs_of {S : N → Prop} (F : FTab) (x : VPos) (d y : raw_id) (m : List (metadata dtyp))
    (c : code dtyp) (hc : x.top.code = p2i d y m :: c) (a : Z) (aid : N)
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hS : ¬ S aid) : ¬ BadAddrObs S F x := by
  have hev : EvalTo F (some ptrT) (EXP_Ident (ID_Local y)) x.st (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hy
  rintro (⟨o, v, c', aid', ho, hv, hp, hS'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh, -⟩ | ⟨_, _, _, _, hh, -⟩)
  · simp only [headAddrObs, hc, List.mem_singleton] at ho
    subst ho
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hv
    subst this
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hS hS'.1
  · simp [headAccess, hc] at hh
  · rw [hc] at hh; cases hh
  · simp [GlueF4.headFree, hc] at hh

theorem hv_arr9 : dtyp_eqb arr9 (DTYPE_Base DTYPE_Void) = false := by decide +kernel
theorem hv_i8 : dtyp_eqb i8 (DTYPE_Base DTYPE_Void) = false := by decide +kernel
theorem mId_ne_aId : mId ≠ aId := by decide +kernel
theorem bId_ne_aId : bId ≠ aId := by decide +kernel
theorem bId_ne_mId : bId ≠ mId := by decide +kernel
theorem iaId_ne_mId : iaId ≠ mId := by decide +kernel
theorem iaId_ne_bId : iaId ≠ bId := by decide +kernel

/-! ## `cascade_obs.ll` (mutation) -/

def cascade_obsDf : definition dtyp (cfg dtyp) := cascade_obsV.m_definitions[0]!
def cascade_obsB0 : block dtyp := (blks (df_instrs cascade_obsDf))[0]!

set_option maxRecDepth 10000 in
theorem cascade_obs_facts : cascade_obsV.m_definitions = [cascade_obsDf] ∧
    RM.find (init (df_instrs cascade_obsDf)) (ocfg_map (blks (df_instrs cascade_obsDf))) = some cascade_obsB0 ∧
    df_args cascade_obsDf = [] ∧
    ∃ m1 m2 m3 m4 m5 c, cascade_obsB0.blk_code = allocaI aId arr9 m1 :: mallocI8 mId m2 ::
      allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i imId mId m5 :: c ∧ metadata_range m2 = none := by
  refine ⟨by unfold cascade_obsDf cascade_obsV; rfl, rfl, by unfold cascade_obsDf cascade_obsV; rfl,
    _, _, _, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_cascade_obs : Equiv.Ops.MemInvInitF4.ModF4 (lower cascade_obsP) cascade_obsM where
  globals := by rw [lower_cascade_obs]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_cascade_obs]; decide +kernel
  nodup := by rw [lower_cascade_obs]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 1 `BadAddrObsHead`, `ptrtoint` of the `malloc` block;
`cascade_obs.ll`): on Vellvm's run, `%im = ptrtoint ptr %m` is reached after the two `alloca`s, the
`malloc(8)` and `%ia = ptrtoint ptr %a`. It reads the address of the `malloc(8)` block, logged at its
Vellvm base, so the sink fires at every `S` that holds that block. -/
theorem cascade_obs_reach_addrObs : ∃ F x aid, Reach6 cascade_obsP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, m1, m2, m3, m4, m5, c, hcode, hm2⟩ := cascade_obs_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry cascade_obsP cascade_obsM cascade_obsDf cascade_obsB0
    modF4_cascade_obs (by rw [lower_cascade_obs]; decide +kernel) (by rw [lower_cascade_obs]; decide +kernel)
    (by rw [lower_cascade_obs]; decide +kernel) (by rw [lower_cascade_obs]; decide +kernel)
    (by rw [lower_cascade_obs, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold cascade_obsDf cascade_obsV; rfl) hargs hfind
  have hxc : x.top.code = allocaI aId arr9 m1 :: mallocI8 mId m2 ::
      allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i imId mId m5 :: c := by rw [hx, hcode]
  -- `%a = alloca [9 x i8]`
  obtain ⟨s1, bA, st1, hA1, -, -⟩ := vstep6_alloca1 (lower cascade_obsP) F x aId arr9 m1 _ hxc hv_arr9
  let c1 := mallocI8 mId m2 :: allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i imId mId m5 :: c
  let x1 : VPos := ⟨{ x.top with code := c1 }, x.callers, s1,
    fun a => if a = np8 x.st then some (aLog arr9 bA) else x.log a⟩
  -- `%m = malloc(8)`
  have st2 := vstep6_malloc8 (lower cascade_obsP) F x1 mId m2 hm2 _ rfl
  let x2 := mallocPos x1 mId (allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i imId mId m5 :: c)
  have hm2l : Maps.lookup mId (locals x2.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) :=
    lookup_malloc8 _ _
  have hlog2 : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  -- `%b = alloca i8`
  obtain ⟨s3, bB, st3, -, hB3, hP3⟩ := vstep6_alloca1 (lower cascade_obsP) F x2 bId i8 m3 _ rfl hv_i8
  let c3 := p2i iaId aId m4 :: p2i imId mId m5 :: c
  let x3 : VPos := ⟨{ x2.top with code := c3 }, x2.callers, s3,
    fun a => if a = np8 x2.st then some (aLog i8 bB) else x2.log a⟩
  have hne : np8 x1.st ≠ np8 x2.st := Ne.symm (np8_malloc8 _ _)
  have hm3 : Maps.lookup mId (locals x3.st) = some (DVALUE_Base (DVALUE_Pointer (nk8 x1.st, some [np8 x1.st]))) := by
    show Maps.lookup mId (locals s3) = _
    rw [hB3 _ (Ne.symm bId_ne_mId)]; exact hm2l
  have hlog3 : x3.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if np8 x1.st = np8 x2.st then _ else _) = _
    simp only [hne, ↓reduceIte]; exact hlog2
  have hR3 : Reach6 cascade_obsP F x3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  -- `%ia = ptrtoint ptr %a`
  have ha3 : ∃ pa, Maps.lookup aId (locals x3.st) = some (DVALUE_Base (DVALUE_Pointer pa)) := by
    refine ⟨(bA, some [np8 x.st]), ?_⟩
    show Maps.lookup aId (locals s3) = _
    rw [hB3 _ (Ne.symm bId_ne_aId)]
    show Maps.lookup aId (locals (malloc8St s1 mId)) = _
    rw [lookup_malloc8_ne _ _ _ mId_ne_aId]; exact hA1
  obtain ⟨pa, hpa⟩ := ha3
  obtain ⟨i, hr⟩ := ptrtoint_local_step F iaId aId m4 x3.top.va x3.st _ hpa
  have st4 := vstep6_instr (q := lower cascade_obsP) x3.top _ (p2i imId mId m5 :: c) x3.callers x3.st _
    x3.log x3.log rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
  refine ⟨F, _, np8 x1.st, Reach6.steps hR3 (.step st4 (.refl _)), ⟨nk8 x1.st, hlog3⟩, fun S hS =>
    p2i_addrObs F _ imId mId m5 c rfl (nk8 x1.st) (np8 x1.st) ?_ hS⟩
  show Maps.lookup mId (Maps.add iaId _ (locals x3.st)) = _
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ iaId_ne_mId]; exact hm3

/-! ## `cascade.ll` (control) -/

def cascadeDf : definition dtyp (cfg dtyp) := cascadeV.m_definitions[0]!
def cascadeB0 : block dtyp := (blks (df_instrs cascadeDf))[0]!

set_option maxRecDepth 10000 in
theorem cascade_facts : cascadeV.m_definitions = [cascadeDf] ∧
    RM.find (init (df_instrs cascadeDf)) (ocfg_map (blks (df_instrs cascadeDf))) = some cascadeB0 ∧
    df_args cascadeDf = [] ∧
    ∃ m1 m2 m3 m4 m5 c, cascadeB0.blk_code = allocaI aId arr9 m1 :: mallocI8 mId m2 ::
      allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i ibId bId m5 :: c ∧ metadata_range m2 = none := by
  refine ⟨by unfold cascadeDf cascadeV; rfl, rfl, by unfold cascadeDf cascadeV; rfl,
    _, _, _, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_cascade : Equiv.Ops.MemInvInitF4.ModF4 (lower cascadeP) cascadeM where
  globals := by rw [lower_cascade]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_cascade]; decide +kernel
  nodup := by rw [lower_cascade]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Control** (heap-only `S`; `cascade.ll`): on Vellvm's run, both `ptrtoint`s are
reached: `%ia = ptrtoint ptr %a` at `xa`, then `%ib = ptrtoint ptr %b` at `xb`. They read the `alloca`
blocks `aidA` and `aidB`, both different from the `malloc(8)` block `aidM` (logged at its Vellvm
base). So at any `S` that leaves `aidA` (resp. `aidB`) out, in particular any heap-only `S` such as
`{aidM}`, the sink does not fire at `xa` (resp. `xb`). The `ptrtoint`s are the only reads of an
address in `cascade.ll`. -/
theorem cascade_reach_noAddrObs : ∃ F xa xb aidA aidB aidM, Reach6 cascadeP F xa ∧ Reach6 cascadeP F xb ∧
    (∃ m c, xa.top.code = p2i iaId aId m :: c) ∧ (∃ m c, xb.top.code = p2i ibId bId m :: c) ∧
    (∃ base, xb.log aidM = some (mLog base)) ∧ aidA ≠ aidM ∧ aidB ≠ aidM ∧
    (∃ base, xa.log aidA = some (aLog arr9 base)) ∧ (∃ base, xb.log aidB = some (aLog i8 base)) ∧
    (∀ S : N → Prop, ¬ S aidA → ¬ BadAddrObs S F xa) ∧ (∀ S : N → Prop, ¬ S aidB → ¬ BadAddrObs S F xb) := by
  obtain ⟨hdf, hfind, hargs, m1, m2, m3, m4, m5, c, hcode, hm2⟩ := cascade_facts
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry cascadeP cascadeM cascadeDf cascadeB0
    modF4_cascade (by rw [lower_cascade]; decide +kernel) (by rw [lower_cascade]; decide +kernel)
    (by rw [lower_cascade]; decide +kernel) (by rw [lower_cascade]; decide +kernel)
    (by rw [lower_cascade, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold cascadeDf cascadeV; rfl) hargs hfind
  have hxc : x.top.code = allocaI aId arr9 m1 :: mallocI8 mId m2 ::
      allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i ibId bId m5 :: c := by rw [hx, hcode]
  -- `%a = alloca [9 x i8]`
  obtain ⟨s1, bA, st1, hA1, -, hP1⟩ := vstep6_alloca1 (lower cascadeP) F x aId arr9 m1 _ hxc hv_arr9
  let c1 := mallocI8 mId m2 :: allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i ibId bId m5 :: c
  let x1 : VPos := ⟨{ x.top with code := c1 }, x.callers, s1,
    fun a => if a = np8 x.st then some (aLog arr9 bA) else x.log a⟩
  -- `%m = malloc(8)`
  have st2 := vstep6_malloc8 (lower cascadeP) F x1 mId m2 hm2 _ rfl
  let x2 := mallocPos x1 mId (allocaI bId i8 m3 :: p2i iaId aId m4 :: p2i ibId bId m5 :: c)
  have hlog2 : x2.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if _ = _ then _ else _) = _
    simp only [↓reduceIte]
  -- `%b = alloca i8`
  obtain ⟨s3, bB, st3, hBB, hB3, -⟩ := vstep6_alloca1 (lower cascadeP) F x2 bId i8 m3 _ rfl hv_i8
  let c3 := p2i iaId aId m4 :: p2i ibId bId m5 :: c
  let x3 : VPos := ⟨{ x2.top with code := c3 }, x2.callers, s3,
    fun a => if a = np8 x2.st then some (aLog i8 bB) else x2.log a⟩
  have hne : np8 x1.st ≠ np8 x2.st := Ne.symm (np8_malloc8 _ _)
  have hlog3 : x3.log (np8 x1.st) = some (mLog (nk8 x1.st)) := by
    show (if np8 x1.st = np8 x2.st then _ else _) = _
    simp only [hne, ↓reduceIte]; exact hlog2
  have hR3 : Reach6 cascadeP F x3 := Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  -- the allocation ids
  have hAM : np8 x.st ≠ np8 x1.st := by
    show np8 x.st ≠ Vellvm.Semantics.Interfaces.Provenance.next_provenance s1.1.state_provenance
    rw [hP1]; exact Ne.symm (next_ne _)
  have ha3 : Maps.lookup aId (locals x3.st) = some (DVALUE_Base (DVALUE_Pointer (bA, some [np8 x.st]))) := by
    show Maps.lookup aId (locals s3) = _
    rw [hB3 _ (Ne.symm bId_ne_aId)]
    show Maps.lookup aId (locals (malloc8St s1 mId)) = _
    rw [lookup_malloc8_ne _ _ _ mId_ne_aId]; exact hA1
  -- `%ia = ptrtoint ptr %a`
  obtain ⟨i, hr⟩ := ptrtoint_local_step F iaId aId m4 x3.top.va x3.st _ ha3
  have st4 := vstep6_instr (q := lower cascadeP) x3.top _ (p2i ibId bId m5 :: c) x3.callers x3.st _
    x3.log x3.log rfl rfl hr rfl ⟨rfl, rfl⟩ rfl
  have hA2 : np8 x.st ≠ np8 x2.st := by
    have e1 : np8 x1.st = Vellvm.Semantics.Interfaces.Provenance.next_provenance (np8 x.st) := by
      show Vellvm.Semantics.Interfaces.Provenance.next_provenance s1.1.state_provenance = _; rw [hP1]
    have e2 : np8 x2.st = Vellvm.Semantics.Interfaces.Provenance.next_provenance (np8 x1.st) := rfl
    have g1 := Equiv.Ops.next_provenance_toNat_gt (np8 x.st)
    have g2 := Equiv.Ops.next_provenance_toNat_gt (np8 x1.st)
    rw [← e1] at g1; rw [← e2] at g2
    intro h; rw [h] at g1; omega
  have hlogA : x3.log (np8 x.st) = some (aLog arr9 bA) := by
    show (if np8 x.st = np8 x2.st then _ else if np8 x.st = np8 x1.st then _ else
      if np8 x.st = np8 x.st then _ else _) = _
    simp only [hA2, hAM, ↓reduceIte]
  have hlogB : x3.log (np8 x2.st) = some (aLog i8 bB) := by
    show (if np8 x2.st = np8 x2.st then _ else _) = _
    simp only [↓reduceIte]
  refine ⟨F, x3, _, np8 x.st, np8 x2.st, np8 x1.st, hR3, Reach6.steps hR3 (.step st4 (.refl _)),
    ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨nk8 x1.st, hlog3⟩, hAM, Ne.symm hne, ⟨bA, hlogA⟩, ⟨bB, hlogB⟩,
    fun S hS => p2i_not_addrObs_of F x3 iaId aId m4 _ rfl _ _ ha3 hS,
    fun S hS => p2i_not_addrObs_of F _ ibId bId m5 c rfl bB _ ?_ hS⟩
  show Maps.lookup bId (Maps.add iaId _ (locals x3.st)) = _
  rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ iaId_ne_bId]; exact hBB

end Equiv.Whole.AARelocSinkF6Cascade
