import Equiv.Whole.GlueF6AALeaves
import Equiv.Whole.AAWitnessRetNoObs
import Equiv.Whole.AALinksF0Free
import Equiv.Whole.LogClosedAtF0
import Equiv.Whole.AAWitnessRetTplReach
import Equiv.Whole.AAWitnessRetTplKB

/-!
# `AALeaves` on `witness_ret.ll`

Rule 6 for `GlueF6AALeaves.equiv_F6F_aa_of_leaves` on a program that **relocates**: unlike
`ret1.ll` (`ra_ret1_empty`), `witness_ret.ll` runs two `malloc(8)`s, and the two `free`s at the
end are reached.

```
%p = malloc(8); %q = malloc(8); store i32 40, %p; store i32 2, %q;
%a = load %p; %b = load %q; %s = add %a, %b; free(%q); free(%p); ret i32 %s
```

* `putsArgSingle_witness_ret`: `AALeaves`' one field, `PutsArgSingle`, on `witness_ret.ll`. Its
  only call heads are `@malloc` and `@free`, which are unbound globals at every reached position
  (`AAWitnessRetNoObs.wr_unbound`). So no call head evaluates its callee, and no `puts` is reached.
  Every other head is not a one-argument call.
* `aaLeaves_witness_ret`: `AALeaves witness_retP`, with no premise.
* `equiv_F6F_aa_witness_ret`: **the headline, with no premise**: `equiv_F6F_aa_stmt`'s conclusion on
  `witness_ret.ll`. `RunHypF6AA witness_retP` is `AAWitnessRetTplKB.witness_ret_aa.2`, from its two
  halves (`AAWitnessRetRunHyp.witness_ret_aa_of`): (1) `AAWitnessRetTplKB.runHypF6X_witness_ret`
  and (2) `AAWitnessRetTplReach.noAddrObs_witness_ret`.
* `equiv_F6F_aa_witness_ret_of`: the same conclusion with (1) `h1 : RunHypF6XWitnessRetStmt` as a
  premise, kept by name; the headline is this form at `runHypF6X_witness_ret`.
* `hZR_F0_witness_ret`: the hZR producer `AALinksF0Free.hZR_F0_bad` on `witness_ret.ll`.
  The `free` heads are reached here (`free(%q)`, `free(%p)`, block indices 7 and 8), but `hZR`
  still holds **vacuously** there: `FreeZeroOk`/`FreeLinkHead` only fire at address 0, and Vellvm
  never allocates at 0 (`next_key_with_alignment`, `VMainF1.next_key_pos`), so both freed pointers
  are non-zero. It is not a non-vacuous exercise of the free link. That instance is
  `AALinksF0FreeReached` on `zw_gep_malloc.ll`. No premise.
* `ra_witness_ret_nonempty`: the relocated set `RA witness_retP = relocR witness_retP (F0 witness_retP)`
  is non-empty, with no premise: one of the two leading `malloc(8)` heads at the chosen entry's table
  has its next address at `8 mod 16`. So the instance exercises the relocation half of the leaves,
  unlike `ret1.ll`'s.

The non-instance on `heap_gap.ll` is `GlueF6BxAA.not_runHypF6AA_heap_gap`: the headline's
`RunHypF6AA` premise fails there, and `AALeaves heap_gapP` (= `PutsArgSingle`) is not refuted.
No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.GlueF6AALeavesWitRet
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## `PutsArgSingle`: no one-argument call head evaluates its callee -/

/-- "A one-argument call head of `x` whose callee evaluates" (the part of `PutsArgSingle`'s
premises that fails on `witness_ret.ll`). -/
def CallEval (F : FTab) (x : VPos) : Prop :=
  ∃ (iid : instr_id) (dt : dtyp) (f : exp dtyp) (t : dtyp) (e : exp dtyp)
    (pa : List param_attr) (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp))
    (md : List (metadata dtyp)) (cc : code dtyp) (fv : dvalue),
    x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc ∧
    EvalTo F none f x.st fv

section Heads
variable {F : FTab} {x : VPos}

theorem noCall_nil (hc : x.top.code = []) : ¬ CallEval F x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩; rw [hc] at h; cases h

theorem noCall_store {n : int_ast} {v : exp dtyp} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = storeI n v y m :: c) : ¬ CallEval F x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩; rw [hc] at h; cases h

theorem noCall_load {d y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = loadI d y m :: c) : ¬ CallEval F x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩; rw [hc] at h; cases h

theorem noCall_add {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = addI m :: c) : ¬ CallEval F x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩; rw [hc] at h; cases h

theorem noCall_malloc {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 y m :: c)
    (hU : Maps.lookup (Name (string% "malloc")) (globals x.st) = none) : ¬ CallEval F x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, hf⟩; rw [hc] at h; cases h
  exact RunHypTplF6AA.not_evalTo_global hU hf

theorem noCall_free {n : int_ast} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = freeI n y m :: c)
    (hU : Maps.lookup (Name (string% "free")) (globals x.st) = none) : ¬ CallEval F x := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, hf⟩; rw [hc] at h; cases h
  exact RunHypTplF6AA.not_evalTo_global hU hf

end Heads

set_option maxRecDepth 100000 in
/-- **No reached position of `witness_ret.ll` has a one-argument call head whose callee
evaluates**, at every table `F`: the callees are `@malloc`/`@free` (unbound), and the other heads
are not calls. -/
theorem noCallEval_witness_ret (F : FTab) (x : VPos) (hR : Reach6 witness_retP F x) :
    ¬ CallEval F x := by
  obtain ⟨k, hk⟩ := reach_wr_suffix F x hR
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hk
  have hUm := wr_unbound hR (Name (string% "malloc")) (by decide +kernel)
  have hUf := wr_unbound hR (Name (string% "free")) (by decide +kernel)
  match k, hk with
  | 0, hk => exact noCall_malloc hk hUm
  | 1, hk => exact noCall_malloc hk hUm
  | 2, hk => exact noCall_store hk
  | 3, hk => exact noCall_store hk
  | 4, hk => exact noCall_load hk
  | 5, hk => exact noCall_load hk
  | 6, hk => exact noCall_add hk
  | 7, hk => exact noCall_free hk hUf
  | 8, hk => exact noCall_free hk hUf
  | k + 9, hk => exact noCall_nil (by rw [hk]; simp)

/-- **`AALeaves`' field on `witness_ret.ll`**: `PutsArgSingle` holds vacuously, since no reached
call head evaluates its callee (`noCallEval_witness_ret`). -/
theorem putsArgSingle_witness_ret :
    Equiv.Whole.AARelocObsLogged.PutsArgSingle witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP) := by
  intro x hR _ iid dt f t e pa anns obs md cc hc fv hf
  exact absurd ⟨iid, dt, f, t, e, pa, anns, obs, md, cc, fv, hc, hf⟩ (noCallEval_witness_ret _ x hR)

/-- **Instance (rule 6)**: `witness_ret.ll`'s leaves, with no premise. -/
theorem aaLeaves_witness_ret : Equiv.Whole.GlueF6AALeaves.AALeaves witness_retP :=
  ⟨putsArgSingle_witness_ret⟩

/-! ## The headline on `witness_ret.ll` -/

theorem fileOk_witness_ret : FileOk "witness_ret.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_witness_ret : Equiv.Whole.GlueF3.ArgcFileOk witness_retM "witness_ret.ll" :=
  Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 0) (fn := witness_retM.funcs[0]) _ (by decide +kernel)
    (by rfl) (by rfl)

/-- **Instance (rule 6), end to end on a relocating program**: `equiv_F6F_aa_stmt`'s conclusion on
`witness_ret.ll` at `oracleOf6AA`, through `equiv_F6F_aa_of_leaves` with `aaLeaves_witness_ret`.
The premise `h1` is half (1) of `RunHypF6AA witness_retP` (`AAWitnessRetRunHyp.witness_ret_aa_of`).
Half (2) is `AAWitnessRetTplReach.noAddrObs_witness_ret`. -/
theorem equiv_F6F_aa_witness_ret_of (h1 : AAWitnessRetRunHyp.RunHypF6XWitnessRetStmt)
    (ι : Equiv.Bridge.PtrMap) :
    ∃ f args, startL witness_retM "witness_ret.ll" = some (f, args) ∧
      ∃ oV, ObsV (runV witness_retP) oV ∧
        Agree (RetRel ι) oV (ObsL (runL witness_retM f args
          (Equiv.Whole.F6OracleAA.oracleOf6AA witness_retP witness_retM "witness_ret.ll"))) :=
  Equiv.Whole.GlueF6AALeaves.equiv_F6F_aa_of_leaves witness_retP inF6_witness_ret
    (AAWitnessRetRunHyp.witness_ret_aa_of h1 AAWitnessRetTplReach.noAddrObs_witness_ret).2
    aaLeaves_witness_ret ι witness_retM
    "witness_ret.ll" corrP_witness_ret fileOk_witness_ret argcFileOk_witness_ret

/-- **Instance (rule 6), end to end on a relocating program, with no premise**:
`equiv_F6F_aa_witness_ret_of` at (1) `AAWitnessRetTplKB.runHypF6X_witness_ret`. -/
theorem equiv_F6F_aa_witness_ret (ι : Equiv.Bridge.PtrMap) :
    ∃ f args, startL witness_retM "witness_ret.ll" = some (f, args) ∧
      ∃ oV, ObsV (runV witness_retP) oV ∧
        Agree (RetRel ι) oV (ObsL (runL witness_retM f args
          (Equiv.Whole.F6OracleAA.oracleOf6AA witness_retP witness_retM "witness_ret.ll"))) :=
  equiv_F6F_aa_witness_ret_of AAWitnessRetTplKB.runHypF6X_witness_ret ι

/-- **`hZR` on `witness_ret.ll`**: the hZR producer `AALinksF0Free.hZR_F0_bad`. Its `free(%q)` and
`free(%p)` (block indices 7 and 8) are reached, but `hZR` holds there **vacuously**:
`FreeZeroOk`/`FreeLinkHead` only fire at address 0, and Vellvm never allocates at 0
(`VMainF1.next_key_pos`). The non-vacuous reached instance of the free link is
`AALinksF0FreeReached` (`zw_gep_malloc.ll`). No premise: `RunHypF6AA witness_retP` is
`AAWitnessRetTplKB.witness_ret_aa.2`. -/
theorem hZR_F0_witness_ret :
    Equiv.Whole.FreeSiteF6.FreeZeroOk witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP)
      (Equiv.Whole.RelocTestAA.relocR witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP))
      (Equiv.Whole.AAStmtProvisional.Bad6AA (lower witness_retP) (Equiv.Whole.F6EntryF0.F0 witness_retP)) :=
  Equiv.Whole.AALinksF0Free.hZR_F0_bad inF6_witness_ret AAWitnessRetTplKB.witness_ret_aa.2

/-! ## Non-vacuity: `witness_ret.ll` relocates at `F0` -/

/-- `witness_ret.ll`'s run has an entry. -/
theorem witness_ret_entry : ∃ e, Entry6 witness_retP e := by
  obtain ⟨hdf, hfind, hargs, -⟩ := witness_ret_facts
  have hgl : (lower witness_retP).m_globals = [] := by rw [lower_witness_ret]; rfl
  obtain ⟨F, x, hR, -⟩ := LogClosedAtExamples.reach6_main0_entry_abE witness_retP witness_retM
    witness_retDf witness_retB0 modF4_witness_ret (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) (by rw [hgl]; decide) (by rw [hgl]; decide)
    (by rw [lower_witness_ret, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl) hargs hfind
  obtain ⟨e, he, -⟩ := RelocTestAA.FreshExamples.entry_of_reach6' hR
  exact ⟨e, he⟩

set_option maxRecDepth 100000 in
/-- **`RA witness_retP` is non-empty** (no premise): at the chosen entry `e` (table `F0`), the
first `malloc(8)` head is relocated if its next address is `8 mod 16`; otherwise the second one is,
eight bytes later. -/
theorem ra_witness_ret_nonempty :
    ∃ aid, Equiv.Whole.RelocTestAA.relocR witness_retP (Equiv.Whole.F6EntryF0.F0 witness_retP) aid := by
  obtain ⟨he, hF⟩ := Equiv.Whole.F6EntryF0.F0_spec witness_ret_entry
  generalize Classical.choose witness_ret_entry = e at he hF
  rw [← hF]
  obtain ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := witness_ret_facts
  have hgl : (lower witness_retP).m_globals = [] := by rw [lower_witness_ret]; rfl
  obtain ⟨hx, -, -, -⟩ := LogClosedAtExamples.entry_abE_at witness_retP witness_retM witness_retDf
    witness_retB0 modF4_witness_ret (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) (by rw [hgl]; decide) (by rw [hgl]; decide)
    (F6.nodup_of_inF6 inF6_witness_ret)
    (by rw [lower_witness_ret, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl) hargs hfind he
  have hxc : e.2.2.2.2.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have hR0 := LogClosedAtExamples.reach6_of_entry he
  have hd : (8:Int) ∣ (nk8 e.2.2.2.2.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  by_cases h16 : (16 : Int) ∣ (nk8 e.2.2.2.2.st).toInt
  · have h8 := nk8_after e.2.2.2.2.st pId
    let x1 := AASinkExamples.mallocPos e.2.2.2.2 pId (mallocI8 qId m2 :: c)
    have hR1 : Reach6 witness_retP e.1 x1 :=
      Reach6.steps hR0 (.step (AASinkExamples.vstep6_malloc8 (lower witness_retP) e.1 e.2.2.2.2 pId m1
        hm1 _ hxc) (.refl _))
    refine ⟨_, x1, hR1, RelocTestAA.Examples.headMalloc_mallocI8 (mi := m2) rfl, rfl, ?_⟩
    show (nk8 (malloc8St e.2.2.2.2.st pId)).toInt % 16 = 8
    rw [h8]; omega
  · refine ⟨_, e.2.2.2.2, hR0, RelocTestAA.Examples.headMalloc_mallocI8 hxc, rfl, ?_⟩
    show (nk8 e.2.2.2.2.st).toInt % 16 = 8
    omega

end Equiv.Whole.GlueF6AALeavesWitRet
