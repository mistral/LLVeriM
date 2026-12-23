import Equiv.Whole.F6Full
import Equiv.Whole.F6Mutations
import Equiv.Whole.GlobalAlignF4
import Equiv.Differences.D0041E3
import Equiv.Differences.D0050D0053E3
import Equiv.Whole.E3Examples
import Equiv.Whole.GlueF6FullStoreWrap
import Equiv.Whole.GlueF6FullRet1

/-!
# The premises of `F6Full.equiv_F6F_stmt` are load-bearing

Rule 6 for the frozen headline statement `F6Full.equiv_F6F_stmt`.
For a premise, a **witness** is a pair `(p, m, file)` on which that premise fails and the
statement's conclusion `ConclF6F ι p m file` fails too, for every `ι`. A witness where the other
premises are proved shows that the theorem cannot drop that premise. The conclusion is refuted
through `E3` (some oracle, `Whole.Defs.E3`): `ConclF6F` (at `oracleOf6`) gives `E3`
(`E3_of_concl`), so a `¬ E3` theorem refutes it at every oracle, `oracleOf6` included.

* **`InF6`** (`inF6_witness`): D-0041, `differences/D-0041.ll` (a `load` through a function's
  address, DIFFERENCES D-0041; excluded by F6's `instrOk`). Vellvm returns `i32 0`, LLVM2Lean's run
  is UB at every oracle (`D0041E3.not_E3`). `CorrP`, `FileOk` and `ArgcFileOk` hold;
  `RunHypF6` is not established on it.
* **`CorrP`** (`corrP_witness`): Vellvm's `ret1.ll` (`i32 1`) against LLVM2Lean's `ret.ll`
  (`i32 42` at every oracle; `E3Examples.not_E3_ret1_retM`). **Every other premise is proved**:
  `InF6`, `FileOk`, `ArgcFileOk` and `RunHypF6` (`GlueF6FullRet1.runHypF6_ret1`).
* **`RunHypF6`, clause `RunHypF4At` (`Bad`/`BadAlign` over `logG`)** (`runHyp_witness`): D-0053,
  `differences/D-0053.ll` (`load i8, ptr @g, align 8` with `@g` declared align 1). Vellvm's run is
  UB (alignment), LLVM2Lean's is not at any oracle (`D0053AllOracle.not_E3`). Here **every other
  premise is proved** (`InF6`, `CorrP`, `FileOk`, `ArgcFileOk`), and `RunHypF6` fails at `@main`'s
  entry (`not_runHypF6_d53`, the `Reach6` lift of `GlobalAlignF4.not_alignedOn4_d53`).
* **`RunHypF6`, clause 2 `StoreInRange`** (`storeInRange_witness`): `sir_store_wrap.ll`
  (D-0045-b without `memcpy`: a pointer wrapped past `2^64` by two
  `getelementptr`s, stored to memory). Vellvm's run is UB, LLVM2Lean's is not at any oracle
  (`GlueF6FullSW.not_E3`). **Every other premise is proved** (`InF6`, `CorrP`, `FileOk`,
  `ArgcFileOk`), and `StoreInRange` fails (`F6Mutations.not_storeInRange_sir_store_wrap`).
-/

namespace Equiv.Whole.GlueF6FullExamples

open Equiv Equiv.Corr Equiv.Whole
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full
open Equiv.Bridge (PtrMap)

/-! ## The conclusion -/

/-- **The conclusion of `equiv_F6F_stmt`** at `(ι, p, m, file)`, as stated there: `m` has a start,
and Vellvm's observation of `p` agrees with LLVM2Lean's run under the witness oracle `oracleOf6`. -/
def ConclF6F (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6 p m file)))

/-- `equiv_F6F_stmt` is, literally, its premises → `ConclF6F`. -/
theorem equiv_F6F_stmt_iff : equiv_F6F_stmt ↔
    ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
      Equiv.Fragment.InF6 p → CorrP p m → FileOk file →
      GlueF3.ArgcFileOk m file → RunHypF6 p → ConclF6F ι p m file :=
  Iff.rfl

/-- The conclusion at `oracleOf6` gives `E3` (some oracle). -/
theorem E3_of_concl {ι p m file} (h : ConclF6F ι p m file) : E3 ι p m file :=
  let ⟨f, a, hs, oV, hV, hA⟩ := h
  ⟨f, a, hs, oV, hV, _, hA⟩

/-- So a `¬ E3` theorem refutes the conclusion. -/
theorem not_concl_of_not_E3 {ι p m file} (h : ¬ E3 ι p m file) : ¬ ConclF6F ι p m file :=
  fun hc => h (E3_of_concl hc)

/-! ## `InF6`: D-0041 (a `load` through a function's address) -/

section InF6W
open Equiv.Differences.D0041E3

theorem not_inF6_d41 : ¬ Equiv.Fragment.InF6 d41P := by decide +kernel

theorem corrP_d41 : CorrP d41P Equiv.Differences.D0041.prog :=
  ⟨lower_d41 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_d41 : FileOk "D-0041.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_d41 : GlueF3.ArgcFileOk Equiv.Differences.D0041.prog "D-0041.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 1) (fn := Equiv.Differences.D0041.prog.funcs[1]) _
    (by decide +kernel) (by rfl) (by rfl)

/-- **Witness for `InF6`**: D-0041 is outside F6, in correspondence, with a valid file name and a
plain `@main`, and the conclusion fails (no oracle makes LLVM2Lean's run agree with Vellvm's
`ret 0`). -/
theorem inF6_witness (ι : PtrMap) :
    ¬ Equiv.Fragment.InF6 d41P ∧ CorrP d41P Equiv.Differences.D0041.prog ∧ FileOk "D-0041.ll" ∧
      GlueF3.ArgcFileOk Equiv.Differences.D0041.prog "D-0041.ll" ∧
      ¬ ConclF6F ι d41P Equiv.Differences.D0041.prog "D-0041.ll" :=
  ⟨not_inF6_d41, corrP_d41, fileOk_d41, argcFileOk_d41, not_concl_of_not_E3 (not_E3 ι)⟩

end InF6W

/-! ## `CorrP`: Vellvm's `ret1.ll` against LLVM2Lean's `ret.ll` -/

section CorrPW
open Equiv.Whole.ExamplesRunF1 (ret1P lower_ret1)
open Equiv.Whole.ExamplesRun (retM)

theorem inF6_ret1 : Equiv.Fragment.InF6 ret1P := by decide +kernel

/-- The entry blocks differ (`ret i32 1` against `ret i32 42`), so `Corr` fails. -/
theorem not_corrP_ret1_retM : ¬ CorrP ret1P retM :=
  fun h => absurd (Corr.entryCode h.1) (by rw [lower_ret1]; decide +kernel)

theorem fileOk_ret : FileOk "ret.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_ret : GlueF3.ArgcFileOk retM "ret.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := retM.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

/-- **Witness for `CorrP`**: an F6 program against a module that does not correspond to it, with a
valid file name and a plain `@main`; the conclusion fails (`i32 1` against `i32 42` at every
oracle). -/
theorem corrP_witness (ι : PtrMap) :
    Equiv.Fragment.InF6 ret1P ∧ ¬ CorrP ret1P retM ∧ FileOk "ret.ll" ∧
      GlueF3.ArgcFileOk retM "ret.ll" ∧ ¬ ConclF6F ι ret1P retM "ret.ll" :=
  ⟨inF6_ret1, not_corrP_ret1_retM, fileOk_ret, argcFileOk_ret,
    not_concl_of_not_E3 (E3Examples.not_E3_ret1_retM ι)⟩

/-- **The full witness for `CorrP`** (`corrP_witness` with `RunHypF6`): every premise of
`equiv_F6F_stmt` but `CorrP` is proved, `RunHypF6 ret1P` through the template
(`GlueF6FullRet1.runHypF6_ret1`), and the conclusion fails. -/
theorem corrP_witness_full (ι : PtrMap) :
    Equiv.Fragment.InF6 ret1P ∧ ¬ CorrP ret1P retM ∧ FileOk "ret.ll" ∧
      GlueF3.ArgcFileOk retM "ret.ll" ∧ RunHypF6 ret1P ∧ ¬ ConclF6F ι ret1P retM "ret.ll" :=
  ⟨inF6_ret1, not_corrP_ret1_retM, fileOk_ret, argcFileOk_ret, GlueF6FullRet1.runHypF6_ret1,
    not_concl_of_not_E3 (E3Examples.not_E3_ret1_retM ι)⟩

end CorrPW

/-! ## `RunHypF6`, clause `RunHypF4At` (`BadAlign` over `logG`): D-0053 -/

section RunHypW
open Equiv.Whole.GlobalAlignF4

theorem inF6_d53 : Equiv.Fragment.InF6 d53P := by decide +kernel

theorem corrP_d53 : CorrP d53P d53M :=
  ⟨lower_d53 ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

theorem fileOk_d53 : FileOk "D-0053.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_d53 : GlueF3.ArgcFileOk d53M "D-0053.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := d53M.funcs[0]) _ (by decide +kernel) (by rfl) (by rfl)

set_option maxRecDepth 100000 in
/-- `D-0053.ll`'s entry as a `Reach6` position (`GlobalAlignF4.entry_d53` over `Reach6`): the head
is `%v = load i8, ptr @g, align 8`, globals pinned, empty log. -/
theorem entry6_d53 : ∃ F x md c, Reach6 d53P F x ∧ x.top.code = (ld8, md) :: c ∧
    GlueF4.GenvPin (lower d53P) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨md, c, hc⟩ := d53_head
  obtain ⟨F, x, hR, hx, hG, hl, -⟩ := F6Mutations.reach6_main0_entry d53P d53M
    d53V.m_definitions[0]! (blks (df_instrs d53V.m_definitions[0]!))[0]! modF4_d53
    (by rw [lower_d53]; decide +kernel) (by rw [lower_d53]; decide +kernel)
    (by rw [lower_d53]; decide +kernel) (by rw [lower_d53]; decide +kernel)
    (by rw [lower_d53, d53_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold d53V; rfl) (by unfold d53V; rfl) (by unfold d53V; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl⟩

/-- **`D-0053.ll` fails `RunHypF6`**, in its first conjunct (`RunHypF4At`'s `Bad`, disjunct
`BadAlign` over `withLogG`): the entry `load` asks for alignment 8 and every global is declared
align 1. -/
theorem not_runHypF6_d53 : ¬ RunHypF6 d53P := by
  intro h
  obtain ⟨F, x, md, c, hR, hc, hG, hl⟩ := entry6_d53
  have hg : d53G ∈ (lower d53P).m_globals := by rw [lower_d53]; exact d53G_mem
  obtain ⟨addr, aid, hb, -, -⟩ := hG d53G hg
  refine h.1.1 F x hR (.inr (.inr (.inl ?_)))
  refine badAlign_logG_global (lower d53P) F x i8 8 (DTYPE_Base DTYPE_Pointer) d53G hg addr aid ?_ hb
    (hl aid) (by rw [lower_d53]; exact d53_declAlign)
  rw [headAccess, hc]; show some (i8, accAlign i8 [al8], _, _) = _; rw [acc8, d53G_ident]

/-- **Witness for `RunHypF6`** (clause `RunHypF4At`/`BadAlign`, D-0053): every other premise of
`equiv_F6F_stmt` holds, `RunHypF6` fails, and so does the conclusion (Vellvm's UB against
LLVM2Lean's non-UB end at every oracle). -/
theorem runHyp_witness (ι : PtrMap) :
    Equiv.Fragment.InF6 d53P ∧ CorrP d53P d53M ∧ FileOk "D-0053.ll" ∧
      GlueF3.ArgcFileOk d53M "D-0053.ll" ∧ ¬ RunHypF6 d53P ∧ ¬ ConclF6F ι d53P d53M "D-0053.ll" :=
  ⟨inF6_d53, corrP_d53, fileOk_d53, argcFileOk_d53, not_runHypF6_d53,
    not_concl_of_not_E3 (Equiv.Differences.D0053AllOracle.not_E3 ι)⟩

end RunHypW

/-! ## `RunHypF6`, clause 2 `StoreInRange`: `sir_store_wrap.ll` -/

section StoreInRangeW
open Equiv.Whole.F6Corpus (sir_store_wrapP sir_store_wrapM inF6_sir_store_wrap corrP_sir_store_wrap)

theorem fileOk_sw : FileOk "sir_store_wrap.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_sw : GlueF3.ArgcFileOk sir_store_wrapM "sir_store_wrap.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := sir_store_wrapM.funcs[0]) _ (by decide +kernel) (by rfl)
    (by rfl)

/-- **`sir_store_wrap.ll` fails `RunHypF6`**, in clause 2 (`StoreInRange`, `BadStoreRange`). -/
theorem not_runHypF6_sw : ¬ RunHypF6 sir_store_wrapP :=
  fun h => F6Mutations.not_storeInRange_sir_store_wrap h.2.2.1

/-- **Witness for `RunHypF6`, clause `StoreInRange`** (`sir_store_wrap.ll`): every other premise of
`equiv_F6F_stmt` holds, `RunHypF6` fails (clause 2), and so does the conclusion (Vellvm's UB
against LLVM2Lean's non-UB end at every oracle). -/
theorem storeInRange_witness (ι : PtrMap) :
    Equiv.Fragment.InF6 sir_store_wrapP ∧ CorrP sir_store_wrapP sir_store_wrapM ∧
      FileOk "sir_store_wrap.ll" ∧ GlueF3.ArgcFileOk sir_store_wrapM "sir_store_wrap.ll" ∧
      ¬ StoreInRange sir_store_wrapP ∧ ¬ RunHypF6 sir_store_wrapP ∧
      ¬ ConclF6F ι sir_store_wrapP sir_store_wrapM "sir_store_wrap.ll" :=
  ⟨inF6_sir_store_wrap, corrP_sir_store_wrap, fileOk_sw, argcFileOk_sw,
    F6Mutations.not_storeInRange_sir_store_wrap, not_runHypF6_sw,
    not_concl_of_not_E3 (GlueF6FullSW.not_E3 ι)⟩

end StoreInRangeW

end Equiv.Whole.GlueF6FullExamples

