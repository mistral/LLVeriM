import Equiv.Whole.ArgvStrPlace
import Equiv.Whole.ArgvStrLock
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.F6HeadsRun
import Equiv.Whole.F6Mutations

/-!
# Rule-6 examples for `ArgvStrPlace` (F4a)

* **Instance, oracle level** (`oracleOf6_place_so`): on `sir_store_ok.ll` (in F6, `AddrAdmissible`
  by `F6RunHypInstClauses.addrAdmissible_so`), every premise of `oracleOf6_place'` (`HeadsEval6`
  from `InF6`) is discharged, so every placement answer `oracleOf6` gives along
  Vellvm's run is `PlaceOk` at a reached head and below `argvLow`.
* **Instance, reached `alloca`** (`place_so_alloca`): `main`'s entry position of `sir_store_ok.ll`,
  head `%x = alloca i32, align 4`, is reached; its one request is `.place c`, and `placeOk_of_rq6`
  gives `c + 4 < argvLow` at LLVM2Lean's size `4` and alignment `4`.
* **Instance at the chosen entry's cursor** (`so_place_cursor`): every `Entry6` of `sir_store_ok.ll`
  starts at the `alloca` (`entry6_so_code`), which steps (`entry6_so_step`). At the entry
  `oracleOf6_place'` gives, the first run request is that `alloca`'s `.place c`. `oracleOf6` answers
  it at cursor `(initAns6 …).length` with `c`, `PlaceOk` at its size and alignment, below `argvLow`.
  **Same-cursor mutation** (same theorem): the oracle that answers `argvLow` at that one cursor is not
  `oracleOf6`, and its answer fails `PlaceOk`.
* **Instance, reached `malloc`** (`malloc_rq6_heap_gap`): `heap_gap.ll`'s reached `malloc(8)` head
  makes a `.place` request (`Rq6` = `allocSucceeds`' read, then the placement), so the `malloc` arm
  is not vacuous.
* **Mutation, an answer at `argvLow`** (`not_placeOk_argvLow`, `not_placeAt_argvLow`): a placement
  answered `argvLow` (or above) fails `PlaceOk`, and fails F4's `PlaceAt` (ArgvStrLock), for any
  non-negative size. So `oracleOf6_place`'s conclusion excludes it: the oracle never answers there.
* **Mutation, `¬ BadPlace` is needed** (`heap_gap_reach_bad'`): on `heap_gap.ll` a reached `malloc`
  is `BadPlace` (D-0039, `F6Mutations.heap_gap_reach_bad`), so `placeOk_of_rq6`'s premise is not
  vacuous either.
-/

namespace Equiv.Whole.ArgvStrPlaceExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6
open Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypF3Reach (xId i32 al4)

set_option autoImplicit false

/-- A `Reach6` position gives an `Entry6` witness. (The same projection as
`RelocTestAA.FreshExamples.entry_of_reach6'`.) -/
theorem entry6_of_reach6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach6 p F x) :
    ∃ e, Entry6 p e := by
  obtain ⟨fv, a, s0, x0, ht, hv, -, h1, h2, h3, h4⟩ := h
  exact ⟨(F, fv, a, s0, x0), ht, hv, h1, h2, h3, h4⟩

/-- **Instance, oracle level**: `oracleOf6_place`'s premises hold on `sir_store_ok.ll`. -/
theorem oracleOf6_place_so (m : LLVM2Lean.IR.Module) (file : String) :
    ∃ e, Entry6 sir_store_okP e ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6 sir_store_okP m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower sir_store_okP) e.1) Rq6 (oracleOf6 sir_store_okP m file)
        e.2.2.2.2 (initAns6 m e.2.2.2.1).length ∧
      ∀ (rs : List Req6) (z : VPos),
      ReadsTo6 (VStep6 (Equiv.Corr.lower sir_store_okP) e.1) Rq6 e.2.2.2.2 rs z →
      ∀ j (hj : j < rs.length) (c : Nat), rs[j] = .place c →
        (oracleOf6 sir_store_okP m file).int ((initAns6 m e.2.2.2.1).length + j) = c ∧
        ∃ x size align, Reach6 sir_store_okP e.1 x ∧ PlaceSize e.1 x size align ∧
          PlaceOk x.st.1 size align c ∧ c + size < argvLow := by
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6HeadsRun.sir_store_ok_heads
  exact oracleOf6_place' inF6_sir_store_ok m file F6RunHypInstClauses.addrAdmissible_so
    (entry6_of_reach6 hR)

/-- **Instance, reached `alloca`**: at `sir_store_ok.ll`'s reached `%x = alloca i32, align 4`, the
head's one request is a placement `c`, `PlaceOk` at size `4` and alignment `4`, below `argvLow`. -/
theorem place_so_alloca : ∃ F x c, Reach6 sir_store_okP F x ∧ Rq6 x = [.place c] ∧
    PlaceSize F x 4 4 ∧ PlaceOk x.st.1 4 4 c ∧ c + 4 < argvLow := by
  obtain ⟨F, x, hR, ⟨md, cd, hc⟩, hH, hn, ht, hal⟩ := Equiv.Whole.F6HeadsRun.sir_store_ok_heads
  have hq : Rq6 x = [.place (RunHypF3.nextAddr x.st.1 (RunHypF3.declAlign i32 [al4]).toNat).toNat] := by
    unfold Rq6; rw [hc]
  obtain ⟨size, align, hS, hP⟩ := placeOk_of_rq6 (F6RunHypInstClauses.addrAdmissible_so.2 F x hR) hH
    (hq ▸ List.mem_singleton_self _)
  obtain ⟨id, t, anns, md', cd', n, tl, hc', hn', ht', hal', rfl⟩ | ⟨t, e, v, vb, hm, -⟩ := hS
  · rw [hc] at hc'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hc'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hc'
    rw [hal] at hal'; cases hal'
    rw [ht] at ht'; cases ht'
    have hn1 : n = 1 := hn'
    subst hn1
    refine ⟨F, x, _, hR, hq, .inl ⟨xId, i32, [al4], md, cd, 1, .int 32, hc, hn', ht, hal, rfl⟩, hP, ?_⟩
    have h := hP.2.2.2.1
    rw [Int.toNat_natCast] at h
    exact h
  · unfold Equiv.Whole.GlueF4.headMalloc at hm; rw [hc] at hm; cases hm

/-- **Instance, reached `malloc`**: `heap_gap.ll`'s reached `malloc(8)` head requests a placement
(after `allocSucceeds`' read), so `placeOk_of_rq6`'s `malloc` arm is reached. -/
theorem malloc_rq6_heap_gap : ∃ F x, Reach6 heap_gapP F x ∧ HeadsEval6 F x ∧
    ∃ c, Req6.place c ∈ Rq6 x := by
  obtain ⟨F, x, hR, ⟨m1, m2, c, hxc⟩, hH, hm, -⟩ := Equiv.Whole.F6HeadsRun.heap_gap_heads
  refine ⟨F, x, hR, hH, (RunHypF3.nextAddr x.st.1 Equiv.Whole.GlueF4.mallocAlign.toNat).toNat, ?_⟩
  have hs : (Equiv.Whole.GlueF4.headMalloc x).isSome = true := by rw [hm]; rfl
  unfold Rq6
  rw [hxc]
  dsimp only [Equiv.Whole.F6Mutations.mallocI8]
  simp only [hs, ↓reduceIte]
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- **Mutation**: a placement answered at `argvLow` or above is not `PlaceOk`. -/
theorem not_placeOk_argvLow (x : VPos) (size align c : Nat)
    (hc : argvLow ≤ c) : ¬ PlaceOk x.st.1 size align c := fun h => by
  have := h.2.2.2.1
  simp only [Int.toNat_natCast] at this
  omega

/-- **Mutation**: the same answer fails F4's `PlaceAt` (ArgvStrLock). -/
theorem not_placeAt_argvLow (mem : LLVM2Lean.IR.Mem) (size align c : Nat) (hc : argvLow ≤ c) :
    ¬ Equiv.Whole.ArgvStrEq.PlaceAt mem size align c := fun h => by
  have := h.2
  omega

/-- **Mutation**: `¬ BadPlace` is needed; a reached `malloc` on `heap_gap.ll` is `BadPlace`. -/
theorem heap_gap_reach_bad' : ∃ F x, Reach6 heap_gapP F x ∧ BadPlace F x :=
  Equiv.Whole.F6Mutations.heap_gap_reach_bad

/-! ### The chosen entry's cursor: instance and same-cursor mutation -/

/-- Every `Entry6` of `sir_store_ok.ll` starts at `main`'s entry block, head `%x = alloca i32, align 4`. -/
theorem entry6_so_code {e}
    (he : Entry6 sir_store_okP e) :
    ∃ md c, e.2.2.2.2.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) :: c := by
  obtain ⟨-, ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb0, -, -, -, hx⟩, -⟩ := he
  obtain ⟨hdfs, -, hfind, -, mdA, mdS, mdA2, mdS2, c, hcode⟩ := Equiv.Whole.F6Mutations.so_facts
  rw [lower_sir_store_ok, hdfs, List.mem_singleton] at hdf
  subst hdf
  rw [hfind] at hb0
  cases hb0
  rw [hx]
  show ∃ md c, Equiv.Whole.F6Mutations.soB0.blk_code = _
  rw [hcode]
  exact ⟨mdA, _, rfl⟩

/-- From any `Entry6` of `sir_store_ok.ll`, the entry `alloca` takes one `VStep6`. -/
theorem entry6_so_step {e}
    (he : Entry6 sir_store_okP e) : ∃ y, VStep6 (Equiv.Corr.lower sir_store_okP) e.1 e.2.2.2.2 y := by
  obtain ⟨md, c, hc⟩ := entry6_so_code he
  have hAl := Equiv.Whole.RunHypF3Reach.alloca_al i32 4 e.2.2.2.2.st.1 rfl
  exact ⟨_, Equiv.Whole.F6Mutations.vstep6_instr e.2.2.2.2.top _ c e.2.2.2.2.callers e.2.2.2.2.st _
    e.2.2.2.2.log _ hc rfl (Equiv.Whole.RunHypF3Reach.alloca_step e.1 xId i32 [al4] md e.2.2.2.2.top.va
      rfl e.2.2.2.2.st _ _ hAl) ⟨1, _, _, _, rfl, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl⟩
    ⟨rfl, rfl⟩ rfl⟩

/-- **Instance at the chosen entry's cursor** (`sir_store_ok.ll`): at the entry `oracleOf6_place'`
gives, the first run request is the entry `alloca`'s placement `.place c`. `oracleOf6` answers it
at cursor `(initAns6 …).length` with exactly `c`, and `c` is `PlaceOk` at that head's LLVM2Lean
size and alignment, below `argvLow`. **Same-cursor mutation**: the oracle with that one cursor
moved to `argvLow` is not `oracleOf6`, and its answer there fails `PlaceOk`. -/
theorem so_place_cursor (m : LLVM2Lean.IR.Module) (file : String) :
    ∃ e, Entry6 sir_store_okP e ∧ ∃ c, Rq6 e.2.2.2.2 = [.place c] ∧
      (oracleOf6 sir_store_okP m file).int (initAns6 m e.2.2.2.1).length = c ∧
      ∃ size align, PlaceSize e.1 e.2.2.2.2 size align ∧ PlaceOk e.2.2.2.2.st.1 size align c ∧
        c + size < argvLow ∧
        let o' : FVM.Orc := { oracleOf6 sir_store_okP m file with
          int := fun n => if n = (initAns6 m e.2.2.2.1).length then argvLow
            else (oracleOf6 sir_store_okP m file).int n }
        o' ≠ oracleOf6 sir_store_okP m file ∧
          ¬ PlaceOk e.2.2.2.2.st.1 size align (o'.int (initAns6 m e.2.2.2.1).length) := by
  obtain ⟨e, he, -, -, hP⟩ := oracleOf6_place_so m file
  obtain ⟨md, cd, hc⟩ := entry6_so_code he
  obtain ⟨y, hy⟩ := entry6_so_step he
  have hq : Rq6 e.2.2.2.2 =
      [.place (RunHypF3.nextAddr e.2.2.2.2.st.1 (RunHypF3.declAlign i32 [al4]).toNat).toNat] := by
    unfold Rq6; rw [hc]
  have hr : ReadsTo6 (VStep6 (Equiv.Corr.lower sir_store_okP) e.1) Rq6 e.2.2.2.2
      (Rq6 e.2.2.2.2 ++ []) y := .step hy (.refl y)
  have hR0 : Reach6 sir_store_okP e.1 e.2.2.2.2 := reach6_of_readsTo6 he (.refl _)
  refine ⟨e, he, _, hq, ?_⟩
  obtain ⟨hans, -⟩ := hP _ _ hr 0 (by simp [hq])
    (RunHypF3.nextAddr e.2.2.2.2.st.1 (RunHypF3.declAlign i32 [al4]).toNat).toNat (by simp [hq])
  rw [Nat.add_zero] at hans
  refine ⟨hans, ?_⟩
  obtain ⟨size, align, hS, hOk⟩ := placeOk_of_rq6 (F6RunHypInstClauses.addrAdmissible_so.2 _ _ hR0)
    (Equiv.Whole.F6Heads.headsEval6_of_InF6 inF6_sir_store_ok _ _ hR0) (hq ▸ List.mem_singleton_self _)
  have hlt := hOk.2.2.2.1
  rw [Int.toNat_natCast] at hlt
  refine ⟨size, align, hS, hOk, hlt, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun o : FVM.Orc => o.int (initAns6 m e.2.2.2.1).length) heq
    simp only [ite_true] at h1
    omega
  · simp only [ite_true]
    exact not_placeOk_argvLow e.2.2.2.2 size align argvLow (Nat.le_refl _)

end Equiv.Whole.ArgvStrPlaceExamples
