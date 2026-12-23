import Equiv.Whole.F6Oracle
import Equiv.Whole.F6Heads

/-!
# F4a: `oracleOf6`'s placement answers are below `argvLow`

F4 of the argc-drop lock facts (`ArgvStrEq.StrPlace`, ArgvStrLock.lean) asks that every placement
answer the oracle gives at an `alloca`/`malloc` is `c + size < argvLow`. It splits in two:

* **F4a (this file)**, oracle side: every `.place c` request of a run of F6's machine from the entry
  `oracleOf6` chose is answered `c`, and `c` is Vellvm's address at a reached `alloca`/`malloc` head
  `x`, `PlaceOk` at `x`'s LLVM2Lean size and alignment (`PlaceSize`), so `c + size < argvLow`
  (`oracleOf6_place`; at the same entry it also gives the init-prefix answers and `OracleFrom6`).
  Premises: `InF6 p`, `AddrAdmissible p` (no reached `BadPlace`) and
  `HeadsEval6` on `Reach6`. `oracleOf6_place'` drops `HeadsEval6`, which `InF6` gives
  (`F6Heads.headsEval6_of_InF6`), so `AddrAdmissible p` is its only premise beyond `InF6`.
* **F4b (in the correspondence)**: the tick ↔ request-index match, LLVM2Lean's
  size/alignment at the L-side head equal to `PlaceSize`'s, and `Admissible` from `PlaceOk` under
  `MemF6` (`PlaceF6.admissible_of_placeOk`).

Rule-6 instances and mutations are in `ArgvStrPlaceExamples`.
-/

namespace Equiv.Whole.F6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Equiv.Whole.RunHypF3 (FTab VPos AllocaCount EvalTo nextAddr declAlign)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section GenericHead
universe u
variable {α : Type u} {S : α → α → Prop} {Rq : α → List Req6}

theorem ReadsTo6.head_of_lt {x0 z : α} {rs : List Req6} (h : ReadsTo6 S Rq x0 rs z) (j : Nat)
    (hj : j < rs.length) :
    ∃ pre x, ReadsTo6 S Rq x0 pre x ∧ pre.length ≤ j ∧
      ∃ hi : j - pre.length < (Rq x).length, rs[j] = (Rq x)[j - pre.length] := by
  induction h generalizing j with
  | refl x => simp at hj
  | @step x y z rs hs hr ih =>
    by_cases hlt : j < (Rq x).length
    · exact ⟨[], x, .refl x, Nat.zero_le _, by simpa using hlt,
        by simp [List.getElem_append_left hlt]⟩
    · have hj' : j - (Rq x).length < rs.length := by simp at hj; omega
      obtain ⟨pre, w, hw, hle, hi, he⟩ := ih (j - (Rq x).length) hj'
      refine ⟨Rq x ++ pre, w, .step hs hw, by simp; omega, by simp; omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simp only [List.length_append] at *
      rw [he]
      congr 1
      omega

end GenericHead

section Place

/-- `nanReq` makes no placement request. -/
theorem nanReq_not_place {w : Nat} (cs : List (BitVec w)) (r : BitVec w) (c : Nat) :
    Req6.place c ∉ nanReq cs r := by
  unfold nanReq; split <;> simp

/-- An F5 operation's requests are NaN reads, never placements. -/
theorem opReqs_not_place (l : Vellvm.Semantics.Handlers.Local.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (e : exp dtyp) (c : Nat) :
    Req6.place c ∉ opReqs l genv e := by
  unfold opReqs
  split
  · split
    · split
      · split
        · exact nanReq_not_place _ _ _
        · simp
      · simp
    · simp
  · simp only
    split
    · split
      · split
        · exact nanReq_not_place _ _ _
        · simp
      · simp
    · simp
  · simp

/-- **The size and alignment LLVM2Lean places the head of `x` at**: an `alloca` of `n` elements of
`t` (`n * Ty.allocSize` at `allocaAlignL`), or a `malloc` of the evaluated request (at
`mallocAlignL`); the same data `BadPlace` reads. -/
def PlaceSize (F : FTab) (x : VPos) (size align : Nat) : Prop :=
  (∃ (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (cd : code dtyp) (n : N) (tl : LLVM2Lean.IR.Ty),
    x.top.code = ((IId id, INSTR_Alloca t anns), md) :: cd ∧ AllocaCount F anns x.st n ∧
    Equiv.Bridge.toTy? t = some tl ∧ allocaAlignL t anns = some align ∧
    size = n.toNat * tl.allocSize) ∨
  (∃ (t : dtyp) (e : exp dtyp) (v : dvalue) (vb : dvalue_base),
    headMalloc x = some (t, e) ∧ EvalTo F (some t) e x.st v ∧
    dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
    size = (Z.to_N (dvalue_base_int_unsigned vb)).toNat ∧ align = mallocAlignL)

/-- **A placement request of a head that is not `BadPlace` is `PlaceOk`**: if `.place c` is one of
`Rq6 x`'s requests, `x` is an `alloca` or `malloc` head, and at its LLVM2Lean size and alignment
Vellvm's address `c` passes `PlaceOk`; in particular `c + size < argvLow`. -/
theorem placeOk_of_rq6 {F : FTab} {x : VPos} (hB : ¬ BadPlace F x) (hH : HeadsEval6 F x)
    {c : Nat} (hc : Req6.place c ∈ Rq6 x) :
    ∃ size align, PlaceSize F x size align ∧ PlaceOk x.st.1 size align c := by
  unfold Rq6 at hc
  split at hc
  · rename_i id t anns md cd hcode
    obtain ⟨n, tl, al, hn, ht, hal⟩ := hH.1 id t anns md cd hcode
    simp only [List.mem_singleton, Req6.place.injEq] at hc
    by_cases hP : PlaceOk x.st.1 (n.toNat * tl.allocSize) al (nextAddr x.st.1 (declAlign t anns).toNat)
    · refine ⟨_, al, .inl ⟨id, t, anns, md, cd, n, tl, hcode, hn, ht, hal, rfl⟩, ?_⟩
      have h0 := hP.1
      rw [hc, Int.toNat_of_nonneg h0]
      exact hP
    · exact absurd (.inl ⟨id, t, anns, md, cd, n, tl, al, hcode, hn, ht, hal, .inr hP⟩) hB
  · exact absurd hc (opReqs_not_place _ _ _ _)
  · split at hc
    · rename_i hs
      obtain ⟨⟨t, e⟩, he⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨v, vb, hv, hvb⟩ := hH.2 t e he
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        Req6.place.injEq] at hc
      by_cases hP : PlaceOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat mallocAlignL
          (nextAddr x.st.1 mallocAlign.toNat)
      · refine ⟨_, _, .inr ⟨t, e, v, vb, he, hv, hvb, rfl, rfl⟩, ?_⟩
        rw [hc, Int.toNat_of_nonneg hP.1]
        exact hP
      · exact absurd (.inr ⟨t, e, v, vb, he, hv, hvb, hP⟩) hB
    · cases hc

/-- **A placement request of a run from the entry is `PlaceOk` at a reached head**: under
`AddrAdmissible` and `HeadsEval6` on `Reach6`, the `j`-th request of a run of F6's machine from an
entry, if it is `.place c`, is made by a `Reach6` head `x` that is an `alloca` or `malloc`, and `c`
passes `PlaceOk` at that head's LLVM2Lean size and alignment. -/
theorem place_of_readsTo6 {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × Vellvm.Semantics.InterpretationStack.FusedS × VPos}
    (he : Entry6 p e) (hA : AddrAdmissible p) (hH : ∀ x, Reach6 p e.1 x → HeadsEval6 e.1 x)
    {rs : List Req6} {z : VPos} (hr : ReadsTo6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 rs z)
    {j : Nat} (hj : j < rs.length) {c : Nat} (hc : rs[j] = .place c) :
    ∃ x size align, Reach6 p e.1 x ∧ PlaceSize e.1 x size align ∧ PlaceOk x.st.1 size align c := by
  obtain ⟨pre, x, hx, -, hi, hrs⟩ := ReadsTo6.head_of_lt hr j hj
  have hR := reach6_of_readsTo6 he hx
  have hmem : Req6.place c ∈ Rq6 x := hc ▸ hrs ▸ List.getElem_mem hi
  obtain ⟨size, align, hS, hP⟩ := placeOk_of_rq6 (hA.2 _ _ hR) (hH x hR) hmem
  exact ⟨x, size, align, hR, hS, hP⟩

/-- **F4a: `oracleOf6`'s placement answers are below `argvLow`** (F4 of the
lock facts, oracle half). At the entry `oracleOf6` chose, the answer at counter
`(initAns6 …).length + j` to the `j`-th request of a run of F6's machine, when that request is a
placement `.place c`, is `c`; and `c` is Vellvm's address for a reached `alloca`/`malloc` head `x`,
`PlaceOk` at `x`'s LLVM2Lean size and alignment, so `c + size < argvLow` and `c ≠ 1`.
The conclusion also carries `oracleFrom6_oracleOf6`'s two other facts at the same entry `e` (the
first `(initAns6 …).length` answers are `initAns6`, and `OracleFrom6` from there), so a consumer
gets the init answers and the run answers from one entry.
The other half (F4b), that LLVM2Lean's placement read at a `ReachL` configuration is that request
at that size and alignment, is the machine↔lock correspondence (F3). -/
theorem oracleOf6_place {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (hA : AddrAdmissible p)
    (hH : ∀ F x, Reach6 p F x → HeadsEval6 F x) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6 p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 (oracleOf6 p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length ∧
      ∀ (rs : List Req6) (z : VPos),
      ReadsTo6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 rs z →
      ∀ j (hj : j < rs.length) (c : Nat), rs[j] = .place c →
        (oracleOf6 p m file).int ((initAns6 m e.2.2.2.1).length + j) = c ∧
        ∃ x size align, Reach6 p e.1 x ∧ PlaceSize e.1 x size align ∧
          PlaceOk x.st.1 size align c ∧ c + size < argvLow := by
  obtain ⟨e, he, hI, hO⟩ := oracleFrom6_oracleOf6 hp m file h
  refine ⟨e, he, hI, hO, fun rs z hr j hj c hc => ⟨?_, ?_⟩⟩
  · rw [hO rs z hr j hj, hc]; rfl
  · obtain ⟨x, size, align, hR, hS, hP⟩ := place_of_readsTo6 he hA (hH e.1) hr hj hc
    have h4 := hP.2.2.2.1
    have hc0 := hP.1
    refine ⟨x, size, align, hR, hS, hP, ?_⟩
    simpa [Int.toNat_natCast] using h4

/-- **F4a, `InF6` form**: `oracleOf6_place` with `HeadsEval6` discharged by
`F6Heads.headsEval6_of_InF6`; the one remaining premise beyond `InF6` is `AddrAdmissible p`. -/
theorem oracleOf6_place' {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (hA : AddrAdmissible p) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6 p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 (oracleOf6 p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length ∧
      ∀ (rs : List Req6) (z : VPos),
      ReadsTo6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 rs z →
      ∀ j (hj : j < rs.length) (c : Nat), rs[j] = .place c →
        (oracleOf6 p m file).int ((initAns6 m e.2.2.2.1).length + j) = c ∧
        ∃ x size align, Reach6 p e.1 x ∧ PlaceSize e.1 x size align ∧
          PlaceOk x.st.1 size align c ∧ c + size < argvLow :=
  oracleOf6_place hp m file hA (Equiv.Whole.F6Heads.headsEval6_of_InF6 hp) h

end Place

end Equiv.Whole.F6
