import Equiv.Whole.F6
import Equiv.Whole.F6Examples
import Equiv.Whole.CallPremState
import Equiv.Whole.ExamplesRunF1
import Equiv.Whole.F6FullNoInbF6aEntry

/-!
# F6's run hypotheses from F4's, up to the typing clauses

`runHypF6_of_F4_stmt` and `runHypF6_of_F5_stmt` (`F6.lean`) take `InF4 p`/`InF5 p`, `CorrP p m`,
F4's run hypotheses and three of F6's clauses (`AddrAdmissible`, `NoWildAccess`, `NoDanglingObs`).
Of `RunHypF6`'s eight conjuncts:

* clause 0 (F4's six clauses over `Reach6`) is `runHypF4At_reach6`, since `Reach6 ⊆ Reach4`;
* clauses 1, 3 and 5 are premises;
* clauses 2 (`StoreInRange`) and 4 (`NoUnnamedAddrObs`) are `TypedRunF4 p` below; clause 2's
  `ptrtoint` arm (`BadPtrIntRange`) is a code fact, since F4 and F5 have no `ptrtoint`
  (`noPtrToInt_F4`, `noPtrToInt_F5`, `storeInRange_of_store_F45`);
* clause 6 (`NoPtrMix`) is proved here (`noPtrMix_of_loadsPtrFree`): every `load` of an F4/F5
  program has a memory type, which has no `ptr` part (`loadsPtrFree_F4`, `loadsPtrFree_F5`), so
  `not_badPtrMix_of_ptrFree` applies at every reached `load`. It is a code fact and needs no typing;
* clause 7 (`NoInboundsWild`) is proved here (`noInboundsWild_F45`): an F4/F5 program has no
  `inttoptr` (`noIntToPtr_F5`), so it is in F6a and `F6FullNoInbF6a.noInboundsWild_of_F6a_proof`
  applies.

`TypedRunF4` rests on value typing along the run. An F4 `store` has a pointer-free memory type
(`instrOkD4`'s `memTyD`) and an F4 `icmp` integer operands (`opOkD4`'s `vecIntD`), but `f4?` checks
constructs, not types, so only `CorrP p m` gives that the values have those types
(`F6CoverageCex.storeIllTypedP`, `unnamedIcmpP`). This file proves both `_stmt`s from `TypedRunF4`
for every F4/F5 program in correspondence (`runHypF6_of_F4_of`, `runHypF6_of_F5_of`).

`TypedRunF4` is a stepping stone for those two proofs. It is not a premise of any `_stmt` or
`equiv_*` theorem.

Rule 6: `typedRunF4_callchain` is an instance on `callchain.ll` (F1, so in F4 and F5; `CorrP` by
`corrP_callchain`). It has no `store` (`noStoreD`) and no `unnamed_addr` symbol
(`F6Examples.noUnnamedAddrObs_of_none`), both checked by the kernel.
-/

namespace Equiv.Whole.F6Cover

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.F6
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos)

set_option autoImplicit false

/-! ## Clause 6 (`NoPtrMix`): no `ptr` load below F6 -/

mutual
/-- An F3/F4 memory type has no `ptr` part. -/
theorem ptrFreeD_of_memTyD : (dt : dtyp) → Equiv.Corr.memTyD dt = true →
    Equiv.Corr.ptrFreeD dt = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [Equiv.Corr.memTyD, Equiv.Corr.ptrFreeD]
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I _)), _ => rfl
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeD_of_memTyD t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeDL_of_memTyDL ts h.2
  | .DTYPE_Array true n (.DTYPE_Base b), h => by
      cases b <;> simp [Equiv.Corr.memTyD] at h <;> rfl
  | .DTYPE_Array true n (.DTYPE_Array _ _ _), h | .DTYPE_Array true n (.DTYPE_Struct _ _), h
  | .DTYPE_Struct true _, h => by
      simp [Equiv.Corr.memTyD] at h
/-- `ptrFreeD_of_memTyD` on field lists. -/
theorem ptrFreeDL_of_memTyDL : (ts : List dtyp) → Equiv.Corr.memTyDL ts = true →
    Equiv.Corr.ptrFreeDL ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyDL, Bool.and_eq_true] at h
      simp only [Equiv.Corr.ptrFreeDL, ptrFreeD_of_memTyD t h.1, ptrFreeDL_of_memTyDL ts h.2,
        Bool.and_self]
end

mutual
/-- An F5 memory type has no `ptr` part. A twin of `Equiv.Sim.InstrF5Mem.ptrFreeD_of_memTyD5`
(`Sim/InstrF5Mem.lean`), copied so that this file does not import the `RelF4Walk` chain. Remove
the copy if that import becomes acceptable. -/
theorem ptrFreeD_of_memTyD5 : (dt : dtyp) → Equiv.Corr.memTyD5 dt = true →
    Equiv.Corr.ptrFreeD dt = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [Equiv.Corr.memTyD5, Equiv.Corr.ptrFreeD]
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I _)), _ => rfl
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeD_of_memTyD5 t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      rw [Equiv.Corr.ptrFreeD]; exact ptrFreeDL_of_memTyD5L ts h.2
  | .DTYPE_Array true n (.DTYPE_Base b), h => by
      cases b <;> simp [Equiv.Corr.memTyD5] at h <;> rfl
  | .DTYPE_Array true n (.DTYPE_Array _ _ _), h | .DTYPE_Array true n (.DTYPE_Struct _ _), h
  | .DTYPE_Struct true _, h => by
      simp [Equiv.Corr.memTyD5] at h
/-- `ptrFreeD_of_memTyD5` on field lists. -/
theorem ptrFreeDL_of_memTyD5L : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true →
    Equiv.Corr.ptrFreeDL ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
      simp only [Equiv.Corr.ptrFreeDL, ptrFreeD_of_memTyD5 t h.1, ptrFreeDL_of_memTyD5L ts h.2,
        Bool.and_self]
end

/-- Every `load` in a definition of the lowered program has a pointer-free type: the code fact
`noPtrMix_of_loadsPtrFree` reads. -/
def LoadsPtrFree (q : mcfg dtyp) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ b ∈ blks (df_instrs d), ∀ i ∈ b.blk_code,
    ∀ (id : raw_id) (t du : dtyp) (e : exp dtyp) (anns : List (annotation dtyp)),
      i.1 = (IId id, INSTR_Load t (du, e) anns) → Equiv.Corr.ptrFreeD t = true

/-- **Clause 6 from a code fact**: if every `load` of `lower p` has a pointer-free type, no reached
position is `BadPtrMix` (`Reach4.head_mem`, then `not_badPtrMix_of_ptrFree`). No typing is used. -/
theorem noPtrMix_of_loadsPtrFree {p : Equiv.Fragment.Prog}
    (h : LoadsPtrFree (Equiv.Corr.lower p)) : NoPtrMix p := by
  intro F x hx hbad
  have ⟨_, ⟨r, t, du, e, anns, md, cc, _, _, hc, _⟩, _⟩ := (badPtrMix_iff F x).1 hbad
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  exact not_badPtrMix_of_ptrFree F x r t du e anns md cc hc (h d hd b hb _ hi r t du e anns rfl)
    hbad

/-- An F4 program's loads have pointer-free types (`instrOkD4`'s `memTyD`). -/
theorem loadsPtrFree_F4 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF4 p) :
    LoadsPtrFree (Equiv.Corr.lower p) := by
  intro d hd b hb i hi id t du e anns he
  have h4 := Equiv.Corr.lower_F4 p hp
  have hdo := List.all_eq_true.1 (Equiv.Corr.f4frD?_defOk h4) d hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hdo
  have hbo := hdo.1.1.2 b hb
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hbo
  have hio := (hbo.1.2 i hi).1
  rw [he] at hio
  simp only [Equiv.Corr.instrOkD4, Bool.and_eq_true] at hio
  exact ptrFreeD_of_memTyD t hio.1.1.1

/-- An F5 program's loads have pointer-free types (`instrOkD5`'s `memTyD5`). -/
theorem loadsPtrFree_F5 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF5 p) :
    LoadsPtrFree (Equiv.Corr.lower p) := by
  intro d hd b hb i hi id t du e anns he
  have h5 : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F5 p hp
  unfold Equiv.Corr.f5frD? at h5
  simp only [Bool.and_eq_true, List.all_eq_true] at h5
  have hdo := h5.1.2 d hd
  simp only [Equiv.Corr.defOkD5, Bool.and_eq_true, List.all_eq_true] at hdo
  have hbo := hdo.1.1.2 b hb
  simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true, List.all_eq_true] at hbo
  have hio := (hbo.1.2 i hi).1
  rw [he] at hio
  simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hio
  exact ptrFreeD_of_memTyD5 t hio.1.1.1

/-! ## Clause 2's `ptrtoint` arm from a code fact -/

/-- No `ptrtoint` in any definition of the lowered program: the code fact
`noPtrIntRange_of_noPtrToInt` reads. -/
def NoPtrToInt (q : mcfg dtyp) : Prop :=
  ∀ d ∈ q.m_definitions, ∀ b ∈ blks (df_instrs d), ∀ i ∈ b.blk_code,
    ∀ (id : instr_id) (t : dtyp) (e : exp dtyp) (t' : dtyp),
      i.1 ≠ (id, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e t'))

/-- **`StoreInRange`'s `ptrtoint` arm from a code fact**: with no `ptrtoint` in `lower p`, no reached
position is `BadPtrIntRange` (`Reach4.head_mem`). -/
theorem noPtrIntRange_of_noPtrToInt {p : Equiv.Fragment.Prog}
    (h : NoPtrToInt (Equiv.Corr.lower p)) : ∀ F x, Reach6 p F x → ¬ BadPtrIntRange F x := by
  rintro F x hx ⟨id, t, e, sz, md, c, a, hc, -⟩
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  exact h d hd b hb _ hi id t e _ rfl

/-- An F4 program has no `ptrtoint` (`opOkD4` has no `Ptrtoint` case; it is `opF6`'s). -/
theorem noPtrToInt_F4 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF4 p) :
    NoPtrToInt (Equiv.Corr.lower p) := by
  intro d hd b hb i hi id t e t' he
  have h4 := Equiv.Corr.lower_F4 p hp
  have hdo := List.all_eq_true.1 (Equiv.Corr.f4frD?_defOk h4) d hd
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hdo
  have hbo := hdo.1.1.2 b hb
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hbo
  have hio := (hbo.1.2 i hi).1
  rw [he] at hio
  cases id <;> simp [Equiv.Corr.instrOkD4, Equiv.Corr.opOkD4, Equiv.Corr.opOkD] at hio

/-- An F5 program has no `ptrtoint` (`opOkD5` has no `Ptrtoint` case; it is `opF6`'s). -/
theorem noPtrToInt_F5 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF5 p) :
    NoPtrToInt (Equiv.Corr.lower p) := by
  intro d hd b hb i hi id t e t' he
  have h5 : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F5 p hp
  unfold Equiv.Corr.f5frD? at h5
  simp only [Bool.and_eq_true, List.all_eq_true] at h5
  have hdo := h5.1.2 d hd
  simp only [Equiv.Corr.defOkD5, Bool.and_eq_true, List.all_eq_true] at hdo
  have hbo := hdo.1.1.2 b hb
  simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true, List.all_eq_true] at hbo
  have hio := (hbo.1.2 i hi).1
  rw [he] at hio
  cases id <;> simp [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hio

/-- `StoreInRange` from its store arm and the code fact for its `ptrtoint` arm. -/
theorem storeInRange_of_store {p : Equiv.Fragment.Prog}
    (hs : ∀ F x, Reach6 p F x → ¬ BadStoreRange F x) (hi : NoPtrToInt (Equiv.Corr.lower p)) :
    StoreInRange p :=
  fun F x hx => ⟨hs F x hx, noPtrIntRange_of_noPtrToInt hi F x hx⟩

/-- On an F4 or F5 program, `StoreInRange` is its store arm. -/
theorem storeInRange_of_store_F45 {p : Equiv.Fragment.Prog}
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (hs : ∀ F x, Reach6 p F x → ¬ BadStoreRange F x) : StoreInRange p :=
  storeInRange_of_store hs (hp.elim noPtrToInt_F4 noPtrToInt_F5)

/-- An F5 program has no `inttoptr` (`opX 5` has no `Inttoptr` case; it is `opF6`'s), so an F4 or F5
program is in F6a. -/
theorem noIntToPtr_F5 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF5 p) : noIntToPtr p = true := by
  have h : Equiv.FragX.fxfr? 5 false p = true := hp
  unfold Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  unfold noIntToPtr
  simp only [List.all_eq_true]
  intro d hd b hb i hi
  have hdx := h.1.1.2 d hd
  unfold Equiv.FragX.defX at hdx
  simp only at hdx
  generalize (if Equiv.Fragment.isMain d.df_prototype.dc_name = true then _ else _) = rt? at hdx
  rcases rt? with _ | rt
  · simp at hdx
  simp only [Bool.and_eq_true, List.all_eq_true] at hdx
  have hbx := hdx.1.1.2 b hb
  unfold Equiv.FragX.blockX at hbx
  simp only [Bool.and_eq_true, List.all_eq_true] at hbx
  have hix := (hbx.1.2 i hi).1
  rcases i with ⟨⟨id, ins⟩, md⟩
  split
  · rename_i e1 e2 e3 e4 heq
    cases heq
    cases id <;> simp [Equiv.FragX.instrX, Equiv.Fragment.instrOk, Equiv.FragX.opX,
      Equiv.Fragment.opOk, Equiv.FragX.opF2, Equiv.FragX.opF3, Equiv.FragX.opF5,
      Equiv.FragX.instrF3] at hix
  · rfl

/-- An F4 or F5 program in correspondence has no reached wild inbounds gep (clause 7): it is in F6a
(`noIntToPtr_F5`), so `F6FullNoInbF6a.noInboundsWild_of_F6a_proof` applies. -/
theorem noInboundsWild_F45 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m) :
    NoInboundsWild p :=
  have h5 : Equiv.Fragment.InF5 p := hp.elim Equiv.Fragment.InF4.inF5 id
  Equiv.Whole.F6FullNoInbF6a.noInboundsWild_of_F6a_proof p m ⟨h5.inF6, noIntToPtr_F5 h5⟩ hc

/-! ## The reduction -/

/-- **F6's typing clauses on `p`'s run**: clause 2 (`StoreInRange`, no stored pointer outside
`[0, 2^64)`) and clause 4 (`NoUnnamedAddrObs`, no observed `unnamed_addr` address). It is not a
premise of any `_stmt` or `equiv_*` theorem. -/
def TypedRunF4 (p : Equiv.Fragment.Prog) : Prop := StoreInRange p ∧ NoUnnamedAddrObs p

/-- **The reduction**: F4's run hypotheses, F6's clauses 1, 3 and 5, clause 6's code fact
(`LoadsPtrFree`), `TypedRunF4 p` and clause 7 (`NoInboundsWild`, proved on F4/F5 programs in
correspondence by `noInboundsWild_F45`) give `RunHypF6 p`. -/
theorem runHypF6_of_typed {p : Equiv.Fragment.Prog} (hrun : GlueF4.RunHypF4 p)
    (ha : AddrAdmissible p) (hw : NoWildAccess p) (hd : NoDanglingObs p)
    (hl : LoadsPtrFree (Equiv.Corr.lower p)) (ht : TypedRunF4 p) (hn : NoInboundsWild p) :
    RunHypF6 p :=
  ⟨runHypF4At_reach6 hrun, ha, ht.1, hw, ht.2, hd, noPtrMix_of_loadsPtrFree hl, hn⟩

/-- `runHypF6_of_F4_stmt` from `TypedRunF4` on F4's programs in correspondence. -/
theorem runHypF6_of_F4_of
    (ht : ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), Equiv.Fragment.InF4 p →
      Equiv.Corr.CorrP p m → TypedRunF4 p) :
    runHypF6_of_F4_stmt :=
  fun p m hp hc hrun ha hw hd =>
    runHypF6_of_typed hrun ha hw hd (loadsPtrFree_F4 hp) (ht p m hp hc) (noInboundsWild_F45 (.inl hp) hc)

/-- `runHypF6_of_F5_stmt` from `TypedRunF4` on F5's programs in correspondence. -/
theorem runHypF6_of_F5_of
    (ht : ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), Equiv.Fragment.InF5 p →
      Equiv.Corr.CorrP p m → TypedRunF4 p) :
    runHypF6_of_F5_stmt :=
  fun p m hp hc hrun ha hw hd =>
    runHypF6_of_typed hrun ha hw hd (loadsPtrFree_F5 hp) (ht p m hp hc) (noInboundsWild_F45 (.inr hp) hc)

/-! ## Rule 6: an instance -/

/-- An instruction that is not a `store`. -/
def noStoreI (i : VInstrT) : Bool :=
  match i.1.2 with
  | INSTR_Store _ _ _ => false
  | _ => true

/-- **No `store`** in any block of any definition of `q`. -/
def noStoreD (q : mcfg dtyp) : Bool :=
  q.m_definitions.all fun d => (blks (df_instrs d)).all fun b => b.blk_code.all noStoreI

/-- A program with no `store` has no `BadStoreRange` on its run: every `Reach6` head is an
instruction of the program (`Reach4.head_mem`). -/
theorem noBadStoreRange_of_noStore {p : Equiv.Fragment.Prog}
    (h : noStoreD (Equiv.Corr.lower p) = true) : ∀ F x, Reach6 p F x → ¬ BadStoreRange F x := by
  rintro F x hx ⟨id, t, ev, pa, anns, md, c, v, a, hc, -⟩
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (reach4_of_reach6 hx) hc
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h d hd) b hb) _ hi
  simp [noStoreI] at this

/-- A program with no `store` and no `ptrtoint` satisfies `StoreInRange`. -/
theorem storeInRange_of_noStore {p : Equiv.Fragment.Prog}
    (h : noStoreD (Equiv.Corr.lower p) = true) (hi : NoPtrToInt (Equiv.Corr.lower p)) :
    StoreInRange p :=
  storeInRange_of_store (noBadStoreRange_of_noStore h) hi

set_option maxRecDepth 100000 in
theorem noStore_callchain : noStoreD (Equiv.Corr.lower Equiv.Whole.ExamplesRunF1.callchainP) = true := by
  rw [Equiv.Whole.ExamplesRunF1.lower_callchain]; decide +kernel

/-- `callchain.ll` is in F4 and F5 and in correspondence, so the instance meets the premises of
`runHypF6_of_F4_of`'s and `runHypF6_of_F5_of`'s hypotheses. -/
theorem inF4_callchain : Equiv.Fragment.InF4 Equiv.Whole.ExamplesRunF1.callchainP := by decide +kernel
theorem inF5_callchain : Equiv.Fragment.InF5 Equiv.Whole.ExamplesRunF1.callchainP := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Instance** (rule 6): `callchain.ll` satisfies `TypedRunF4`. -/
theorem typedRunF4_callchain : TypedRunF4 Equiv.Whole.ExamplesRunF1.callchainP :=
  ⟨storeInRange_of_noStore noStore_callchain (noPtrToInt_F4 inF4_callchain),
    F6Examples.noUnnamedAddrObs_of_none _
      (by rw [Equiv.Whole.ExamplesRunF1.lower_callchain]; decide +kernel)
      (by rw [Equiv.Whole.ExamplesRunF1.lower_callchain]; decide +kernel)⟩


end Equiv.Whole.F6Cover

