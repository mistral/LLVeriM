import Equiv.Whole.AAWitnessRetTplSteps

/-!
# The run-invariant table of `witness_ret.ll`

```
%p = malloc(8); %q = malloc(8); store i32 40, %p; store i32 2, %q;
%a = load %p; %b = load %q; %s = add %a, %b; free(%q); free(%p); ret i32 %s
```

`WRJ b k x` is a `RunHypTplF6` table on `witness_ret.ll`'s single block (`AAWitnessRetNoObs.wrL`). It
holds at index `k` of `witness_retB0.blk_code`, before that instruction runs:
* `k = 0`: keys below `B < 200` (`KBn`).
* `k = 1`: keys below `B < 216`, and `%p` is a `Blk`: the start `a` of its own `malloc(8)` block `aid`,
  with `0 < a < 2^40`, `8 ∣ a`, `x.log aid = ⟨a, 8, mallocAlign⟩` and its 8 bytes owned by `aid`
  (`One`; `aid` is at most the provenance counter).
* `2 ≤ k ≤ 7`: `%p` and `%q` are both `Blk`s, and `%p`'s block ends at or below `%q`'s (`Two`).
* `3 ≤ k ≤ 6`: `%p`'s first 4 bytes hold no pointer byte; from `k = 4` also `%q`'s (`NoPtr4`).
* `7 ≤ k ≤ 8`: `%p` and `%q` still point at their logged bases (`Lg`).

The obligations: `TplInstrN` at `k = 2..6` (`wrJ_instr`, here); `TplEntry` (`wrJ_entry`), `TplJump`
(`wrJ_jump`) and `TplLib` at the two `malloc`s and the two `free`s (`wrJ_lib`) are in
`AAWitnessRetTplLib`, which imports this file. `AAWitnessRetTplReach` assembles them: `reach_wrJ`,
`wrJ_slot` (the `Slot4` clauses of `AAWitnessRetHeadOk.WRHeadFacts` at `k = 2..5`), `wrFacts_of` (the
`WRFacts` of `AAWitnessRetNoObs.noAddrObs_witness_ret_of`) and `noAddrObs_witness_ret`.

The reach part with `TplInstr` asked at non-calls only (`TplInstrN`, `reach6_tplN`) corresponds to
`RunHypG7wLateF6`.

No `sorry`. Standard axioms only.
-/

namespace Equiv.Whole.AAWitnessRetTplFacts
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs Equiv.Whole.AAWitnessRetTplSteps
open Equiv.Whole.RunHypTplF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The template's reach part, with `TplInstr` asked at non-calls only -/

section tplN
variable {p : Equiv.Fragment.Prog}

/-- `TplInstr` at a non-call instruction (`isCall i = false`), which is the only instruction a
`VStep.instr` runs. -/
def TplInstrN (L : Layout p) (I : block dtyp → Nat → VPos → Prop) : Prop :=
  ∀ (F : FTab) (b : block dtyp) (k : Nat) (x : VPos) (i : VInstrT) (c : code dtyp) (s' : FusedS)
      (log' : N → Option LogE),
    b ∈ L.bs → x.callers = [] → x.top.code = i :: c → b.blk_code.drop k = i :: c → isCall i = false →
    I b k x → RunsTo F (denote_instr i x.top.va) x.st () s' → logAfter F i x.st s' x.log log' →
    s'.2.2 = x.st.2.2 → I b (k + 1) ⟨{ x.top with code := c }, [], s', log'⟩

theorem tinvN_step {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (hI : TplInstrN L I)
    (hL : TplLib L I) (hJ : TplJump L I) {F : FTab} {x y : VPos} (hx : TInv L I x) (h : VStep6 (lower p) F x y) :
    TInv L I y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hcs, hbm, b, hb, k, hterm, hcode, hIk⟩ := hx
  simp only at hcs hbm hterm hcode hIk
  subst hcs
  obtain ⟨h, hg⟩ := h
  cases hc : fr.code with
  | cons i c =>
    have hi : i ∈ b.blk_code := List.mem_of_mem_drop (by rw [← hcode, hc]; exact List.mem_cons_self)
    have hd : b.blk_code.drop k = i :: c := by rw [← hcode, hc]
    have hc' : c = b.blk_code.drop (k + 1) := by
      rw [← List.tail_drop, hd]; rfl
    rcases L.nouser b hb i hi with hnc | hsome
    · have hni := libIntr_none_of_noCall hnc
      have hnio : GlueF4.libIO? (lower p) i = false := libIO_false_of_noCall hnc
      rcases h with ⟨hs, -, -⟩ | ⟨hl, hok⟩
      · obtain ⟨s', log', rfl, hr, hla⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hnc hs
        exact ⟨rfl, hbm, b, hb, k + 1, hterm, hc',
          hI F b k ⟨fr, [], s, log⟩ i c s' log' hb rfl hc hd hnc hIk hr hla hg⟩
      · exfalso
        cases hl with
        | intr _ _ _ _ _ _ _ _ _ hc' hn =>
          rw [hc] at hc'; cases hc'; rw [hni] at hn; cases hn
        | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' =>
          rw [hc] at hc'; cases hc'
          have := hok _ _ hc hni
          rw [hnio] at this; cases this
    · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hsome
      rcases h with ⟨-, hnl, -⟩ | ⟨hl, -⟩
      · exfalso
        have := (hnl i c hc).1
        rw [hn] at this; cases this
      · cases hl with
        | intr _ _ _ _ _ s' _ log' _ hc'' _ hr hla =>
          rw [hc] at hc''; cases hc''
          exact ⟨rfl, hbm, b, hb, k + 1, hterm, hc',
            hL F b k ⟨fr, [], s, log⟩ i c n s' log' hb rfl hc hd hIk hn hr hla hg⟩
        | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc'' _ hni =>
          rw [hc] at hc''; cases hc''
          rw [hn] at hni; cases hni
  | nil =>
    rcases h with ⟨hs, -, -⟩ | ⟨hl, -⟩
    · obtain ⟨s', s'', tgt, b', ht, hfind, hp, rfl⟩ := Equiv.Whole.RunHypF3Loop.vstep_jump_inv hc hs
      have hd : b.blk_code.drop k = [] := by rw [← hcode, hc]
      rw [hterm] at ht
      rw [hbm] at hfind
      obtain ⟨hb', hI'⟩ := hJ F b k ⟨fr, [], s, log⟩ tgt b' s' s'' hb rfl hc hd hterm hbm hIk ht hfind hp hg
      refine ⟨rfl, hbm, b', hb', 0, rfl, rfl, ?_⟩
      simp only [hbm]
      exact hI'
    · exfalso
      cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem tinvN_steps {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (hI : TplInstrN L I)
    (hL : TplLib L I) (hJ : TplJump L I) {F : FTab} {x y : VPos} (hx : TInv L I x) (h : VSteps6 (lower p) F x y) :
    TInv L I y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (tinvN_step hI hL hJ hx h1)

/-- **`RunHypTplF6.reach6_tpl` with `TplInstrN`.** -/
theorem reach6_tplN (L : Layout p) (I : block dtyp → Nat → VPos → Prop) (hE : TplEntry L I)
    (hI : TplInstrN L I) (hL : TplLib L I) (hJ : TplJump L I) : ∀ F x, Reach6 p F x → TInv L I x := by
  intro F x hR
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, ha, hP⟩ := hR
  refine tinvN_steps hI hL hJ ?_ hs
  have hI0 := hE F fv a s0 x0 he ha hP
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, -, -, -, rfl⟩ := he
  rw [L.defs] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [L.find0] at hb; cases hb
  exact ⟨rfl, rfl, L.b0, L.mem0, 0, rfl, rfl, hI0⟩

/-- A `TplInstr` is a `TplInstrN`. -/
theorem TplInstr.n {L : Layout p} {I : block dtyp → Nat → VPos → Prop} (h : TplInstr L I) : TplInstrN L I :=
  fun F b k x i c s' log' hb hcs hc hd _ hI hr hla hg => h F b k x i c s' log' hb hcs hc hd hI hr hla hg

end tplN

/-! ## The table -/

/-- Keys below some `B < n`. -/
def KBn (n : Nat) (x : VPos) : Prop :=
  ∃ B, 1 ≤ B ∧ B < n ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B

/-- **`%y` is the start `a` of its own `malloc(8)` block `aid`**: logged at `⟨a, 8, mallocAlign⟩`,
its 8 bytes owned by `aid`. -/
def Blk (y : raw_id) (x : VPos) (a : Z) (aid : N) : Prop :=
  Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    0 < a.toInt ∧ a.toInt < 2 ^ 40 ∧ (8 : Int) ∣ a.toInt ∧
    x.log aid = some ⟨a, size8N, GlueF4.mallocAlign⟩ ∧
    ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) = some (mb, some aid)

/-- After the first `malloc`: `%p` is a `Blk` whose `aid` is at most the provenance counter. -/
def One (x : VPos) : Prop :=
  ∃ a aid, Blk pId x a aid ∧ aid.toNat ≤ x.st.1.state_provenance.toNat

/-- After both `malloc`s: `%p` and `%q` are `Blk`s, `%p`'s block below `%q`'s. -/
def Two (x : VPos) : Prop :=
  ∃ ap aidp aq aidq, Blk pId x ap aidp ∧ Blk qId x aq aidq ∧ ap.toInt + 8 ≤ aq.toInt

/-- None of the 4 bytes at `%y`'s address is a pointer byte. -/
def NoPtr4 (y : raw_id) (x : VPos) : Prop :=
  ∀ (a : Z) (aid : N), Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) →
    ∀ j : Nat, j < 4 → ∀ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (o : Option N),
      read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) ≠ some (BYTE_Pointer pp idx, o)

/-- `%y` points at its logged `malloc(8)` base. -/
def Lg (y : raw_id) (x : VPos) : Prop :=
  ∃ a aid, Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
    x.log aid = some ⟨a, size8N, GlueF4.mallocAlign⟩

/-- **`witness_ret.ll`'s table**, at index `k` of its single block (module docstring). -/
def WRJ (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  (k = 0 → KBn 200 x) ∧ (k = 1 → KBn 216 x ∧ One x) ∧ (2 ≤ k → k ≤ 7 → Two x) ∧
    (3 ≤ k → k ≤ 6 → NoPtr4 pId x) ∧ (4 ≤ k → k ≤ 6 → NoPtr4 qId x) ∧
    (7 ≤ k → k ≤ 8 → Lg pId x ∧ Lg qId x)

/-! ## Transfer lemmas -/

/-- A `Blk` survives a step that keeps `%y`, the log and its 8 bytes' owners. -/
theorem blk_of {y : raw_id} {x x' : VPos} {a : Z} {aid : N} (h : Blk y x a aid)
    (hl : Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st)) (hg : x'.log = x.log)
    (hb : ∀ j : Nat, j < 8 → ∀ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) = some (mb, some aid) →
      ∃ mb', read_byte_raw_mem (Equiv.Ops.memV x'.st.1) (Z.ofInt (a.toInt + j)) = some (mb', some aid)) :
    Blk y x' a aid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hl.trans h1, h2, h3, h4, by rw [hg]; exact h5, fun j hj => ?_⟩
  obtain ⟨mb, hm⟩ := h6 j hj
  exact hb j hj mb hm

/-- A `Blk` disjoint from a 4-byte write at `a` survives it. -/
theorem blk_keep {y : raw_id} {x x' : VPos} {b : Z} {aid : N} (h : Blk y x b aid)
    (hl : Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st)) (hg : x'.log = x.log) {a : Z}
    (hout : ∀ z : Z, z.toInt < a.toInt ∨ a.toInt + 4 ≤ z.toInt →
      read_byte_raw_mem (Equiv.Ops.memV x'.st.1) z = read_byte_raw_mem (Equiv.Ops.memV x.st.1) z)
    (hd : b.toInt + 8 ≤ a.toInt ∨ a.toInt + 4 ≤ b.toInt) : Blk y x' b aid :=
  blk_of h hl hg fun j hj mb hm => ⟨mb, by rw [hout _ (by rw [Z.toInt_ofInt]; omega)]; exact hm⟩

/-- The `Blk` written at its first 4 bytes, by its own owner, survives the write. -/
theorem blk_self {y : raw_id} {x x' : VPos} {a : Z} {aid : N} (h : Blk y x a aid)
    (hl : Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st)) (hg : x'.log = x.log)
    (hin : ∀ j : Nat, j < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x'.st.1) (Z.ofInt (a.toInt + j)) =
      some (mb, some aid) ∧ ∀ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N), mb ≠ BYTE_Pointer pp idx)
    (hout : ∀ z : Z, z.toInt < a.toInt ∨ a.toInt + 4 ≤ z.toInt →
      read_byte_raw_mem (Equiv.Ops.memV x'.st.1) z = read_byte_raw_mem (Equiv.Ops.memV x.st.1) z) :
    Blk y x' a aid :=
  blk_of h hl hg fun j hj mb hm => by
    by_cases hj4 : j < 4
    · obtain ⟨mb', h1, -⟩ := hin j hj4
      exact ⟨mb', h1⟩
    · exact ⟨mb, by rw [hout _ (by rw [Z.toInt_ofInt]; omega)]; exact hm⟩

/-- A `Blk` survives a step that keeps the memory. -/
theorem blk_mem {y : raw_id} {x x' : VPos} {a : Z} {aid : N} (h : Blk y x a aid)
    (hl : Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st)) (hg : x'.log = x.log)
    (hm : Equiv.Ops.memV x'.st.1 = Equiv.Ops.memV x.st.1) : Blk y x' a aid :=
  blk_of h hl hg fun _ _ mb h => ⟨mb, by rw [hm]; exact h⟩

theorem ptr_inj {a a' : Z} {aid aid' : N}
    (h : some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid'])))) :
    a = a' ∧ aid = aid' := by
  cases h
  exact ⟨rfl, rfl⟩

/-- After the write: the 4 written bytes are not pointer bytes. -/
theorem noPtr4_self {y : raw_id} {x' : VPos} {a : Z} {aid : N}
    (hy : Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hin : ∀ j : Nat, j < 4 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x'.st.1) (Z.ofInt (a.toInt + j)) =
      some (mb, some aid) ∧ ∀ (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N), mb ≠ BYTE_Pointer pp idx) :
    NoPtr4 y x' := by
  intro a' aid' hy' j hj pp idx o he
  obtain ⟨rfl, rfl⟩ := ptr_inj (hy.symm.trans hy')
  obtain ⟨mb, h1, h2⟩ := hin j hj
  rw [h1] at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  exact h2 pp idx he.1

/-- `NoPtr4` at `b` survives a 4-byte write at `a` disjoint from `[b, b+4)`. -/
theorem noPtr4_keep {y : raw_id} {x x' : VPos} {b : Z} {aid : N}
    (hy : Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (b, some [aid]))))
    (hl : Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st)) (h : NoPtr4 y x) {a : Z}
    (hout : ∀ z : Z, z.toInt < a.toInt ∨ a.toInt + 4 ≤ z.toInt →
      read_byte_raw_mem (Equiv.Ops.memV x'.st.1) z = read_byte_raw_mem (Equiv.Ops.memV x.st.1) z)
    (hd : b.toInt + 4 ≤ a.toInt ∨ a.toInt + 4 ≤ b.toInt) : NoPtr4 y x' := by
  intro a' aid' hy' j hj pp idx o he
  rw [hl, hy] at hy'
  obtain ⟨rfl, rfl⟩ := ptr_inj hy'
  rw [hout _ (by rw [Z.toInt_ofInt]; omega)] at he
  exact h _ _ hy j hj pp idx o he

/-- `NoPtr4` survives a step that keeps `%y` and the memory. -/
theorem noPtr4_mem {y : raw_id} {x x' : VPos} (h : NoPtr4 y x)
    (hl : Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st))
    (hm : Equiv.Ops.memV x'.st.1 = Equiv.Ops.memV x.st.1) : NoPtr4 y x' := by
  intro a aid hy j hj pp idx o he
  rw [hl] at hy; rw [hm] at he
  exact h a aid hy j hj pp idx o he

theorem lg_of_blk {y : raw_id} {x : VPos} {a : Z} {aid : N} (h : Blk y x a aid) : Lg y x :=
  ⟨a, aid, h.1, h.2.2.2.2.1⟩

set_option maxRecDepth 100000 in
theorem wr_loadMd : ∀ i ∈ witness_retB0.blk_code, Equiv.Corr.loadMdNone i.2 = true := by decide +kernel

/-! ## The non-call steps (`k = 2 .. 6`) -/

set_option maxRecDepth 10000 in
/-- **`TplInstrN`**: the two `store`s, the two `load`s and the `add` keep the table. -/
theorem wrJ_instr : TplInstrN wrL WRJ := by
  intro F b k x i c s' log' hb hcs hc hd hnc hI hr hla hg
  have hb0 : b = witness_retB0 := List.mem_singleton.1 hb
  subst hb0
  have hi : i ∈ witness_retB0.blk_code := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self ..)
  have hlm : Equiv.Corr.loadMdNone i.2 = true := wr_loadMd i hi
  obtain ⟨-, -, hI2, hI3, hI4, -⟩ := hI
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hd
  have hpa : aId ≠ pId := by decide
  have hqa : aId ≠ qId := by decide
  have hpb : bId ≠ pId := by decide
  have hqb : bId ≠ qId := by decide
  have hps : AAWitnessRetNoObs.sId ≠ pId := by decide
  have hqs : AAWitnessRetNoObs.sId ≠ qId := by decide
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [isCall] at hnc
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [isCall] at hnc
  · -- k = 2: `store i32 40, ptr %p`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, hQ, hpq⟩ := hI2 (by omega) (by omega)
    obtain ⟨hl, hloc, -, hin, hout, -, -⟩ := wr_store_res (Or.inl rfl) hP.1 (by have := hP.2.2.2.1; omega)
      (fun j hj => hP.2.2.2.2.2 j (by omega)) hr hla
    have hlp : Maps.lookup pId (locals s') = Maps.lookup pId (locals x.st) := by rw [hloc]
    have hlq : Maps.lookup qId (locals s') = Maps.lookup qId (locals x.st) := by rw [hloc]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => ⟨ap, aidp, aq, aidq,
      blk_self (x' := ⟨_, [], s', log'⟩) hP hlp hl hin hout,
      blk_keep (x' := ⟨_, [], s', log'⟩) hQ hlq hl hout (Or.inr (by omega)), hpq⟩,
      fun _ _ => noPtr4_self (x' := ⟨_, [], s', log'⟩) (hlp.trans hP.1) hin,
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · -- k = 3: `store i32 2, ptr %q`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, hQ, hpq⟩ := hI2 (by omega) (by omega)
    have hNP := hI3 (by omega) (by omega)
    obtain ⟨hl, hloc, -, hin, hout, -, -⟩ := wr_store_res (Or.inr rfl) hQ.1 (by have := hQ.2.2.2.1; omega)
      (fun j hj => hQ.2.2.2.2.2 j (by omega)) hr hla
    have hlp : Maps.lookup pId (locals s') = Maps.lookup pId (locals x.st) := by rw [hloc]
    have hlq : Maps.lookup qId (locals s') = Maps.lookup qId (locals x.st) := by rw [hloc]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => ⟨ap, aidp, aq, aidq,
      blk_keep (x' := ⟨_, [], s', log'⟩) hP hlp hl hout (Or.inl hpq),
      blk_self (x' := ⟨_, [], s', log'⟩) hQ hlq hl hin hout, hpq⟩,
      fun _ _ => noPtr4_keep (x' := ⟨_, [], s', log'⟩) hP.1 hlp hNP hout (Or.inl (by omega)),
      fun _ _ => noPtr4_self (x' := ⟨_, [], s', log'⟩) (hlq.trans hQ.1) hin,
      fun h => absurd h (by omega)⟩
  · -- k = 4: `%a = load i32, ptr %p`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, hQ, hpq⟩ := hI2 (by omega) (by omega)
    have hNP := hI3 (by omega) (by omega)
    have hNQ := hI4 (by omega) (by omega)
    obtain ⟨v, rfl, rfl⟩ := wr_load_res hlm hP.1 hr hla
    have hlp : Maps.lookup pId (locals (withLocals x.st (Maps.add aId v (locals x.st)))) =
        Maps.lookup pId (locals x.st) := by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hpa]
    have hlq : Maps.lookup qId (locals (withLocals x.st (Maps.add aId v (locals x.st)))) =
        Maps.lookup qId (locals x.st) := by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hqa]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => ⟨ap, aidp, aq, aidq,
      blk_mem (x' := ⟨_, [], _, x.log⟩) hP hlp rfl rfl, blk_mem (x' := ⟨_, [], _, x.log⟩) hQ hlq rfl rfl, hpq⟩,
      fun _ _ => noPtr4_mem (x' := ⟨_, [], _, x.log⟩) hNP hlp rfl,
      fun _ _ => noPtr4_mem (x' := ⟨_, [], _, x.log⟩) hNQ hlq rfl, fun h => absurd h (by omega)⟩
  · -- k = 5: `%b = load i32, ptr %q`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, hQ, hpq⟩ := hI2 (by omega) (by omega)
    have hNP := hI3 (by omega) (by omega)
    have hNQ := hI4 (by omega) (by omega)
    obtain ⟨v, rfl, rfl⟩ := wr_load_res hlm hQ.1 hr hla
    have hlp : Maps.lookup pId (locals (withLocals x.st (Maps.add bId v (locals x.st)))) =
        Maps.lookup pId (locals x.st) := by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hpb]
    have hlq : Maps.lookup qId (locals (withLocals x.st (Maps.add bId v (locals x.st)))) =
        Maps.lookup qId (locals x.st) := by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hqb]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => ⟨ap, aidp, aq, aidq,
      blk_mem (x' := ⟨_, [], _, x.log⟩) hP hlp rfl rfl, blk_mem (x' := ⟨_, [], _, x.log⟩) hQ hlq rfl rfl, hpq⟩,
      fun _ _ => noPtr4_mem (x' := ⟨_, [], _, x.log⟩) hNP hlp rfl,
      fun _ _ => noPtr4_mem (x' := ⟨_, [], _, x.log⟩) hNQ hlq rfl, fun h => absurd h (by omega)⟩
  · -- k = 6: `%s = add i32 %a, %b`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, hQ, hpq⟩ := hI2 (by omega) (by omega)
    obtain ⟨v, rfl, rfl⟩ := wr_add_res hr hla
    have hlp : Maps.lookup pId (locals (withLocals x.st (Maps.add AAWitnessRetNoObs.sId v (locals x.st)))) =
        Maps.lookup pId (locals x.st) := by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hps]
    have hlq : Maps.lookup qId (locals (withLocals x.st (Maps.add AAWitnessRetNoObs.sId v (locals x.st)))) =
        Maps.lookup qId (locals x.st) := by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hqs]
    have hP' := blk_mem (x' := ⟨{ x.top with code := c }, [], _, x.log⟩) hP hlp rfl rfl
    have hQ' := blk_mem (x' := ⟨{ x.top with code := c }, [], _, x.log⟩) hQ hlq rfl rfl
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun _ _ => ⟨ap, aidp, aq, aidq, hP', hQ', hpq⟩, fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ _ => ⟨lg_of_blk hP', lg_of_blk hQ'⟩⟩
  · rcases k with _ | _ | k
    · simp only [List.drop, List.cons.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      simp [isCall] at hnc
    · simp only [List.drop, List.cons.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      simp [isCall] at hnc
    · simp at hd

end Equiv.Whole.AAWitnessRetTplFacts
