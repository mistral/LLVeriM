import Equiv.Whole.F6
import Equiv.Whole.RelF5Det
import Equiv.Ops.FloatCandsMem

/-!
# F6's witness oracle: the reads lemmas

Lemmas over `oracleOf6` (`Whole/F6.lean`), for the proof of `equiv_F6`. Nothing here changes a
definition of `F6.lean`.

1. **Generic layer over `Req6`** (`RelF5Reads`'s over `Req`, copied with `Req → Req6`, as
   `F6.lean`'s `ReadsTo6`/`runAns6` are; open point 4 of `F6.lean`): `OracleFrom6`, `ReadsDet6`,
   `ReadsOk6`; the tick lemma `oracleFrom6_step`, the hand-off `oracleFrom6_handoff`,
   `readsDet6_of_det`, `oracleFrom6_runAns6` (the witness answers the runs from its entry, at any
   offset) and `runAns6_ne_one` (`LibOk`'s internal half).
2. **Determinism of F6's machine**: `VStep6.s5` (a `VStep6` step is an `RelF5.S5` step: they differ
   only in `LibHeadOK` versus `¬ NoLibHead` on the library branch, and `LibHeadOK` at a library step's
   head implies `¬ NoLibHead`), so `vstep6_det` on an `InF6` program (`nodup_of_inF6`: `fxfr?`'s
   `names.Nodup`), and `readsDet6_VStep6`.
3. **The entry**: `entry6_s0` / `entry6_args` (every `Entry6` witness has the same entry state and
   arguments, `PinF4`'s `VPre` and `GlueF4.vpre_det`), so `initAns6` does not depend on the chosen
   entry (`entry6_initAns6`); `oracleOf6_entry` unfolds `oracleOf6` at its chosen entry, and
   `oracleFrom6_oracleOf6` gives the hand-off invariant at the chosen entry's `x0`, from counter
   `(initAns6 …).length`.
4. **`opReqs_ok`**: every NaN request of an F5 operation is well formed (`Req6.Ok`): Vellvm's result
   is one of LLVM2Lean's candidates (`FloatCands.fbin64_mem`/`fbin32_mem`, `fpext_nan_mem`/
   `fptrunc_nan_mem`, and `FConv.fpcastCands_nonNaN` with `fpext_bits`/`fptrunc_bits` off NaN).
   This is D-0011's `vellvm_mem_cands` at `oracleOf6`'s requests, unconditionally.
5. **The run's answers are not `1`** (`oracleOf6_run_ne_one`): `rq6_ok` (a placement satisfies
   `PlaceOk` by `AddrAdmissible`'s `¬ BadPlace`, so it is not `1`), `readsOk6_entry`.
6. **`LibOk`** (`libOk_oracleOf6`): `oracleOf6` is a `LibOk` oracle under `AddrAdmissible` and two
   hypotheses left as open obligations: `HeadsEval6` along the run (the `alloca`/`malloc` heads
   evaluate) and `GenvNeOne` at the entry (no entry address is `1`; every key is
   above `build_main_args`'s key `8`, not yet carried through `build_global_environment`).
7. **Examples** (rule 6): the literal `fdiv double 0.0, 0.0` reads one well-formed NaN answer, a
   non-NaN `fadd` reads none; mutation: `.place 1` is not `Ok`.
-/

namespace Equiv.Whole.F6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Numeric
open Equiv.Whole.RunHypF3 (FTab VPos VStep CallPin)
open Equiv.Whole.GlueF4 (NoLibHead LibHeadOK LibCallStep)
open Equiv.Ops.FOracle (OracleAt pickAns_ne_one)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The generic layer over `Req6` -/

section Generic
universe u
variable {α : Type u} (S : α → α → Prop) (Rq : α → List Req6)

/-- The answers of a list of requests, in order. -/
def ansList6 (rs : List Req6) : List Nat := rs.map Req6.ans

/-- **The oracle answers the run from `x` from counter `k`** (`RelF5.OracleFrom` over `Req6`). -/
def OracleFrom6 (o : FVM.Orc) (x : α) (k : Nat) : Prop :=
  ∀ rs z, ReadsTo6 S Rq x rs z → ∀ j (hj : j < rs.length), o.int (k + j) = rs[j].ans

/-- **The runs from `x0` make prefix-comparable requests** (`RelF5.ReadsDet` over `Req6`). -/
def ReadsDet6 (x0 : α) : Prop :=
  ∀ rs z rs' z', ReadsTo6 S Rq x0 rs z → ReadsTo6 S Rq x0 rs' z' → rs <+: rs' ∨ rs' <+: rs

/-- **Every request of a run from `x0` is well formed** (`Req6.Ok`). -/
def ReadsOk6 (x0 : α) : Prop :=
  ∀ rs z, ReadsTo6 S Rq x0 rs z → ∀ r ∈ rs, r.Ok

end Generic

section GenericLemmas
universe u
variable {α : Type u} {S : α → α → Prop} {Rq : α → List Req6}

/-- **The tick lemma**: one step from `x` moves the counter past the step's own requests. -/
theorem oracleFrom6_step {o : FVM.Orc} {x y : α} {k : Nat} (h : OracleFrom6 S Rq o x k)
    (hs : S x y) : OracleFrom6 S Rq o y (k + (Rq x).length) := by
  intro rs z hr j hj
  have := h _ _ (ReadsTo6.step hs hr) ((Rq x).length + j) (by simp; omega)
  rw [show k + ((Rq x).length + j) = k + (Rq x).length + j by omega] at this
  rw [this, List.getElem_append_right (by omega)]
  simp

/-- **The hand-off**: at a state whose internal counter is `k`, the step's own requests are
`OracleAt`. -/
theorem oracleFrom6_handoff {H : Type} {o : FVM.Orc} {x y : α} {k : Nat}
    (h : OracleFrom6 S Rq o x k) (hs : S x y) {s : LLVM2Lean.IR.StG H}
    (ht : FVM.HasTicks.tick s .int = k) : OracleAt o s (ansList6 (Rq x)) := by
  intro j hj
  have hj' : j < (Rq x).length := by simpa [ansList6] using hj
  have := h _ _ (ReadsTo6.step hs (ReadsTo6.refl y)) j (by simpa using hj')
  rw [ht, this]
  simp [ansList6]

/-- **A deterministic machine is request-deterministic** (`RelF5.readsDet_of_det`). -/
theorem readsDet6_of_det {x0 : α}
    (hdet : ∀ x y y', (∃ rs, ReadsTo6 S Rq x0 rs x) → S x y → S x y' → y = y') :
    ReadsDet6 S Rq x0 := by
  intro rs z rs' z' h h'
  induction h generalizing rs' with
  | refl x => exact .inl (List.nil_prefix)
  | @step x y z rs hs hr ih =>
    cases h' with
    | refl => exact .inr (List.nil_prefix)
    | @step _ y' _ rs'' hs' hr' =>
      obtain rfl := hdet _ _ _ ⟨[], .refl _⟩ hs hs'
      have hdet' : ∀ a b b', (∃ rs, ReadsTo6 S Rq y rs a) → S a b → S a b' → b = b' :=
        fun a b b' ⟨rs0, h0⟩ => hdet a b b' ⟨_, .step hs h0⟩
      rcases ih hdet' rs'' hr' with hp | hp
      · exact .inl ((List.prefix_append_right_inj _).2 hp)
      · exact .inr ((List.prefix_append_right_inj _).2 hp)

/-- **`runAns6` answers the runs from `x0`**: under `ReadsDet6`, the `j`-th request of every run
from `x0` is answered by `runAns6 … x0 j`. -/
theorem runAns6_eq {x0 : α} (hD : ReadsDet6 S Rq x0) {rs : List Req6} {z : α}
    (hr : ReadsTo6 S Rq x0 rs z) (j : Nat) (hj : j < rs.length) :
    runAns6 S Rq x0 j = rs[j].ans := by
  have hex : ∃ rs z, ReadsTo6 S Rq x0 rs z ∧ j < rs.length := ⟨rs, z, hr, hj⟩
  unfold runAns6
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨z', hr', hj'⟩ := Classical.choose_spec hex
  congr 1
  rcases hD _ _ _ _ hr' hr with hp | hp
  · exact hp.getElem hj'
  · exact (hp.getElem hj).symm

/-- **The witness answers the runs from `x0`, at an offset**: an oracle whose internal answers from
`k` on are `runAns6 … x0` answers the runs from `x0` from counter `k`. -/
theorem oracleFrom6_runAns6 {x0 : α} (hD : ReadsDet6 S Rq x0) {o : FVM.Orc} {k : Nat}
    (ho : ∀ j, o.int (k + j) = runAns6 S Rq x0 j) : OracleFrom6 S Rq o x0 k := by
  intro rs z hr j hj
  rw [ho, runAns6_eq hD hr j hj]

/-- A well-formed request's answer is not `1`. -/
theorem Req6.ans_ne_one {r : Req6} (h : r.Ok) : r.ans ≠ 1 := by
  cases r with
  | base r =>
    cases r with
    | nan cs i => exact pickAns_ne_one cs h
    | free => simp [Req6.ans, Equiv.Ops.FOracle.Req.ans]
  | place c => exact h

/-- **No answer of `runAns6` is `1`** when every request of a run from `x0` is well formed. -/
theorem runAns6_ne_one {x0 : α} (hOk : ReadsOk6 S Rq x0) (n : Nat) : runAns6 S Rq x0 n ≠ 1 := by
  unfold runAns6
  split
  · rename_i hex
    obtain ⟨z', hr', hj'⟩ := Classical.choose_spec hex
    exact Req6.ans_ne_one (hOk _ _ hr' _ (List.getElem_mem hj'))
  · simp

/-- `ReadsOk6` from a per-step condition: every position a run from `x0` reaches makes well-formed
requests. -/
theorem readsOk6_of {x0 : α} (hok : ∀ x, (∃ rs, ReadsTo6 S Rq x0 rs x) → ∀ r ∈ Rq x, r.Ok) :
    ReadsOk6 S Rq x0 := by
  intro rs z h
  induction h with
  | refl x => intro r hr; cases hr
  | @step x y z rs hs hr ih =>
    intro r hmem
    rcases List.mem_append.1 hmem with h1 | h1
    · exact hok x ⟨[], .refl _⟩ r h1
    · exact ih (fun a ⟨rs0, h0⟩ => hok a ⟨_, .step hs h0⟩) r h1

end GenericLemmas

/-! ## 2. Determinism of F6's machine -/

section Det
variable {q : mcfg dtyp} {F : FTab} {x y y' : VPos}

/-- `LibHeadOK` at a library step's head rules out `NoLibHead`. -/
theorem not_noLibHead_of_lib (hl : LibCallStep F x y) (hok : LibHeadOK q x) : ¬ NoLibHead q x := by
  intro hn
  cases hl with
  | intr fr i c cs s s' log log' n hc hi _ _ =>
    have := (hn i c hc).1
    rw [hi] at this; cases this
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc _ hi _ _ =>
    have h1 := (hn i c hc).2
    have h2 := hok i c hc hi
    rw [h1] at h2; cases h2

/-- **A `VStep6` step is an `S5` step** (F5's machine, `RelF5Det`). -/
theorem VStep6.s5 (h : VStep6 q F x y) : Equiv.Whole.RelF5.S5 q F x y := by
  obtain ⟨hA, hg⟩ := h
  refine ⟨hA.imp id (fun ⟨hl, hok⟩ => ⟨hl, not_noLibHead_of_lib hl hok⟩), hg⟩

/-- The definitions of an `InF6` program have distinct names (`fxfr?`'s `names.Nodup`). -/
theorem nodup_of_inF6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    ((Equiv.Corr.lower p).m_definitions.map (fun d => dc_name (df_prototype d))).Nodup := by
  have h := hp
  unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn := h.1.1.1.2
  have h1 : (Equiv.Fragment.defNames p).Nodup :=
    (List.nodup_append.1 (List.nodup_append.1 hn).1).1
  have h2 := Equiv.Corr.Lower.defNamesD_lower p
  unfold Equiv.Corr.defNamesD at h2
  rw [← h2] at h1
  exact h1

/-- **F6's machine is deterministic** on an `InF6` program. -/
theorem vstep6_det {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (h1 : VStep6 (Equiv.Corr.lower p) F x y) (h2 : VStep6 (Equiv.Corr.lower p) F x y') : y = y' :=
  Equiv.Whole.RelF5.S5_det (nodup_of_inF6 hp) h1.s5 h2.s5

/-- **`ReadsDet6` for F6's machine is a lemma**: on an `InF6` program, the runs of `VStep6` from
any `x0` make prefix-comparable requests, whatever the request map. -/
theorem readsDet6_VStep6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (Rq : VPos → List Req6) (x0 : VPos) : ReadsDet6 (VStep6 (Equiv.Corr.lower p) F) Rq x0 :=
  readsDet6_of_det (fun _ _ _ _ h1 h2 => vstep6_det hp h1 h2)

end Det

/-! ## 3. The entry -/

section Entry
/-- Every `Entry6` witness has the same entry state (`PinF4`'s `VPre`, `GlueF4.vpre_det`). -/
theorem entry6_s0 {p : Equiv.Fragment.Prog} {e e' : FTab × dvalue × List (dtyp × dvalue) × Vellvm.Semantics.InterpretationStack.FusedS × VPos}
    (h : Entry6 p e) (h' : Entry6 p e') : e.2.2.2.1 = e'.2.2.2.1 :=
  Equiv.Whole.GlueF4.vpre_det h.2.2.2.2.2.1 h'.2.2.2.2.2.1

/-- Every `Entry6` witness has the same `main` arguments (`PinF4`: `mainArgs`). -/
theorem entry6_args {p : Equiv.Fragment.Prog} {e e' : FTab × dvalue × List (dtyp × dvalue) × Vellvm.Semantics.InterpretationStack.FusedS × VPos}
    (h : Entry6 p e) (h' : Entry6 p e') : e.2.2.1 = e'.2.2.1 :=
  h.2.2.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.2.2.symm

/-- `initAns6` does not depend on the chosen entry. -/
theorem entry6_initAns6 {p : Equiv.Fragment.Prog} (m : LLVM2Lean.IR.Module)
    {e e' : FTab × dvalue × List (dtyp × dvalue) × Vellvm.Semantics.InterpretationStack.FusedS × VPos}
    (h : Entry6 p e) (h' : Entry6 p e') : initAns6 m e.2.2.2.1 = initAns6 m e'.2.2.2.1 := by
  rw [entry6_s0 h h']

/-- **`oracleOf6` at its chosen entry**: some entry `e` of `p`'s run is the one `oracleOf6` uses;
its internal answers are `initAns6` at `e`'s state, then `runAns6` of `VStep6` from `e`'s `x0`, and
its environment answers are `0`. -/
theorem oracleOf6_entry {p : Equiv.Fragment.Prog} (m : LLVM2Lean.IR.Module) (file : String)
    (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ (∀ n, (oracleOf6 p m file).int n =
        if n < (initAns6 m e.2.2.2.1).length then (initAns6 m e.2.2.2.1).getD n 0
        else runAns6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 (n - (initAns6 m e.2.2.2.1).length)) ∧
      ∀ n, (oracleOf6 p m file).env n = 0 := by
  refine ⟨Classical.choose h, Classical.choose_spec h, fun n => ?_, fun n => ?_⟩ <;>
    simp only [oracleOf6, h, ↓reduceDIte]
  by_cases hn : n < (initAns6 m (Classical.choose h).2.2.2.1).length <;> simp only [hn, ↓reduceIte]

/-- Without an entry, `oracleOf6` is the zero oracle. -/
theorem oracleOf6_none {p : Equiv.Fragment.Prog} (m : LLVM2Lean.IR.Module) (file : String)
    (h : ¬ ∃ e, Entry6 p e) : oracleOf6 p m file = FVM.Orc.zero := by
  simp only [oracleOf6, h, ↓reduceDIte]

/-- **The witness answers F6's run from the chosen entry**: on an `InF6` program, `oracleOf6`'s
internal answers from counter `(initAns6 …).length` answer every `VStep6` run from the chosen
entry's `x0`; the first `(initAns6 …).length` answers are `initAns6`. -/
theorem oracleFrom6_oracleOf6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6 p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 (oracleOf6 p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length := by
  obtain ⟨e, he, hint, -⟩ := oracleOf6_entry m file h
  refine ⟨e, he, fun j hj => ?_, oracleFrom6_runAns6 (readsDet6_VStep6 hp _ _) fun j => ?_⟩
  · rw [hint, if_pos hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  · rw [hint, if_neg (by omega), Nat.add_sub_cancel_left]

end Entry

/-! ## 4. `opReqs_ok` -/

section OpReqs

open Equiv.Ops.FloatRound (AOp)
open Equiv.Bridge.Float (toBits64 toBits32)

theorem ftyOf_some {dt : dtyp} {f : LLVM2Lean.IR.FTy} (h : ftyOf dt = some f) :
    (dt = DTYPE_Base (DTYPE_FP .FP_float) ∧ f = .float) ∨
      (dt = DTYPE_Base (DTYPE_FP .FP_double) ∧ f = .double) := by
  unfold ftyOf at h
  split at h
  · rename_i fp
    cases fp <;> simp [Equiv.Corr.fpArith?] at h <;> subst h <;> simp
  · cases h

theorem fbitsAt_double {v : dvalue} {x : BitVec 64} (h : fbitsAt .double v = some x) :
    ∃ g, v = DVALUE_Base (DVALUE_Double g) ∧ x = toBits64 g := by
  cases v <;> try simp [fbitsAt] at h
  rename_i b
  cases b <;> simp at h
  exact ⟨_, rfl, (Option.some.inj h).symm⟩

theorem fbitsAt_float {v : dvalue} {x : BitVec 32} (h : fbitsAt .float v = some x) :
    ∃ g, v = DVALUE_Base (DVALUE_Float g) ∧ x = toBits32 g := by
  cases v <;> try simp [fbitsAt] at h
  rename_i b
  cases b <;> simp at h
  exact ⟨_, rfl, (Option.some.inj h).symm⟩

theorem fbinopTr_some {fop : fbinop} {op : LLVM2Lean.IR.FBinOp} (h : Equiv.Corr.fbinopTr fop = some op) :
    ∃ a : AOp, fop = a.v ∧ op = a.l := by
  cases fop <;> simp [Equiv.Corr.fbinopTr] at h <;> subst h
  · exact ⟨.add, rfl, rfl⟩
  · exact ⟨.sub, rfl, rfl⟩
  · exact ⟨.mul, rfl, rfl⟩
  · exact ⟨.div, rfl, rfl⟩


theorem nanReq_ok {w : Nat} {cs : List (BitVec w)} {rb : BitVec w} (h : rb ∈ cs) :
    ∀ r ∈ nanReq cs rb, r.Ok := by
  intro r hr
  unfold nanReq at hr
  split at hr
  · simp only [List.mem_singleton] at hr
    subst hr
    exact List.idxOf_lt_length_of_mem h
  · cases hr

theorem fbin_mem {dt : dtyp} {f : LLVM2Lean.IR.FTy} {fop : fbinop} {op : LLVM2Lean.IR.FBinOp}
    {v1 v2 r : dvalue} {x y rb : BitVec f.width} (hf : ftyOf dt = some f)
    (hop : Equiv.Corr.fbinopTr fop = some op) (h1 : fbitsAt f v1 = some x)
    (h2 : fbitsAt f v2 = some y) (he : eval_fop fop dt v1 v2 = raise_ret r)
    (hr : fbitsAt f r = some rb) :
    rb ∈ LLVM2Lean.IR.fbinCands ({} : LLVM2Lean.IR.FpCfg).nan op {} f x y := by
  obtain ⟨a, rfl, rfl⟩ := fbinopTr_some hop
  rcases ftyOf_some hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨g1, rfl, rfl⟩ := fbitsAt_float h1
    obtain ⟨g2, rfl, rfl⟩ := fbitsAt_float h2
    rw [Equiv.Sim.InstrFloat.eval_fop32] at he
    cases he
    obtain ⟨g, hg, rfl⟩ := fbitsAt_float hr
    cases hg
    exact Equiv.Ops.FloatCands.fbin32_mem a _ {} rfl rfl g1 g2
  · obtain ⟨g1, rfl, rfl⟩ := fbitsAt_double h1
    obtain ⟨g2, rfl, rfl⟩ := fbitsAt_double h2
    rw [Equiv.Sim.InstrFloat.eval_fop64] at he
    cases he
    obtain ⟨g, hg, rfl⟩ := fbitsAt_double hr
    cases hg
    exact Equiv.Ops.FloatCands.fbin64_mem a _ {} rfl rfl g1 g2

open Vellvm.Semantics.Operations in
theorem fpcast_mem {c : pure_conversion} {dt dt' : dtyp} {s d : LLVM2Lean.IR.FTy} {v r : dvalue}
    {x : BitVec s.width} {rb : BitVec d.width}
    (hc : (match c with | Fpext _ | Fptrunc _ => true | _ => false) = true)
    (hs : ftyOf dt = some s) (hd : ftyOf dt' = some d) (hx : fbitsAt s v = some x)
    (he : convert_pure c dt v dt' = raise_ret r) (hr : fbitsAt d r = some rb) :
    rb ∈ LLVM2Lean.IR.fpcastCands ({} : LLVM2Lean.IR.FpCfg).nan {} s d x := by
  rcases ftyOf_some hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ftyOf_some hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨g, rfl, rfl⟩ := fbitsAt_float hx
    cases c <;> simp [convert_pure, convert_pure_base, get_base_conversion_type] at hc he <;>
      cases he
  · obtain ⟨g, rfl, rfl⟩ := fbitsAt_float hx
    cases c <;> simp [convert_pure, convert_pure_base, get_base_conversion_type] at hc he
    cases he
    obtain ⟨g', hg, rfl⟩ := fbitsAt_double hr
    cases hg
    cases hn : Binary.is_nan 24 128 g
    · rw [Equiv.Ops.FConv.fpcastCands_nonNaN _ {} rfl rfl .float .double (toBits32 g) _
        (by rw [Equiv.Bridge.Float.isNaN_toBits32]; exact hn) (Equiv.Ops.FConv.fpext_bits _ g hn)]
      exact List.mem_singleton_self _
    · exact Equiv.Ops.FloatCands.fpext_nan_mem _ {} rfl rfl g hn
  · obtain ⟨g, rfl, rfl⟩ := fbitsAt_double hx
    cases c <;> simp [convert_pure, convert_pure_base, get_base_conversion_type] at hc he
    cases he
    obtain ⟨g', hg, rfl⟩ := fbitsAt_float hr
    cases hg
    cases hn : Binary.is_nan 53 1024 g
    · rw [Equiv.Ops.FConv.fpcastCands_nonNaN _ {} rfl rfl .double .float (toBits64 g) _
        (by rw [Equiv.Bridge.Float.isNaN_toBits64]; exact hn) (Equiv.Ops.FConv.fptrunc_bits _ g hn)]
      exact List.mem_singleton_self _
    · exact Equiv.Ops.FloatCands.fptrunc_nan_mem _ {} rfl rfl g hn
  · obtain ⟨g, rfl, rfl⟩ := fbitsAt_double hx
    cases c <;> simp [convert_pure, convert_pure_base, get_base_conversion_type] at hc he <;>
      cases he

theorem opReqs_ok (l : Vellvm.Semantics.Handlers.Local.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (e : exp dtyp) :
    ∀ r ∈ opReqs l genv e, r.Ok := by
  unfold opReqs
  split
  · split
    · split
      · split
        · exact nanReq_ok (fbin_mem ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
        · simp
      · simp
    · simp
  · simp only
    split
    · split
      · split
        · exact nanReq_ok (fpcast_mem ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
        · simp
      · simp
    · simp
  · simp

end OpReqs

/-! ## 5. The run's answers are not `1` -/

section RunOk

open Equiv.Whole.RunHypF3 (AllocaCount EvalTo nextAddr declAlign)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)

/-- `PlaceOk`'s last conjunct, at the answer `oracleOf6` gives (`Int.toNat`). -/
theorem placeOk_toNat_ne_one {σ : Vellvm.Semantics.Interfaces.Memory.state} {size align : Nat} {c : Int} (h : PlaceOk σ size align c) :
    c.toNat ≠ 1 := by
  obtain ⟨h0, -, -, -, h1⟩ := h
  omega

/-- **The requests of one position are well formed** (`Req6.Ok`) when `BadPlace` does not hold
there and the allocation's operands evaluate: the placement answers are Vellvm's addresses, which
`PlaceOk` keeps off `1`; `allocSucceeds`' read is answered `0`; the NaN reads are `opReqs_ok`.
`PlaceOk` is checked at LLVM2Lean's alignment `allocaAlignL` (an `alloca` without `align` takes
`Ty.prefAlign`, as the front end records it), so a Vellvm address that is only aligned to Vellvm's
smaller declared alignment (D-0050) is a `BadPlace`, not an answer. -/
theorem rq6_ok {F : FTab} {x : VPos} (hB : ¬ BadPlace F x)
    (hA : ∀ id t anns md c, x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c →
      ∃ n tl al, AllocaCount F anns x.st n ∧ Equiv.Bridge.toTy? t = some tl ∧
        allocaAlignL t anns = some al)
    (hM : ∀ t e, headMalloc x = some (t, e) →
      ∃ v vb, EvalTo F (some t) e x.st v ∧ dvalue_to_dvalue_base v = raise_ret vb) :
    ∀ r ∈ Rq6 x, r.Ok := by
  unfold Rq6
  split
  · rename_i id t anns md c hc
    obtain ⟨n, tl, al, hn, ht, hal⟩ := hA id t anns md c hc
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    show _ ≠ 1
    by_cases hP : PlaceOk x.st.1 (n.toNat * tl.allocSize) al (nextAddr x.st.1 (declAlign t anns).toNat)
    · exact placeOk_toNat_ne_one hP
    · exact absurd (.inl ⟨id, t, anns, md, c, n, tl, al, hc, hn, ht, hal, .inr hP⟩) hB
  · exact opReqs_ok _ _ _
  · split
    · rename_i hs
      obtain ⟨⟨t, e⟩, he⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨v, vb, hv, hvb⟩ := hM t e he
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact trivial
      · show _ ≠ 1
        by_cases hP : PlaceOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat mallocAlignL
            (nextAddr x.st.1 mallocAlign.toNat)
        · exact placeOk_toNat_ne_one hP
        · exact absurd (.inr ⟨t, e, v, vb, he, hv, hvb, hP⟩) hB
    · intro r hr; cases hr

/-- A run of `ReadsTo6` is a run of the machine. -/
theorem ReadsTo6.vsteps6 {q : mcfg dtyp} {F : FTab} {x z : VPos} {rs : List Req6}
    (h : ReadsTo6 (VStep6 q F) Rq6 x rs z) : VSteps6 q F x z := by
  induction h with
  | refl x => exact .refl x
  | step hs _ ih => exact .step hs ih

/-- A position the chosen entry's run reaches is a `Reach6` position. -/
theorem reach6_of_readsTo6 {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × Vellvm.Semantics.InterpretationStack.FusedS × VPos}
    (he : Entry6 p e) {rs : List Req6} {z : VPos}
    (h : ReadsTo6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 rs z) : Reach6 p e.1 z :=
  let ⟨ht, hv, h1, h2, h3, h4⟩ := he
  ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, ht, hv, h.vsteps6, h1, h2, h3, h4⟩

/-- **The allocation heads evaluate** at `x`: an `alloca` head has its element count and LLVM2Lean
type and alignment (`allocaAlignL`: its `align`, else `Ty.prefAlign`), a `malloc` head's size
operand evaluates. Both hold on every F6 position
(F6's `alloca`s are `align`-only of a memory type, `malloc`'s argument is a positive literal); stated
here as `rq6_ok`'s side condition, discharged per position. -/
def HeadsEval6 (F : FTab) (x : VPos) : Prop :=
  (∀ id t anns md c, x.top.code = ((IId id, INSTR_Alloca t anns), md) :: c →
      ∃ n tl al, AllocaCount F anns x.st n ∧ Equiv.Bridge.toTy? t = some tl ∧
        allocaAlignL t anns = some al) ∧
  (∀ t e, headMalloc x = some (t, e) →
      ∃ v vb, EvalTo F (some t) e x.st v ∧ dvalue_to_dvalue_base v = raise_ret vb)

/-- **Every request of the chosen entry's run is well formed** (`ReadsOk6`), from
`AddrAdmissible`'s `¬ BadPlace` on `Reach6` and `HeadsEval6` there. -/
theorem readsOk6_entry {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × Vellvm.Semantics.InterpretationStack.FusedS × VPos}
    (he : Entry6 p e) (hA : AddrAdmissible p) (hH : ∀ x, Reach6 p e.1 x → HeadsEval6 e.1 x) :
    ReadsOk6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6 e.2.2.2.2 :=
  readsOk6_of fun x ⟨_, hr⟩ =>
    have hR := reach6_of_readsTo6 he hr
    rq6_ok (hA.2 _ _ hR) (hH x hR).1 (hH x hR).2

/-- **`oracleOf6`'s answers past the initial ones are not `1`** (the run half of `LibOk`): on an
`InF6` program with `AddrAdmissible` and `HeadsEval6` along its run. -/
theorem oracleOf6_run_ne_one {p : Equiv.Fragment.Prog} (m : LLVM2Lean.IR.Module) (file : String)
    (hA : AddrAdmissible p)
    (hH : ∀ F x, Reach6 p F x → HeadsEval6 F x) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ ∀ n, (initAns6 m e.2.2.2.1).length ≤ n → (oracleOf6 p m file).int n ≠ 1 := by
  obtain ⟨e, he, hint, -⟩ := oracleOf6_entry m file h
  refine ⟨e, he, fun n hn => ?_⟩
  rw [hint, if_neg (by omega)]
  exact runAns6_ne_one (readsOk6_entry he hA (hH e.1)) _

end RunOk

/-! ## 6. `LibOk` for `oracleOf6`

The initial answers are Vellvm's addresses of the module's names in the entry environment, `0`,
and `argv`'s `argvLow`/`argvLow + 2^33`. That none of Vellvm's entry addresses is `1` is stated here as
`GenvNeOne` and left open: every entry key lies above `build_main_args`'s
key `8` (`lt_next_key`), which needs a "contains key 8" invariant through `build_global_environment`. -/

section LibOk

/-- **No address `1` in the global environment** of `env`: every pointer bound there has an address
other than `1`. -/
def GenvNeOne (env : Vellvm.Semantics.InterpretationStack.FusedS) : Prop :=
  ∀ k v c aid, Maps.lookup k env.2.2 = some v → Equiv.Whole.RunHypF3.ptrOf v = some (c, aid) →
    c.toInt.toNat ≠ 1

/-- **The initial answers are not `1`** under `GenvNeOne`: each is an entry address (not `1`), `0`,
`argvLow` or `argvLow + 2^33`. -/
theorem initAns6_ne_one (m : LLVM2Lean.IR.Module) {env : Vellvm.Semantics.InterpretationStack.FusedS}
    (hG : GenvNeOne env) : ∀ a ∈ initAns6 m env, a ≠ 1 := by
  have haddr : ∀ s : String,
      (match Maps.lookup (Name (string.ofString s)) env.2.2 with
        | some v => match Equiv.Whole.RunHypF3.ptrOf v with
          | some (c, _) => c.toInt.toNat
          | none => 0
        | none => 0) ≠ 1 := by
    intro s
    split
    · rename_i v hv
      split
      · rename_i c aid hp
        exact hG _ _ _ _ hv hp
      · decide
    · decide
  intro a ha
  simp only [initAns6, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_replicate] at ha
  rcases ha with (((⟨g, -, rfl⟩ | ⟨f, -, rfl⟩) | ⟨d, -, rfl⟩) | ⟨fn, -, -, rfl⟩) | ha
  · exact haddr _
  · exact haddr _
  · exact haddr _
  · decide
  · split at ha
    · split at ha
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl <;> decide
      · cases ha
    · cases ha

/-- **`oracleOf6` is a `LibOk` oracle** (`Defs.lean`'s `LibOk`: no answer `1`, environment answers
`0`): its environment answers are `0`; its initial answers are not `1` under `GenvNeOne` at the
entry (`initAns6_ne_one`); its run answers are not `1` under `AddrAdmissible` and `HeadsEval6`
(`oracleOf6_run_ne_one`). Without an entry it is `Orc.zero` (`libOk_zero`). -/
theorem libOk_oracleOf6 {p : Equiv.Fragment.Prog} (m : LLVM2Lean.IR.Module) (file : String)
    (hA : AddrAdmissible p) (hH : ∀ F x, Reach6 p F x → HeadsEval6 F x)
    (hG : ∀ e, Entry6 p e → GenvNeOne e.2.2.2.1) :
    Equiv.Whole.LibOk m file (oracleOf6 p m file) := by
  by_cases h : ∃ e, Entry6 p e
  · obtain ⟨e, he, hint, henv⟩ := oracleOf6_entry m file h
    refine ⟨fun n => ?_, henv⟩
    rw [hint]
    split
    · rename_i hn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
      exact initAns6_ne_one m (hG e he) _ (List.getElem_mem hn)
    · exact runAns6_ne_one (readsOk6_entry he hA (hH e.1)) _
  · rw [oracleOf6_none m file h]
    exact Equiv.Whole.libOk_zero m file

end LibOk

/-! ## 7. Examples (rule 6)

`fdiv double 0.0, 0.0` (F-1 probe, `f1probe2`): one NaN request, well formed
(`opReqs_ok`); `fadd double 0.0, 0.0` is not NaN and makes none. Mutation: a placement at `1` is not
`Ok`, so `rq6_ok`'s `¬ BadPlace` premise is the one that excludes it. -/

section Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

/-- The float literal `0.0`. -/
def zeroLit : exp dtyp :=
  EXP_Float (FS_decimal (Decimal.decimal.DecimalExp (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil))
    (Decimal.uint.D0 Decimal.uint.Nil) (Decimal.signed_int.Pos (Decimal.uint.D0 (Decimal.uint.D0 Decimal.uint.Nil)))))

/-- `fdiv double 0.0, 0.0`. -/
def fdivZeroZero : exp dtyp := OP_FBinop FDiv [] (DTYPE_Base (DTYPE_FP .FP_double)) zeroLit zeroLit

/-- `fadd double 0.0, 0.0`. -/
def faddZeroZero : exp dtyp := OP_FBinop FAdd [] (DTYPE_Base (DTYPE_FP .FP_double)) zeroLit zeroLit

/-- The literal `fdiv` reads one NaN answer (F-1: literal operands are evaluated). -/
theorem opReqs_fdivZeroZero : (opReqs Maps.empty Maps.empty fdivZeroZero).length = 1 := by
  decide +kernel

/-- Its answer is `0`, Vellvm's NaN at index 0 of LLVM2Lean's candidates. -/
theorem opReqs_fdivZeroZero_ans : (opReqs Maps.empty Maps.empty fdivZeroZero).map Req6.ans = [0] := by
  decide +kernel

/-- …and it is well formed (`opReqs_ok` at this instance). -/
theorem opReqs_fdivZeroZero_ok : ∀ r ∈ opReqs Maps.empty Maps.empty fdivZeroZero, r.Ok :=
  opReqs_ok _ _ _

/-- A non-NaN `fadd` makes no request. -/
theorem opReqs_faddZeroZero : opReqs Maps.empty Maps.empty faddZeroZero = [] := by
  decide +kernel

/-- **Mutation**: a placement at `1` is not well formed. -/
theorem not_ok_place_one : ¬ (Req6.place 1).Ok := fun h => h rfl

/-- `GenvNeOne` holds at an empty global environment (where `initAns6` answers only `0`s and
`argv`'s). -/
theorem genvNeOne_empty (pv : Vellvm.Semantics.InterpretationStack.FusedS)
    (h : pv.2.2 = Maps.empty) : GenvNeOne pv := by
  intro k v c aid hk
  rw [h] at hk
  have h0 : Maps.lookup k (Maps.empty : Vellvm.Semantics.Handlers.Global.global_env) = none := rfl
  rw [h0] at hk
  cases hk

end Examples

end Equiv.Whole.F6
