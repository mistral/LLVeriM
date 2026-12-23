import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Spec.Float
import LLVM2Lean.IR.Memory.Model.Sep

/-!
# The floating-point steps for `llvm_lvcgen`

`llvm_lvcgen` takes a memory-free step through LLVM's whole-state specification of it, tagged
`@[lspec_pres]` (`IR/Own/VCGen.lean`), by the first route of `FVM/Core/Memory/VCGen.lean` that
applies. This module tags those of the floating-point instructions at `double` (and
`sitofp`/`uitofp` at `float` too):

* **by the `wp` of a smaller program** (route 1): an instruction to its value step
  (`Spec.exec_fbin`, `Spec.exec_fcmp`, `Spec.exec_fcast`, `Spec.exec_select`, `Spec.exec_fneg`),
  and `fptosi` / `fptoui` to their `match` on `FP.fptoi`, poison where it is `none`;
* **by a deterministic step** (route 2): `fcmp` without `nnan`/`ninf` on defined operands
  (`FCmpPred.bits`), `select` on an `i1`, `sitofp`/`uitofp` without flags on a defined operand
  (`FP.itofp`, at `float` and `double`): the only conversions from integers covered.

**An arithmetic step** (`fadd` … `frem`) `pick`s among its candidates (`FP.Res.cands`), which may
read the oracle and so change the state: neither route takes LLVM's specification of it.
`triple_fbinVal_double_bits` is its guarded form (route 3) for a result that is not a NaN: the
exact bits are the only candidate, and a single candidate reads nothing unless every operation
reads (`FpReads.always`), so the step keeps the state and gives the bits. The guard is that
condition. A NaN result, or a configuration that always reads, is not covered: the walk leaves the
guard (`(op.bits …).isNaN = false`, or the configuration's) as a goal that cannot be proved, or
reports the failure of a local spec given for the step, so no NaN case is defined away. The local
specifications of the last section keep every value: `fadd` … `frem` at `double` under any flags
(a NaN result, `nnan`/`ninf` poison), `fneg` and `fpext`/`fptrunc` without flags, and
`llvm.fma`/`llvm.fmuladd` at `double`. A flagged `fneg`, `fpext` or `fptrunc` (`nsz`, `nnan`,
`ninf`) has no named specification: it takes `ltripleL_pick_int` after a rewrite by `fnegVal_eq` or
`fpcastVal_eq`, and until then the walk leaves it as a goal, never deciding it. `sitofp nsz` and
`uitofp nsz` (both zeros on a `0` input) have no named specification and no rewrite to a `pick`
either: the walk leaves `fcastVal … ⟨_, _, true⟩` as a goal, to be unfolded by hand.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR

attribute [lspec_pres] Spec.exec_fbin Spec.exec_fcmp Spec.exec_fcast Spec.exec_select
  Spec.select_i1 Spec.fcmpVal_double_val Spec.fptosi_double Spec.fptoui_double

section
variable {w : Who}

/-- `select` on a defined condition that is a comparison's value: the arm it chooses. -/
theorem selectWith_ofBool {α : Type} (pois : α) (b : Bool) (x y : α) :
    PVal.selectWith pois (.val (BitVec.ofBool b)) x y = if b then x else y := by
  cases b <;> rfl

/-- The exact bits' first candidate. -/
@[simp] theorem dflt_bits {n : Nat} (x : BitVec n) : (FP.Res.bits x).dflt = x := rfl

/-- The exact bits are not a NaN. -/
@[simp] theorem isNaN_bits {n : Nat} (x : BitVec n) : (FP.Res.bits x).isNaN = false := rfl

/-- A single candidate, unless every operation reads, keeps the oracle counters. -/
theorem pickTicks_one {fp : FpCfg} (h : (fp.reads == .always) = false) (t : Ticks) :
    pickTicks fp 1 t = t := by
  simp [pickTicks, h]

/-- **A `double` literal**, elaborated as `bitcast (i64 k to double)` (`Frontend/Elab/Consts.lean`):
its bits, the state kept. -/
@[lspec_pres] theorem triple_bitcast_i64_double (fl : CastFlags) (k : BitVec 64)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (castVal .bitcast fl (.int 64) (.fp .double) (.int 64 (.val k)) : M Val)
      (Q (.int 64 (.val k))) Q E :=
  triple_of_eq_wp (y := pure (.int 64 (.val k)))
    (by simp [castVal, bitcastVal, bitcastLanesVal, Ty.bitLanes, Val.bitLanes, Val.asInt,
      FTy.width])
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **`fadd` … `frem` at `double` without flags, on defined operands, with a result that is not a
NaN** (guarded, deterministic): the exact bits, the state kept, when the configuration does not
read on every operation. -/
@[lspec_pres] theorem triple_fbinVal_double_bits (fp : FpCfg) (op : FBinOp) (x y : BitVec 64)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (fbinVal fp op FFlags.none .double (.int 64 (.val x)) (.int 64 (.val y)))
      ((fun _ (_ : St) _ => (op.bits fp.nan .double x y).isNaN = false ∧
          (fp.reads == .always) = false) ⊓
        Q (.int 64 (.val (op.bits fp.nan .double x y).dflt))) Q E := by
  refine ⟨fun o s h hp => (Spec.fbinVal_double_val fp Q E op x y).le_wp o s h ?_⟩
  rw [meet_apply_3] at hp
  obtain ⟨⟨hn, hr⟩, hq⟩ := hp
  generalize op.bits fp.nan .double x y = b at hn hq ⊢
  cases b with
  | nan _ _ => simp [FP.Res.isNaN] at hn
  | bits d =>
    intro c hc
    have hcd : c = d := List.mem_singleton.mp hc
    subst hcd
    have hs : StG.setTicks s (pickTicks fp 1 s.ticks) = s := by
      rw [pickTicks_one hr]; cases s; rfl
    show Q _ o (StG.setTicks s (pickTicks fp 1 s.ticks)) h
    rw [hs]; exact hq

end

/-! ## Steps that may return several values, every value kept

A math step's `pick` reads the oracle when it has two candidates or more, so it changes the state
(its counters) and neither route above takes it before more program. Its result is one of a list,
the state changed in its counters only (`RetsIn`, `IR/Spec/Float/Pick.lean`), which is a local
triple of the step (`ltripleL_retsIn`): the memory is kept (`memPres_of_retsIn`), and so is any
fact on the state that a change of the counters keeps (`Φ`, `hΦ`). Its postcondition names the
value as one of the list, a pure fact the walk takes apart into one goal per kind of result: so the
walk continues from **every** candidate and from the poison of an empty list, as the whole-state
step's ∀-specification does (`Spec.pickM`), never fewer. They are local specifications, passed in
`specs […]` (the state fact `Φ` is the caller's):

* `ltripleL_pick_int`: `pick` over `cs`, its result an integer value: poison when `cs` is empty,
  else some `c ∈ cs`;
* at `double` on defined operands: `fadd` … `frem` under any flags (`ltripleL_fbinVal_double`, a
  flag's poison an empty list: `nnan` on a NaN, `ninf` on an infinity), and without flags
  (`ltripleL_fbinVal_double_none`: some candidate of `FBinOp.bits`, never poison); `fneg` without
  flags (`ltripleL_fnegVal_double_none`: the sign flipped); `llvm.fma` (`ltripleL_fma_double`: some
  candidate of `FP.fma`) and `llvm.fmuladd` (`ltripleL_fmuladd_double`: a fused candidate or an
  unfused one, `either`'s two branches); `fpext`/`fptrunc` without flags between two formats
  (`ltripleL_fpcastVal_none`: some candidate of `FP.fpcast`).

`sitofp`/`uitofp` without flags on a defined operand (no choice: `FP.itofp`) and `fneg`'s
instruction step are tagged `@[lspec_pres]` above them.
-/

attribute [lspec_pres] Spec.exec_fneg Spec.sitofp_float_val Spec.sitofp_double_val
  Spec.uitofp_float_val Spec.uitofp_double_val

section
variable {w : Who}
open FVM.Memory FVM.SemM MemModel MProp LLVM2Lean.IR.MemInst

/-- A step that returns one of a list, its state changed in its counters only, keeps the memory. -/
theorem memPres_of_retsIn {α : Type} {x : M α} {R : List α} (hx : RetsIn x R) :
    MemPres stL x := by
  intro o s l r s' hrun
  obtain ⟨r', -, t, h⟩ := hx o s
  rw [h] at hrun
  cases hrun
  rfl

/-- **A step that returns one of `R`, as a local triple**: from a fact `Φ` on the state that a
change of the oracle counters keeps, and any owned `F`, it returns some `v ∈ R`; `Φ` and `F` are
kept; no error. -/
theorem ltripleL_retsIn {α : Type} {x : M α} {R : List α} (hx : RetsIn x R) (Φ : St → Prop)
    (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL x (fun _ s _ r => Φ s ∧ F r) (fun v _ s _ r => v ∈ R ∧ Φ s ∧ F r) QE D :=
  LTriple.ofPresR (memPres_of_retsIn hx) fun r =>
    ⟨fun o s h ⟨hφ, hF⟩ => (RetsIn.spec hx (fun v _ s _ => v ∈ R ∧ Φ s ∧ F r)
      (fun e s hi => QE e s hi r, D)).le_wp o s h fun _ hv t => ⟨hv, hΦ s t hφ, hF⟩⟩

/-- **`pick` over `cs`, its result an integer value** (`do return Val.int w (← pick fp cs)`):
poison when `cs` is empty, else some candidate `c ∈ cs`; `Φ` and `F` kept. -/
theorem ltripleL_pick_int {wd : Nat} (fp : FpCfg) (cs : List (BitVec wd)) (Φ : St → Prop)
    (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (do return Val.int wd (← pick fp cs) : M Val) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => ((cs = [] ∧ v = .int wd .poison) ∨
        ∃ c, c ∈ cs ∧ v = .int wd (.val c)) ∧ Φ s ∧ F r) QE D :=
  (ltripleL_retsIn ((RetsIn.pick fp cs).map (Val.int wd)) Φ hΦ F QE D).post
    fun v _ _ _ _ ⟨hv, h⟩ => ⟨by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
      by_cases hc : cs = []
      · simp only [hc, ↓reduceIte, List.mem_singleton] at hr
        subst hr; exact Or.inl ⟨hc, rfl⟩
      · simp only [hc, ↓reduceIte, List.mem_map] at hr
        obtain ⟨c, hc', rfl⟩ := hr; exact Or.inr ⟨c, hc', rfl⟩, h⟩

/-- `pick` over a result's candidates (never empty), its result an integer value: some
candidate. -/
theorem ltripleL_pick_cands {wd : Nat} (fp : FpCfg) (r : FP.Res wd) (Φ : St → Prop)
    (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (do return Val.int wd (← pick fp r.cands) : M Val) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ res => (∃ c, c ∈ r.cands ∧ v = .int wd (.val c)) ∧ Φ s ∧ F res)
      QE D :=
  (ltripleL_pick_int fp r.cands Φ hΦ F QE D).post fun _ _ _ _ _ ⟨hv, h⟩ =>
    ⟨hv.resolve_left fun ⟨h0, _⟩ => FP.Res.cands_ne_nil r h0, h⟩

/-- **`fadd` … `frem` at `double` on defined operands, any flags**: poison when the candidates
under the flags are none (`nnan` on a NaN operand or result, `ninf` on an infinity), else some
candidate (`fbinCands`). -/
theorem ltripleL_fbinVal_double (fp : FpCfg) (op : FBinOp) (fl : FFlags) (x y : BitVec 64)
    (Φ : St → Prop) (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (fbinVal fp op fl .double (.int 64 (.val x)) (.int 64 (.val y)))
      (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => ((fbinCands fp.nan op fl .double x y = [] ∧ v = .int 64 .poison) ∨
        ∃ c : BitVec 64, c ∈ fbinCands fp.nan op fl .double x y ∧ v = .int 64 (.val c)) ∧
        Φ s ∧ F r)
      QE D := by
  have e : (fbinVal fp op fl .double (.int 64 (.val x)) (.int 64 (.val y)) : M Val) =
      (do return Val.int 64 (← pick fp (fbinCands fp.nan op fl .double x y))) :=
    fbinVal_eq fp (f := .double) rfl op fl (.val x) (.val y)
  rw [e]; exact ltripleL_pick_int fp _ Φ hΦ F QE D

/-- **`fadd` … `frem` at `double` on defined operands, no flags**: some candidate of
`FBinOp.bits` (the exact bits, or one of LangRef's NaNs), never poison. -/
theorem ltripleL_fbinVal_double_none (fp : FpCfg) (op : FBinOp) (x y : BitVec 64)
    (Φ : St → Prop) (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (fbinVal fp op FFlags.none .double (.int 64 (.val x)) (.int 64 (.val y)))
      (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r =>
        (∃ c : BitVec 64, c ∈ (op.bits fp.nan .double x y).cands ∧ v = .int 64 (.val c)) ∧
        Φ s ∧ F r) QE D := by
  have e : (fbinVal fp op FFlags.none .double (.int 64 (.val x)) (.int 64 (.val y)) : M Val) =
      (do return Val.int 64 (← pick fp (op.bits fp.nan .double x y).cands)) :=
    fbinVal_none_eq fp (f := .double) rfl op (.val x) (.val y)
  rw [e]; exact ltripleL_pick_cands fp _ Φ hΦ F QE D

/-- **`fneg` at `double` on a defined operand, no flags**: the sign flipped, no choice. -/
theorem ltripleL_fnegVal_double_none (fp : FpCfg) (x : BitVec 64) (Φ : St → Prop)
    (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (fnegVal fp FFlags.none .double (.int 64 (.val x))) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => v = .int 64 (.val (FP.fneg x)) ∧ Φ s ∧ F r) QE D := by
  have e : (fnegVal fp FFlags.none .double (.int 64 (.val x)) : M Val) =
      (do return Val.int 64 (← pick fp [FP.fneg x])) :=
    fnegVal_eq fp (f := .double) rfl FFlags.none (.val x)
  rw [e]
  exact (ltripleL_pick_int fp [FP.fneg x] Φ hΦ F QE D).post fun _ _ _ _ _ ⟨hv, h⟩ => ⟨by
    rcases hv with ⟨h0, -⟩ | ⟨c, hc, rfl⟩
    · cases h0
    · rw [List.mem_singleton.mp hc], h⟩

/-- **`llvm.fma` at `double` on defined operands**: some candidate of `FP.fma`, never poison. -/
theorem ltripleL_fma_double (ps : List Ty) (va : Bool) (cfg : SemCfg)
    (x y z : BitVec 64) (Φ : St → Prop) (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .fma [.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)]
        ⟨ps, .fp .double, va⟩ cfg) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r =>
        (∃ c : BitVec 64, c ∈ (FP.fma cfg.fp.nan .double x y z).cands ∧
          v = .int 64 (.val c)) ∧ Φ s ∧ F r) QE D := by
  have e : (Intrinsic.exec .fma [.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)]
      ⟨ps, .fp .double, va⟩ cfg : M Val) =
      (do return Val.int 64 (← pick cfg.fp (FP.fma cfg.fp.nan .double x y z).cands)) :=
    (Intrinsic.exec_fma_mk _ _ _ ps _ va cfg).trans
      (fmaVal_eq cfg.fp (f := .double) rfl (.val x) (.val y) (.val z))
  rw [e]; exact ltripleL_pick_cands cfg.fp _ Φ hΦ F QE D

/-- **`llvm.fmuladd` at `double` on defined operands**: a fused candidate (`FP.fma`) or an unfused
one (a candidate of the sum of a candidate of the product, `mulAddCands`), never poison: both
branches of its `either`, every candidate of each. -/
theorem ltripleL_fmuladd_double (ps : List Ty) (va : Bool) (cfg : SemCfg)
    (x y z : BitVec 64) (Φ : St → Prop) (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (Intrinsic.exec .fmuladd [.int 64 (.val x), .int 64 (.val y), .int 64 (.val z)]
        ⟨ps, .fp .double, va⟩ cfg) (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s _ r => (∃ c : BitVec 64, (c ∈ (FP.fma cfg.fp.nan .double x y z).cands ∨
          c ∈ mulAddCands cfg.fp.nan .double x y z) ∧ v = .int 64 (.val c)) ∧ Φ s ∧ F r)
      QE D := by
  rw [Intrinsic.exec_fmuladd_mk]
  refine (ltripleL_retsIn
    (fmuladdVal_retsIn cfg.fp (f := .double) rfl (.val x) (.val y) (.val z)) Φ hΦ F QE D).post
    fun v _ _ _ _ ⟨hv, h⟩ => ⟨?_, h⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  simp only [fmuladdRes, fmaCands, List.mem_map, List.mem_append] at hr
  obtain ⟨c, hc, rfl⟩ := hr
  exact ⟨c, hc, rfl⟩

/-- **`fpext`/`fptrunc` without flags from format `s` to `d`, on a defined operand**: some
candidate of `FP.fpcast`, never poison. -/
theorem ltripleL_fpcastVal_none (fp : FpCfg) {s d : FTy} (hs : s.arith = true)
    (hd : d.arith = true) {op : FCastOp} (hop : op = .fptrunc ∨ op = .fpext) (nn : Bool)
    (x : BitVec s.width) (Φ : St → Prop) (hΦ : ∀ s t, Φ s → Φ (s.setTicks t)) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (fcastVal fp op FFlags.none nn (.fp s) (.fp d) (.int s.width (.val x)))
      (fun _ s _ r => Φ s ∧ F r)
      (fun v _ s' _ r =>
        (∃ c, c ∈ (FP.fpcast fp.nan s d x).cands ∧ v = .int d.width (.val c)) ∧
        Φ s' ∧ F r) QE D := by
  rw [fpcastVal_none_eq fp hs hd hop nn (.val x)]
  exact ltripleL_pick_cands fp _ Φ hΦ F QE D

end

end LLVM2Lean.IR.Own
