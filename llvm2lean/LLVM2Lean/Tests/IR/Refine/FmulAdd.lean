import LLVM2Lean.Tests.IR.Refine.Support
import LLVM2Lean.IR.Spec.Float.Pick
import LLVM2Lean.IR.Spec.Float.Basic

/-!
# (d) `llvm.fmuladd`

`llvm.fmuladd(a, b, c)` is `a * b + c`, fused (one rounding) or not, at the implementation's
choice (`LangRef c46feed:20261-20265`); lowering it to `llvm.fma` or to `fmul` then `fadd` refines
it. The three modules below (`fmuladdM`, `fmaM`, `mulAddM`) are elaborated by `ll_def`, which fails
on IR the front end rejects: `llvm.fmuladd.f64`, `llvm.fma.f64`, `fmul` and `fadd` are accepted.

**The step** (`IR.fmuladdVal`): the fused candidates `F` (`FP.fma`) and the unfused ones `U`
(every sum of a candidate of the product with the addend, `mulAddCands`). Under
`FpReads.several`, when `F = U` there is no choice: the result is `pick` over `U`; otherwise, and
always under `FpReads.always`, it is `either .int (pick F) (pick U)`, unfused at index 0.

**The refinements, for both branches:**

* to `llvm.fma` (`refines_fmuladd_fma`, on any operands): the target is `pick F`. When `F = U` and
  the mode is `several`, the source is `pick U`, the same program; otherwise the source's `either`
  answers "fused" (`refines_either_left`);
* to `fmul` then `fadd` (`refines_fmuladd_mulAdd`, on defined operands): the target picks a product
  `p`, then a sum of `p` and the addend. The source is first refined by its unfused branch (when
  `F = U` under `several` it is that branch; otherwise `refines_either_right`), then by the target
  (`refines_pick_bind`): for every target oracle, the source answers the index of the target's
  result in `U` (`decCand_surj`); without a read (one candidate) the source's only result is the
  target's.

**Oracle counters.** Source and target do not read the internal oracle position by position.
Against `llvm.fma`, the source reads the `either` bit before its `pick` when it chooses. Against
`fmul`/`fadd`, the target makes two choices (product, then sum: up to two reads) where the source
makes one among `U` (after the `either` bit when it chooses). Refinement compares final states up
to the internal counter (`IntEqv`), so the counters need not agree: the source's answers are
spliced in front of the target's (`refines_choose_left`, through `refines_either_left`/`right`),
or chosen from the target's result (`refines_pick_bind`). Around the step, the common prefix and
continuation go through the splicing congruence `refines_bind`, not position by position; this is
what `FpReads.several` requires, as a step may read nothing on one side and one position on the
other. Every statement holds at every configuration (`cfg`: both read modes, both NaN orders).

**On the elaborated IR** (`fmaLowering`, `mulAddLowering`): the call of `@f` calling
`llvm.fmuladd.f64` is refined by the call of `@f` calling `llvm.fma.f64`, and by the call of `@f`
computing `fmul` then `fadd`, for every defined argument (the parameters are `noundef`). The
continuation after the step is the same on both sides once the boundary checks of a defined
`double` are removed (`retDouble`, through `RetsIn.bind_congr`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.HasTicks LLVM2Lean.Tests.IR.Logic LLVM2Lean.IR.Logic

namespace LLVM2Lean.Tests.IR.Refine.FmulAdd
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## Choices among candidates refine -/

/-- The results `pick fp cs` allows: poison for no candidate, every candidate otherwise. -/
def pickRes {w : Nat} (cs : List (BitVec w)) : List (PVal w) :=
  if cs = [] then [.poison] else cs.map .val

theorem decCand_mem_pickRes {w : Nat} (cs : List (BitVec w)) (n : Nat) :
    decCand cs n ∈ pickRes cs := by
  rcases decCand_cases cs n with ⟨hc, hd⟩ | ⟨c, hc, hd⟩
  · subst hc; simp [pickRes, hd]
  · simp only [pickRes, List.ne_nil_of_mem hc, ↓reduceIte, hd, List.mem_map]
    exact ⟨c, hc, rfl⟩

theorem decCand_onto_pickRes {w : Nat} {cs : List (BitVec w)} {r : PVal w} (h : r ∈ pickRes cs) :
    ∃ n, decCand cs n = r := by
  unfold pickRes at h
  split at h
  · rename_i hc; subst hc; simp only [List.mem_singleton] at h; exact ⟨0, by simp [h]⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h; exact decCand_surj hc

/-- A computation that returns, with no event and no error, one of `R`, the state changed in its
internal counter only. -/
def PicksIn {α : Type} (x : M α) (R : List α) : Prop :=
  ∀ o s, ∃ r ∈ R, ∃ n, x.run o s = .ret [] (.ok r, atInt s n)

theorem pickTicks_env (fp : FpCfg) (k : Nat) (t : Ticks) : (pickTicks fp k t).env = t.env := by
  unfold pickTicks; split <;> rfl

theorem setTicks_pickTicks (fp : FpCfg) (k : Nat) (s : St) :
    s.setTicks (pickTicks fp k s.ticks) = atInt s (pickTicks fp k s.ticks).int := by
  show _ = s.setTicks ⟨_, s.ticks.env⟩
  rw [← pickTicks_env fp k s.ticks]

theorem PicksIn.pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) :
    PicksIn (IR.pick fp cs) (pickRes cs) := fun o s => by
  have h := pick_run fp cs o s
  rw [setTicks_pickTicks] at h
  exact ⟨_, by split <;> exact decCand_mem_pickRes cs _, _, h⟩

theorem PicksIn.map {α β : Type} {x : M α} {R : List α} (hx : PicksIn x R) (g : α → β) :
    PicksIn (do return g (← x)) (R.map g) := fun o s => by
  obtain ⟨r, hr, n, hrun⟩ := hx o s
  refine ⟨g r, List.mem_map_of_mem hr, n, ?_⟩
  rw [SemM.run_bind, hrun]; rfl

theorem PicksIn.bind {α β : Type} {x : M α} {f : α → M β} {R : List α} {S : α → List β}
    (hx : PicksIn x R) (hf : ∀ a ∈ R, PicksIn (f a) (S a)) : PicksIn (x >>= f) (R.flatMap S) :=
  fun o s => by
    obtain ⟨r, hr, n, hrun⟩ := hx o s
    obtain ⟨r', hr', n', hrun'⟩ := hf r hr o (atInt s n)
    refine ⟨r', List.mem_flatMap.mpr ⟨r, hr, hr'⟩, n', ?_⟩
    rw [SemM.run_bind, hrun, T.ret_bind, T.prepend_nil]
    simp only
    rw [hrun', atInt_atInt]

theorem pickRes_of_ne_nil {w : Nat} {cs : List (BitVec w)} (h : cs ≠ []) :
    pickRes cs = cs.map .val := by simp [pickRes, h]

/-- **A choice among candidates is refined by any computation whose results are among them**,
with the state changed in its internal counter only: for every target oracle, the source answers
the index of the target's result (`decCand_onto_pickRes`); without a read (one candidate or none
under `FpReads.several`) the only result is the target's. The source's continuation `h` returns
`g p` on every allowed result `p`. -/
theorem refines_pick_bind {w : Nat} {β : Type} {Rv : β → β → Prop} (fp : FpCfg)
    (cs : List (BitVec w)) (h : PVal w → M β) (g : PVal w → β)
    (hh : ∀ p ∈ pickRes cs, h p = pure (g p)) {y : M β} {R : List β} (hy : PicksIn y R)
    (hR : ∀ r ∈ R, ∃ p ∈ pickRes cs, Rv (g p) r) :
    RefinedBy Outcome.IsUB Rv IntEqv (IR.pick fp cs >>= h) y := by
  intro env ss st hst i
  obtain ⟨r, hr, n, hrun⟩ := hy ⟨i, env⟩ st
  obtain ⟨p, hp, hrv⟩ := hR r hr
  obtain ⟨m, hm⟩ := decCand_onto_pickRes hp
  refine ⟨fun _ => m, Or.inr ?_⟩
  have hs : IntEqv (ss.setTicks (pickTicks fp cs.length ss.ticks)) (atInt st n) := by
    rw [setTicks_pickTicks]
    exact (intEqv_atInt_left _ _).trans (hst.trans (intEqv_atInt_right _ _))
  -- the source's result is `p`
  have hsrc : (if (fp.reads == .always || 2 ≤ cs.length) = true then
      decCand cs m else decCand cs 0) = p := by
    split
    · exact hm
    · rename_i hread
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_le] at hread
      rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩
      · simp only [pickRes, ↓reduceIte, List.mem_singleton] at hp; simp [hp]
      · simp only [pickRes, List.cons_ne_nil, ↓reduceIte, List.map_cons, List.map_nil,
          List.mem_singleton] at hp
        simp [hp, decCand]
      · exact absurd hread.2 (by simp)
  rw [SemM.run_bind, pick_run, T.ret_bind, T.prepend_nil, hrun]
  dsimp only
  rw [hsrc, hh p hp, SemM.run_pure]
  exact ⟨rfl, hrv, hs⟩

/-- `refines_pick_bind` for a source that returns its choice wrapped by `g`. -/
theorem refines_pick_ret {w : Nat} {Rv : Val → Val → Prop} (fp : FpCfg) (cs : List (BitVec w))
    (g : PVal w → Val) {y : M Val} {R : List Val} (hy : PicksIn y R)
    (hR : ∀ r ∈ R, ∃ p ∈ pickRes cs, Rv (g p) r) :
    RefinedBy Outcome.IsUB Rv IntEqv (do return g (← IR.pick fp cs) : M Val) y :=
  refines_pick_bind fp cs _ g (fun _ _ => rfl) hy hR

theorem PicksIn.retsIn {α : Type} {x : M α} {R : List α} (hx : PicksIn x R) : RetsIn x R :=
  fun o s => by
    obtain ⟨r, hr, n, h⟩ := hx o s
    exact ⟨r, hr, _, h⟩

/-! ## The steps relocate -/

theorem reloc_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) : Reloc (IR.pick fp cs) := by
  unfold IR.pick; split
  · exact reloc_decode _ _
  · exact reloc_pure _

theorem reloc_pick_ret {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) (g : PVal w → Val) :
    Reloc (do return g (← IR.pick fp cs) : M Val) :=
  reloc_bind (reloc_pick fp cs) fun _ => reloc_pure _

/-! ## `fmuladd` refined by its two lowerings, at the value level -/

/-- The fused candidates on operands that may be poison: none if one is. -/
def fusedP (nd : NanDefault) (f : FTy) : PVal f.width → PVal f.width → PVal f.width →
    List (BitVec f.width)
  | .val x, .val y, .val z => fmaCands nd f x y z
  | _, _, _ => []

/-- The unfused candidates on operands that may be poison: none if one is. -/
def unfusedP (nd : NanDefault) (f : FTy) : PVal f.width → PVal f.width → PVal f.width →
    List (BitVec f.width)
  | .val x, .val y, .val z => mulAddCands nd f x y z
  | _, _, _ => []

section Steps
variable (fp : FpCfg) {f : FTy} (hf : f.arith = true)
include hf

theorem fmuladdVal_eq' (x y z : PVal f.width) :
    fmuladdVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z) =
      if (fp.reads == .several && fusedP fp.nan f x y z == unfusedP fp.nan f x y z) = true then
        (do return Val.int f.width (← IR.pick fp (unfusedP fp.nan f x y z)) : M Val)
      else either .int (do return Val.int f.width (← IR.pick fp (fusedP fp.nan f x y z)))
        (do return Val.int f.width (← IR.pick fp (unfusedP fp.nan f x y z))) := by
  cases x <;> cases y <;> cases z <;>
    simp only [fmuladdVal, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind, fusedP, unfusedP] <;> rfl

theorem fmaVal_eq' (x y z : PVal f.width) :
    fmaVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z) =
      (do return Val.int f.width (← IR.pick fp (fusedP fp.nan f x y z)) : M Val) := by
  rw [fmaVal_eq fp hf]; cases x <;> cases y <;> cases z <;> rfl

/-- The source is refined by its unfused branch: it is that branch when the candidates agree under
`FpReads.several`, and `either` answers "unfused" otherwise. -/
theorem refines_fmuladd_unfused (x y z : PVal f.width) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (fmuladdVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z))
      (do return Val.int f.width (← IR.pick fp (unfusedP fp.nan f x y z))) := by
  rw [fmuladdVal_eq' fp hf]
  split
  · exact refines_refl (fun _ => rfl) (reloc_pick_ret _ _ _)
  · exact refines_either_right (reloc_pick_ret _ _ _)

/-- **`fmuladd` lowered to `llvm.fma` refines it**, on any operands, in both read modes. -/
theorem refines_fmuladd_fma (x y z : PVal f.width) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (fmuladdVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z))
      (fmaVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z)) := by
  rw [fmuladdVal_eq' fp hf, fmaVal_eq' fp hf]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.2]
    exact refines_refl (fun _ => rfl) (reloc_pick_ret _ _ _)
  · exact refines_either_left (reloc_pick_ret _ _ _)

theorem fbinVal_none_val (op : FBinOp) (x y : BitVec f.width) :
    fbinVal fp op FFlags.none f (.int f.width (.val x)) (.int f.width (.val y)) =
      (do return Val.int f.width (← IR.pick fp (op.bits fp.nan f x y).cands) : M Val) := by
  rw [fbinVal_eq fp hf, ← fbinCands_none]

/-- `fmul` then `fadd`, without flags, on defined operands: a sum of a candidate of the product
with the addend. -/
theorem picksIn_mulAdd (x y z : BitVec f.width) :
    PicksIn (do
        let m ← fbinVal fp .fmul FFlags.none f (.int f.width (.val x)) (.int f.width (.val y))
        fbinVal fp .fadd FFlags.none f m (.int f.width (.val z)))
      ((pickRes (FBinOp.fmul.bits fp.nan f x y).cands).flatMap fun p => match p with
        | .val p => (FBinOp.fadd.bits fp.nan f p z).cands.map fun c => Val.int f.width (.val c)
        | .poison => []) := by
  rw [fbinVal_none_val fp hf, bind_assoc]
  simp only [pure_bind]
  refine PicksIn.bind (PicksIn.pick fp _) fun p hp => ?_
  rw [pickRes_of_ne_nil (FP.Res.cands_ne_nil _)] at hp
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hp
  rw [fbinVal_none_val fp hf]
  have := (PicksIn.pick fp (FBinOp.fadd.bits fp.nan f p z).cands).map (Val.int f.width)
  rwa [pickRes_of_ne_nil (FP.Res.cands_ne_nil _), List.map_map] at this

/-- Equal values that are defined values of width `w`: what the call-result check of the source
needs to be the identity (`checkAttrsAll_int_eq`). -/
def DefEq (w : Nat) (a b : Val) : Prop := a = b ∧ ∃ c : BitVec w, a = .int w (.val c)

/-- **`fmuladd` lowered to `fmul` then `fadd` refines it**, on defined operands, in both read
modes; the results are equal and defined (`DefEq`). -/
theorem refines_fmuladd_mulAdd (x y z : BitVec f.width) :
    RefinedBy Outcome.IsUB (DefEq f.width) IntEqv
      (fmuladdVal fp (.fp f) (.int f.width (.val x)) (.int f.width (.val y))
        (.int f.width (.val z)))
      (do
        let m ← fbinVal fp .fmul FFlags.none f (.int f.width (.val x)) (.int f.width (.val y))
        fbinVal fp .fadd FFlags.none f m (.int f.width (.val z))) := by
  refine refines_trans (Rv₁ := Eq) (Rs₁ := IntEqv) (Rs₂ := IntEqv)
    (fun a _ h => ⟨a, IntEqv.refl a, h⟩) (fun _ _ _ hab hbc => hab ▸ hbc)
    (fun _ _ _ => IntEqv.trans)
    (refines_fmuladd_unfused fp hf _ _ _) (refines_pick_ret fp _ _ (picksIn_mulAdd fp hf x y z) ?_)
  intro r hr
  simp only [List.mem_flatMap] at hr
  obtain ⟨q, hq, hr⟩ := hr
  rw [pickRes_of_ne_nil (FP.Res.cands_ne_nil _)] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  refine ⟨.val c, ?_, rfl, c, rfl⟩
  have hu : c ∈ mulAddCands fp.nan f x y z := by
    simp only [mulAddCands, List.mem_eraseDups, List.mem_flatMap]; exact ⟨p, hp, hc⟩
  simp only [unfusedP]
  rw [pickRes_of_ne_nil (mulAddCands_ne_nil _ _ _ _ _)]
  exact List.mem_map_of_mem hu

theorem reloc_fmuladdVal_int (x y z : PVal f.width) :
    Reloc (fmuladdVal fp (.fp f) (.int f.width x) (.int f.width y) (.int f.width z)) := by
  rw [fmuladdVal_eq' fp hf]
  split
  · exact reloc_pick_ret _ _ _
  · exact reloc_either _ (reloc_pick_ret _ _ _) (reloc_pick_ret _ _ _)

theorem retsIn_fmuladd_gen (x y z : BitVec f.width) :
    RetsIn (fmuladdVal fp (.fp f) (.int f.width (.val x)) (.int f.width (.val y))
        (.int f.width (.val z)))
      ((fmaCands fp.nan f x y z ++ mulAddCands fp.nan f x y z).map
        fun r => Val.int f.width (.val r)) := fun o s => by
  obtain ⟨r, hr, t, h⟩ := fmuladdVal_retsIn fp hf (.val x) (.val y) (.val z) o s
  refine ⟨r, ?_, t, h⟩
  simp only [fmuladdRes, List.map_map, List.mem_map, Function.comp_def] at hr ⊢
  exact hr

theorem retsIn_fma_gen (x y z : BitVec f.width) :
    RetsIn (fmaVal fp (.fp f) (.int f.width (.val x)) (.int f.width (.val y))
        (.int f.width (.val z)))
      ((fmaCands fp.nan f x y z).map fun r => Val.int f.width (.val r)) := by
  have := ((PicksIn.pick fp (fmaCands fp.nan f x y z)).map (Val.int f.width)).retsIn
  rw [pickRes_of_ne_nil (show fmaCands fp.nan f x y z ≠ [] from FP.Res.cands_ne_nil _),
    List.map_map] at this
  rw [fmaVal_eq' fp hf]
  exact this

theorem retsIn_mulAdd_gen (x y z : BitVec f.width) :
    RetsIn (do
        let m ← fbinVal fp .fmul FFlags.none f (.int f.width (.val x)) (.int f.width (.val y))
        fbinVal fp .fadd FFlags.none f m (.int f.width (.val z)))
      ((mulAddCands fp.nan f x y z).map fun r => Val.int f.width (.val r)) := fun o s => by
  obtain ⟨r, hr, t, h⟩ := (picksIn_mulAdd fp hf x y z).retsIn o s
  refine ⟨r, ?_, t, h⟩
  simp only [List.mem_flatMap] at hr
  obtain ⟨q, hq, hr⟩ := hr
  rw [pickRes_of_ne_nil (FP.Res.cands_ne_nil _)] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  have hu : c ∈ mulAddCands fp.nan f x y z := by
    simp only [mulAddCands, List.mem_eraseDups, List.mem_flatMap]; exact ⟨p, hp, hc⟩
  exact List.mem_map_of_mem hu

end Steps

/-! ## Continuations on the results a step can return -/

/-- Continuations that agree on every result a computation can return give the same program. -/
theorem RetsIn.bind_congr {α β : Type} {x : M α} {R : List α} (hx : RetsIn x R) {k k' : α → M β}
    (h : ∀ a ∈ R, k a = k' a) : x >>= k = x >>= k' := by
  apply M.ext; intro o s
  obtain ⟨r, hr, t, hrun⟩ := hx o s
  rw [SemM.run_bind, SemM.run_bind, hrun, T.ret_bind, T.ret_bind, T.prepend_nil, T.prepend_nil]
  dsimp only
  rw [h r hr]

/-- The end of `@f` on a `double` result: the frame pop and the result (the boundary checks of a
defined `double` under no attribute are the identity). -/
def retDouble : Val → M Ret
  | .int 64 (.val r) => popFrame >>= fun _ => pure (.ret (.int 64 (.val r)))
  | v => pure (.ret v)

theorem reloc_retDouble (v : Val) : Reloc (retDouble v) := by
  unfold retDouble; split
  · exact reloc_bind reloc_popFrame fun _ => reloc_pure _
  · exact reloc_pure _

/-- A step whose results are defined `double`s, then the source's call-result check and `ret`:
`retDouble`. -/
theorem bind_ret_call {x : M Val} {R : List (BitVec 64)}
    (hx : RetsIn x (R.map fun r => Val.int 64 (.val r))) :
    (x >>= fun v => checkAttrsAll "call result" [{ }, { }] { } v >>= fun v =>
        checkAttrs (toString "return value of @" ++ toString "f") { } v >>= fun v =>
          popFrame >>= fun _ => pure (Ret.ret v)) = x >>= retDouble := by
  refine RetsIn.bind_congr hx fun v hv => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hv
  rw [checkAttrsAll_int_eq _ (by rfl)]
  simp only [Val.hasPoison_int_val, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [checkAttrs_int_eq _ (by rfl)]
  simp [retDouble]

/-- A step whose results are defined `double`s, then the target's `ret`: `retDouble`. -/
theorem bind_ret {x : M Val} {R : List (BitVec 64)}
    (hx : RetsIn x (R.map fun r => Val.int 64 (.val r))) :
    (x >>= fun v => checkAttrs (toString "return value of @" ++ toString "f") { } v >>= fun v =>
          popFrame >>= fun _ => pure (Ret.ret v)) = x >>= retDouble := by
  refine RetsIn.bind_congr hx fun v hv => ?_
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hv
  rw [checkAttrs_int_eq _ (by rfl)]
  simp [retDouble]

theorem retsIn_fmuladd (fp : FpCfg) (a b c : BitVec 64) :
    RetsIn (fmuladdVal fp (.fp .double) (.int 64 (.val a)) (.int 64 (.val b)) (.int 64 (.val c)))
      ((fmaCands fp.nan .double a b c ++ mulAddCands fp.nan .double a b c).map
        fun r => Val.int 64 (.val r)) :=
  retsIn_fmuladd_gen fp (f := .double) rfl a b c

theorem retsIn_fma (fp : FpCfg) (a b c : BitVec 64) :
    RetsIn (fmaVal fp (.fp .double) (.int 64 (.val a)) (.int 64 (.val b)) (.int 64 (.val c)))
      ((fmaCands fp.nan .double a b c).map fun r => Val.int 64 (.val r)) :=
  retsIn_fma_gen fp (f := .double) rfl a b c

theorem retsIn_mulAdd (fp : FpCfg) (a b c : BitVec 64) :
    RetsIn (do
        let m ← fbinVal fp .fmul FFlags.none .double (.int 64 (.val a)) (.int 64 (.val b))
        fbinVal fp .fadd FFlags.none .double m (.int 64 (.val c)))
      ((mulAddCands fp.nan .double a b c).map fun r => Val.int 64 (.val r)) :=
  retsIn_mulAdd_gen fp (f := .double) rfl a b c

/-! ## On the elaborated IR -/

ll_def fmuladdM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @f(double noundef %a, double noundef %b, double noundef %c) {
  %r = call double @llvm.fmuladd.f64(double %a, double %b, double %c)
  ret double %r
}
declare double @llvm.fmuladd.f64(double, double, double)"

ll_def fmaM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @f(double noundef %a, double noundef %b, double noundef %c) {
  %r = call double @llvm.fma.f64(double %a, double %b, double %c)
  ret double %r
}
declare double @llvm.fma.f64(double, double, double)"

ll_def mulAddM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @f(double noundef %a, double noundef %b, double noundef %c) {
  %m = fmul double %a, %b
  %r = fadd double %m, %c
  ret double %r
}"

theorem getElem?_one {α : Type} (a b : α) (l : List α) : (a :: b :: l)[1]? = some b := rfl
theorem getElem?_two {α : Type} (a b c : α) (l : List α) : (a :: b :: c :: l)[2]? = some c := rfl
theorem getElem?_three {α : Type} (a b c d : α) (l : List α) :
    (a :: b :: c :: d :: l)[3]? = some d := rfl

theorem headers_fma : fmuladdM.SameHeaders fmaM :=
  ⟨rfl, fun g hs _ => by
    have : g = 0 := by simp [fmuladdM] at hs; omega
    subst this; rfl⟩

theorem headers_mulAdd : fmuladdM.SameHeaders mulAddM :=
  ⟨rfl, fun g hs _ => by
    have : g = 0 := by simp [fmuladdM] at hs; omega
    subst this; rfl⟩

/-- **`llvm.fmuladd` lowered to `llvm.fma` refines it** on the elaborated IR: the call of `@f`
calling `llvm.fma.f64` refines the call of `@f` calling `llvm.fmuladd.f64`, for every defined
argument, at every configuration (both read modes, both NaN orders). -/
theorem fmaLowering (cfg : SemCfg) (a b c : BitVec 64) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Module.call cfg fmuladdM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩)
      (Module.call cfg fmaM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩) := by
  rw [Module.call_fn_entry fmuladdM.get_f0 rfl, runBM_unfold,
    Module.call_fn_entry fmaM.get_f0 rfl, runBM_unfold]
  refine_norm
  refine_norm_calls [Module.func?, LLVM2Lean.IR.Intrinsic.exec_fmuladd_mk,
    LLVM2Lean.IR.Intrinsic.exec_fma_mk, getElem?_one, getElem?_two]
  rw [headers_fma.enterActive_eq, bind_ret_call (retsIn_fmuladd cfg.fp a b c),
    bind_ret_call (retsIn_fma cfg.fp a b c)]
  -- the entry (activation, limits, frame) is common
  refine_common
  · exact reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _
  · exact reloc_retDouble _
  -- the step, then a common continuation
  exact refines_bind (reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _) reloc_retDouble
    (refines_fmuladd_fma cfg.fp (f := .double) rfl _ _ _)
    fun _ _ h => h ▸ refines_refl (fun _ => rfl) (reloc_retDouble _)

/-- **`llvm.fmuladd` lowered to `fmul` then `fadd` refines it** on the elaborated IR, for every
defined argument, at every configuration. -/
theorem mulAddLowering (cfg : SemCfg) (a b c : BitVec 64) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Module.call cfg fmuladdM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩)
      (Module.call cfg mulAddM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩) := by
  rw [Module.call_fn_entry fmuladdM.get_f0 rfl, runBM_unfold,
    Module.call_fn_entry mulAddM.get_f0 rfl, runBM_unfold]
  refine_norm
  refine_norm_calls [Module.func?, LLVM2Lean.IR.Intrinsic.exec_fmuladd_mk, getElem?_one, getElem?_two,
    getElem?_three]
  -- the target's two steps as one
  rw [show ∀ k : Val → M Ret, (fbinVal cfg.fp .fmul { } .double (.int 64 (.val a))
      (.int 64 (.val b)) >>= fun x => fbinVal cfg.fp .fadd { } .double x (.int 64 (.val c)) >>= k) =
      (do
        let m ← fbinVal cfg.fp .fmul FFlags.none .double (.int 64 (.val a)) (.int 64 (.val b))
        fbinVal cfg.fp .fadd FFlags.none .double m (.int 64 (.val c))) >>= k from
    fun k => by simp only [bind_assoc]]
  rw [headers_mulAdd.enterActive_eq, bind_ret_call (retsIn_fmuladd cfg.fp a b c),
    bind_ret (retsIn_mulAdd cfg.fp a b c)]
  refine_common
  · exact reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _
  · exact reloc_retDouble _
  exact refines_bind (reloc_fmuladdVal_int cfg.fp (f := .double) rfl _ _ _) reloc_retDouble
    (refines_fmuladd_mulAdd cfg.fp (f := .double) rfl a b c)
    fun _ _ h => h.1 ▸ refines_refl (fun _ => rfl) (reloc_retDouble _)

end LLVM2Lean.Tests.IR.Refine.FmulAdd
