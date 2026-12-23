import Equiv.Whole.ArgvStrLowNew
import Equiv.Whole.ArgvStrLowNewMalloc
import Equiv.Whole.ArgvStrBundles
import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.UBFreeOracleIndepAEnvAvoidStep
import Equiv.Whole.MemF6InitArgvHigh

/-!
# F5 (c), the `alloca` arm: `newLowAlloca : NewLowAllocaStmt`

A machine step from a function frame at an `alloca` adds at most one block. Under F4's
`StrLockV.place.alloca`, that block ends below `argvLow` (`NewLow`).

* `place_eq_of_admissible_live`: an answer admissible over the alive ranges is kept by
  `Mem.place` in either lifecycle state. An alive placement checks against the alive ranges; a dead
  one (`startsDead`) checks against none, and there admissibility is its static part.
* `newLow_alloca`: `Mem.alloca` at a `PlaceAt` answer pushes one block at that answer, which ends
  below `argvLow`.
* `newLow_allocaStep`: `allocaStep`'s run evaluates the count, which is plain (`OpdPlain`, so its
  evaluation keeps the state, `MemFree.opdEval`). It then reads it as a defined `iN`, checks
  `maxAlloc`, takes the answer at the internal tick (`chooseInt`), charges the stack (block records
  kept, `blocks_charge`) and calls `Mem.alloca`. `StrPlace.alloca`'s premise is exactly what that
  run has read: the count's value (`OpdVal`) and the size below `maxAlloc`.
* `strNewStmt_of_rest`: `StrNewStmt` from `NewLowRestStmt` alone, with the alloca and malloc arms
  discharged.
* `newLow_machineT_alloca` is the step-level form (`fnStep`'s `alloca` arm). `newLowAlloca` takes
  `OpdPlain` from `CorrP` (`allocaPlainM_of_corrP`) and the placement from `hV.place.alloca`.

Nothing is assumed: no `axiom`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (oracleOf6 argvLow)

/-- **An answer admissible over the alive ranges is kept by `Mem.place`**, alive or dead. -/
theorem place_eq_of_admissible_live {m : Mem} {live : Live} {size align c : Nat}
    (h : Layout.Admissible Mem.layout m.occupied size align c) :
    m.place live size align c = some c := by
  unfold Mem.place
  simp only [h.toStatic, ↓reduceIte]
  split
  · rfl
  · cases live <;> simp [Mem.rivals, Layout.decode, h, Layout.admissible_nil, h.toStatic]

/-- `NewLow` reads only the block records. -/
theorem newLow_of_blocks {mm mm1 mm' : Mem} (hb : mm1.blocks = mm.blocks) (h : NewLow mm1 mm') :
    NewLow mm mm' := by
  intro b k' hsz hk hpos
  exact h b k' (by rw [hb]; exact hsz) hk hpos

/-- **`Mem.alloca` at a `PlaceAt` answer** adds one block, ending below `argvLow`. -/
theorem newLow_alloca {mm mm' : Mem} {size al c : Nat} {d : Bool} {p : Ptr}
    (h : mm.alloca size al d c = .ok (p, mm')) (hP : PlaceAt mm size (max al 1) c) :
    NewLow mm mm' := by
  obtain ⟨_, _, x, -, -, hx, -, rfl⟩ := Mem.alloca_eq_ok h
  obtain ⟨hA, hlt⟩ := hP
  rw [place_eq_of_admissible_live hA] at hx
  cases hx
  have hfit : c < 2 ^ 64 := by
    have : c + size < 2 ^ 46 := hlt
    omega
  intro b k' hb hk _
  simp only [Mem.meta?, Array.getElem?_push] at hk
  split at hk
  · cases hk
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
    exact Nat.le_of_lt hlt
  · rw [Array.getElem?_eq_none hb] at hk; cases hk

theorem getDefined_run_ok [Who] {w : Nat} {why : String} {x : PVal w} {o : Orc} {s s' : St}
    {l : List Event} {n : BitVec w}
    (h : (PVal.getDefined why x : M (BitVec w)).run o s = .ret l (.ok n, s')) :
    x = .val n ∧ s' = s := by
  cases x with
  | val y =>
    change (pure y : M (BitVec w)).run o s = _ at h
    rw [SemM.run_pure] at h; cases h; exact ⟨rfl, rfl⟩
  | poison =>
    change (throw (Outcome.ub why) : M (BitVec w)).run o s = _ at h
    rw [SemM.run_throw] at h; cases h

/-- **`allocaStep`'s run** with a plain count adds only a low block, given `PlaceAt` at the answer
of the internal tick, whenever the count evaluates to a defined `n` and the size is below
`maxAlloc`. -/
theorem newLow_allocaStep [Who] {cfg : SemCfg} {ρ : Env} {static sd : Bool} {t : Ty} {cw : Nat}
    {count : Opd} {al : Nat} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    (hpl : OpdPlain count)
    (h : (allocaStep cfg ρ static sd t cw count al : M Val).run o s = .ret l (.ok v, s'))
    (hP : ∀ n : BitVec cw, (∃ l1 s1, (count.eval ρ : M Val).run o s =
        .ret l1 (.ok (.int cw (.val n)), s1)) → n.toNat * t.allocSize < Mem.maxAlloc →
      PlaceAt s.mem (n.toNat * t.allocSize) (max (alignOr t al) 1)
        (o.int (HasTicks.tick s .int))) :
    NewLow s.mem s'.mem := by
  unfold allocaStep at h
  obtain ⟨_, w, s1, _, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨r, hr, -⟩ := MemFree.opdEval ρ hpl o s
  rw [hr] at h1
  cases h1
  obtain ⟨_, pv, s2, _, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨x, hw, hpv, hs2⟩ : ∃ x : PVal cw, w = .int cw x ∧ pv = x ∧ s2 = s := by
    cases w with
    | int w' x =>
      by_cases hw : w' = cw
      · subst hw
        rw [Val.asInt_int, SemM.run_pure] at h2; cases h2
        exact ⟨_, rfl, rfl, rfl⟩
      · simp only [Val.asInt, hw, ↓reduceDIte] at h2
        exact absurd (show (throw _ : M _).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | _ =>
      simp only [Val.asInt] at h2
      exact absurd (show (throw _ : M _).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
  subst hpv hw
  rw [hs2] at hB
  obtain ⟨_, n, s3, _, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨hn, hs3⟩ := getDefined_run_ok h3
  cases hn
  rw [hs3] at hC
  clear h hA hB
  have h := hC
  clear hC
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    exact absurd hu (by simp [ub, SemM.run_throw])
  · rename_i hmax
    have hPl := hP n ⟨_, _, hr⟩ (by omega)
    obtain ⟨_, c, s5, _, h5, h⟩ := run_bind_ok_inv h
    rw [SemM.run_choose] at h5; cases h5
    obtain ⟨_, _, s6, _, h6, h⟩ := run_bind_ok_inv h
    rw [stackWrite_charge, run_memWrite] at h6
    split at h6
    · rename_i mm1 hch
      cases h6
      obtain ⟨_, p, s7, _, h7, h⟩ := run_bind_ok_inv h
      rw [access_mem, memAccess_alloca, run_liftMem] at h7
      split at h7
      · rename_i p' mm2 hal
        cases h7
        rw [SemM.run_pure] at h; cases h
        have hb1 := Equiv.Whole.UBFreeOracleIndepAEnvAvoid.blocks_charge hch
        refine newLow_of_blocks hb1 (newLow_alloca hal ?_)
        have hocc : mm1.occupied = s.mem.occupied := by
          unfold Mem.occupied; rw [hb1]; rfl
        obtain ⟨hA, hlt⟩ := hPl
        exact ⟨by rw [hocc]; exact hA, hlt⟩
      · cases h7
    · cases h6

open UBFreeOracleIndepAReach (machineT_inl run_map_ok) in
/-- **A machine step from a function frame at an `alloca`** with a plain count adds only a low
block, given `StrPlace.alloca`'s placement. -/
theorem newLow_machineT_alloca {m : Module} {o : Orc} {x x' : MCfg} {l' : List Event}
    {fr : FnFrame} {st : List CallFrame} {t : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    (hx1 : x.1 = .exec (.fn fr) st) (hi : headInst m fr = some (.alloca t cw count al sd))
    (hpl : OpdPlain count) (hm : machineT {} m o x = .ret l' (.inl x'))
    (hP : ∀ n, OpdVal o x.2 fr.env count (.int cw (.val n)) →
      n.toNat * t.allocSize < Mem.maxAlloc →
      PlaceAt x.2.mem (n.toNat * t.allocSize) (max (alignOr t al) 1) (o.int x.2.ticks.int)) :
    NewLow x.2.mem x'.2.mem := by
  letI : Who := Who.main
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hP ⊢
  subst hx1
  obtain ⟨y, h1, -⟩ := run_map_ok h
  change (fnStep {} m fr : M StepRes).run o s = _ at h1
  unfold headInst at hi
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
  obtain ⟨fn0, hfe0, b0, hb0, hi0⟩ := hi
  unfold fnStep at h1
  obtain ⟨_, fn, s1, _, h2, h1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, rfl⟩ := UBFreeOracleIndepAFnStep.func?_run h2
  rw [hfe0] at hfe; cases hfe
  obtain ⟨_, b, s2, _, h3, h1⟩ := run_bind_ok_inv h1
  obtain ⟨hb, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h3
  rw [hb0] at hb; cases hb
  simp only [hi0] at h1
  obtain ⟨_, v, s3, _, h4, h1⟩ := run_bind_ok_inv h1
  rw [SemM.run_pure] at h1; cases h1
  exact newLow_allocaStep hpl h4 fun n hn hlt => hP n hn hlt

open Equiv.Whole (ReachL mainIdx) in
open Equiv.Whole.GlueF6Full (argcArgsL) in
/-- **(c), the `alloca` arm, proved.** -/
theorem newLowAlloca : NewLowAllocaStmt := by
  intro p m f fn l s1 hc x x' l' fr st t cw count al sd _ hV hx1 hi hm
  obtain ⟨-, hcp, -⟩ := hc
  have hpl : OpdPlain count := by
    unfold headInst at hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
    obtain ⟨fn0, hfe0, b0, hb0, hi0⟩ := hi
    exact allocaPlainM_of_corrP hcp _ _ _ _ _ _ _ _ _ _ hfe0 hb0 hi0
  exact newLow_machineT_alloca hx1 hi hpl hm (hV.place.alloca fr st t cw count al sd hx1 hi)

/-- F5 (c) assembled from the alloca arm (`newLowAlloca`) and the malloc arm
(`newLowMalloc`): only the no-new-block rest arm (`NewLowRestStmt`) remains. -/
theorem strNewStmt_of_rest (hR : NewLowRestStmt) : StrNewStmt :=
  strNewStmt_of newLowAlloca newLowMalloc hR

end Equiv.Whole.ArgvStrEq
