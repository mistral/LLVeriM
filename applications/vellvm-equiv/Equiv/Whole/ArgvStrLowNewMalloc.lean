import Equiv.Whole.ArgvStrLowNew
import Equiv.Whole.LibOkExactEffect
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.UBFreeOracleIndepAStepAlloc
import Equiv.Whole.FreeZeroProvF6
import Equiv.Whole.OtherIntrStepF6
import Equiv.Whole.MemF6InitArgvHigh

/-!
# F5 (c), the `malloc` arm: `newLowMalloc : NewLowMallocStmt`

A machine step from an environment frame acting for `malloc` (`e.exit = none`) adds at most one
block, and that block ends at or below `argvLow` (`NewLow`), under F4's `StrLockV.place.malloc`.

* **Started frame** (`e.started = true`): `envStep` returns `.inl (.env e)` with the state
  unchanged, so `NewLow` is `newLow_refl`.
* **Acting frame**: `envStep` runs `Libc.prelude` (state and ticks kept; its integer head is the
  frame's head argument, `rets_prelude_int`), `withLimits` (the act mark, the ticks kept), then
  `Libc.execAlloc .malloc`: `natArg` (`natArg_inv`: the argument is `.int 64 (.val kb)`),
  `heapAlloc` (`t_heapAlloc`: `Mem.malloc` at alignment `16`, success when the answer at the tick
  is not `1`, placement at the tick after), `errnoSet` (memory kept). `exitLimits`, `builtinResult`,
  the pending events and `beginExit` keep the memory.
* `newLow_malloc`: when `Mem.malloc` adds a block, `PlaceAt` (admissible and below `argvLow`) makes
  `Mem.place` return the answer (`place_eq_of_admissible`), so the one new block ends below
  `argvLow`; otherwise the memory is unchanged.
* `newLow_machineT_malloc` is the step-level form; `newLowMalloc` takes `dc.builtin? = some .malloc`
  and `dc.paramAttrs = {}` from `CorrP` and `InF6` (`heapDecl_of_declOk6`, `pinnedFn?`), and the
  placement premise from `hV.place.malloc`.

Rule 6 is in `ArgvStrLowNewMallocExamples`. Nothing is assumed: no `axiom`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false
namespace Equiv.Whole.ArgvStrEq
open Equiv.Whole.F6 (oracleOf6 argvLow)

theorem t_heapAlloc [Who] {n : Nat} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    (h : (Libc.heapAlloc {} .malloc n : M Val).run o s = .ret l (.ok v, s')) :
    ∃ q, s.mem.malloc .malloc n 16 (o.int (HasTicks.tick s .int) != 1)
      (o.int (HasTicks.tick s .int + 1)) = .ok (q, s'.mem) := by
  simp only [Libc.heapAlloc, Libc.allocOk, Libc.allocSucceeds, Libc.heapFits, SemM.run_bind,
    bind_assoc, pure_bind] at h
  simp only [FVM.chooseInt, FVM.SemM.run_choose, FVM.T.ret_bind, FVM.T.prepend_nil,
    access_mem, memAccess_malloc, run_liftMem, Bool.and_true, SemM.run_pure] at h
  have hm : (HasTicks.bump (HasTicks.bump s ChoiceKind.int) ChoiceKind.int).mem = s.mem := rfl
  have ht : HasTicks.tick (HasTicks.bump s ChoiceKind.int) ChoiceKind.int =
      HasTicks.tick s ChoiceKind.int + 1 := HasTicks.tick_bump_self _ _
  rw [hm, ht] at h
  change ∃ q, s.mem.malloc Fam.malloc n 16 (o.get ChoiceKind.int (HasTicks.tick s ChoiceKind.int) != 1)
    (o.get ChoiceKind.int (HasTicks.tick s ChoiceKind.int + 1)) = .ok (q, s'.mem)
  generalize s.mem.malloc Fam.malloc n 16 _ _ = r at h ⊢
  rcases r with e | ⟨q, mm⟩
  · simp [T.ret_bind] at h
  · simp only [T.ret_bind, T.prepend_nil] at h
    cases h
    exact ⟨q, rfl⟩

theorem meta?_ge_none {mm : Mem} {b : Nat} (hb : mm.blocks.size ≤ b) : mm.meta? b = none := by
  unfold Mem.meta?; exact Array.getElem?_eq_none hb

theorem newLow_refl (mm : Mem) : NewLow mm mm := fun _ _ hb hk _ => by
  rw [meta?_ge_none hb] at hk; cases hk

/-- A write that keeps the block table (`MemWriteNF`: `malloc`'s `errno` store on a null result)
after a `NewLow` step keeps it `NewLow`. -/
theorem newLow_writeNF {mm mm1 mm' : Mem} (h : NewLow mm mm1)
    (hw : UBFreeOracleIndepAEnvCase.MemWriteNF mm1 mm') : NewLow mm mm' :=
  fun b k' hb hk hpos => h b k' hb (by rw [← hw.meta? b]; exact hk) hpos

theorem newLow_malloc {mm mm' : Mem} {n : Nat} {ok : Bool} {c : Nat} {q : Ptr}
    (h : mm.malloc .malloc n 16 ok c = .ok (q, mm'))
    (hP : ok = true → n < Mem.maxAlloc → PlaceAt mm n 16 c) : NewLow mm mm' := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact newLow_refl _
  · rename_i hc
    have hok : ok = true := by cases ok <;> simp_all
    have hn : n < Mem.maxAlloc := by
      cases ok <;> simp_all
    obtain ⟨hA, hlt⟩ := hP hok hn
    obtain ⟨x, hx, rfl, rfl⟩ := Mem.alloc_eq_ok h
    rw [show max 16 1 = 16 from rfl, MemF6InitArgvHigh.place_eq_of_admissible hA] at hx
    cases hx
    have hfit : c < 2 ^ 64 := by
      have : c + n < 2 ^ 46 := hlt
      omega
    intro b k' hb hk _
    rw [Mem.meta?_push] at hk
    split at hk
    · cases hk
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      exact Nat.le_of_lt hlt
    · rename_i hne
      rw [meta?_ge_none hb] at hk; cases hk

open Equiv.Whole.UBFreeOracleIndepAStepAlloc (rets_checkAttrs_lib) in
open Equiv.Whole.UBFreeOracleIndepB (applyLeaf_empty_int' paramAt_empty builtinChecks_empty) in
theorem rets_checkAttrs_int [Who] (what : String) (v : Val) :
    Rets (fun w => ∀ n x, w = .int n x → v = .int n x) (checkAttrs what {} v : M Val) := by
  have e : (checkAttrs what {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind fun _ => Rets.pure fun _ _ h => by cases h
  | ptr q =>
    simp only [ValMd.applyPoison]
    rw [UBFreeOracleIndepB.applyLeaf_empty_ptr]
    intro o s l a s' h
    rw [run_memRead] at h
    cases h
    intro n x hp
    split at hp <;> cases hp
  | int n x =>
    simp only [ValMd.applyPoison]
    rw [applyLeaf_empty_int']
    exact Rets.pure fun _ _ h => h
  | _ =>
    simp only [ValMd.applyPoison]
    exact Rets.pure fun _ _ h => h

/-- What `Libc.prelude` returns at the head, if an integer: the frame's head argument. -/
theorem rets_prelude_int [Who] (f : Libc.Fn) (e : EnvFrame) (dc : Decl)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) :
    Rets (fun as : List Val => ∀ n x, as.head? = some (.int n x) → e.args.head? = some (.int n x))
      (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine Rets.bind_of (Q := fun as : List Val => ∀ n x, as.head? = some (.int n x) →
    e.args.head? = some (.int n x)) ?_ fun args hargs => ?_
  · unfold checkArgs
    cases ha : e.args with
    | nil => simp only [List.zipIdx_nil, List.mapM_nil]; exact Rets.pure fun _ _ h => by cases h
    | cons v vs =>
      simp only [List.zipIdx_cons, List.mapM_cons]
      rw [UBFreeOracleIndepB.paramAt_empty hp, UBFreeOracleIndepB.builtinChecks_empty]
      refine Rets.bind_of (rets_checkAttrs_int _ v) fun w hw => Rets.bind fun ws => Rets.pure ?_
      intro n x hh
      simp only [List.head?_cons, Option.some.injEq] at hh ⊢
      exact hw n x hh
  · dsimp only
    repeat' (first
      | exact Rets.pure hargs
      | exact Rets.throw _
      | (refine Rets.bind fun _ => ?_)
      | split)

theorem natArg_inv [Who] {v : Val} {k : Nat} {o : Orc} {s s' : St} {l : List Event}
    (h : (Libc.natArg 64 v : M Nat).run o s = .ret l (.ok k, s')) :
    ∃ kb : BitVec 64, v = .int 64 (.val kb) ∧ k = kb.toNat := by
  unfold Libc.natArg at h
  obtain ⟨_, x, s1, _, h1, h⟩ := run_bind_ok_inv h
  cases v with
  | int w x' =>
    by_cases hw : w = 64
    · subst hw
      rw [Val.asInt_int, SemM.run_pure] at h1; cases h1
      cases x with
      | val kb => rw [SemM.run_pure] at h; cases h; exact ⟨kb, rfl, rfl⟩
      | poison => exact absurd h (by simp [ub, SemM.run_throw])
    · simp only [Val.asInt, hw, ↓reduceDIte] at h1
      exact absurd (show (throw _ : M _).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
  | _ =>
    simp only [Val.asInt] at h1
    exact absurd (show (throw _ : M _).run o s = _ from h1) (by rw [SemM.run_throw]; simp)

open LibOkExactEffect (tk k_natArg tick_of_tk k_prelude k_access) in
open UBFreeOracleIndepAEnvFacts (mk_natArg nf_errnoSet) in
/-- **`malloc`'s own run** (`Libc.execAlloc .malloc`) from `s`, given that the placement answer is
`PlaceAt` whenever the allocation succeeds, adds only a low block. -/
theorem newLow_execMalloc [Who] {e : EnvFrame} {dc : Decl} {as : List Val} {o : Orc} {s s' : St}
    {l : List Event} {r : Libc.Res}
    (h : (Libc.execAlloc {} .malloc e dc as : M Libc.Res).run o s = .ret l (.ok r, s'))
    (hP : ∀ kb : BitVec 64, as.head? = some (.int 64 (.val kb)) →
      o.int (HasTicks.tick s .int) ≠ 1 → kb.toNat < Mem.maxAlloc →
      PlaceAt s.mem kb.toNat 16 (o.int (HasTicks.tick s .int + 1))) :
    NewLow s.mem s'.mem := by
  unfold Libc.execAlloc at h
  match as, h, hP with
  | [n], h, hP =>
    simp only at h
    obtain ⟨_, k, s1, _, hn, h⟩ := run_bind_ok_inv h
    have t1 : tk s1 = tk s := (k_natArg 64 n).run hn
    have e1 : s1.mem = s.mem := (mk_natArg _ _).run hn
    obtain ⟨kb, rfl, rfl⟩ := natArg_inv hn
    obtain ⟨_, v, s2, _, ha, h⟩ := run_bind_ok_inv h
    obtain ⟨_, _, s3, _, he, h⟩ := run_bind_ok_inv h
    have hw3 := nf_errnoSet _ _ _ _ _ _ _ _ _ he
    rw [SemM.run_pure] at h; cases h
    obtain ⟨q, hq⟩ := t_heapAlloc ha
    refine newLow_writeNF ?_ hw3
    rw [tick_of_tk t1, e1] at hq
    refine newLow_malloc hq fun hok hlt => hP kb rfl ?_ hlt
    simpa using hok
  | [], h, _ => cases h
  | _ :: _ :: _, h, _ => cases h

open LibOkExactEffect (tk tick_of_tk k_prelude k_access) in
open UBFreeOracleIndepAEnvCase (mk_prelude mk_acc_actMark mk_exitLimits mk_br mk_pending
  mk_beginExit) in
/-- **An acting `malloc` environment frame's step** adds only a low block, given `PlaceAt` at the
answers `malloc`'s run reads (success at the tick, placement at the tick after) whenever the frame
has not started. -/
theorem newLow_envStep_malloc [Who] {m : Module} {e : EnvFrame} {dc : Decl} {o : Orc} {s s' : St}
    {l : List Event} {y : StepRes} (hex : e.exit = none) (hd : m.decls[e.decl]? = some dc)
    (hb : dc.builtin? = some .malloc) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok y, s'))
    (hP : e.started = false → ∀ kb : BitVec 64, e.args.head? = some (.int 64 (.val kb)) →
      o.int (HasTicks.tick s .int) ≠ 1 → kb.toNat < Mem.maxAlloc →
      PlaceAt s.mem kb.toNat 16 (o.int (HasTicks.tick s .int + 1))) :
    NewLow s.mem s'.mem := by
  have hr : m.replaces? Libc.Fn.malloc = none := rfl
  simp only [envStep, hex, Module.decl?, hd, hb, hr, pure_bind] at h
  cases hst : e.started with
  | true =>
    simp only [hst, ↓reduceIte] at h
    rw [SemM.run_pure] at h; cases h
    exact newLow_refl _
  | false =>
    simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, as, s1, _, h1, h⟩ := run_bind_ok_inv h
    have e1 : s1.mem = s.mem := (mk_prelude _ e dc).run h1
    have t1 : tk s1 = tk s := (k_prelude _ e dc).run h1
    have hh := rets_prelude_int _ e dc hpa _ _ _ _ _ h1
    obtain ⟨_, s0, s2, _, hg, h⟩ := run_bind_ok_inv h
    rw [run_get] at hg; cases hg
    obtain ⟨_, r, s5, _, hw, h⟩ := run_bind_ok_inv h
    unfold withLimits at hw
    obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
    have e3 : s3.mem = s1.mem := (mk_acc_actMark _).run ha
    have t3 : tk s3 = tk s1 := (k_access _).run ha
    obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
    rw [run_modify] at hm; cases hm
    obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
    obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
    rw [SemM.run_pure] at hw; cases hw
    have e6 : s5.mem = s4.mem := (mk_exitLimits _).run hel
    have hN : NewLow s.mem s5.mem := by
      rw [e6]
      have := newLow_execMalloc (o := o) (s := s3.setActs (e.attrs.envAct mk :: s3.acts))
        (s' := s4) (as := as) (e := e) (dc := dc) hxr ?_
      · simpa [StG.setActs, e3, e1] using this
      · intro kb hk h1' hlt
        have ht : HasTicks.tick (s3.setActs (e.attrs.envAct mk :: s3.acts)) .int =
            HasTicks.tick s .int := by
          rw [← tick_of_tk t1, ← tick_of_tk t3]; rfl
        have hm' : (s3.setActs (e.attrs.envAct mk :: s3.acts)).mem = s.mem := by
          simp [StG.setActs, e3, e1]
        rw [ht, hm']
        rw [ht] at h1'
        exact hP hst kb (hh _ _ hk) h1' hlt
    cases r with
    | ret v =>
      simp only at h
      obtain ⟨_, v1, s7, _, hbr, h⟩ := run_bind_ok_inv h
      have e7 : s7.mem = s5.mem := (mk_br e dc as v hpa).run hbr
      obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
      have e8 : s8.mem = s7.mem := (mk_pending _).run hpe
      rw [SemM.run_pure] at h; cases h
      rw [e8, e7]; exact hN
    | exit c =>
      simp only at h
      obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
      have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
      have e9 : s'.mem = s8.mem := (mk_beginExit e _).run h
      rw [e9, e8]; exact hN
    | trap =>
      exfalso
      simp only at h
      obtain ⟨_, _, s8, _, -, h⟩ := run_bind_ok_inv h
      exact absurd (show (throw _ : M StepRes).run o s8 = _ from h)
        (by rw [SemM.run_throw]; simp)
    | hang =>
      simp only at h
      obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
      have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
      rw [SemM.run_pure] at h; cases h
      rw [e8]; exact hN
    | next c =>
      simp only at h
      obtain ⟨_, _, s8, _, hpe, h⟩ := run_bind_ok_inv h
      have e8 : s8.mem = s5.mem := (mk_pending _).run hpe
      rw [SemM.run_pure] at h; cases h
      rw [e8]; exact hN

open UBFreeOracleIndepAReach (machineT_inl run_map_ok) in
/-- **A machine step from an acting `malloc` environment frame** adds only a low block, given
`PlaceAt` at the answers `malloc`'s run reads whenever the frame has not started. -/
theorem newLow_machineT_malloc {m : Module} {o : Orc} {x x' : MCfg} {l' : List Event}
    {e : EnvFrame} {st : List CallFrame} {dc : Decl} (hx1 : x.1 = .exec (.env e) st)
    (hex : e.exit = none) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hm : machineT {} m o x = .ret l' (.inl x'))
    (hP : e.started = false → ∀ kb : BitVec 64, e.args.head? = some (.int 64 (.val kb)) →
      o.int (HasTicks.tick x.2 .int) ≠ 1 → kb.toNat < Mem.maxAlloc →
      PlaceAt x.2.mem kb.toNat 16 (o.int (HasTicks.tick x.2 .int + 1))) :
    NewLow x.2.mem x'.2.mem := by
  letI : Who := Who.main
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hP ⊢
  subst hx1
  obtain ⟨y, h1, -⟩ := run_map_ok h
  exact newLow_envStep_malloc hex hd hb hpa h1 hP

open Equiv.Whole (ReachL mainIdx) in
open Equiv.Whole.GlueF6Full (argcArgsL) in
/-- **(c), the `malloc` arm, proved.** -/
theorem newLowMalloc : NewLowMallocStmt := by
  intro p m f fn l s1 hc x x' l' e st dc _ hV hx1 hex hd hname hm
  obtain ⟨hp, hcp, -⟩ := hc
  obtain ⟨ws, hC⟩ := hcp.1
  have hH := FreeZeroProvF6.heapDecl_of_declOk6 hC (OtherIntrF6.declOkD_of_inF6 hp)
  have hb : dc.builtin? = some .malloc := by
    have := hH.1 _ dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hpa := (hH.2 _ dc hd hb).2
  refine newLow_machineT_malloc hx1 hex hd hb hpa hm fun hst kb hk h1' hlt => ?_
  exact hV.place.malloc e st dc kb hx1 hex hst hd hname hk h1' hlt

end Equiv.Whole.ArgvStrEq
