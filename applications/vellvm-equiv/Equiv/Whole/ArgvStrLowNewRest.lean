import Equiv.Whole.ArgvStrLowNewRestSeam
import Equiv.Whole.ArgvStrLowNewEnv
import Equiv.Whole.ArgvStrLowNewWf
import Equiv.Whole.UBFreeF4ConverseWalkInstr

/-!
# F5 (c), the rest arm: a step that is not `Placing` adds no block

`NewLowRestStmt` (`ArgvStrLowNew`): a continuing machine step of the `"todo"` run from a reached
configuration that is not `Placing` (no `alloca` head, no acting `malloc` frame) places its new
blocks below `argvLow` (`NewLow`). It holds because such a step adds **no** block:
`x'.2.mem.blocks.size ≤ x.2.mem.blocks.size` (`size_step_rest`), and a block at or above the old
count is then absent from the new memory, so `NewLow` holds vacuously (`newLow_of_size_le`).

The block count, by machine state:

| state | step | why the count does not grow |
|---|---|---|
| `.call cc st` | `init` | keeps the view (`viewK_init`) |
| `.exec (.fn fr) st`, `call` head | `fnStep` | the seam `SizeCallArmStmt` |
| `.exec (.fn fr) st`, `alloca` head | | excluded: `Placing` |
| `.exec (.fn fr) st`, other head | `fnStep` | `SzK` walk (`szK_checkInstEffect`, `szK_inst_exec`, the checks' views) |
| `.exec (.fn fr) st`, past the last instruction | `fnStep` | the seam `SizeTermArmStmt` |
| `.exec (.env e) st` | `envStep` | `size_machineT_env_rest`; the acting `malloc` frame is `Placing` |
| `.ret r []` | | does not continue |
| `.ret r (.fn fr :: st)` | `fnResume` | `r = .ret v` (F8 `noUnwind`), `fr` is `FrameF4` so its arguments end plainly: `viewK_fnResume_ret` |
| `.ret r (.env e :: st)` | `EnvFrame.resume` | `r = .ret v`, `e.exit ≠ none` (F8 `noCallback`): an exit flag or nothing |

`Mem.Wf` at the reached configuration (the `SzK` walk's and the seams' premise) is `wf_reach6`;
F8 is `strShape_reach`, `FrameF4` is `stackF4_of_reach`.

* `newLowRest_of_arms (hC : SizeCallArmStmt) (hT : SizeTermArmStmt) : NewLowRestStmt`.

Nothing is assumed: no `axiom`, no `sorry`. Rule 6 is in `ArgvStrLowNewRestExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 argvLow)
open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok)
open Equiv.Whole.UBFreeOracleIndepAFnStep (func?_run block?_run)
open Equiv.Whole.UBFreeF4Converse4.SzWalk (SzK szK_checkInstEffect szK_inst_exec)

/-- **No block at or above the old count**: a step that does not grow the block count places
nothing new, so `NewLow` holds. -/
theorem newLow_of_size_le {mm mm' : Mem} (h : mm'.blocks.size ≤ mm.blocks.size) :
    NewLow mm mm' := by
  intro b k' hb hk _
  simp only [Mem.meta?] at hk
  rw [Array.getElem?_eq_none (Nat.le_trans h hb)] at hk
  cases hk

section
variable [Who]

omit [Who] in
/-- A returning run of an `SzK` step from a well-formed memory does not grow the count. -/
theorem size_le_of_szK {α : Type} {x : M α} (hx : SzK α x) {o : Orc} {s s' : St}
    {l : List Event} {a : α} (hw : s.mem.Wf) (h : x.run o s = .ret l (.ok a, s')) :
    s'.mem.blocks.size ≤ s.mem.blocks.size := by
  have := (hx s.mem.blocks.size).run (o := o) (s := s) ⟨hw, Nat.le_refl _⟩
  rw [h] at this
  exact this.2

/-- A returning run of a view-keeping step keeps the count. -/
theorem size_le_of_view {α : Type} {x : M α} (hx : ViewK α x) {o : Orc} {s s' : St}
    {l : List Event} {a : α} (hw : s.mem.Wf) (h : x.run o s = .ret l (.ok a, s')) :
    s'.mem.blocks.size ≤ s.mem.blocks.size :=
  size_le_of_szK (SzK.of_view hx) hw h

/-- **The other instructions** (not `call`, not `alloca`): `fnStep`'s body at such a head is an
`SzK` walk. -/
theorem szK_instBody (m : Module) (fn : Func) (fr : FnFrame) (i : Inst) :
    SzK Val (do
      let (ur, pz) ← checkInstEffect fr.env i
      let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
      checkCasWrite fr.env i v
      poisonInits pz
      nosyncLate m i
      pure v : M Val) := by
  repeat' (first
    | exact szK_inst_exec _ _ _ _ _ _
    | exact szK_checkInstEffect _ _
    | exact SzK.of_view viewK_poisonInits
    | exact SzK.of_view (viewK_nosyncLate _ _)
    | exact SzK.of_view (viewK_checkCasWrite _ _ _)
    | exact Closed.pure _
    | sz_struct)

end

/-- **A function frame's step that is not at an `alloca`** does not grow the count: the `call`
class by `hC`, the terminator class by `hT`, the other instructions by `szK_instBody`. -/
theorem size_fnStep_rest (hC : SizeCallArmStmt) (hT : SizeTermArmStmt) {p : Equiv.Fragment.Prog}
    {m : Module} (hp : Equiv.Fragment.InF6 p) (hcp : Equiv.Corr.CorrP p m) {fr : FnFrame}
    (hA : ∀ t cw count al sd, headInst m fr ≠ some (.alloca t cw count al sd))
    {o : Orc} {s s' : St} {l : List Event} {y : StepRes} (hW : s.mem.Wf)
    (h0 : (letI : Who := Who.main; (fnStep {} m fr : M StepRes).run o s) = .ret l (.ok y, s')) :
    s'.mem.blocks.size ≤ s.mem.blocks.size := by
  letI : Who := Who.main
  have h1 := h0
  unfold fnStep at h1
  obtain ⟨_, fn, s1, _, h2, hr1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, hs1⟩ := func?_run h2
  subst s1
  obtain ⟨_, b, s2, l2, h3, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, hs2⟩ := block?_run h3
  subst s2
  split at hr2
  · rename_i c hc
    exact hC p m hp hcp fr fn b c hfe hb hc o s s' l y hW h0
  · rename_i t cw count al sd hc
    exact absurd (by simp [headInst, hfe, hb, hc]) (hA t cw count al sd)
  · rename_i i hnc hna hc
    have hr3 : ((do
        let (ur, pz) ← checkInstEffect fr.env i
        let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) >>= fun v =>
          (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) : M StepRes)).run o s
        = .ret l2 (.ok y, s') := by
      simpa only [bind_assoc, pure_bind] using hr2
    obtain ⟨_, v, s3, _, h4, h5⟩ := run_bind_ok_inv hr3
    rw [run_pure] at h5; cases h5
    exact size_le_of_szK (szK_instBody m fn fr i) hW h4
  · rename_i hn
    exact hT p m hp hcp fr fn b hfe hb hn o s s' l y hW h0

/-- **The count does not grow** across a continuing step of the `"todo"` run from a reached
configuration that is not `Placing`, given the two seams. -/
theorem size_step_rest (hC : SizeCallArmStmt) (hT : SizeTermArmStmt) :
    ∀ p m f fn l s1, StrCtx p m f fn l s1 →
      ∀ x x' l', ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x → ¬ Placing m x →
        machineT {} m (oracleOf6 p m "todo") x = .ret l' (.inl x') →
        x'.2.mem.blocks.size ≤ x.2.mem.blocks.size := by
  intro p m f fn l s1 hc x x' l' hx hP hm
  have hW := wf_reach6 p m f fn l s1 hc x hx
  have hSh := strShape_reach p m f fn l s1 hc x hx
  have hst := stackF4_of_reach (shapeCtx_of_strShape strShape_reach hc) hx
  have hdb : Equiv.Corr.DeclsBuiltin m := declsBuiltin_of_ctx hc.1 hc.2.1
  letI : Who := Who.main
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h hW hst ⊢
  match c, h, hm, hP, hSh, hst with
  | .call cc st, h, _, _, _, _ =>
    obtain ⟨fr, h1, -⟩ := run_map_ok h
    change (init {} m cc : M CallFrame).run _ s = _ at h1
    exact size_le_of_view (viewK_init {} m cc) hW h1
  | .exec (.fn fr) st, h, _, hP, _, _ =>
    obtain ⟨y, h1, -⟩ := run_map_ok h
    change (fnStep {} m fr : M StepRes).run _ s = _ at h1
    exact size_fnStep_rest hC hT hc.1 hc.2.1
      (fun t cw count al sd hi => hP (Or.inl ⟨fr, st, t, cw, count, al, sd, rfl, hi⟩)) hW h1
  | .exec (.env e) st, _, hm, hP, _, _ =>
    exact Nat.le_of_eq (size_machineT_env_rest hdb (x := (.exec (.env e) st, s)) rfl
      (fun ⟨he, dc, hd, hn⟩ => hP (Or.inr ⟨e, st, dc, rfl, he, hd, hn⟩)) hm)
  | .ret r [], h, _, _, _, _ =>
    simp [mstep, SemM.run_pure] at h
  | .ret r (.fn fr :: st), h, _, _, hSh, hst =>
    obtain ⟨v, rfl⟩ := hSh.noUnwind r (.fn fr) st rfl
    obtain ⟨y, h1, -⟩ := run_map_ok h
    change (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)).run _ s = _ at h1
    have hF : Equiv.Whole.UBFreeOracleIndepB.FrameF4 fr := hst (.fn fr) List.mem_cons_self
    have hA := hF.2.2.2.2.1
    exact size_le_of_view (viewK_fnResume_ret m fr v fun a ha => by
      rw [hA a ha]; exact ⟨rfl, rfl⟩) hW h1
  | .ret r (.env e :: st), h, _, _, hSh, _ =>
    obtain ⟨v, rfl⟩ := hSh.noUnwind r (.env e) st rfl
    have hne := hSh.noCallback v e st rfl
    obtain ⟨y, h1, -⟩ := run_map_ok h
    change (EnvFrame.resume e (.ret v) : M (CallFrame ⊕ Ret)).run _ s = _ at h1
    simp only [EnvFrame.resume] at h1
    split at h1
    · obtain ⟨_, _, s1, _, h2, h3⟩ := run_bind_ok_inv h1
      rw [IR.run_modify] at h2; cases h2
      rw [SemM.run_pure] at h3; cases h3
      exact Nat.le_refl _
    · rw [SemM.run_pure] at h1; cases h1
      exact Nat.le_refl _
    · rename_i hn
      exact absurd hn hne

/-- **The rest arm, given its two seams.** -/
theorem newLowRest_of_arms (hC : SizeCallArmStmt) (hT : SizeTermArmStmt) : NewLowRestStmt :=
  fun p m f fn l s1 hc x x' l' hx _ hP hm =>
    newLow_of_size_le (size_step_rest hC hT p m f fn l s1 hc x x' l' hx hP hm)

end Equiv.Whole.ArgvStrEq
