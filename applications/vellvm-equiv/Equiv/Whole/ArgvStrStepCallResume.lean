import Equiv.Whole.ArgvStrStepCall
import Equiv.Whole.ArgvStrStepAlloc
import Equiv.Whole.UBFreeOracleIndepBResume
import Equiv.Whole.UBFreeOracleIndepBMem

/-!
# The `fnResume` arm of `.call` (`CallArmStmt FnResumeG`)

`callArm_fnResume_of : CallResumeShapeStmt → CallArmStmt FnResumeG`: at a reached `"todo"`
configuration `.ret r (.fn fr :: st)` under the `.call` bundle (`StrHypCall`), the two runs of
`fnResume m fr r` (`IR/Sem/Step.lean:1334`) from `ArgvStrEq`-related states are related.

| step of `fnResume` | F6 | why both sides run alike |
|---|---|---|
| `releaseCopies fr.copyCharge` | `copyCharge = 0` (`FrameF4`) | `pure ()` |
| `m.func? fr.fn` | a lookup | reads no memory (`memFree_func?`) |
| `if fr.tail then hideFrame fn ρ false` | no `byval` parameter (`modFacts_F6`) | `St.hideMem false` changes the `hidden`/`noModRef` flags of the top frame's blocks, none of them `sb` (`StrHypCall.frames`, `MemStrEq.foldl_modifyMeta`) |
| `callResult` | `R.callResult_plain`: three `applyPoison {}` | reads only whether a pointer has an address (`SS.applyPoison_empty`) |
| `fr.k = .inst` | not `invoke` (`FrameF4`) | `pure` |
| `.unwind e` | excluded (`StrHypCall.noUnwind`) | none |

The caller's shape is the named premise `CallResumeShapeStmt`: `ArgvStrAvoidResume.ResumeShapeStmt`'s
body (every reached `.ret r (.fn fr :: st)` has `UBFreeOracleIndepB.FrameF4 fr`) at `CallArmStmt`'s
context, so one F6 `ReachL` proof discharges both. It is discharged at the argc-drop assembly
(`CallResumeShapeStmt_of_shape`, from `ShapeCtx`'s `stackF4_of_reach` and
`strShape_reach`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-! ## The caller's shape (named premise) -/

/-- **A reached return goes to an F4-shaped caller**, at `CallArmStmt`'s context: the body of
`ArgvStrAvoidResume.ResumeShapeStmt` (`∀ r fr st, x.1 = .ret r (.fn fr :: st) → FrameF4 fr` at every
`ReachL` configuration `x` of the `"todo"` run) under `CallArmStmt`'s binders (`InF6`, `CorrP`,
`RunHypF6`, the argc `@main`, `initModule`'s run). One F6 `ReachL` proof discharges both. -/
def CallResumeShapeStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
        ∀ (r : Ret) (fr : FnFrame) (st : List CallFrame), x.1 = .ret r (.fn fr :: st) → FrameF4 fr

section ResumeKit
variable {sb : BlockId} {o : Orc}

/-- A fold of `modifyMeta` keeps the frames. -/
theorem frames_foldl_modifyMeta (g : BlockMeta → BlockMeta) :
    ∀ (bs : List BlockId) (mm : Mem), (bs.foldl (fun m b => m.modifyMeta b g) mm).frames = mm.frames
  | [], _ => rfl
  | b :: bs, mm => by
    rw [List.foldl_cons, frames_foldl_modifyMeta g bs]
    rfl

/-- **A tail frame's reveal** (`St.hideMem false`) keeps `MemStrEq` and `StrBound` when no frame owns
`sb` (`FramesStr`). -/
theorem MemStrEq.hideMem_false {s s' : St} (hs : ArgvStrEq sb s s') (hB : StrBound sb s'.mem)
    (hF : FramesStr sb s.mem) :
    MemStrEq sb (s.hideMem false) (s'.hideMem false) ∧ StrBound sb (s'.hideMem false) := by
  have hfr : s'.mem.frames = s.mem.frames := hs.mem.frames
  unfold St.hideMem Mem.setFrameHidden
  simp only [Bool.false_eq_true, ite_false]
  rw [hfr]
  cases hm : s.mem.frames with
  | nil =>
    simp only [Mem.setNoModRef, Stack.topBlks, Mem.stack, hm, hfr, List.foldl_nil]
    exact ⟨hs.mem, hB⟩
  | cons fr frs =>
    have hbs : ∀ b ∈ fr.blks, b ≠ sb := hF fr (by rw [hm]; exact List.mem_cons_self)
    obtain ⟨h1, h2⟩ := MemStrEq.foldl_modifyMeta (fun k => { k with hidden := false })
      (fun _ => ⟨rfl, rfl⟩) fr.blks hbs hs.mem hB
    simp only [Mem.setNoModRef, Stack.topBlks, Mem.stack, frames_foldl_modifyMeta, hm, hfr]
    exact MemStrEq.foldl_modifyMeta (fun k => { k with noModRef := false })
      (fun _ => ⟨rfl, rfl⟩) fr.blks hbs h1 h2

variable [Who]

/-- **`hideFrame fn ρ false`** of a function without `byval` parameter, at states whose memory's
frames own no `sb`. -/
theorem SS.hideFrame_false {P : St → Prop} (hP : ∀ s, P s → FramesStr sb s.mem) {fn : Func}
    (hbv : fn.paramAttrs.all (·.byval.isNone) = true) (ρ : Env) :
    SS sb o P Eq (hideFrame fn ρ false : M Unit) (hideFrame fn ρ false) := by
  intro s s' hPs hs hB
  obtain ⟨h1, h2⟩ := MemStrEq.hideMem_false hs hB (hP s hPs)
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [Equiv.Sim.L.run_hideFrame hbv] at h
    cases h
    exact ⟨_, _, Equiv.Sim.L.run_hideFrame hbv s', rfl, hs.setMem h1, h2⟩
  · rw [Equiv.Sim.L.run_hideFrame hbv] at h
    cases h

/-- `applyPoison {}` reads only whether a pointer has an address. -/
theorem SS.applyPoison_empty {P : St → Prop} (v : Val) :
    SS sb o P Eq (ValMd.applyPoison {} v : M Val) (ValMd.applyPoison {} v) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine SS.bind' (SS.mapM_mem vs fun a _ => SS.applyLeaf_empty a) fun _ _ h => ?_
    subst h; exact SS.pure rfl
  | _ => simp only [ValMd.applyPoison]; exact SS.applyLeaf_empty _

/-- **The F6 call result check** (`R.callResult_plain`'s right side). -/
theorem SS.checkAttrsAll_result {P : St → Prop} (v : Val) :
    SS sb o P Eq (checkAttrsAll "call result" [{}, {}] {} v : M Val)
      (checkAttrsAll "call result" [{}, {}] {} v) := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact SS.bindS' (SS.applyPoison_empty v) fun a =>
    SS.bindS' (SS.applyPoison_empty a) fun b => SS.applyPoison_empty b

/-- **`fnResume` at a returned value into an F4-shaped caller** whose function has no `byval`
parameter, from a state whose memory's frames own no `sb`. -/
theorem SS.fnResume_ret {m : Module} {fr : FnFrame} (s : St) (hF : FramesStr sb s.mem)
    (h4 : FrameF4 fr)
    (hbv : ∀ fn, m.funcs[fr.fn]? = some fn → fn.paramAttrs.all (·.byval.isNone) = true) (v : Val) :
    SS sb o (· = s) Eq (fnResume m fr (.ret v) : M (CallFrame ⊕ Ret)) (fnResume m fr (.ret v)) := by
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := h4
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  have hP : ∀ t : St, t = s → FramesStr sb t.mem := fun _ h => h ▸ hF
  unfold fnResume
  rw [hcc, releaseCopies_zero, pure_bind]
  cases hf : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hf]
    exact SS.of_memFree (memFree_throw_bind _ _)
  | some fn =>
    rw [func?_of hf, pure_bind]
    dsimp only
    rw [hcr, hcl, UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk']
    split
    · refine SS.bind' (SS.hideFrame_false hP (hbv fn hf) _) fun _ _ _ => ?_
      exact SS.bindS' (SS.checkAttrsAll_result v) fun _ => SS.pure rfl
    · exact SS.bindS' (SS.checkAttrsAll_result v) fun _ => SS.pure rfl

end ResumeKit

/-! ## The arm -/

/-- **The `fnResume` arm of `.call`**, from the caller's shape (`CallResumeShapeStmt`). -/
theorem callArm_fnResume_of (hRS : CallResumeShapeStmt) : CallArmStmt FnResumeG := by
  intro p m f fn hp hc hR hmi hf hty l s1 hi x hx hA hG
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | call _ _ => cases hG
  | exec _ _ => cases hG
  | ret r st =>
    cases st with
    | nil => cases hG
    | cons susp st =>
      cases susp with
      | env e => cases hG
      | fn fr =>
        have h4 := hRS p m f fn hp hc hR hmi hf hty l s1 hi _ hx r fr st rfl
        obtain ⟨v, rfl⟩ := hA.noUnwind _ _ _ rfl
        have hbv : ∀ g, m.funcs[fr.fn]? = some g → g.paramAttrs.all (·.byval.isNone) = true :=
          fun g hg => List.all_eq_true.mpr fun a ha => by
            rw [(modFacts_F6 hp hc hg).1 a ha]; rfl
        letI : Who := Who.main
        show SS _ _ _ Eq (mstep (sem {} m) (.ret (.ret v) (.fn fr :: st)) : M _)
          (mstep (sem {} m) (.ret (.ret v) (.fn fr :: st)))
        rw [mstep_ret_cons]
        refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
        exact SS.fnResume_ret x2 hA.frames h4 hbv v

end Equiv.Whole.ArgvStrEq
