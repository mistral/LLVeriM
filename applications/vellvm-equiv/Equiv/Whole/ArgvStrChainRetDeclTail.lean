import Equiv.Whole.ArgvStrChainRetResumeDecl

/-!
# Case 5, the `decl` arm: a `tail` suspension owns no `alloca` (gap b)

`stackTail_of_reach`: at every reached configuration of the setting, every suspended function frame
`fr` with `fr.tail = true` is of a function without `alloca` (`TailOk`). A `ReachL` induction, as
`stackF4_of_reach` (ArgvStrAvoidResumeShape):

| step | why every suspended frame stays `TailOk` |
|---|---|
| set-up (`rootStack`) | one environment frame |
| `init` | the stack is unchanged |
| `fnStep` (`rets_fnStepTail`) | a call suspends `{fr with tail := c.tail == .tail ∨ c.tail == .musttail, ..}`; `CorrP`'s `CallRel` relates `c.tail` to the Vellvm call's `tailTr`, `callOkD5`'s annotations allow `tail` only without `alloca` (`tail_ok3`) and no `musttail`, and `hasAllocaL_le` carries it to the LLVM2Lean function (`tailSite_of`) |
| `envStep` (`rets_envStepTail`) | it suspends only environment frames (`DeclsBuiltin`) |
| `fnResume`, `EnvFrame.resume` | the stack loses its top frame |

`declRetTail : DeclRetTail` then reads it at the reached `.ret r (.fn fc :: st)`, and `FramesF3`'s
last conjunct in the resumed caller's `MidBlockF6At` (`RetF6Decl`) gives `TopFrameEmpty`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.ChainRet

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.UBFreeOracleIndepAStack (rets_mono rets_leave rets_fnResume rets_envResume)

/-- A suspended function frame marked `tail` is of a function without `alloca`. -/
def TailOk (m : Module) : CallFrame → Prop
  | .fn fr => fr.tail = true → ∀ fn, m.funcs[fr.fn]? = some fn → Equiv.Corr.hasAllocaL fn = false
  | .env _ => True

/-- What a frame step may return: a call suspends a `TailOk` frame. -/
def StepTail (m : Module) : StepRes → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (_, f)) => TailOk m f

/-- Every suspended frame of a machine state is `TailOk`. -/
def StackTail (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .call _ st => ∀ c ∈ st, TailOk m c
  | .exec _ st => ∀ c ∈ st, TailOk m c
  | .ret _ st => ∀ c ∈ st, TailOk m c

/-- **A `tail` call site of the setting is in a function without `alloca`**: `CallRel`'s last
conjunct (`tailTr … = c.tail`), `callOkD5`'s annotations (`tail_ok3`: `tail` only when
`hasAllocaD d = false`; never `musttail`), and `hasAllocaL_le`. -/
theorem tailSite_of {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call} (hi : b.insts[pc]? = some (.call c)) :
    (c.tail == .tail || c.tail == .musttail) = true → Equiv.Corr.hasAllocaL fn = false := by
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hC =>
  obtain ⟨s, hfe, -, -, -, -, -, -, -, -, -, -, -, htail⟩ := hC
  subst hfe
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci := List.mem_of_getElem? hcode
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts
    (Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb hci ⟨_, _, _, _, rfl⟩)
  intro h
  rw [← htail] at h
  rcases Equiv.Corr.tail_ok3 hparts.annsOk with h1 | ⟨-, h2⟩ | h1
  · rw [h1] at h; cases h
  · cases hh : Equiv.Corr.hasAllocaL fn
    · rfl
    · rw [Equiv.Corr.hasAllocaL_le hR.blocks hh] at h2; cases h2
  · rw [h1] at h; cases h

section
variable [Who]

/-- **A frame step of the setting** suspends a `TailOk` frame (`tailSite_of`). -/
theorem rets_fnStepTail (cfg : SemCfg) {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (fr : FnFrame) :
    Rets (StepTail m) (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  refine Rets.bind_of (rets_funcAt m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (rets_blockAt fn fr.blk) fun b hb => ?_
  have hTR : ∃ bs w sc src vt, Equiv.Corr.TermRel m bs w sc src fn.ty.ret vt b.term := by
    obtain ⟨d, w, -, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hfn
    obtain ⟨bid, vb, -, -, hB⟩ := hR.blocks fr.blk b hb
    obtain ⟨sc0, -, -, -, -, -, hT⟩ := hB
    exact ⟨_, _, _, _, _, hT⟩
  obtain ⟨bs, w, sc, src, vt, hTR⟩ := hTR
  dsimp only
  split
  · -- a call
    rename_i c hci
    have htl := tailSite_of hp hCW hfn hb hci
    have hT : TailOk m (.fn { fr with k := .inst, tail := (c.tail == .tail || c.tail == .musttail) }) := by
      intro h fn' hfn'
      rw [hfn] at hfn'
      cases hfn'
      exact htl h
    refine Rets.bind fun r => ?_
    split
    · exact Rets.pure trivial
    · repeat (first
        | exact Rets.throw _
        | exact Rets.pure hT
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))
  · -- an `alloca`
    inl_walk6
  · -- another instruction
    inl_walk6
  · -- the terminator
    split
    next => inl_walk6
    next => inl_walk6
    next => inl_walk6
    next => exact rets_mono (rets_leave fn _ _) fun y hy => by subst hy; trivial
    next o ht =>
      refine Rets.bind fun v => ?_
      refine Rets.bind fun w => ?_
      exact rets_mono (rets_leave fn _ _) fun y hy => by subst hy; trivial
    next => exact Rets.throw _
    all_goals
      rename_i ht
      rw [ht] at hTR
      cases hTR

omit [Who] in
theorem rets_exitStepTail (m : Module) (e : EnvFrame) (how : EnvExit) :
    Rets (StepTail m) (exitStep m e how : M StepRes) := by
  unfold exitStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- **An environment step of the setting** (`DeclsBuiltin`) suspends only environment frames. -/
theorem rets_envStepTail (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Rets (StepTail m) (envStep cfg m e : M StepRes) := by
  unfold envStep
  cases he : e.exit with
  | some how => exact rets_exitStepTail m e how
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
    | some dc =>
      obtain ⟨f, hb, -⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure trivial
        | exact rets_mono (UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
            fun y hy => by subst hy; trivial
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))

end

/-- **`StackTail` along `ReachL`** in the setting (`InF6`, `CorrWith`, `DeclsBuiltin`). -/
theorem stackTail_of_reach {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hdb : Equiv.Corr.DeclsBuiltin m) {f : FnId} {args : M (List Val)} {o : Orc} {x : MCfg}
    (hx : ReachL m f args o x) : StackTail m x.1 := by
  induction hx with
  | start h => simp [StackTail, rootStack, TailOk]
  | @step x x' l hx hmt ih =>
    letI : Who := Who.main
    have h := machineT_inl hmt
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, -, he⟩ := run_map_ok h
      cases he
      exact ih
    | .exec (.fn fr) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepTail m y := rets_fnStepTail {} hp hCW fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .exec (.env e) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepTail m y := rets_envStepTail {} hdb e _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (susp :: st), h =>
      obtain ⟨y, -, he⟩ := run_map_ok h
      rcases y with c | r' <;> cases he
      · exact fun c hc => ih c (List.mem_cons_of_mem _ hc)
      · exact fun c hc => ih c (List.mem_cons_of_mem _ hc)

section Chain
open Equiv.Whole.F6 (oracleOf6)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- **`FramesF3`'s last conjunct**: in a function without `alloca`, the
top frame owns no block. -/
theorem framesF3_topFrameEmpty {m : Module} {g : FnId} {s0 s : St}
    (h : Equiv.Whole.RelF3.FramesF3 m g s0 s) :
    ∀ fn, m.funcs[g]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem :=
  h.2.2.2.2.2.2

/-- **`MidBlockF6At`'s `FramesF3` field**. -/
theorem midBlockF6At_framesF3 {q μ F m o genv w d dead cv cl Tr inv x? wild lb isp ρ s Ad}
    (h : MidBlockF6At q μ F m o genv w d dead cv cl Tr inv x? wild lb isp ρ s Ad) :
    Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s := by
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hF3, -⟩ := h
  exact hF3

/-- **Gap (b), proved**: a declaration returning into a `tail` suspension `fc` leaves no block in
the top frame. `fc` is `TailOk` (`stackTail_of_reach`), so its function has no `alloca`, and the
resumed caller's `MidBlockF6At` (`RetF6Decl`) has `FramesF3`, whose last conjunct gives
`TopFrameEmpty`. -/
theorem declRetTail : DeclRetTail := by
  intro p ws m F genv f fn l s1 hS μ x c s0 sv sl dt fc r st s hR hret htl
  obtain ⟨⟨hp, hcp, -⟩, hCW, -⟩ := hS
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hcp.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp)
  have hst := stackTail_of_reach hp hCW hdb hR
  have hfc : TailOk m (.fn fc) := hst _ List.mem_cons_self
  obtain ⟨w, -, -, cv', cl', isp, c', hf, -, hMid, -⟩ := retF6_decl_iff.1 hret
  obtain ⟨-, d0, w0, hH, -, -, -, hMB, -⟩ := hMid
  have hfn : m.funcs[fc.fn]? = some cl'.fn := by rw [← hf]; exact hH.1
  exact framesF3_topFrameEmpty (midBlockF6At_framesF3 hMB) cl'.fn hH.1 (hfc htl cl'.fn hfn)

/-- **Case 5, the `decl` arm**. -/
theorem retResumeDecl : RetResumeDecl := retResumeDecl_of declRetTail

/-- **Case 5's premise `RetResumeF6`**, from the `fn` arm (`retResumeFn`) and the
`decl` arm; the base arm is `callerF6_base` (`retResumeF6_of_arms`). -/
theorem retResumeF6 : RetResumeF6 := retResumeF6_of_arms retResumeFn retResumeDecl

end Chain

end Equiv.Whole.ArgvStrEq.ChainRet
