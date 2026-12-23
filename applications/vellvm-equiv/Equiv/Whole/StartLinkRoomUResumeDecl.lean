import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.ArgvStrChainRetDeclTail

/-!
# RoomU chain, case 5, the `decl` arm: the L-side facts (F4 ports of F6's decl arm)

The resumption of a caller `fc` after a declaration (a library call) returned `.ret w`, at an
**arbitrary oracle** `o'` with `LibOk m file o'` (as `reachL_lockPairAt_stmt`), in the setting of
`StartLinkStepMem.Hyp` (the premises of `startLink_stmt`) and `GlueF3.ArgcFileOk m file`:

* (a) `stackTail4_of_reach`: every suspended `tail` function frame is of a function without
  `alloca` (`StackTail`), along `ReachL` at any oracle. The F4 port of
  `ArgvStrEq.ChainRet.stackTail_of_reach`: the call-site fact `tailSite4_of` reads `callOkD4`'s
  annotations (`callOkD4_of_f4frD`, `tail_ok3`) instead of `callOkD5`'s.
* (b) `stackOkL4_of_reach`: every suspended function frame is `FrameF4`
  (`UBFreeOracleIndepAStack.stackOkL_of_reach` at `inSetting_of_hyp`; `FileOk` from
  `StartFileOk`).
* `stackDef4_of_reach`: every suspended function frame is of a defined function.
* (c) `declResumeL4`: the one machine step `.ret (.ret w) (.fn fc :: st) → .exec (.fn (resumeFr fc w)) st`
  at the same state (`machineT_ret_frameF4`), given `PlainVS s w` and the resumed caller's
  `FramesF3` last conjunct (`hasAllocaL fn = false → TopFrameEmpty s.mem`).
* `retResumeDecl4_core`: case 5's `decl` arm, generic in the resumed caller's frame relation `Rm`
  (F6 `retResumeDecl_of`): the step (c) plus the frame at `lkc` re-read at `resumeFr fc w`.

No premise beyond `Hyp`, `ArgcFileOk` and `LibOk m file o'`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Whole (ReachL)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Equiv.Whole.ArgvStrEq.ChainRet (TailOk StepTail StackTail rets_envStepTail machineT_ret_frameF4)
open Equiv.Whole.UBFreeOracleIndepAStack (rets_mono rets_leave StackOkL SuspF4)
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)
open Equiv.Sim.CallF3 (PlainVS)
open Equiv.Whole.ArgvStrEq.ChainRet (resumeFr)
open Equiv.Whole.ArgvStrEq (rets_funcAt rets_blockAt machineT_inl run_map_ok)

/-! ## (b) the setting of `stackOkL_of_reach` -/

/-- `StartFileOk` (`utf8ByteSize + 17 ≤ 2^21`) gives `FileOk` (`< 2^32` bytes). -/
theorem fileOk_of_startFileOk {file : String} (h : StartLink.StartFileOk file) : FileOk file := by
  unfold FileOk
  rw [Equiv.Corr.ba_toList, Array.length_toList, ByteArray.size_data, String.toUTF8_eq_toByteArray,
    String.size_toByteArray]
  have h2 := h.2
  unfold LLVM2Lean.IR.Libc.startLimit at h2
  omega

/-- **`InSetting` at any oracle `o'`** with `LibOk m file o'`, from `Hyp` and `ArgcFileOk`. -/
theorem inSetting_of_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hL : LibOk m file o') : InSetting m f args o' :=
  ⟨p, file, ⟨h.inF4, h.sp, h.corr, fileOk_of_startFileOk h.fileOk, hA⟩, h.start, hL⟩

/-- **(b) Every suspended function frame is `FrameF4`** along `ReachL` at `o'`. -/
theorem stackOkL4_of_reach {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hL : LibOk m file o') {x : MCfg} (hx : ReachL m f args o' x) :
    StackOkL x.1 :=
  UBFreeOracleIndepAStack.stackOkL_of_reach (inSetting_of_hyp h hA hL) hx

/-- **The suspended frame of a return is `FrameF4`** (b). -/
theorem frameF4_of_reach_ret {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hL : LibOk m file o') {r : Ret} {fc : FnFrame}
    {st : List CallFrame} {s : St} (hx : ReachL m f args o' (.ret r (.fn fc :: st), s)) :
    FrameF4 fc :=
  (stackOkL4_of_reach h hA hL hx).1 _ List.mem_cons_self

/-! ## (a) `StackTail` along `ReachL`, F4 -/

/-- **A `tail` call site of an F4 program is in a function without `alloca`**: `CallRel`'s last
conjunct (`tailTr … = c.tail`), `callOkD4`'s annotations (`tail_ok3`: `tail` only when
`hasAllocaD d = false`; never `musttail`), and `hasAllocaL_le` (F4 port of `tailSite_of`). -/
theorem tailSite4_of {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hD : Equiv.Corr.InF4D (Equiv.Corr.lower p))
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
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
  have hparts := Equiv.Corr.callOkD4_parts
    (Equiv.Corr.callOkD4_of_f4frD hD hdm hvb hci ⟨_, _, _, _, rfl⟩)
  intro h
  rw [← htail] at h
  rcases Equiv.Corr.tail_ok3 hparts.annsOk with h1 | ⟨-, h2⟩ | h1
  · rw [h1] at h; cases h
  · cases hh : Equiv.Corr.hasAllocaL fn
    · rfl
    · rw [Equiv.Corr.hasAllocaL_le hR.blocks hh] at h2; cases h2
  · rw [h1] at h; cases h

/-- A suspended function frame is of a defined function. -/
def DefOk (m : Module) : CallFrame → Prop
  | .fn fr => ∃ fn, m.funcs[fr.fn]? = some fn
  | .env _ => True

/-- What a frame step may return: a call suspends a `DefOk` frame. -/
def StepDef (m : Module) : StepRes → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr (_, f)) => DefOk m f

/-- Every suspended frame of a machine state is `DefOk`. -/
def StackDef (m : Module) : MState CallTarget CallFrame Ret → Prop
  | .call _ st => ∀ c ∈ st, DefOk m c
  | .exec _ st => ∀ c ∈ st, DefOk m c
  | .ret _ st => ∀ c ∈ st, DefOk m c

section
variable [Who]

/-- **A frame step of an F4 program** suspends a `TailOk` frame (`tailSite4_of`; F4 port of
`rets_fnStepTail`). -/
theorem rets_fnStepTail4 (cfg : SemCfg) {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : Module} (hD : Equiv.Corr.InF4D (Equiv.Corr.lower p))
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
    have htl := tailSite4_of hD hCW hfn hb hci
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

/-- **A frame step of an F4 program** suspends a frame of a defined function (`DefOk`). -/
theorem rets_fnStepDef4 (cfg : SemCfg) {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : Module} (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (fr : FnFrame) :
    Rets (StepDef m) (fnStep cfg m fr : M StepRes) := by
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
    have hT : DefOk m (.fn { fr with k := .inst, tail := (c.tail == .tail || c.tail == .musttail) }) :=
      ⟨fn, hfn⟩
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
theorem rets_exitStepDef (m : Module) (e : EnvFrame) (how : EnvExit) :
    Rets (StepDef m) (exitStep m e how : M StepRes) := by
  unfold exitStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- **An environment step of the setting** (`DeclsBuiltin`) suspends only environment frames. -/
theorem rets_envStepDef (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Rets (StepDef m) (envStep cfg m e : M StepRes) := by
  unfold envStep
  cases he : e.exit with
  | some how => exact rets_exitStepDef m e how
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

/-- **(a) `StackTail` along `ReachL`** for an F4 program (`InF4D`, `CorrWith`, `DeclsBuiltin`), at
any oracle (F4 port of `stackTail_of_reach`). -/
theorem stackTail4_of_reach' {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hD : Equiv.Corr.InF4D (Equiv.Corr.lower p))
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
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
      have hy : StepTail m y := rets_fnStepTail4 {} hD hCW fr _ _ _ _ _ h1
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

/-- **`StackDef` along `ReachL`**: every suspended function frame is of a defined function. -/
theorem stackDef4_of_reach' {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hdb : Equiv.Corr.DeclsBuiltin m) {f : FnId} {args : M (List Val)} {o : Orc} {x : MCfg}
    (hx : ReachL m f args o x) : StackDef m x.1 := by
  induction hx with
  | start h => simp [StackDef, rootStack, DefOk]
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
      have hy : StepDef m y := rets_fnStepDef4 {} hCW fr _ _ _ _ _ h1
      rcases y with fr' | r | ⟨cc, susp⟩ <;> cases he
      · exact ih
      · exact ih
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hy
        · exact ih c hc
    | .exec (.env e) st, h =>
      obtain ⟨y, h1, he⟩ := run_map_ok h
      have hy : StepDef m y := rets_envStepDef {} hdb e _ _ _ _ _ h1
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

/-- **(a) at the premises of `startLink_stmt`**: `InF4 p` and `CorrP p m` (`DeclsBuiltin` from
`declsBuiltin_of_corr`), at any oracle `o'`. -/
theorem stackTail4_of_reach {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    {f : FnId} {args : M (List Val)} {o' : Orc} {x : MCfg}
    (hx : ReachL m f args o' x) : StackTail m x.1 := by
  have hD := Equiv.Corr.lower_F4 p hp
  obtain ⟨ws, hCW⟩ := hc.1
  exact stackTail4_of_reach' hD hCW (Equiv.Corr.declsBuiltin_of_corr hc.1 hD) hx

/-! ## (c) the L step -/

/-- In an F4 program, no defined function has a `byval` parameter (`paramAttrs_of_InF4L`). -/
theorem byvalFree4 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hi : Equiv.Corr.scalarParamsD p = true) (hc : Equiv.Corr.CorrP p m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    fn.paramAttrs.all (·.byval.isNone) = true :=
  have hm := Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hp) hp hi hc
  List.all_eq_true.mpr fun a ha => by
    rw [UBFreeOracleIndepB.paramAttrs_of_InF4L hm (Array.mem_of_getElem? hg) a ha]; rfl

/-- **Every suspended function frame is of a defined function**, at the premises of
`startLink_stmt` (`stackDef4_of_reach'`). -/
theorem stackDef4_of_reach {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    {f : FnId} {args : M (List Val)} {o' : Orc} {x : MCfg}
    (hx : ReachL m f args o' x) : StackDef m x.1 := by
  have hD := Equiv.Corr.lower_F4 p hp
  obtain ⟨ws, hCW⟩ := hc.1
  exact stackDef4_of_reach' hCW (Equiv.Corr.declsBuiltin_of_corr hc.1 hD) hx

/-- **(c) A declaration's `.ret w` resumes the suspended caller** in one machine step at the same
state, at any oracle `o'` with `LibOk m file o'`: `fc` is `FrameF4` (b), of a defined function
(`stackDef4_of_reach`) without `byval` parameter (`byvalFree4`), and a `tail` suspension is of a
function without `alloca` (a), so the top frame is empty by the resumed caller's `FramesF3` last
conjunct (`hT`). -/
theorem declResumeL4 {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hL : LibOk m file o') {w : Val} {fc : FnFrame}
    {st : List CallFrame} {s : St}
    (hx : ReachL m f args o' (.ret (.ret w) (.fn fc :: st), s))
    (hw : haveI : Who := Who.main; PlainVS (o := o') s w)
    (hT : ∀ fn, m.funcs[fc.fn]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem) :
    machineT {} m o' (.ret (.ret w) (.fn fc :: st), s) =
      .ret [] (.inl (.exec (.fn (resumeFr fc w)) st, s)) := by
  have hF4 := frameF4_of_reach_ret h hA hL hx
  have hTail : TailOk m (.fn fc) := stackTail4_of_reach h.inF4 h.corr hx _ List.mem_cons_self
  obtain ⟨caller, hfc⟩ : DefOk m (.fn fc) := stackDef4_of_reach h.inF4 h.corr hx _ List.mem_cons_self
  exact machineT_ret_frameF4 hfc (byvalFree4 h.inF4 h.sp h.corr hfc) hF4
    (fun htl => hT caller hfc (hTail htl caller hfc)) hw

/-! ## Case 5's `decl` arm, generic in the frame relation

The `retResumeDecl_of` (ArgvStrChainRetResumeDecl.lean:160) with the chain's names abstracted, like
`retResumeFn4_core` (generic in `Rr`): `Rm w isp cv cl` stands for `RetF4Decl`'s
`MidF4R … fc.blk isp (fc.env.push w) s μ x cv cl`, and `hT` reads `FramesF3`'s last conjunct from it
(`topFrameEmpty_of_midBlockF4At` at `MidF4R`'s `MidBlockF4At`). The wiring against the skeleton's
`RetResumeDecl4` instantiates `Rm` and re-reads the result at `resumeFr fc w`. -/

/-- **Case 5, the `decl` arm's core**: a declaration's return `r` into the suspended caller `fc`,
with `RetF4Decl`'s content (`r = .ret w`, `PlainVS s w`, the resumed caller's frame relation `Rm` at
`isp ++ [.call c']` with the segment's `s0`/`dt` at `sv`/`sl`/`dt`) and `CallerAt4`'s `decl` arm's
link tie (`hLk`), steps the machine to the resumed caller `resumeFr fc w` with no event and the state
unchanged, and that frame is related at `lkc` (`LinkSeg`, function, pc) by `Rm` at its own prefix. -/
theorem retResumeDecl4_core {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hL : LibOk m file o') {r : Ret} {fc : FnFrame}
    {st : List CallFrame} {s : St} {sv} {sl : St} {dt : Vellvm.Syntax.DynamicTypes.dtyp}
    {lkc : Equiv.Whole.ArgvStrEq.Link}
    {Rm : Val → List Inst → GlueF1.SegV → GlueF1.SegL → Prop}
    (hx : ReachL m f args o' (.ret r (.fn fc :: st), s))
    (hRet : ∃ w, r = .ret w ∧ (haveI : Who := Who.main; PlainVS (o := o') s w) ∧
      ∃ (cv' : GlueF1.SegV) (cl' : GlueF1.SegL) (isp : List Inst) (c' : Call),
        cl'.f = fc.fn ∧ isp.length = fc.pc ∧ Rm w (isp ++ [.call c']) cv' cl' ∧
        cv'.s0 = sv ∧ cl'.s0 = sl ∧ cv'.dt = dt)
    (hLk : ∀ (cv : GlueF1.SegV) (cl : GlueF1.SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt →
      Equiv.Whole.ArgvStrEq.LinkSeg lkc cv cl)
    (hT : ∀ w isp cv cl, Rm w isp cv cl → cl.f = fc.fn →
      ∀ fn, m.funcs[fc.fn]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)
    {l' : List Event} {y' : MCfg}
    (hstep : machineT {} m o' (.ret r (.fn fc :: st), s) = .ret l' (.inl y')) :
    ∃ w, r = .ret w ∧ l' = [] ∧ y' = (.exec (.fn (resumeFr fc w)) st, s) ∧
      ∃ (cv : GlueF1.SegV) (cl : GlueF1.SegL) (isp : List Inst),
        Equiv.Whole.ArgvStrEq.LinkSeg lkc cv cl ∧ cl.f = (resumeFr fc w).fn ∧
        isp.length = (resumeFr fc w).pc ∧ Rm w isp cv cl := by
  obtain ⟨w, rfl, hw, cv', cl', isp, c', hf, hpc, hR, hv, hl, hd⟩ := hRet
  have hs := declResumeL4 h hA hL hx hw (hT w _ cv' cl' hR hf)
  rw [hs] at hstep
  simp only [T.ret.injEq, Sum.inl.injEq] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  exact ⟨w, rfl, rfl, rfl, cv', cl', isp ++ [.call c'], hLk cv' cl' hv hl hd, hf,
    by simp [resumeFr, hpc], hR⟩

/-! ## Case 5's `decl` arm against the chain's clause shapes (local stand-ins)

The skeleton does not state these clauses yet, so `RetF4DeclG` and `FrameF4AtG` are F6's `RetF6Decl` and `FrameF6At` texts
(ArgvStrChain.lean:333, `frameF6At_resume_of_retF6Decl`) over an abstract mid-block relation `Mid`, which
the skeleton would instantiate with `MidF4R p ws m F genv …`. `RetResumeDecl4` is then
`retResumeDecl4_of` at `Mid := MidF4R …`, with `μ' = μ` and `x' = x` (F6's `retResumeDecl_of`). -/

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `RetF6Decl` over an abstract mid-block relation `Mid lb isp ρ s μ x cv cl` (stand-in for the
skeleton's `RetF4Decl`). -/
def RetF4DeclG (Mid : Label → List Inst → Env → St → Equiv.Bridge.MemMap →
      Equiv.Whole.RunHypF3.VPos → GlueF1.SegV → GlueF1.SegL → Prop)
    (o : Orc) (μ : Equiv.Bridge.MemMap) (x : Equiv.Whole.RunHypF3.VPos) (sv : Vellvm.Semantics.InterpretationStack.FusedS) (sl : St)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (fc : FnFrame) (r : Ret) (s : St) : Prop :=
  ∃ w, r = .ret w ∧ (haveI : Who := Who.main; PlainVS (o := o) s w) ∧
    ∃ (cv' : GlueF1.SegV) (cl' : GlueF1.SegL) (isp : List Inst) (c' : Call),
    cl'.f = fc.fn ∧ isp.length = fc.pc ∧
    Mid fc.blk (isp ++ [.call c']) (fc.env.push w) s μ x cv' cl' ∧
    cv'.s0 = sv ∧ cl'.s0 = sl ∧ cv'.dt = dt

/-- F6's `FrameF6At` over an abstract mid-block relation `Mid` (stand-in for the skeleton's
`FrameF4At`): the exec frame `fr` at link `lk`. -/
def FrameF4AtG (Mid : Label → List Inst → Env → St → Equiv.Bridge.MemMap →
      Equiv.Whole.RunHypF3.VPos → GlueF1.SegV → GlueF1.SegL → Prop)
    (μ : Equiv.Bridge.MemMap) (x : Equiv.Whole.RunHypF3.VPos) (lk : Equiv.Whole.ArgvStrEq.Link)
    (fr : FnFrame) (s : St) : Prop :=
  ∃ (cv : GlueF1.SegV) (cl : GlueF1.SegL) (isp : List Inst),
    Equiv.Whole.ArgvStrEq.LinkSeg lk cv cl ∧ cl.f = fr.fn ∧ isp.length = fr.pc ∧
    Mid fr.blk isp fr.env s μ x cv cl

/-- **Case 5, the `decl` arm, at the chain's clause shapes** (F6 `retResumeDecl_of`): the decl's
return clause `RetF4DeclG`, `CallerAt4`'s `decl`-arm link tie `hL`, and the tail fact that every `Mid`
carries (`hTail`: `FramesF3`'s last conjunct inside `MidBlockF4At`, `topFrameEmpty_of_midBlockF4At`)
make the machine step resume `resumeFr fc w` with no event at the same state, related at `lkc` at
the same `μ` and `x`. -/
theorem retResumeDecl4_of {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) (hL : LibOk m file o')
    {Mid : Label → List Inst → Env → St → Equiv.Bridge.MemMap →
      Equiv.Whole.RunHypF3.VPos → GlueF1.SegV → GlueF1.SegL → Prop}
    {μ : Equiv.Bridge.MemMap} {x : Equiv.Whole.RunHypF3.VPos} {sv : Vellvm.Semantics.InterpretationStack.FusedS} {sl : St}
    {dt : Vellvm.Syntax.DynamicTypes.dtyp} {fc : FnFrame} {r : Ret} {st : List CallFrame} {s : St}
    {lkc : Equiv.Whole.ArgvStrEq.Link}
    (hx : ReachL m f args o' (.ret r (.fn fc :: st), s))
    (hret : RetF4DeclG Mid o' μ x sv sl dt fc r s)
    (hLk : ∀ (cv : GlueF1.SegV) (cl : GlueF1.SegL), cv.s0 = sv → cl.s0 = sl → cv.dt = dt →
      Equiv.Whole.ArgvStrEq.LinkSeg lkc cv cl)
    (hTail : ∀ lb isp ρ cv cl, Mid lb isp ρ s μ x cv cl →
      ∀ fn, m.funcs[cl.f]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)
    {l' : List Event} {y' : MCfg}
    (hstep : machineT {} m o' (.ret r (.fn fc :: st), s) = .ret l' (.inl y')) :
    ∃ w, r = .ret w ∧ l' = [] ∧ y' = (.exec (.fn (resumeFr fc w)) st, s) ∧
      FrameF4AtG Mid μ x lkc (resumeFr fc w) s := by
  obtain ⟨w, hr, hl, hy, cv, cl, isp, hlk, hf, hpc, hM⟩ :=
    retResumeDecl4_core (Rm := fun w isp cv cl => Mid fc.blk isp (fc.env.push w) s μ x cv cl)
      h hA hL hx (by unfold RetF4DeclG at hret; exact hret) hLk
      (fun _ isp cv cl hM hf => by rw [← hf]; exact hTail _ isp _ cv cl hM) hstep
  exact ⟨w, hr, hl, hy, cv, cl, isp, hlk, hf, hpc, hM⟩

end Equiv.Whole.StartLinkRoomUChain
