import Equiv.Whole.ArgvStrBundles
import Equiv.Ops.AccessFreeF4Frames
import Equiv.Whole.EntryF6LSet

/-!
# `AccessFreeStmt`: the `"todo"` run stays on the fast path

`AccessFreeStmt` (`ArgvStrBundles`, `OnReach fun _ _ _ _ x => x.2.accessFree = true`) is
`MemStrHyp.free`'s producer: at every `ReachL` configuration of the `"todo"` run of an F6 program,
no pointer carries a root (`tagged = false`) and every activation is `readwrite`
(`Equiv.Ops.accessFree_iff`), so `checkInstEffect`, `checkRead` and `checkEffect` take their fast
path.

The proof is an induction on `ReachL` (as `ArgvStrShape.strShape_reach`):

* **start** (`accessFree_start`, proved): `mainSetupG m f (argcArgsL "todo")` is
  `mainSetupL m f "todo"`, which keeps any `J` that `bump`, `setMem` and `setAddrs` keep
  (`EntryF6LSet.mainSetupL_keeps`), from `St.init` on the fast path.
* **step** (`mstep_free`, proved from `FreeArms`): one lemma per piece of `sem`, collected in
  `FreeArms m`. Each piece keeps `accessFree` (`Equiv.Ops.KeepsFree`) and returns frames whose
  attributes keep the next piece on the fast path (`FreeMS`): a call target's site attributes are
  `{}` (`CallRel`'s `c.attrs = {}`, the start target's default), and an environment frame's
  attributes have the default `memory(...)` (`declOkD`'s inert attributes met with `{}`, and
  `EnvFrame.start`'s `{}`), so its `withLimits` activation is `readwrite` (`he_of_meet`).
* **the run** (`accessFree_reach_of`, proved): `FreeMS x.1 ∧ x.2.accessFree` along `ReachL`, by
  `machineT_free` (the `St` twin of `machineT_of_rets`).

`freeArms_of_ctx : InF6 p → CorrP p m → FreeArms m` is split by piece. The
assembly (`ArgvStrAccessFreeAsm.freeArms_of_ctx`) proves it from the arms below, and
`ArgvStrAccessFreeAsm.accessFree_stmt : AccessFreeStmt` follows:

| arm | writers of `tagged`/`acts` it passes |
|---|---|
| `init` | `pushAct (fn.attrs.meet c.site)`, `bindRoots` (inert attributes, `{}` parameters) |
| `fnResume`, `envResume` | `callResult`, `releaseCopies`, `hideFrame`; `Act.setCbLate` |
| `fnStep`, generic arm and `alloca` | `Const.eval`'s `inrange` (none at F6), `checkEffect` |
| `fnStep`'s `leave`, `vaNoteCall` | `popFrame`, `checkFinalize`, `exitParams`; `Act.vaSetCall` |
| `fnStep`'s terminator and `call` arms | `takeJump`, `checkAttrs`; `beginCall`, `Intrinsic.exec` |
| `envStep` | `withLimits` (`he`), `checkEffect`, `beginExit`'s `pushExt`, `exitStep` |
| the assembly (`ArgvStrAccessFreeAsm`) | none: it cases `fnStep` and cites the arms |

A suspended function frame has `k = .inst` (`SuspOk`): F6 has no `invoke`, so `fnResume` evaluates
no jump arguments (an arbitrary `invoke` frame's arguments could hold an `inrange` constant).

Nothing here is assumed: `accessFree_reach_of` takes `FreeArms` as a premise, and
`ArgvStrAccessFreeAsm.accessFree_stmt` discharges it with `freeArms_of_ctx`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops (KeepsFree)
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-! ## The frame invariant -/

/-- An environment frame's attributes have the default `memory(...)`; a function frame: nothing. -/
def EnvMemOk : CallFrame → Prop
  | .fn _ => True
  | .env e => e.attrs.mem = {}

/-- A suspended frame: a function frame waits for a plain call's result (`k = .inst`: F6 has no
`invoke`, so resuming it evaluates no jump arguments); an environment frame has the default
`memory(...)`. -/
def SuspOk : CallFrame → Prop
  | .fn fr => fr.k = .inst
  | .env e => e.attrs.mem = {}

/-- **The frame invariant** of a machine state: a pending call has no site attributes, the running
environment frame has the default `memory(...)`, and every suspended frame is `SuspOk`. -/
def FreeMS : MState CallTarget CallFrame Ret → Prop
  | .call c st => c.site = {} ∧ ∀ fr ∈ st, SuspOk fr
  | .exec fr st => EnvMemOk fr ∧ ∀ fr ∈ st, SuspOk fr
  | .ret _ st => ∀ fr ∈ st, SuspOk fr

/-- What a frame step returns keeps `FreeMS`: a continuing frame, or a call with no site
attributes and its suspended caller. -/
def StepResOk : StepRes → Prop
  | .inl fr => EnvMemOk fr
  | .inr (.inl _) => True
  | .inr (.inr (c, susp)) => c.site = {} ∧ SuspOk susp

/-- What a resumption returns keeps `FreeMS`. -/
def ResumeOk : CallFrame ⊕ Ret → Prop
  | .inl fr => EnvMemOk fr
  | .inr _ => True

/-! ## The arms -/

/-- **The pieces of `sem {} m` keep the fast path** and `FreeMS`'s frame facts. One field per
piece; `freeArms_of_ctx` (`ArgvStrAccessFreeAsm`) proves them at F6. -/
structure FreeArms (m : Module) : Prop where
  init : ∀ c : CallTarget, c.site = {} →
    (letI : Who := Who.main; KeepsFree (IR.init (H := Mem) {} m c : M CallFrame)) ∧
    (letI : Who := Who.main; Rets EnvMemOk (IR.init (H := Mem) {} m c : M CallFrame))
  fnStep : ∀ fr : FnFrame,
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes))
  envStep : ∀ e : EnvFrame, e.attrs.mem = {} →
    (letI : Who := Who.main; KeepsFree (IR.envStep (H := Mem) {} m e : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.envStep (H := Mem) {} m e : M StepRes))
  fnResume : ∀ (fr : FnFrame) (r : Ret), fr.k = .inst →
    (letI : Who := Who.main; KeepsFree (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret))) ∧
    (letI : Who := Who.main; Rets ResumeOk (IR.fnResume (H := Mem) m fr r : M (CallFrame ⊕ Ret)))
  envResume : ∀ (e : EnvFrame) (r : Ret), e.attrs.mem = {} →
    (letI : Who := Who.main; KeepsFree (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret))) ∧
    (letI : Who := Who.main; Rets ResumeOk (EnvFrame.resume (H := Mem) e r : M (CallFrame ⊕ Ret)))

/-! ## One machine step -/

private theorem rets_map_of {ε σ E α β : Type} {P : β → Prop} {Q : α → Prop} {x : SemM ε σ E α}
    {f : α → β} (hx : Rets Q x) (hf : ∀ a, Q a → P (f a)) : Rets P (f <$> x) := by
  rw [map_eq_pure_bind]
  exact Rets.bind_of hx fun a ha => Rets.pure (hf a ha)

/-- **A machine step keeps the fast path and `FreeMS`**, from the arms. -/
theorem mstep_free {m : Module} (h : FreeArms m) {ms : MState CallTarget CallFrame Ret}
    (hms : FreeMS ms) :
    (letI : Who := Who.main;
      KeepsFree (mstep (sem (H := Mem) {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) ∧
    (letI : Who := Who.main;
      Rets (fun x => ∀ ms', x = .inl ms' → FreeMS ms')
        (mstep (sem (H := Mem) {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  cases ms with
  | call c st =>
    obtain ⟨hc, hst⟩ := hms
    obtain ⟨k, r⟩ := h.init c hc
    exact ⟨k.map, rets_map_of r fun fr hfr ms' e => by cases e; exact ⟨hfr, hst⟩⟩
  | exec fr st =>
    obtain ⟨hfr, hst⟩ := hms
    have hk : ∀ x : StepRes, StepResOk x → ∀ ms', execK st x = .inl ms' → FreeMS ms' := by
      intro x hx ms' e
      rcases x with fr' | r | ⟨c, susp⟩
      · cases e; exact ⟨hx, hst⟩
      · cases e; exact hst
      · cases e
        refine ⟨hx.1, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with h' | h'
        · subst h'; exact hx.2
        · exact hst f h'
    cases fr with
    | fn fr =>
      obtain ⟨k, r⟩ := h.fnStep fr
      exact ⟨k.map, rets_map_of r hk⟩
    | env e =>
      obtain ⟨k, r⟩ := h.envStep e hfr
      exact ⟨k.map, rets_map_of r hk⟩
  | ret r st =>
    cases st with
    | nil => exact ⟨FixesFrom.of_fixes (Fixes.pure' _), Rets.pure fun _ e => by cases e⟩
    | cons susp st =>
      have htl : ∀ f ∈ st, SuspOk f := fun f hf => hms f (List.mem_cons_of_mem _ hf)
      have hk : ∀ x : CallFrame ⊕ Ret, ResumeOk x → ∀ ms', retK st x = .inl ms' → FreeMS ms' := by
        intro x hx ms' e
        rcases x with fr' | r'
        · cases e; exact ⟨hx, htl⟩
        · cases e; exact htl
      cases susp with
      | fn fr =>
        obtain ⟨k, r⟩ := h.fnResume fr r (hms (.fn fr) List.mem_cons_self)
        exact ⟨k.map, rets_map_of r hk⟩
      | env e =>
        obtain ⟨k, r⟩ := h.envResume e r (hms (.env e) List.mem_cons_self)
        exact ⟨k.map, rets_map_of r hk⟩

/-- **`machineT`'s `St` twin of `machineT_of_rets`**: a machine step that continues, from a state
on the fast path, by a step that keeps it and admits `P`, reaches a state on the fast path that
`P` admits. -/
theorem machineT_free {m : Module} {o : Orc} {P : MState CallTarget CallFrame Ret → Prop}
    {x x' : MCfg} {l : List Event}
    (hk : KeepsFree (haveI : Who := Who.main;
      (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))))
    (hr : Rets (fun y => ∀ ms', y = .inl ms' → P ms')
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))))
    (hs : x.2.accessFree = true)
    (hx : machineT {} m o x = .ret l (.inl x')) : P x'.1 ∧ x'.2.accessFree = true := by
  obtain ⟨ms, s⟩ := x
  obtain ⟨ms', s'⟩ := x'
  unfold machineT SemM.cstep at hx
  dsimp only at hx hk hr hs ⊢
  revert hk hr hx
  generalize (haveI : Who := Who.main;
    (mstep (sem {} m) ms : M (MState CallTarget CallFrame Ret ⊕ Ret))) = c
  intro hk hr hx
  cases hrun : c.run o s with
  | div d => rw [hrun] at hx; cases hx
  | ret l0 p =>
    obtain ⟨y, s0⟩ := p
    rw [hrun, T.map_ret] at hx
    rcases y with err | y
    · simp [route] at hx
    · rcases y with y | y
      · simp only [route, T.ret.injEq, Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, rfl, rfl⟩ := hx
        exact ⟨hr o s l0 _ s0 hrun _ rfl, hk o s l0 _ s0 hs hrun⟩
      · simp [route] at hx

/-! ## The start -/

/-- `mainSetupG` at `argcArgsL` is the harness's `mainSetupL`. -/
theorem mainSetupG_argcArgsL (m : Module) (f : FnId) (file : String) :
    (mainSetupG m f (argcArgsL file) : M CallTarget) = Equiv.Sim.L.mainSetupL m f file := rfl

/-- **The start of the `"todo"` run is on the fast path** (`mainSetupL_accessFree6` at any trace). -/
theorem accessFree_start {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {f : FnId} {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    s.accessFree = true := by
  rw [mainSetupG_argcArgsL] at hrun
  -- `accessFree` also reads `addrs.errno` (llvm2lean IR/Sem/State.lean:1365-1367), which
  -- `setAddrs` may set; the start keeps `tagged = false ∧ acts = []`, under which it holds.
  have := (Equiv.Whole.EntryF6LSet.mainSetupL_keeps (f := f)
    (fun s => s.tagged = false ∧ s.acts = [])
    (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc)
    (fun s k h => by simpa [HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa using h) (fun s _ h => by simpa [StG.setAddrs] using h)).run
    (o := o) (s := St.init) ⟨rfl, rfl⟩
  rw [hrun] at this
  obtain ⟨ht, ha⟩ := this
  simp [StG.accessFree, HeapReg.quiet_mem, ht, ha]

/-- The start's call target has no site attributes. -/
theorem mainSetupG_site (m : Module) (f : FnId) (args : M (List Val)) :
    Rets (fun c : CallTarget => c.site = {}) (mainSetupG m f args : M CallTarget) := by
  unfold mainSetupG
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure rfl

/-- The start configuration satisfies `FreeMS`. -/
theorem freeMS_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {l : List Event}
    {c : CallTarget} {s : St} (hrun : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    FreeMS (.call c rootStack) := by
  refine ⟨mainSetupG_site m f args o St.init l c s hrun, fun fr hfr => ?_⟩
  simp only [rootStack, List.mem_singleton] at hfr
  subst hfr
  rfl

/-! ## The run -/

/-- **`FreeMS` and the fast path at every `ReachL` configuration** of the `"todo"` run, from the
arms. -/
theorem accessFree_reachL {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    (h : FreeArms m) {f : FnId} {o : Orc} {x : MCfg}
    (hx : ReachL m f (argcArgsL "todo") o x) : FreeMS x.1 ∧ x.2.accessFree = true := by
  induction hx with
  | start hrun => exact ⟨freeMS_start hrun, accessFree_start hc hrun⟩
  | step _ hstep ih =>
    obtain ⟨k, r⟩ := mstep_free h ih.1
    exact machineT_free k r ih.2 hstep

/-- **`AccessFreeStmt` from the arms**: the arms at every module of `StrCtx` give the statement. -/
theorem accessFree_reach_of
    (harms : ∀ p m, Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → FreeArms m) :
    AccessFreeStmt := by
  intro p m f fn l s1 hc x hx
  exact (accessFree_reachL hc.corr (harms p m hc.1 hc.corr) hx).2

end Equiv.Whole.ArgvStrEq

/-! ## The `.mem` bundle from the link and `AccessFreeStmt` -/

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- **`MemStrHyp` from the lock facts and the fast path**: `acc` is `memAcc_of_facts`, `free` is
the fast path itself. -/
theorem memStrHyp_of_facts {m : Module} {o : Orc} {sb : BlockId} {x : MCfg}
    (h : StrLockFacts m o sb x) (hf : x.2.accessFree = true) : MemStrHyp m sb o x :=
  ⟨fun _ _ _ hx hi _ hop _ hv => memAcc_of_facts h hx hi hop hv, hf⟩

/-- **`MemStrOfStmt`'s premise** from the link (`StrLinkStmt`) and `AccessFreeStmt`: every reached
`.mem` configuration of the `"todo"` run satisfies `MemStrHyp`. The `strKind` premise is
`MemStrOfStmt`'s and is not used: the facts hold at every reached configuration. -/
theorem memStrHyp_reach (hL : StrLinkStmt) (hF : AccessFreeStmt) :
    ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
      Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
      mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
      ∀ (l : List Event) (s1 : St),
        (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
          .ret l (.ok (), s1) →
        ∀ x, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x → strKind m x.1 = .mem →
          MemStrHyp m s1.mem.blocks.size (oracleOf6 p m "todo") x := by
  intro p m f fn hp hc hr hf hfn hty l s1 hi x hx _
  have hctx : StrCtx p m f fn l s1 := ⟨hp, hc, hr, hf, hfn, hty, hi⟩
  exact memStrHyp_of_facts (hL p m f fn l s1 hctx x hx) (hF p m f fn l s1 hctx x hx)

/-- **The `.mem` piece** from the dispatcher (`MemStrOfStmt`), the link and `AccessFreeStmt`. -/
theorem stepStrOn_mem_of_link (hD : MemStrOfStmt) (hL : StrLinkStmt) (hF : AccessFreeStmt) :
    StepStrOn .mem :=
  hD (memStrHyp_reach hL hF)

end Equiv.Whole.ArgvStrEq
