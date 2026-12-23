import Equiv.Whole.PlainActsEnter
import Equiv.Whole.PlainActsEnv
import Equiv.Whole.ArgvStrAccessFreeAsm
import Equiv.Whole.UBFreeOracleIndepBM4
import Equiv.Whole.PlainActsCall

/-!
# `ActsReachU`: the assembly

`PF` (access-free and every activation plain) at every unlinked `ReachL` configuration of an F4
program started by `startL`, at any oracle: `pf_reach_core`. It is `PlainActsWalk.pf_reachL` with
`PFArms` from the arm files (`PlainActsEnter`, `PlainActsEnv` and, for `fnStep`, the
`PlainActs{Call,Inst,Alloca,Term,Opd}`), `FreeArms` from `ArgvStrAccessFreeAsm.freeArms_of_ctx`,
and the start's arguments from `mainArgsL`, which only allocate globals and write bytes
(`kt_mainArgsL_noAct`).

The `…F` forms take the `fnStep` arm as the premise `FnStepPF m`; `fnStepPF_of_ctx` discharges it
with `keepsPF_fnStep`, so `pfArms_of_ctx`, `pf_reach_core`, `plainActs_reach_core` and
`accessFree4_core` assume nothing.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.PlainActs

open Equiv.Ops Equiv.Whole.PlainActsWalk
open Equiv.Whole (ReachL startL mainArgsL)

/-- `argvSetupL` keeps `NoAct`: it draws two integers, allocates two global blocks and writes
bytes. -/
theorem kt_argvSetupL_noAct (file : String) :
    KT NoAct (Equiv.Sim.L.argvSetupL file : M Val) (fun _ => NoAct) := by
  unfold Equiv.Sim.L.argvSetupL
  dsimp only
  have hc : KT NoAct (chooseInt : M Nat) (fun _ => NoAct) :=
    ST.toKT (Sound.ST.post (Q' := fun (_ : Nat) (s : St) => NoAct s) Sound.ST.chooseInt
      fun _ _ ⟨_, h, hs⟩ => by subst hs; simpa [NoAct, HasTicks.bump, HasTicks.setTicks] using h)
  have ha : ∀ n c, KT NoAct (liftMem (·.allocGlobal n 8 false c) : M Ptr) (fun _ => NoAct) :=
    fun _ _ => KT.liftMem fun _ hs _ _ _ => by simpa [NoAct] using hs
  have hw : ∀ b bs, KT NoAct (memWrite fun mm => .ok (mm.writeBytes b 0 bs) : M Unit)
      (fun _ => NoAct) :=
    fun _ _ => KT.memWrite fun _ hs _ _ => by simpa [NoAct] using hs
  exact hc.bind fun _ => (ha _ _).bind fun _ => (hw _ _).bind fun _ => hc.bind fun _ =>
    (ha _ _).bind fun _ => (hw _ _).bind fun _ => KT.pure _ fun _ h => h

theorem kt_mainArgsL_noAct {file : String} {fn : Func} {args : M (List Val)}
    (h : mainArgsL file fn = .ok args) : KT NoAct args (fun _ => NoAct) := by
  unfold mainArgsL at h
  split at h
  · cases h
    exact (kt_argvSetupL_noAct file).bind fun v => KT.pure _ fun _ h => h
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => h

/-- **`startL`'s arguments keep `NoAct`.** -/
theorem kt_args_of_startL {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : startL m file = some (f, args)) :
    (letI : Who := Who.main; KT NoAct args (fun _ => NoAct)) := by
  letI : Who := Who.main
  obtain ⟨fn, -, -, ha⟩ := Equiv.Whole.UBFreeOracleIndepB.startL_inv hs
  exact kt_mainArgsL_noAct ha

/-- The `fnStep` field of `PFArms`. -/
def FnStepPF (m : Module) : Prop :=
  ∀ fr : FnFrame, (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes))

/-- **`PFArms` at an F4 module**, given the `fnStep` arm. -/
theorem pfArms_of_ctxF {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hfn : FnStepPF m) : PFArms m where
  init c hs := keepsPF_init (Equiv.Whole.ArgvStrEq.fnsFree_of_ctx hp.inF5.inF6 hc) c hs
  fnStep := hfn
  envStep e he := keepsPF_envStep hp hc e he
  fnResume fr r hk := keepsPF_fnResume m fr r hk
  envResume e r _ := keepsPF_envResume e r

/-- **`PF` at every unlinked `ReachL` configuration** of an F4 program started by `startL`, at
any oracle, given the `fnStep` arm. -/
theorem pf_reach_coreF {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hfn : FnStepPF m) (hs : startL m file = some (f, args)) (o : Orc) (x : MCfg)
    (hx : ReachL m f args o x) : PF x.2 = true :=
  pf_reachL hc (pfArms_of_ctxF hp hc hfn)
    (Equiv.Whole.ArgvStrEq.freeArms_of_ctx hp.inF5.inF6 hc) (kt_args_of_startL hs) hx

/-- **Plain activations at every reached unlinked configuration** (`ActsReachU`'s body), given the
`fnStep` arm. -/
theorem plainActs_reach_coreF {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hfn : FnStepPF m) (hs : startL m file = some (f, args)) (o : Orc) (x : MCfg)
    (hx : ReachL m f args o x) : HeapSite.PlainActs x.2.acts :=
  plainActs_of_PF (pf_reach_coreF hp hc hfn hs o x hx)

/-- **Access-free at every reached unlinked configuration** (`AccessFree4`'s body), given the
`fnStep` arm. -/
theorem accessFree4_coreF {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hfn : FnStepPF m) (hs : startL m file = some (f, args)) (o : Orc) (x : MCfg)
    (hx : ReachL m f args o x) : x.2.accessFree = true :=
  accessFree_of_PF (pf_reach_coreF hp hc hfn hs o x hx)

/-- **The `fnStep` arm at an F4 module** (`keepsPF_fnStep`). -/
theorem fnStepPF_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : FnStepPF m :=
  fun fr => keepsPF_fnStep hp.inF5.inF6 hc fr

/-- **`PFArms` at an F4 module.** -/
theorem pfArms_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : PFArms m :=
  pfArms_of_ctxF hp hc (fnStepPF_of_ctx hp hc)

/-- **`PF` at every unlinked `ReachL` configuration** of an F4 program started by `startL`, at
any oracle. -/
theorem pf_reach_core {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hs : startL m file = some (f, args)) (o : Orc) (x : MCfg)
    (hx : ReachL m f args o x) : PF x.2 = true :=
  pf_reach_coreF hp hc (fnStepPF_of_ctx hp hc) hs o x hx

/-- **Plain activations at every reached unlinked configuration** (`ActsReachU`'s body). -/
theorem plainActs_reach_core {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hs : startL m file = some (f, args)) (o : Orc) (x : MCfg)
    (hx : ReachL m f args o x) : HeapSite.PlainActs x.2.acts :=
  plainActs_of_PF (pf_reach_core hp hc hs o x hx)

/-- **Access-free at every reached unlinked configuration** (`AccessFree4`'s body). -/
theorem accessFree4_core {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hs : startL m file = some (f, args)) (o : Orc) (x : MCfg)
    (hx : ReachL m f args o x) : x.2.accessFree = true :=
  accessFree_of_PF (pf_reach_core hp hc hs o x hx)

end Equiv.Whole.PlainActs
