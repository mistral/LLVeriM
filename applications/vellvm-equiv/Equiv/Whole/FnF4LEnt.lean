import Equiv.Whole.FnF4VEnt
import Equiv.Whole.GlueF4E1ok
import Equiv.Ops.InitModuleNoOomF4

/-!
# LLVM2Lean's entry of a call, at F4

LLVM2Lean's call of the function at index `g` with arguments `vs` is `runAt {} m g vs o`
(LLVM2Lean `IR/Sem/Run.lean`): `initModule m` from `{ mem := Mem.empty }`, then the call
`⟨.fn g, vs, [], {}⟩` on the root stack, then the exit processing. Unlike `@main`'s `runL … mainSetupG`
there is no `argv` and no varargs allocation.

* `runL_pure`: `runL m g (pure vs) o = runAt {} m g vs o` (`Glue.runL_nil` for any arguments).
* `lent_F4`: for `p` in F4 and `CorrP p m`, at every oracle `o`, `initModule m` returns quietly
  (`[]` events) to `sL`, with no `atexit` handler, no active call, no pending action, `accessFree`
  and no stack block. That is the start state of the call.
* `runAt_call_ret` / `_err` / `_div`: `runAt` from that start state is the call's run from `sL`
  (`L.runAt_of_call`, `Glue.runAt_of_call_err`, `GlueF4.runAt_of_call_divS` with `initModule`'s
  run discharged by `lent_F4`'s `sL`).

The entry map `EntryMap p m o μ0` at the same `sL` is for `initModule`
(`initModule`'s run is deterministic: `initModule_det`).
-/

namespace Equiv.Whole.FnF4LEnt

open LLVM2Lean.IR FVM

set_option autoImplicit false

/-- **`runL` with pure arguments is `runAt`** (`Glue.runL_nil` for any `vs`). -/
theorem runL_pure (m : Module) (g : FnId) (vs : List Val) (o : Orc) :
    Equiv.Whole.runL m g (pure vs) o = runAt {} m g vs o := by
  unfold Equiv.Whole.runL runAt
  rw [Exec.run_eq_finish]
  rfl

/-- `initModule`'s run from `{ mem := Mem.empty }` (= `St.init`) is deterministic. -/
theorem initModule_det {m : Module} {o : Orc} {s1 s1' : St} {l l' : List Event}
    (h : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))
    (h' : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l' (.ok (), s1')) : s1 = s1' ∧ l = l' := by
  rw [h] at h'
  cases h'
  exact ⟨rfl, rfl⟩

/-- For `p` in F4 with `CorrP p m`, at every oracle `o`, `runAt`'s first step
`initModule m` returns without events to a quiet state `sL` (no `atexit` handler, no active call,
no pending action), with `accessFree` and no stack block: the start state of LLVM2Lean's call. -/
theorem lent_F4 (p : Equiv.Fragment.Prog) (m : Module) (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (o : Orc) :
    ∃ sL : St, (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
        .ret [] (.ok (), sL) ∧
      sL.atexit.handlers = [] ∧ sL.active = [] ∧ sL.acts = [] ∧ sL.accessFree = true ∧
      Equiv.Ops.MemInvInitMain.NoStack sL.mem := by
  have hD := Equiv.Corr.lower_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨sL, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 hp hc hD o
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  obtain ⟨s0, hV⟩ := Equiv.Whole.FnF4VEnt.vPreCall_exists p m hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 p hp
  obtain ⟨-, -, -, -, -, -, hNS, -⟩ := Equiv.Ops.MemInvInitF4.memInv_init_F4_call_pad hM hba hV
    (Equiv.Ops.MemInvInitF4.globalsLow_call hM hba hV hD) o sL hrun
  exact ⟨sL, hrun, hQ.2.1, hQ.1, hQ.2.2,
    Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of hM) hrun, hNS⟩

/-- **A call that returns**: `runAt` is the call's run from `initModule`'s state, then the exit
(`atexit` handlers empty at the end). -/
theorem runAt_call_ret {cfg : SemCfg} {m : Module} {g : FnId} {vs : List Val} {o : Orc}
    {sL s2 : St} {l : List Event} {v : Val}
    (hi : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), sL))
    (hc : (haveI : Who := Who.main; Module.call cfg m ⟨.fn g, vs, [], {}⟩).run o sL =
      .ret l (.ok (.ret v), s2))
    (hh : s2.atexit.handlers = []) :
    runAt cfg m g vs o = .ret l (.ok (.ret v), s2.setAtexit { s2.atexit with exiting := true }) :=
  haveI : Who := Who.main
  Equiv.Sim.L.runAt_of_call hi hc hh

/-- **A call that ends in an error** (UB, out of memory, trap, …): `runAt` ends in the same error. -/
theorem runAt_call_err {cfg : SemCfg} {m : Module} {g : FnId} {vs : List Val} {o : Orc}
    {sL s2 : St} {l : List Event} {e : Outcome}
    (hi : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), sL))
    (hc : (haveI : Who := Who.main; Module.call cfg m ⟨.fn g, vs, [], {}⟩).run o sL =
      .ret l (.error e, s2)) :
    runAt cfg m g vs o = .ret l (.error e, s2) :=
  Equiv.Whole.Glue.runAt_of_call_err hi hc

/-- **A call that diverges** with the stream `d`: `runAt` diverges with `d`. -/
theorem runAt_call_div {cfg : SemCfg} {m : Module} {g : FnId} {vs : List Val} {o : Orc}
    {sL : St} {d : Str Event}
    (hi : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), sL))
    (hc : (haveI : Who := Who.main; Module.call cfg m ⟨.fn g, vs, [], {}⟩).run o sL = .div d) :
    runAt cfg m g vs o = .div d :=
  Equiv.Whole.GlueF4.runAt_of_call_divS hi hc

end Equiv.Whole.FnF4LEnt

