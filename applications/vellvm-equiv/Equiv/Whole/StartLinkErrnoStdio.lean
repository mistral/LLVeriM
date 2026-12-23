import Equiv.Whole.StartLinkErrnoLeaves
import Equiv.Whole.LibOkExactEffect

/-!
# (d3) leaves: `puts`/`putchar`'s exec under `withErrno (some q)`

Part of `errno_step_stmt` (StartLinkErrno.lean, obligation (d3)). The assembly
(StartLinkErrnoStep.lean) imports `ce_execStdio`.

`ce_execStdio`: `Libc.execStdio {} f e dc args` (f = puts or putchar) commutes with
`withErrno (some q)` from the states with `GA` and the env counter at `N`, when the environment's
answer at `N + 1` is even. Route (`Sem/Libc/Stdio.lean:26-43`):
* `puts`'s `cStr` is `ce_cStr` and keeps `GA` (`postAt_GA_cStr`) and the counters (`k_cStr`);
  `putchar`'s `natArg` is `CW` and keeps `afProj` and the counters.
* `outEnd?` is `CW`, keeps `afProj` and bumps the env counter to `N + 1` (`postAt_outEnd`).
* `writeOrFail` is `CW`; at tick `N + 1` with an even answer it returns `.ok`
  (`postAt_writeOrFail_even`), so the `.error` branch, the only one with `errnoSet` (the only
  errno reader), is never reached (`ce_tail`).
* The other argument shapes throw before any state change.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.Stdio
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves
open Equiv.Whole.LibOkExactEffect (tk k_cStr k_natArg tick_of_tk chooseEnv_inv outEnd_inv)

variable {α : Type} {q : Ptr} {o : Orc}

/-- The guard at env tick `N`: `GA` and the env counter at `N`. -/
abbrev GN (N : Nat) (t : St) : Prop := GA t ∧ HasTicks.tick t .env = N

theorem postAt_GN {N : Nat} {x : M α} (hG : PostAt o GA x fun _ t => GA t) (hk : Fixes tk x) :
    PostAt o (GN N) x fun _ t => GN N t :=
  fun s l a t hs hr => ⟨hG s l a t hs.1 hr, (tick_of_tk (hk.run hr) _).trans hs.2⟩

theorem postAt_liftExcept {P : St → Prop} (x : Except Outcome α) :
    PostAt o P (IR.liftExcept x : M α) fun _ t => P t := by
  cases x <;> simp only [liftExcept_ok, liftExcept_error]
  · exact PostAt.throw _
  · exact PostAt.pure _ fun _ h => h

theorem postAt_outEnd [Who] {N : Nat} (e : EnvFrame) :
    PostAt o (GN N) (Libc.outEnd? e : M _) fun _ t => GN (N + 1) t := by
  intro s l r t hs hr
  obtain ⟨rfl, -⟩ := outEnd_inv hr
  exact ⟨GA_of_afProj rfl hs.1, by rw [FVM.HasTicks.tick_bump_self, hs.2]⟩

/-- `writeOrFail` at an even answer succeeds. -/
theorem postAt_writeOrFail_even [Who] {N : Nat} (out : Array Char) (hev : o.env N % 2 = 0) :
    PostAt o (fun t => HasTicks.tick t .env = N) (Libc.writeOrFail out : M (Except Nat Nat))
      fun x _ => ∃ j, x = .ok j := by
  intro s l x t hs h
  unfold Libc.writeOrFail at h
  obtain ⟨_, k, s1, _, hk, h⟩ := run_bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := chooseEnv_inv hk
  obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
  have hc : (decide (o.env (HasTicks.tick s .env) % 2 = 0) || out.isEmpty) = true := by
    simp [hs, hev]
  set_option linter.deprecated false in
  rw [if_pos hc] at h
  obtain ⟨_, _, _, _, _, h⟩ := run_bind_ok_inv h
  simp [SemM.run_pure] at h
  exact ⟨_, h.2.1.symm⟩

/-- After `outEnd?`, from tick `N + 1` with an even answer: a trap/hang returns, otherwise the write
succeeds, so `errnoSet` is never run. -/
theorem ce_tail [Who] {N : Nat} (e : EnvFrame) (dc : Decl) (out : Array Char) (v : Nat → Libc.Res)
    (hev : o.env (N + 1) % 2 = 0) (r : Option Libc.Res) :
    CE q o (GN (N + 1)) (match r with
      | some r => pure r
      | _ => do
        match ← (Libc.writeOrFail out : M (Except Nat Nat)) with
        | .ok j => pure (v j)
        | .error _ => do Libc.errnoSet e dc (code := none); pure (Libc.Res.ret Libc.eof)
      : M Libc.Res) := by
  rcases r with _ | r
  · refine ce_bind (ce_of_cw (cw_writeOrFail out 1))
      (fun s l a t hs hr => postAt_writeOrFail_even out hev s l a t hs.2 hr) fun x => ?_
    rcases x with x | j
    · intro s ⟨j, hj⟩; cases hj
    · exact ce_pure _
  · exact ce_pure _

open Equiv.Whole.StartLinkErrno.Leaves in
theorem ce_execStdio [Who] (q : Ptr) (o : Orc) (N : Nat) (f : Libc.Fn)
    (hf : f = .puts ∨ f = .putchar) (e : EnvFrame) (dc : Decl) (args : List Val)
    (hev : o.env (N + 1) % 2 = 0) :
    CE q o (fun t => GA t ∧ HasTicks.tick t .env = N) (Libc.execStdio {} f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl
  · match args with
    | [] => unfold Libc.execStdio; exact CommAt.throwThe _
    | [a] =>
      unfold Libc.execStdio
      refine ce_bind (ce_of_cw (cw_liftExcept _)) (postAt_liftExcept _) fun p => ?_
      refine ce_bind (ce_mono (ce_cStr p none false) fun _ h => h.1)
        (postAt_GN (postAt_GA_cStr p none false) (k_cStr p none false)) fun bs => ?_
      exact ce_bind (ce_of_cw (cw_outEnd e)) (postAt_outEnd e)
        (ce_tail e dc _ (fun j => .ret (.int 32 (.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))) hev)
    | _ :: _ :: _ => unfold Libc.execStdio; exact CommAt.throwThe _
  · match args with
    | [] => unfold Libc.execStdio; exact CommAt.throwThe _
    | [a] =>
      unfold Libc.execStdio
      refine ce_bind (ce_of_cw (cw_natArg 32 a))
        (Q := fun _ t => GN N t) (fun s l x t hs hr => ⟨GA_of_afProj (Equiv.Ops.fixes_natArg.run hr) hs.1,
          (tick_of_tk (k_natArg 32 a |>.run hr) _).trans hs.2⟩) fun c => ?_
      exact ce_bind (ce_of_cw (cw_outEnd e)) (postAt_outEnd e)
        (ce_tail e dc _ (fun _ => .ret (.int 32 (.val (BitVec.ofNat 32 (c % 256))))) hev)
    | _ :: _ :: _ => unfold Libc.execStdio; exact CommAt.throwThe _

end Equiv.Whole.StartLinkErrno.Stdio
