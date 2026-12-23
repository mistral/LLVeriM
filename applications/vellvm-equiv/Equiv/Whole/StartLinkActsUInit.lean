import Equiv.Whole.StartLinkActsU
import Equiv.Whole.StartLinkActsUPush

/-!
# The `init` arm of `activeActsU`

Arm `InitArm` of `StartLinkActsU` (invariant `DepthInv` and assembly
`depthInv_of_arms`). A `.call c st` configuration steps by `init {} m c`
(`IR/Sem/Frame.lean:1499`). `DepthInv (.call c st, s)` gives `lenP s = (n, n)` with
`n = fnCount st` and `SuspOk st`; the stack `st` is kept, so `SuspOk st` carries over, and:

* `.fn g`: `initFn` or `vaInit` pushes one active function and one activation
  (`StartLinkActsUPieces.init_fn_ok`), and the frame is a function frame
  (`init_fn_frame`): `lenP s' = (n + 1, n + 1)`, the `.exec (.fn _)` row.
* `.decl d`: `m.decl? d` is pure or throws, and the frame is the environment frame with the
  default `started := false`, the state untouched (`init_decl_ok`): `lenP s' = (n, n + 0)`, the
  `.exec (.env e)` row.
* `.block ..`: UB, no ok run (`init_block_ok`).

* `initArm` (proved): `StartLinkActsU.InitArm`. No new premise.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.UBFreeOracleIndepARoute (fnCount)

namespace Equiv.Whole.StartLinkActsUInit
open Equiv.Whole.StartLinkActsU Equiv.Whole.StartLinkActsUPieces
set_option autoImplicit false

section
variable [Who]

/-- `init` at a defined function returns a function frame. -/
theorem init_fn_frame {cfg : SemCfg} {m : Module} {c : CallTarget} {f : FnId}
    (hc : c.code = .fn f) {o : Orc} {s s' : St} {l : List Event} {cf : CallFrame}
    (h : (init cfg m c : M CallFrame).run o s = .ret l (.ok cf, s')) :
    ∃ ff, cf = .fn ff := by
  unfold init at h
  rw [hc] at h
  dsimp only at h
  obtain ⟨l0, u0, s0, l0', h0, h⟩ := run_bind_ok_inv h
  split at h
  · obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    have e : (unsupported "call-site norecurse on a call to a function that is not norecurse" :
        M Unit).run o s0 = .ret [] (.error (.unsupported
          "call-site norecurse on a call to a function that is not norecurse"), s0) := rfl
    rw [e] at hu; cases hu
  obtain ⟨l1, fn, s1, l1', h1, h⟩ := run_bind_ok_inv h
  split at h
  · obtain ⟨l2, fr, s2, l2', h2, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    exact ⟨_, h.2.1.symm⟩
  · obtain ⟨l2, fr, s2, l2', h2, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    exact ⟨_, h.2.1.symm⟩

/-- `init` at a declaration: the state is untouched and the frame is an unstarted environment
frame. -/
theorem init_decl_ok {cfg : SemCfg} {m : Module} {c : CallTarget} {d : DeclId}
    (hc : c.code = .decl d) {o : Orc} {s s' : St} {l : List Event} {cf : CallFrame}
    (h : (init cfg m c : M CallFrame).run o s = .ret l (.ok cf, s')) :
    s' = s ∧ ∃ e : EnvFrame, cf = .env e ∧ e.started = false := by
  unfold init at h
  rw [hc] at h
  dsimp only at h
  obtain ⟨l0, dc, s0, l0', h0, h⟩ := run_bind_ok_inv h
  have e0 : s0 = s := by
    unfold Module.decl? at h0
    split at h0
    · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h0
      exact h0.2.2.symm
    · have e : (throwIllFormed "call: no such declaration" : M Decl).run o s =
          .ret [] (.error (.illFormed "call: no such declaration"), s) := rfl
      rw [e] at h0; cases h0
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  exact ⟨e0, _, rfl, rfl⟩

/-- `init` at a block address is UB: no ok run. -/
theorem init_block_ok {cfg : SemCfg} {m : Module} {c : CallTarget} {f : FnId} {lb : Label}
    (hc : c.code = .block f lb) {o : Orc} {s s' : St} {l : List Event} {cf : CallFrame}
    (h : (init cfg m c : M CallFrame).run o s = .ret l (.ok cf, s')) : False := by
  unfold init at h
  rw [hc] at h
  dsimp only at h
  have e : (ub "call: the callee is a block address" : M CallFrame).run o s =
      .ret [] (.error (.ub "call: the callee is a block address"), s) := rfl
  rw [e] at h; cases h

end

/-- **The `init` arm** of `activeActsU`'s depth invariant. -/
theorem initArm : InitArm := by
  intro m f args o _ c st s _ hD l fr s' h
  letI : Who := Who.main
  obtain ⟨hS, hl⟩ := hD
  simp only [lenP, Prod.mk.injEq] at hl
  obtain ⟨ha, hb⟩ := hl
  cases hc : c.code with
  | fn g =>
    obtain ⟨ea, el, -⟩ := init_fn_ok hc h
    obtain ⟨ff, rfl⟩ := init_fn_frame hc h
    refine ⟨hS, ?_⟩
    simp only [lenP, ea, el, List.length_cons, ha, hb]
  | decl d =>
    obtain ⟨rfl, e, rfl, he⟩ := init_decl_ok hc h
    refine ⟨hS, ?_⟩
    simp only [lenP, ha, hb, he, Bool.false_eq_true, ite_false, Nat.add_zero]
  | block g lb =>
    exact (init_block_ok hc h).elim

end Equiv.Whole.StartLinkActsUInit
