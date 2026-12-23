import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.StartLinkMallocRoomUMid

/-!
# `ExtractMalloc4`: the chain's env arm at a reached `malloc` frame

`StartLinkRoomUChain.ExtractMalloc4` (`ChainStmt4 → EntryExists4 → reachL_lockPairMallocAt_stmt`).
At a reached environment frame `e` of the built-in `malloc` with `e.started = false`,
`e.exit = none` and arguments `[.int 64 (.val nb)]`:

* `EntryExists4` gives a setting, `ChainStmt4` gives `ChainF4` at `xU`.
* `ChainAt4`'s env arm: `e.exit = none` rules out its second alternative (`e.exit.isSome`). The
  first gives the pending call `c` (`c.code = .decl d`), its state `s0`, `CallF4c … c s0` and the
  pending-malloc pin `e.started = false → e.exit = none → e.sys = none → l = [] ∧ s = s0 ∧
  e = envOf c d dc`.
* **`e.sys = none`**: `MallocRoomU` gives only `started = false` and `exit = none`. The pin's third
  premise is a reach fact, `SysNoneMalloc`. `EnvFrame.sys` is set only by `Libc.Res.next`
  (`LLVM2Lean/IR/Sem/Env.lean:159`, the POSIX entries); `malloc`'s `Libc.exec` arm (`execAlloc`,
  `Libc/Stdlib.lean:41`) returns only `.ret`, `init` makes the frame with `sys = none`, and the
  other steps and resumes keep a frame's `sys`. `SysNoneMalloc` is proved as `sysNone_of_reachL`
  (`StartLinkMallocSysNone`). It is a lemma, not a new premise of any statement:
  `extractMalloc4_of_sysNone` takes it, and `extractMalloc4` discharges it.
* With the pin, `s = s0` and `e = envOf c d dc`, so `c.args = e.args`. `CallF4c`'s decl arm
  carries `MidF4R` at the caller `fc` at `s0`, `headInst m fc = some (.call c')`,
  `c'.callee = .external d` and `beginCall` at `s0` returning `.inl c`.
  `StartLinkMallocRoomUMid.mallocHead_of_mid` reads the conclusion off them.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkMallocRoomUExtract

open Equiv.Whole.StartLinkRoomUChain
open Equiv.Whole (ReachL)
open Equiv.Whole.ArgvStrEq (envOf headInst)

/-- **A reached `malloc` environment frame has no pending system call**: the reach fact behind
`ExtractMalloc4`'s use of the env arm's pin. -/
def SysNoneMalloc : Prop :=
  ∀ (m : Module) (f : FnId) (args : M (List Val)) (oU : Orc) (xU : MCfg) (e : EnvFrame)
    (st : List CallFrame) (dc : Decl),
    ReachL m f args oU xU → xU.1 = .exec (.env e) st →
    m.decls[e.decl]? = some dc → dc.builtin? = some .malloc → e.sys = none

/-- `headInst` at a frame whose function and block are known. -/
theorem headInst_at {m : Module} {fc : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hf : m.funcs[fc.fn]? = some fn) (hb : fn.blocks[fc.blk]? = some b)
    (h : headInst m fc = some i) : b.insts[fc.pc]? = some i := by
  unfold headInst at h
  rw [hf] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  rw [hb] at h
  simpa using h

/-- **`ExtractMalloc4` from the reach fact `SysNoneMalloc`.** -/
theorem extractMalloc4_of_sysNone (hS : SysNoneMalloc) : ExtractMalloc4 := by
  intro hCh hE p m lm file f args o hH hA oU hL xU e st dc nb hR hx hst hex hdc hbm hargs
  obtain ⟨ws, F, genv, hSet⟩ := hE p m lm file f args o hH hA
  have hsys := hS m f args oU xU e st dc hR hx hdc hbm
  obtain ⟨μ, x, lk, hctx, hAt⟩ := hCh p ws m lm file f args o F genv hSet oU hL xU hR
  obtain ⟨xc, xs⟩ := xU
  simp only at hx
  subst hx
  rcases hAt with ⟨c, s0, l, d, sv, sl, dt, fc, hcd, -, hCall, -, ⟨dc', -, hpin⟩, -⟩ | ⟨-, hexs⟩
  · obtain ⟨-, rfl, rfl⟩ := hpin hst hex hsys
    have hcall := hCall
    unfold CallF4c at hcall
    rw [hcd] at hcall
    obtain ⟨-, -, -, fc', -, cv, cl, isp, c', -, -, -, hclf, hisp, hhead, hcal, hbc, hMid⟩ := hcall
    obtain ⟨-, d', w, b, isr, hHd, -, -, -, hMB, -, hR4⟩ := hMid
    have hb : cl.fn.blocks[fc'.blk]? = some b := by
      obtain ⟨_, _, _, _, _, hb, -⟩ := hMB; exact hb
    have hf : m.funcs[fc'.fn]? = some cl.fn := by rw [← hclf]; exact hHd.1
    have hhead' : b.insts[isp.length]? = some (.call c') := by
      rw [hisp]; exact headInst_at hf hb hhead
    have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true :=
      Equiv.Corr.lower_F4 p hctx.2.1
    obtain ⟨t, ex, v, vb, hh, hev, hvb, hreq, hmem, hw, hsb, hnc⟩ :=
      StartLinkMallocRoomUMid.mallocHead_of_mid hctx.1 hD hHd hMB hhead' hcal hdc hbm hbc hargs
    exact ⟨F, x, μ, t, ex, v, vb, hR4, hh, hev, hvb, hreq, hmem, hw, hsb, hnc⟩
  · rw [hex] at hexs; cases hexs

end Equiv.Whole.StartLinkMallocRoomUExtract
