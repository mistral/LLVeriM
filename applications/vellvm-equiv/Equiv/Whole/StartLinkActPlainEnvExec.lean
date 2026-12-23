import Equiv.Whole.StartLinkActPlainNFKit
import Equiv.Whole.StartLinkActPlainArms
import Equiv.Whole.UBFreeVCNoHandlers

/-!
# `EnvNF`'s built-in side: `Libc.exec`/`execStart` keep `PNF` and the exit handlers

The env arm of the nofree
walk (`EnvNF`, `StartLinkActPlainEnv`) runs a linked declaration's built-in under `withLimits`.
This file gives the built-in half, at any module (no premise beyond `F4Builtin`):

* `keepsPNF_exec_F4`, `keepsPNF_execStart`: the built-in keeps `PNF v` (`NFKit`), i.e. `PF` and
  the activations' `nofree` flags. They are the `keepsPF_*` twins (`PlainActsF4Leaves`,
  `StartLinkActPlainArms`) with `pnf_steps`; `execStart` is `Fixes afProj` (`KeepsPNF.of_afProj`).
* `fixesHandlers_exec_F4`, `fixesHandlers_execStart`: the built-in leaves `atexit.handlers`
  unchanged. For the F4 four this is `UBFreeVCNoHandlers.keeps_exec_*` (`Fixes StG.atexit`)
  projected; for `execStart`, the `Fixes StG.nonHeap` leaves (which contain `atexit`) projected
  (`hx_fixes`).

`NotExit` of the result is `rets_exec_F4`/`rets_execStart` and is not restated here.
No sorry; axioms std-3.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainEnvExec

open Equiv.Ops
open Equiv.Whole.StartLinkActPlainNF

section
variable [Who]

theorem keepsPNF_cStr {v : List Bool} {p : PPtr} {max : Option Nat} {defer : Bool} :
    KeepsPNF v (Libc.cStr p max defer : M (List UInt8)) := by
  unfold Libc.cStr; pnf_steps

theorem keepsPNF_errnoStore {v : List Bool} (code : Option Nat) :
    KeepsPNF v (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine FixesFrom.get_bind fun s hs => ?_
  have ht : s.tagged = false := ((accessFree_iff s).1 (accessFree_of_PF (PF_of_PNF hs))).1
  simp only [Libc.errnoUnaliased, ht, Bool.not_false, Bool.true_or, Bool.not_true,
    checkForeign_mem]
  split
  · refine KeepsPNF.of_afProj ?_
    af_fixes
    all_goals exact absurd ‹false = true› Bool.false_ne_true
  · exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPNF_errnoSet {v : List Bool} (e : EnvFrame) (dc : Decl) (failed : Bool)
    (code : Option Nat) : KeepsPNF v (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine FixesFrom.get_bind fun s _ => ?_
  have hk : KeepsPNF v (if failed = true then Libc.errnoStore code else pure () : M Unit) := by
    split
    · exact keepsPNF_errnoStore code
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  dsimp only
  split
  · exact FixesFrom.bind (keepsPNF_nh (fixes_ub _)) fun _ => hk
  · exact hk

theorem keepsPNF_malloc (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val)
    (v : List Bool) : KeepsPNF v (Libc.execAlloc cfg .malloc e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPNF_errnoSet _ _ _ _ | pnf_steps))

theorem keepsPNF_free (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val)
    (v : List Bool) : KeepsPNF v (Libc.execAlloc cfg .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPNF_errnoSet _ _ _ _ | pnf_steps))

theorem keepsPNF_puts (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val)
    (v : List Bool) : KeepsPNF v (Libc.execStdio cfg .puts e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;>
    (repeat' (first | exact keepsPNF_errnoSet _ _ _ _ | exact keepsPNF_cStr | pnf_steps))

theorem keepsPNF_putchar (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val)
    (v : List Bool) : KeepsPNF v (Libc.execStdio cfg .putchar e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPNF_errnoSet _ _ _ _ | pnf_steps))

theorem keepsPNF_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) (v : List Bool) :
    KeepsPNF v (Libc.exec cfg m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact keepsPNF_malloc cfg e dc args v
  · exact keepsPNF_free cfg e dc args v
  · exact keepsPNF_puts cfg e dc args v
  · exact keepsPNF_putchar cfg e dc args v

theorem keepsPNF_execStart (op : Libc.StartFn) (args : List Val) (v : List Bool) :
    KeepsPNF v (Libc.execStart op args : M Libc.Res) := by
  refine KeepsPNF.of_afProj ?_
  unfold Libc.execStart
  af_fixes
  all_goals first | exact fixes_startVec _ _ | skip

end

/-! ## The exit handlers -/

/-- The leaves of `Fixes` at the handlers: those of `Fixes StG.nonHeap`. -/
local syntax "hx_leaf" : tactic
local macro_rules | `(tactic| hx_leaf) => `(tactic| (refine Fixes.comp (f := StG.nonHeap) ?_ (fun t => t.atexit.handlers); fixes_leaf))
local macro_rules | `(tactic| hx_leaf) => `(tactic| exact Fixes.comp (fixes_ub _) (fun t => t.atexit.handlers))
local macro_rules | `(tactic| hx_leaf) => `(tactic| exact Fixes.comp (fixes_unsupported _) (fun t => t.atexit.handlers))
local macro_rules | `(tactic| hx_leaf) => `(tactic| exact Fixes.comp (LHeapFrame.osReq _ _ : Fixes StG.nonHeapOs _) (fun t => t.atexit.handlers))

/-- `fixes_steps` at the handlers. -/
local syntax "hx_fixes" : tactic
local macro_rules
  | `(tactic| hx_fixes) => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | with_reducible refine Fixes.seq_right ?_ ?_
    | with_reducible refine Fixes.discard ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | fixes_leaf
    | hx_leaf
    | split
    | fixes_unfold
    | af_unfold
    | unfold checkEffect
    | unfold Libc.cStr
    | unfold Libc.errnoStore
    | unfold Libc.startVec))

section
variable [Who]

omit [Who] in
theorem fixesHandlers_chooseEnvs [Who] :
    ∀ n, Fixes (fun s : St => s.atexit.handlers) (chooseEnvs n : M (List Nat))
  | 0 => by rw [chooseEnvs]; exact Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (fixesHandlers_chooseEnvs n) fun _ => Fixes.pure' _

theorem fixesHandlers_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes (fun s : St => s.atexit.handlers) (Libc.exec cfg m f e dc args : M Libc.Res) := by
  open Equiv.Whole.UBFreeVCNoHandlers in
  rcases hf with rfl | rfl | rfl | rfl
  · exact (keeps_exec_malloc cfg m e dc args).comp fun a => a.handlers
  · exact (keeps_exec_free cfg m e dc args).comp fun a => a.handlers
  · exact (keeps_exec_puts cfg m e dc args).comp fun a => a.handlers
  · exact (keeps_exec_putchar cfg m e dc args).comp fun a => a.handlers

theorem fixesHandlers_execStart (op : Libc.StartFn) (args : List Val) :
    Fixes (fun s : St => s.atexit.handlers) (Libc.execStart op args : M Libc.Res) := by
  unfold Libc.execStart
  hx_fixes
  all_goals first | exact fixesHandlers_chooseEnvs _ | skip

end

end Equiv.Whole.StartLinkActPlainEnvExec
