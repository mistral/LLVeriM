import Equiv.Whole.StartLinkActsU
import Equiv.Whole.StartLinkActsUWalk
import Equiv.Whole.PlainActsEnv
import Equiv.Whole.StartLinkActsUEnv

open LLVM2Lean FVM LLVM2Lean.IR
namespace Equiv.Whole.StartLinkActsUExecF4
open Equiv.Whole.StartLinkActsUWalk
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
variable [Who]

theorem sk_cStr (p : PPtr) (max : Option Nat) (defer : Bool) :
    Fixes shapeP (Libc.cStr p max defer : M (List UInt8)) := by
  unfold Libc.cStr; skeeps
attribute [local semwalk] sk_cStr

theorem sk_errnoStore (code : Option Nat) : Fixes shapeP (Libc.errnoStore code : M Unit) := by
  refine FixesFrom.to_fixes fun v => ?_
  unfold Libc.errnoStore
  refine FixesFrom.get_bind fun s hs => ?_
  simp only [checkForeign_mem, pure_bind]
  split
  · refine FixesFrom.bind (FixesFrom.of_fixes (by skeeps)) fun _ => ?_
    split
    · split
      · exact FixesFrom.bind (FixesFrom.of_fixes (Fixes.throw' _)) fun _ =>
          FixesFrom.of_fixes (by skeeps)
      · rename_i acts _ hacc
        refine FixesFrom.bind (fixesFrom_modify fun t ht => ?_) fun _ =>
          FixesFrom.of_fixes (by skeeps)
        have e := ht.trans hs.symm
        simp only [shapeP, Prod.mk.injEq] at e ⊢
        rw [← hs]
        simp only [St.acts_setActs, St.active_setActs, shapeP, e.1, accessAll_ok_nofree hacc]
    · exact FixesFrom.of_fixes (by skeeps)
  · exact FixesFrom.of_fixes (Fixes.pure' _)
attribute [local semwalk] sk_errnoStore

theorem sk_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    Fixes shapeP (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet; skeeps
attribute [local semwalk] sk_errnoSet

theorem sk_natArg (w : Nat) (v : Val) : Fixes shapeP (Libc.natArg w v : M Nat) := by
  unfold Libc.natArg; skeeps
attribute [local semwalk] sk_natArg

theorem sk_allocOk (cfg : SemCfg) (n f : Nat) : Fixes shapeP (Libc.allocOk cfg n f : M Bool) := by
  unfold Libc.allocOk Libc.allocSucceeds Libc.heapFits; skeeps
attribute [local semwalk] sk_allocOk

theorem sk_heapAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) :
    Fixes shapeP (Libc.heapAlloc cfg fam n : M Val) := by
  unfold Libc.heapAlloc; skeeps
attribute [local semwalk] sk_heapAlloc

theorem sk_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (dz : Option Nat) (nn nr : Bool) :
    Fixes shapeP (Libc.freeGuard dc pa p fam dz nn nr : M (Option String)) := by
  unfold Libc.freeGuard; skeeps
attribute [local semwalk] sk_freeGuard

theorem sk_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    Fixes shapeP (Libc.freeChecked dc fam p nr : M Unit) := by
  unfold Libc.freeChecked; skeeps
attribute [local semwalk] sk_freeChecked

theorem sk_outTarget (fd : Nat) : Fixes shapeP (Libc.outTarget fd : M Libc.OutTo) := by
  unfold Libc.outTarget; skeeps
theorem sk_emitTo (to : Libc.OutTo) (out : List UInt8) : Fixes shapeP (Libc.emitTo to out : M Unit) := by
  unfold Libc.emitTo; split <;> skeeps
attribute [local semwalk] sk_emitTo
theorem sk_write (out : Array Char) (to : Libc.OutTo) : Fixes shapeP (Libc.write out to : M Unit) := by
  unfold Libc.write; skeeps
attribute [local semwalk] sk_outTarget sk_write

theorem sk_outEnd (e : EnvFrame) : Fixes shapeP (Libc.outEnd? e : M (Option Libc.Res)) := by
  unfold Libc.outEnd?; skeeps
theorem sk_writeOrFail (out : Array Char) (fd : Nat) :
    Fixes shapeP (Libc.writeOrFail out fd : M (Except Nat Nat)) := by
  unfold Libc.writeOrFail; skeeps
attribute [local semwalk] sk_outEnd sk_writeOrFail

theorem sk_malloc (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes shapeP (Libc.execAlloc cfg .malloc e dc args : M Libc.Res) := by
  unfold Libc.execAlloc; split <;> (try simp_all) <;> skeeps

theorem sk_freeF (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes shapeP (Libc.execAlloc cfg .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc; split <;> (try simp_all) <;> skeeps

theorem sk_puts (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes shapeP (Libc.execStdio cfg .puts e dc args : M Libc.Res) := by
  unfold Libc.execStdio; split <;> (try simp_all) <;> skeeps

theorem sk_putchar (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes shapeP (Libc.execStdio cfg .putchar e dc args : M Libc.Res) := by
  unfold Libc.execStdio; split <;> (try simp_all) <;> skeeps

theorem okLen_of_shape {α : Type} {x : M α} (h : Fixes shapeP x) :
    OkFixes StartLinkActsU.lenP x := by
  intro o s l r s' hr
  have e := OkFixes.of_fixes h o s l r s' hr
  simp only [shapeP, Prod.mk.injEq] at e
  have e2 := congrArg List.length e.2
  simp only [List.length_map] at e2
  simp only [StartLinkActsU.lenP, e.1, e2]

end

/-- `StartLinkActsU.ExecF4Shape`, stated with its body (so that `StartLinkActsUEnvStep` can import
this file): an F4 built-in's ok runs keep `lenP`, via `shapeP`. -/
theorem execF4Shape_proof :
    ∀ (cfg : SemCfg) (m : Module) (f : Libc.Fn), Equiv.Ops.F4Builtin f →
      ∀ (e : EnvFrame) (dc : Decl) (args : List Val),
        (haveI : Who := Who.main;
          StartLinkActsUWalk.OkFixes StartLinkActsU.lenP (Libc.exec cfg m f e dc args : M Libc.Res)) := by
  intro cfg m f hf e dc args
  letI : Who := Who.main
  apply okLen_of_shape
  rcases hf with rfl | rfl | rfl | rfl
  · exact sk_malloc cfg e dc args
  · exact sk_freeF cfg e dc args
  · exact sk_puts cfg e dc args
  · exact sk_putchar cfg e dc args

end Equiv.Whole.StartLinkActsUExecF4
