import Equiv.Whole.StartLinkNoVaKit

/-!
# `StartActNoVa_stmt`: F4's builtins keep `PV`

`keepsPV_exec_F4`: `Libc.exec` at an F4 builtin (`malloc`, `free`, `puts`, `putchar`) keeps `PV`
(`PF` and no activation has a `va_start` area, `NoVa`). This is the `KeepsPV` twin of
`Equiv.Ops.keepsPF_exec_F4` (`PlainActsF4Leaves`), leaf by leaf: `keepsPV_cStr`,
`keepsPV_errnoStore`, `keepsPV_errnoSet`, `keepsPV_malloc`, `keepsPV_free`, `keepsPV_puts`,
`keepsPV_putchar`. Every step is a `Fixes afProj` step, `checkEffect`, or a state read. `PV` reads
only `tagged`, the activations and the `errno` object (`PV_of_afProj`), and no builtin writes the
activations, so `KeepsPV.of_afProj` covers what `KeepsPF.of_afProj` covers.

The only premise is `F4Builtin f`, the same as the `PF` twin's; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkNoVa
open Equiv.Ops (F4Builtin accessFree_iff)

section
variable [Who]

theorem keepsPV_cStr {p : PPtr} {max : Option Nat} {defer : Bool} :
    KeepsPV (Libc.cStr p max defer : M (List UInt8)) := by
  unfold Libc.cStr; pv_steps

/-- **The store into the `errno` object keeps `PV`**: on the fast path no pointer has a root, so
the store updates no `noalias` shadow, and the rest is a heap request. -/
theorem keepsPV_errnoStore (code : Option Nat) : KeepsPV (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine FixesFrom.get_bind fun s hs => ?_
  have ht : s.tagged = false := ((accessFree_iff s).1 (accessFree_of_PV hs)).1
  simp only [Libc.errnoUnaliased, ht, Bool.not_false, Bool.true_or, Bool.not_true,
    checkForeign_mem]
  split
  · refine KeepsPV.of_afProj ?_
    af_fixes
    all_goals exact absurd ‹false = true› Bool.false_ne_true
  · exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPV_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    KeepsPV (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine FixesFrom.get_bind fun s _ => ?_
  have hk : KeepsPV (if failed = true then Libc.errnoStore code else pure () : M Unit) := by
    split
    · exact keepsPV_errnoStore code
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  dsimp only
  split
  · exact FixesFrom.bind (keepsPV_nh (fixes_ub _)) fun _ => hk
  · exact hk

theorem keepsPV_malloc (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPV (Libc.execAlloc cfg .malloc e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPV_errnoSet _ _ _ _ | pv_steps))

theorem keepsPV_free (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPV (Libc.execAlloc cfg .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPV_errnoSet _ _ _ _ | pv_steps))

theorem keepsPV_puts (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPV (Libc.execStdio cfg .puts e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;>
    (repeat' (first | exact keepsPV_errnoSet _ _ _ _ | exact keepsPV_cStr | pv_steps))

theorem keepsPV_putchar (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPV (Libc.execStdio cfg .putchar e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPV_errnoSet _ _ _ _ | pv_steps))

/-- **F4's builtins keep `PV`** (`keepsPF_exec_F4`'s twin). -/
theorem keepsPV_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPV (Libc.exec cfg m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact keepsPV_malloc cfg e dc args
  · exact keepsPV_free cfg e dc args
  · exact keepsPV_puts cfg e dc args
  · exact keepsPV_putchar cfg e dc args

end

end Equiv.Whole.StartLinkNoVa
