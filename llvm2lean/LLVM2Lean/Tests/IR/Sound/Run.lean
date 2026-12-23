import LLVM2Lean.IR.Sound.Run
import LLVM2Lean.Tests.IR.Sound.Main

/-!
# Tests for `LLVM2Lean.IR.Sound.Run`: the whole-program theorem on real modules

* `gcd` (`LLVM2Lean/Tests/IR/Sound/Main.lean`): no reference run `runAt` of `gcd(a, b)` ends in `illFormed`,
  with every hypothesis discharged: the checker by `decide +kernel`, both environment leaves
  because the module has no declaration. Module
  initialisation produces a state satisfying `St.Ok` (`ST.initModule`), so the hypothesis of the
  call theorem is satisfiable.
* `loadG`: a global with an initialiser, read by `main`.
* `vecG`: a global of type `<3 x i1>`, which `Module.wf` accepts but has no memory layout: its
  initialisation is `unsupported`, not `illFormed`.
-/

namespace LLVM2Lean.Tests.IR.Sound.Run

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sound LLVM2Lean.Frontend
open LLVM2Lean.Tests.IR.Sound.Main (gcdM gcdM_wf)
variable {w : Who}

/-- **The whole-program theorem on `gcd`**: no reference run of `gcd(a, b)` ends in `illFormed`,
at any oracle. -/
example (cfg : SemCfg) (a b : BitVec 32) (o : Orc) :
    ∀ l e s', runAt cfg gcdM 0 [.int 32 (.val a), .int 32 (.val b)] o = .ret l (.error e, s') →
      ¬ IsIllFormed e :=
  Module.run_not_illFormed gcdM_wf (LibcExecOk.of_decls_empty rfl) (EnvActOk.of_decls_empty rfl)
    (f := 0) rfl
    (by simp [Val.haveTys, Val.hasTy, gcdM, Main.gcdF]) o

/-- **`St.Ok` of the state initialisation produces**: every run of `initModule gcdM` from the
empty memory that returns ends in a state satisfying `Inv gcdM 0`, so `St.Ok gcdM`. -/
example (o : Orc) : match (initModule gcdM).run o { mem := Mem.empty } with
    | .ret _ (.ok (), s') => St.Ok gcdM s'
    | .ret _ (.error e, _) => NotIll e
    | .div _ => True := by
  have := (ST.initModule (w := w) gcdM_wf).run (o := o) InitBase.empty
  split <;> simp_all [Sound.Inv]

-- The run itself: `gcd(12, 18) = 6`.
#guard match runAt {} gcdM 0 [.int 32 (.val 12), .int 32 (.val 18)] with
  | .ret _ (.ok (.ret (.int 32 (.val 6))), _) => true
  | _ => false

/-- `@g = global i32 7, align 4` read by `main`. -/
def loadF : Func :=
  { name := "main", ty := { params := [], ret := .int 32 }
    blocks := #[
      { idom := none, inherit := 0, params := []
        insts := [.load (.int 32) (.const (.global 0)) 4 false]
        term := .ret (some (.loc 0)) }] }

def loadG : Module :=
  { globals := #[{ name := "g", ty := .int 32, isConst := false, init := some (.int 32 7),
                   align := some 4 }]
    funcs := #[loadF] }

-- `loadG` is the elaboration of its source.
#guard match elaborateText "
@g = global i32 7, align 4
define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
" with
  | .ok m => reprStr m == reprStr loadG
  | .error _ => false

theorem loadG_wf : loadG.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)

/-- **The whole-program theorem on `loadG`**: initialisation writes `7` into `@g` without
`illFormed`, and no reference run of `main` ends in `illFormed`. -/
example (cfg : SemCfg) (o : Orc) :
    ∀ l e s', runAt cfg loadG 0 [] o = .ret l (.error e, s') → ¬ IsIllFormed e :=
  Module.run_not_illFormed loadG_wf (LibcExecOk.of_decls_empty rfl) (EnvActOk.of_decls_empty rfl)
    (f := 0) rfl rfl o

#guard match runAt {} loadG 0 [] with
  | .ret _ (.ok (.ret (.int 32 (.val 7))), _) => true
  | _ => false

/-- `@g = global <3 x i1> <i1 1, i1 0, i1 1>` read by `main` (as `LLVM2Lean/Tests/IR/Sem/calls/g4.ll`). -/
def vecSrc : String := "
@g = global <3 x i1> <i1 1, i1 0, i1 1>
define i32 @main() {
  %v = load <3 x i1>, ptr @g
  %e = extractelement <3 x i1> %v, i32 2
  %r = zext i1 %e to i32
  ret i32 %r
}
"

-- The checker accepts it, and its run is `unsupported`, not `illFormed`.
#guard match elaborateText vecSrc with
  | .ok m => m.wf matches .ok () && match runAt {} m 0 [] with
    | .ret _ (.error (.unsupported _), _) => true
    | _ => false
  | .error _ => false

end LLVM2Lean.Tests.IR.Sound.Run
