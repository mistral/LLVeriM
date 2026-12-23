import LLVM2Lean.IR.Sound.Main
import LLVM2Lean.Tests.IR.Sound.Gaps

/-!
# Tests for `LLVM2Lean.IR.Sound.Main`: the call theorem on a real module

`gcdM` is the module of `Gaps.gcd` (Clang's recursive `gcd`, `-O1`-style SSA), written as a term so
that the kernel can run the checker on it (`decide +kernel`, no axiom); `#guard` checks that it is
what the front end elaborates. `Module.call_not_illFormed` then holds of every call of `@gcd`
with two `i32` arguments from any state satisfying `St.Ok`. Both environment leaves hold because
the module has no declaration (`LibcExecOk.of_decls_empty`, `EnvActOk.of_decls_empty`); `St.Ok`
holds of the state module initialisation produces (`LLVM2Lean/Tests/IR/Sound/Run.lean`).
-/

namespace LLVM2Lean.Tests.IR.Sound.Main

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Sound LLVM2Lean.Frontend
variable {w : Who}

def gcdF : Func :=
  { name := "gcd", ty := { params := [.int 32, .int 32], ret := .int 32 },
    paramAttrs := [{ noundef := true }, { noundef := true }]
    blocks := #[
      { idom := none, inherit := 0, params := [.int 32, .int 32]
        insts := [.icmp .eq false (.int 32) (.loc 1) (.const (.int 32 0))]
        term := .condBr (.loc 2) ⟨2, [.loc 0]⟩ ⟨1, []⟩ },
      { idom := some 0, inherit := 3, params := []
        insts := [.bin .srem {} 32 (.loc 0) (.loc 1),
                  .call { callee := .defined 0, fty := { params := [.int 32, .int 32], ret := .int 32 }
                          args := [{ ty := .int 32, val := .loc 1, attrs := { noundef := true } },
                                   { ty := .int 32, val := .loc 3, attrs := { noundef := true } }] }]
        term := .br ⟨2, [.loc 4]⟩ },
      { idom := some 0, inherit := 3, params := [.int 32], insts := []
        term := .ret (some (.loc 3)) }] }

def gcdM : Module := { funcs := #[gcdF] }

-- `gcdM` is the elaboration of `Gaps.gcd`.
#guard match elaborateText Gaps.gcd with
  | .ok m => reprStr m == reprStr gcdM
  | .error _ => false

theorem gcdM_wf : gcdM.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)

/-- **The call theorem on `gcd`**: no call `gcd(a, b)` from a state satisfying `St.Ok` ends in
`illFormed`, on the big step or on the machine, at any oracle. -/
example (cfg : SemCfg) (a b : BitVec 32) (o : Orc) (s : St) (hs : St.Ok gcdM s) :
    (∀ l e s', (Module.call cfg gcdM ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩).run o s =
        .ret l (.error e, s') → ¬ IsIllFormed e) ∧
    (∀ l e s', (runM (sem cfg gcdM) (.call ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩
        [])).run o s = .ret l (.error e, s') → ¬ IsIllFormed e) :=
  Module.call_not_illFormed gcdM_wf (LibcExecOk.of_decls_empty rfl) (EnvActOk.of_decls_empty rfl)
    (f := 0) rfl (by simp [Val.haveTys, Val.hasTy, gcdM, gcdF]) [] {} o hs

/-- The call contract itself: a call `gcd(a, b)` at depth `g` from `Inv` returns an `i32` at
depth `g`. -/
example (cfg : SemCfg) (g : Nat) (a b : BitVec 32) :
    ST (Pre gcdM g ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩)
      (Module.call cfg gcdM ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩)
      (Post gcdM g ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩) :=
  Module.call_noIll gcdM_wf (LibcExecOk.of_decls_empty rfl) (EnvActOk.of_decls_empty rfl) g _

end LLVM2Lean.Tests.IR.Sound.Main
