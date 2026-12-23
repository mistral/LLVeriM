import LLVM2Lean
import LLVM2Lean.Frontend.LLDef
import Equiv.Ops.HeapCallSite
import Equiv.Ops.HeapCallExecExamples

/-!
# `mallocSite_run` / `freeSite_run` on a real module (site layer, rule 6)

* `heapProg` declares `@malloc` (declaration 0) and `@free` (declaration 1), as clang emits them.
* `malloc_site_inst`: `mallocSite_run` applies to its declaration 0 at LLVM2Lean's entry state
  under `Orc.zero` (`LibOk`'s internal answers), with every premise discharged: the call returns
  block 1's pointer and the memory is `HeapExamples.malloc16L`.
* `free_site_inst`: `freeSite_run` applies to declaration 1 on that pointer after the `malloc`.
* Mutation (`free_site_mut_ub` on `envStep`, `free_site_mut_call_ub` on the same `Module.call` as
  `free_site_inst`): with a live `nofree` activation older than block 1, `hff` fails
  (`free_site_hff_mut`) and the whole call is UB, not `Mem.free`'s answer.
-/

namespace Equiv.Ops.HeapCallSiteExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite
open Equiv.Ops.HeapCallExecExamples (s0 s1 q1 s1nf)

set_option maxRecDepth 100000

local instance : Who := Who.main

ll_def heapProg "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %p = call ptr @malloc(i64 16)
  call void @free(ptr %p)
  ret i32 0
}
"

theorem malloc16_ok :
    s0.mem.malloc .malloc (16#64).toNat 16 true
      (Orc.zero.int (HasTicks.tick (HasTicks.bump s0 .int) .int)) =
        .ok (q1, HeapExamples.malloc16L) := by decide +kernel

/-- **Instance**: `call ptr @malloc(i64 16)` in `heapProg` from LLVM2Lean's entry state. -/
theorem malloc_site_inst (tys : List Ty) :
    ∃ s', (Module.call {} heapProg ⟨.decl 0, [.int 64 (.val 16#64)], tys, {}⟩ : M Ret).run
        Orc.zero s0 =
      .ret [] (.ok (.ret (.ptr (.val q1))), s') ∧ s'.mem = HeapExamples.malloc16L ∧
        s'.acts = s0.acts :=
  let ⟨s', h1, h2, h3, _⟩ :=
    mallocSite_run heapProg 0 (heapProg.decls[0]!) 16#64 tys {} Orc.zero s0 q1 _ rfl
    (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) malloc16_ok
  ⟨s', h1, h2, h3⟩

theorem free16_ok : ∃ m', s1.mem.free .malloc (.val q1) = .ok m' := by
  cases h : s1.mem.free .malloc (.val q1) with
  | ok m' => exact ⟨m', rfl⟩
  | error e =>
    have : (s1.mem.free .malloc (.val q1)).toOption.isSome = true := by decide +kernel
    rw [h] at this; cases this

/-- **Instance**: `call void @free(ptr %p)` in `heapProg` after the `malloc`. -/
theorem free_site_inst (tys : List Ty) :
    ∃ m' s', (Module.call {} heapProg ⟨.decl 1, [.ptr (.val q1)], tys, {}⟩ : M Ret).run
        Orc.zero s1 = .ret [] (.ok (.ret .unit), s') ∧ s'.mem = m' ∧ s'.acts = s1.acts := by
  obtain ⟨m', hr⟩ := free16_ok
  obtain ⟨s', h⟩ := freeSite_run heapProg 1 (heapProg.decls[1]!) q1 (16#64) tys {} Orc.zero s1 m' rfl
    (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    (fun k fam hk hkind => by
      have : (HeapExamples.malloc16L.fixedOf 1).map (fun k => decide (k.kind = .heap .malloc)) =
        some true := by decide +kernel
      simp only [s1] at hk
      rw [hk] at this; simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at this
      rw [this] at hkind; cases hkind; rfl) hr
  exact ⟨m', s', h.1, h.2.1, h.2.2.1⟩

/-- **Mutation**: a live `nofree` activation older than block 1 breaks `hff`. -/
theorem free_site_hff_mut : (pushed {} s1nf).freeForbiddenVia q1.blk (some q1) = true := by
  decide +kernel

/-- Whether a call's run ends in UB. -/
def isUb {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret _ (.error (.ub _), _) => true
  | _ => false

/-- The environment frame of `@free(q1)` with no attributes (the one `Module.call` starts). -/
def freeFrame : EnvFrame := { decl := 1, args := [.ptr (.val q1)], argTys := [.ptr] }

/-- **The mutation is UB**: the whole call of `@free` raises UB (`checkFree`), where
`free_site_inst`'s returns. -/
theorem free_site_mut_ub :
    isUb ((envStep {} heapProg freeFrame : M StepRes).run Orc.zero s1nf) = true := by
  decide +kernel

/-- **The mutation on the whole call**: the same `Module.call` as
`free_site_inst`, from `s1nf` (a live `nofree` activation older than block 1), raises UB. -/
theorem isUb_inv {α : Type} {r : T Event (Except Outcome α × St)} (h : isUb r = true) :
    ∃ es w s', r = .ret es (.error (.ub w), s') := by
  -- the term `match r, h` (its unreachable cases closed by unification) runs out of
  -- heartbeats at `isDefEq` under the new toolchain inputs; `isUb`'s own split closes them.
  unfold isUb at h
  split at h
  · next es w s' => exact ⟨es, w, s', rfl⟩
  · cases h

/-- **The mutation on the whole call**: the same `Module.call` as
`free_site_inst`, from `s1nf` (a live `nofree` activation older than block 1), raises UB. -/
theorem free_site_mut_call_ub :
    isUb ((Module.call {} heapProg ⟨.decl 1, [.ptr (.val q1)], [.ptr], {}⟩ : M Ret).run
      Orc.zero s1nf) = true := by
  obtain ⟨es, w, s', h⟩ := isUb_inv free_site_mut_ub
  rw [Equiv.Ops.HeapSite.call_env_err heapProg 1 (heapProg.decls[1]!) [.ptr (.val q1)] [.ptr] {} Orc.zero s1nf s' es
    (.ub w) rfl h]
  rfl

end Equiv.Ops.HeapCallSiteExamples