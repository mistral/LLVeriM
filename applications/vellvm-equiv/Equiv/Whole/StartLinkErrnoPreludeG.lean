import Equiv.Whole.StartLinkErrnoStep
import Equiv.Whole.ArgvStrAccessFreeEnv
import Equiv.Whole.LibOkExactEffect

/-!
# The prelude of a built-in call keeps the step guard `Step.G`

`postAt_G_prelude`: `Libc.prelude f e dc` (the argument checks of a built-in call) keeps
`StartLinkErrno.Step.G q Ni Ne`. It keeps the counters (`LibOkExactEffect.k_prelude`), the memory
(`UBFreeOracleIndepAEnvCase.mk_prelude`, so `q.blk < mem.blocks.size`), and everything but the
heap (`ArgvStrEq.nh_prelude`: `addrs.errno`, the activations, and through `afProj` the fast path
`accessFree`).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkErrno.PreludeG
set_option autoImplicit false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves

theorem postAt_G_prelude [Who] (q : Ptr) (o : Orc) (Ni Ne : Nat) (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    PostAt o (Step.G q Ni Ne) (Libc.prelude f e dc : M (List Val)) fun _ t => Step.G q Ni Ne t := by
  intro s l a t hs hr
  obtain ⟨he, haf, hpa, hb, hi, hn⟩ := hs
  have hk := LibOkExactEffect.tick_of_tk ((LibOkExactEffect.k_prelude f e dc).run hr)
  have hm : t.mem = s.mem := (UBFreeOracleIndepAEnvCase.mk_prelude f e dc).run hr
  have hp : Equiv.Ops.afProj t = Equiv.Ops.afProj s :=
    (Equiv.Ops.Fixes.afProj_of_nonHeap (ArgvStrEq.nh_prelude f e dc)).run hr
  have hp' := hp
  simp only [Equiv.Ops.afProj, Prod.mk.injEq] at hp'
  refine ⟨hp'.2.2.trans he, (Equiv.Ops.accessFree_of_afProj hp).trans haf, ?_, ?_,
    (hk _).trans hi, (hk _).trans hn⟩
  · rw [hp'.2.1]; exact hpa
  · rw [hm]; exact hb

end Equiv.Whole.StartLinkErrno.PreludeG
