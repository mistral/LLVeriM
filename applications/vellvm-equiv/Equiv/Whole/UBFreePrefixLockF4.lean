import Equiv.Whole.UBFreeF4

/-!
# The prefix lock (statement) and its reduction to the `*_stmt` lemmas

`UBFreeF4`'s per-conjunct lemmas
(`accessAllocEnd_of_ubfree_stmt` … `putsDefined_of_ubfree_stmt`) all say
"a reachable `Bad` position of a kind LLVM2Lean treats as UB contradicts `UBFreeL`". This file
splits that into two leaves:

* **`prefixLock_stmt`**: under `Setting` and `Kept`, a `Reach4` position whose head is
  `BadUB4` (the UB kinds, outside the residuals) makes LLVM2Lean's run end in `.error (.ub _)` at
  every `LibOk` oracle. Proof plan: the lock `RelF4.lock_main0_F4`/`lock_main_argc_F4` relates the
  two runs (`R_F4`, `MidBlockF4` at every head `blk_walk4` reaches) up to the first `Bad4` position;
  `Kept` rules out the non-UB kinds (`BadInbounds`, `BadBound`, `BadBoundMalloc`, `BadRange`,
  `BadIntrRange`, `BadAlignL`, `AllocEndVec`) there, so it is a `BadUB4` position, where
  `converse4_stmt` turns the lock's excused exit (`ExcusedV4`, alternative 5' of `StepF4`) into
  LLVM2Lean's UB.
* **`converse4_stmt`**: at a
  lock-related head (`blk_walk4`'s hypotheses: `HeadF1`, `SegAt`, `GlobalsInv`, `GlobalsLogInv`,
  `LibTable`, `MidBlockF4 … (InvF4 …) (some x)`), `BadUB4` gives LLVM2Lean's segment UB.

**Proved here**: `runHypF4_of_ubfree_of_prefixLock`. `prefixLock_stmt` gives every per-conjunct
`*_stmt` of `UBFreeF4` *with its identical statement*, hence
`runHypF4_of_ubfree_stmt` and, with `equiv_F4_of_ubfree_of_runHyp`, `equiv_F4_of_ubfree_stmt`.

**Ghost call (closed by design)**: `Reach4` is closed under every
`VStep4`, including a `VStep.call` whose premise quantifies over runners. `VNormRunner`
shows that such a step's call data and call-time state `s1` are the real ones whenever the walk
reaches at most one call node (`vstep_call_real`), which holds for every F4 call instruction
(`nwalkOneCall_call_instr`). So there is no ghost position and no residual (no `NoGhostCall` in
`Kept`).

**The lock is per oracle**: `prefixLock_stmt` keeps `∀ o, LibOk o →`
because the lock is proved oracle by oracle (`lock_main0_F4`/`_argc` hold at every `o` that
`LibOk` admits). Its only consumer, `not_badUB4`, uses `Orc.zero`, so a weaker `∃ o` form would
serve the reduction equally.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreePrefixLockF4

open Equiv.Fragment (InF4)
open Equiv.Corr (CorrP)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF4 (Reach4 withLogG BadIntrAccess BadConstWrite BadFree BadPutsByte)
open Equiv.Whole.UBFreeF4

set_option autoImplicit false

/-- **The kinds of `Bad4` that LLVM2Lean treats as UB**, outside the residuals: an access past
Vellvm's allocation (D-0026), a misaligned access outside `BadAlignL` (D-0009), a store to a
constant (D-0008), a memory-intrinsic access outside `BadIntrRange` (constant write or past the
allocation), a bad `free` (D-0042), a `puts` of a non-`i8` byte (D-0049). -/
def BadUB4 (q : mcfg dtyp) (F : FTab) (x : VPos) : Prop :=
  Equiv.Whole.RunHypF3.BadAllocEnd F (withLogG q x) ∨
    (Equiv.Whole.RunHypF3.BadAlign F (withLogG q x) ∧ ¬ BadAlignL q F x) ∨
    BadConstWrite q F x ∨ (BadIntrAccess q F x ∧ ¬ BadIntrRange F x) ∨ BadFree F x ∨
    BadPutsByte F x

/-- **The prefix lock** (statement): in the setting of `equiv_F4`,
under the kept premises, LLVM2Lean starts `main` (`startL`), and every reachable `BadUB4` position
of Vellvm's run makes LLVM2Lean's run end in UB at every `LibOk` oracle. -/
def prefixLock_stmt : Prop :=
  ∀ p m file, Setting p m file → Kept p →
    ∃ f args, startL m file = some (f, args) ∧
      ∀ o, LibOk m file o → ∀ F x, Reach4 p F x → BadUB4 (Equiv.Corr.lower p) F x →
        ∃ evs why s, runL m f args o = .ret evs (.error (.ub why), s)

/-- A `BadUB4` position contradicts `UBFreeL`, given the prefix lock. -/
theorem not_badUB4 (hP : prefixLock_stmt) {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    {file : String} (hS : Setting p m file) (hU : UBFreeL m file) (hK : Kept p) {F : FTab}
    {x : VPos} (hx : Reach4 p F x) : ¬ BadUB4 (Equiv.Corr.lower p) F x := fun hb => by
  obtain ⟨f, args, hs, h⟩ := hP p m file hS hK
  obtain ⟨evs, why, s, hr⟩ := h _ (libOk_zero m file) F x hx hb
  exact hU f args hs _ (libOk_zero m file) evs why s hr

theorem accessAllocEnd_of_prefixLock (hP : prefixLock_stmt) : accessAllocEnd_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4 hP hS hU hK hx (.inl hb)

theorem alignedRun_of_prefixLock (hP : prefixLock_stmt) : alignedRun_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4 hP hS hU hK hx (.inr (.inl hb))

theorem noConstWrite_of_prefixLock (hP : prefixLock_stmt) : noConstWrite_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4 hP hS hU hK hx (.inr (.inr (.inl hb)))

theorem intrAccessOk_of_prefixLock (hP : prefixLock_stmt) : intrAccessOk_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4 hP hS hU hK hx (.inr (.inr (.inr (.inl hb))))

theorem freeOk_of_prefixLock (hP : prefixLock_stmt) : freeOk_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4 hP hS hU hK hx (.inr (.inr (.inr (.inr (.inl hb)))))

theorem putsDefined_of_prefixLock (hP : prefixLock_stmt) : putsDefined_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4 hP hS hU hK hx (.inr (.inr (.inr (.inr (.inr hb)))))

theorem runF3On4_of_prefixLock (hP : prefixLock_stmt) : runF3On4_of_ubfree_stmt :=
  fun p m file hS hU hK =>
    (runF3On4_iff p).2
      ⟨(accessInRange4_iff p).2 ⟨hK.2.2.2.1, accessAllocEnd_of_prefixLock hP p m file hS hU hK⟩,
        hK.1, (alignedRun4_iff p).2 ⟨alignedRun_of_prefixLock hP p m file hS hU hK, hK.2.2.2.2.2.2⟩,
        hK.2.1⟩

/-- **`RunHypF4` from the prefix lock** (proved reduction): with `equiv_F4_of_ubfree_of_runHyp`,
`prefixLock_stmt` gives `equiv_F4_of_ubfree_stmt`. -/
theorem runHypF4_of_ubfree_of_prefixLock (hP : prefixLock_stmt) : runHypF4_of_ubfree_stmt :=
  fun p m file hS hU hK =>
    ⟨runF3On4_of_prefixLock hP p m file hS hU hK, noConstWrite_of_prefixLock hP p m file hS hU hK,
      hK.2.2.1, putsDefined_of_prefixLock hP p m file hS hU hK,
      (intrAccessOk_iff p).2 ⟨hK.2.2.2.2.1, intrAccessOk_of_prefixLock hP p m file hS hU hK⟩,
      freeOk_of_prefixLock hP p m file hS hU hK⟩

theorem equiv_F4_of_ubfree_of_prefixLock (hP : prefixLock_stmt) : equiv_F4_of_ubfree_stmt :=
  equiv_F4_of_ubfree_of_runHyp (runHypF4_of_ubfree_of_prefixLock hP)

end Equiv.Whole.UBFreePrefixLockF4
