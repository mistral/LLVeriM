import Equiv.Whole.UBFreeF4AllocEndVecE
import Equiv.Whole.PrefixLockTopEN5
import Equiv.Whole.UBFreeF4VecPadOnlyLibIo

/-!
# The E-track's corollaries: `prefixLockE_stmt` → `equiv_F4E_of_ubfree_stmt`

`UBFreePrefixLockF4`'s proved reductions (`not_badUB4`, the six `*_of_prefixLock`,
`runHypF4_of_ubfree_of_prefixLock`, `equiv_F4_of_ubfree_of_prefixLock`), restated with `KeptE` for
`Kept` and `prefixLockE_stmt` for `prefixLock_stmt`. The proofs are the same terms: they read
`Kept`'s conjuncts 1–5 and 7, never the 6th (`AllocEndVec`), which is where `KeptE` differs
(`AllocEndVecElem`). The statements are `UBFreeF4AllocEndVecE`'s `*E_of_ubfree_stmt`, unchanged.

`equiv_F4E_of_ubfree_of_io` is the E-track's end-to-end theorem: `equiv_F4E_of_ubfree_stmt` from
`libIoTop_stmt` alone (N5 by `retResumeN5`, the lock layer by `prefixLock_gen`, the context lock by
`ctxE_lock`). `equiv_F4E_of_ubfree_of_parts` states it over hio's three parts (`libIoTop_of`):
head B (`LibIoHead`), body A (`LibBodyRetNoAid`) and A′ (`LibBodyTop`).
-/

namespace Equiv.Whole.UBFreePrefixLockF4E

open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.UBFreeF4
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreeF4AllocEndVecE

/-- A `BadUB4` position contradicts `UBFreeL`, given the prefix lock under `KeptE`. -/
theorem not_badUB4E (hP : prefixLockE_stmt) {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    {file : String} (hS : Setting p m file) (hU : UBFreeL m file) (hK : KeptE p) {F : FTab}
    {x : VPos} (hx : Reach4 p F x) : ¬ BadUB4 (Equiv.Corr.lower p) F x := fun hb => by
  obtain ⟨f, args, hs, h⟩ := hP p m file hS hK
  obtain ⟨evs, why, s, hr⟩ := h _ (libOk_zero m file) F x hx hb
  exact hU f args hs _ (libOk_zero m file) evs why s hr

theorem accessAllocEndE_of_prefixLockE (hP : prefixLockE_stmt) : accessAllocEndE_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4E hP hS hU hK hx (.inl hb)

theorem alignedRunE_of_prefixLockE (hP : prefixLockE_stmt) : alignedRunE_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4E hP hS hU hK hx (.inr (.inl hb))

theorem noConstWriteE_of_prefixLockE (hP : prefixLockE_stmt) : noConstWriteE_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4E hP hS hU hK hx (.inr (.inr (.inl hb)))

theorem intrAccessOkE_of_prefixLockE (hP : prefixLockE_stmt) : intrAccessOkE_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4E hP hS hU hK hx (.inr (.inr (.inr (.inl hb))))

theorem freeOkE_of_prefixLockE (hP : prefixLockE_stmt) : freeOkE_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4E hP hS hU hK hx (.inr (.inr (.inr (.inr (.inl hb)))))

theorem putsDefinedE_of_prefixLockE (hP : prefixLockE_stmt) : putsDefinedE_of_ubfree_stmt :=
  fun _ _ _ hS hU hK _ _ hx hb => not_badUB4E hP hS hU hK hx (.inr (.inr (.inr (.inr (.inr hb)))))

theorem runF3On4E_of_prefixLockE (hP : prefixLockE_stmt) : runF3On4E_of_ubfree_stmt :=
  fun p m file hS hU hK =>
    (runF3On4_iff p).2
      ⟨(accessInRange4_iff p).2 ⟨hK.2.2.2.1, accessAllocEndE_of_prefixLockE hP p m file hS hU hK⟩,
        hK.1, (alignedRun4_iff p).2 ⟨alignedRunE_of_prefixLockE hP p m file hS hU hK, hK.2.2.2.2.2.2⟩,
        hK.2.1⟩

/-- **`RunHypF4` from the prefix lock under `KeptE`**. -/
theorem runHypF4E_of_ubfree_of_prefixLockE (hP : prefixLockE_stmt) : runHypF4E_of_ubfree_stmt :=
  fun p m file hS hU hK =>
    ⟨runF3On4E_of_prefixLockE hP p m file hS hU hK, noConstWriteE_of_prefixLockE hP p m file hS hU hK,
      hK.2.2.1, putsDefinedE_of_prefixLockE hP p m file hS hU hK,
      (intrAccessOk_iff p).2 ⟨hK.2.2.2.2.1, intrAccessOkE_of_prefixLockE hP p m file hS hU hK⟩,
      freeOkE_of_prefixLockE hP p m file hS hU hK⟩

/-- **F4 equivalence from `UBFree` under `KeptE`**, from the prefix lock under `KeptE`. -/
theorem equiv_F4E_of_ubfree_of_prefixLockE (hP : prefixLockE_stmt) : equiv_F4E_of_ubfree_stmt :=
  fun ι p m file hp hi hc hf hav hu hk =>
    Equiv.Whole.equiv_F4 ι p m file hp hi hc hf hav
      (runHypF4E_of_ubfree_of_prefixLockE hP p m file ⟨hp, hi, hc, hf, hav⟩ hu hk)

/-- **The E-track end to end**: `equiv_F4E_of_ubfree_stmt` from `libIoTop_stmt` alone. -/
theorem equiv_F4E_of_ubfree_of_io (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt) :
    equiv_F4E_of_ubfree_stmt :=
  equiv_F4E_of_ubfree_of_prefixLockE (Equiv.Whole.PrefixLockTopEN5.prefixLockE_of_io' hio)

/-- The original corollary (`Kept`) from the E-track, via `keptE_of_kept` (`equiv_F4_of_E`). -/
theorem equiv_F4_of_ubfree_of_io (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt) :
    equiv_F4_of_ubfree_stmt :=
  equiv_F4_of_E (equiv_F4E_of_ubfree_of_io hio)

open Equiv.Whole.UBFreeF4VecPadOnly (LibIoHead LibBodyRetNoAid LibBodyTop libIoTop_of) in
/-- **The E-track end to end, over hio's parts**: `equiv_F4E_of_ubfree_stmt` from the three named
hypotheses of `libIoTop_of`. Part B (`LibIoHead`) is `libIo_head`, parts A and A′ are
`libBody_ret_noAid`/`libBody_top`. -/
theorem equiv_F4E_of_ubfree_of_parts (hHead : LibIoHead) (hRet : LibBodyRetNoAid)
    (hTop : LibBodyTop) : equiv_F4E_of_ubfree_stmt :=
  equiv_F4E_of_ubfree_of_io (libIoTop_of hHead hRet hTop)

open Equiv.Whole.UBFreeF4VecPadOnly (LibIoHead LibBodyRetNoAid LibBodyTop libIoTop_of) in
/-- The original corollary (`Kept`, `equiv_F4_of_ubfree_stmt`) over hio's parts. -/
theorem equiv_F4_of_ubfree_of_parts (hHead : LibIoHead) (hRet : LibBodyRetNoAid)
    (hTop : LibBodyTop) : equiv_F4_of_ubfree_stmt :=
  equiv_F4_of_ubfree_of_io (libIoTop_of hHead hRet hTop)

end Equiv.Whole.UBFreePrefixLockF4E
