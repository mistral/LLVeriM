import LLVM2Lean.Tests.Bench.B2.CopyExact
import LLVM2Lean.Tests.Bench.OwnTests.Writers
import LLVM2Lean.Tests.CaseStudies.RedTeam.RestrictAlias

/-!
# Exact `noalias` through the policy: the contracts apply at concrete states

`IR/Own/Noalias.lean` reads the exact `noalias` check (`SemCfg.exact`) through the access policy.
Each piece is shown here to apply at a concrete state with a well-formed memory (`Applies`,
`concrete_applies`), over `OwnTests/FragMem.lean`'s memory `fragMem`: a source stored as a
pointer's fragments (`fragPtr`), which loads read as `[0x10, 0]`, and a destination of two `i32`
cells holding nothing (`dstPtr`, `OwnTests/Writers.lean`).

* **The rooted entry at `noaliasExact`** (`WriterInvNA.enter`, through `CopyExact.enter_inv`): the
  state entering `copy(dst, p, 2)` at `SemCfg.exact` from `stFrag`, both parameters rooted with
  empty ledgers (`enteredX_inv`).
* **The verdict through the callee's own shadows** (`WriterInvNA.polR`, `.polW`,
  `polPass_of_admitsPtr`): at that state, the effect check of `copy`'s load through `src` and of
  its store through `dst` apply (`checkLoad_applies`, `checkStore_applies`).
* **B2 `copy` under the exact check**: its native contract (`CopyExact.copy_local`), its empty
  contract (`CopyExact.copy_local_nil`), and the re-derived `CopyExact.copy_rel` instantiated:
  `copy(dst, p, 2)` at `SemCfg.exact` writes only `dst`, which then holds `[0x10, 0]`.

Then over `cpMem`, two global `int` arrays, the destination holding `[0, 0]` (`gptr 0`) and the
source `[1, 2]` (`gptr 1`), the other re-derived originals of B2 `copy` under the exact check, which
ask the destination's `int`s writable and holding values (`IntArrW`, which `fragMem`'s cells holding
nothing are not): `CopyExact.copy_rel_call`, `CopyExact.copy_rel_spec` and the claim without
alias metadata `CopyExact.copy_safeX` (`SafeCallStrip`), each instantiated at `copy(dst, src, 2)` from `stC`.

Then over `accMem`, one global `int` holding `3` (`accPtr`), the red team's `accum(p, p)`
(`LLVM2Lean/Tests/CaseStudies/RedTeam/RestrictAlias.lean`), both `noalias` parameters on that `int`:

* **an access through a pointer with the array's block and offset, any roots**
  (`ltripleL_loadInt32At`, `ltripleL_storeInt32At`): the load through `accum`'s rooted `src`, the
  store through its rooted `dst`;
* **its native contracts**: at the relaxed configuration (`acc_local`), and under the exact check
  of the default one, UB (`acc_local_ub`); the re-derived originals instantiated: `accum(p, p)` is
  `SafeCallRelaxed` and not `SafeCall` there (`accum_alias_safe`, `accum_alias_unsafeX`), so neither
  is vacuous;
* **a fact per stage, then the refusal** at the states the exact run reaches: the entered state
  (`sA0`), where the load through `src` passes to the next stage (`ltripleL_checkLoad_polTo`), and
  the state after both loads (`sA2`), where the policy refuses the store through `dst`, UB
  (`ltripleL_checkStore_refused`, `polRefuses_of_naRefuses`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel

namespace BenchProofs.OwnTests.Noalias

open BenchProofs.B2 BenchProofs.OwnTests.Writers BenchProofs.OwnTests.FragMem

export FVM.Memory (Applies)

/-- `copy`'s arguments at the test's state. -/
abbrev copyArgs : List Val := [.ptr (.val dstPtr), .ptr (.val fragPtr), .int 32 (.val 2#32)]

section
variable {w : Who}

theorem copy_rooted :
    rootsNeeded SemCfg.exact Copy.copyMod.f0 {} copyArgs = true := by
  root_simp [dstPtr, fragPtr, gptr]

/-- The state entering `copy(dst, p, 2)` at `SemCfg.exact` from `stFrag`. -/
abbrev sX : St := (enterR SemCfg.exact 0 Copy.copyMod.f0 {} copyArgs stFrag).2

/-- `copy`'s body's pointers. -/
abbrev dX : Ptr := Copy.copyArg dstPtr stFrag 0
abbrev qX : Ptr := Copy.copyArg fragPtr stFrag 1

/-- **The rooted entry at `noaliasExact`**: entering `copy` from `stFrag`, both parameters rooted,
their ledgers empty, the reads through `src` and the writes through `dst` admitted
(`WriterInvNA.enter`). -/
theorem enteredX_inv : CopyExact.InvX 0 stFrag dX qX sX :=
  CopyExact.enter_inv 0 dstPtr fragPtr 2#32 stFrag
    (.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true)
    (.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false)
    (by decide) (by decide) (by decide) copy_rooted

/-- The entered state's memory is well-formed: a frame pushed on `fragMem`. -/
theorem sX_wf : Wf (stL.get sX) := by
  show (enterR SemCfg.exact 0 Copy.copyMod.f0 {} copyArgs stFrag).2.mem.Wf
  rw [enterR_mem]
  exact Mem.Wf.pushFrameB fragMem_wf (pushFrameB_of_room trivial)

-- the entered state: its invariant, its verdicts, its memory's
macro_rules | `(tactic| concrete_leaf) => `(tactic|
  first
  | exact sX_wf
  | exact enteredX_inv
  | exact enteredX_inv.polR _ _
  | exact enteredX_inv.polW _ _)

/-- **The load through `src`'s second element passes the policy at the entered state**, its
ledger updated (`WriterInvNA.polR`): the effect check of `copy`'s `load` at byte offset 4 applies.
-/
theorem checkLoad_applies :
    Applies (ltripleL_checkLoad_policed (w := w) (#[.ptr (.val (qX.add 4))] : Env) (.int 32) 0 4 {}
      {} (CopyExact.InvX 0 stFrag dX qX) MProp.emp (fun _ _ _ _ => False) DivPost.total)
      sX := by
  concrete_applies

/-- **The store through `dst`'s second element passes the policy at the entered state**, its ledger
updated and the write noted (`WriterInvNA.polW`). -/
theorem checkStore_applies :
    Applies (ltripleL_checkStore_policed (w := w) (#[.ptr (.val (dX.add 4))] : Env) (.int 32)
      (.loc 1) 0 4 {} (CopyExact.InvX 0 stFrag dX qX) MProp.emp (fun _ _ _ _ => False) DivPost.total) sX := by
  concrete_applies

/-- **`CopyExact.copy_local` applies**: the destination's cells hold nothing, the source's bytes
are a pointer's fragments, in different blocks. -/
theorem copyX_local_applies :
    Applies (CopyExact.copy_local (w := w) Copy.copyMod 0 Copy.copyMod.get_f0 dstPtr fragPtr ys
      2#32 rfl (by decide) (by decide) [] Perm.full fragBytes fragMem stFrag) stFrag := by
  concrete_applies

/-- **`CopyExact.copy_local_nil` applies** at the two blocks. -/
theorem copyX_local_nil_applies :
    Applies (CopyExact.copy_local_nil (w := w) Copy.copyMod 0 Copy.copyMod.get_f0 dstPtr fragPtr []
      rfl 0#32 rfl [] stFrag) stFrag := by
  concrete_applies

/-- **The re-derived `CopyExact.copy_rel`**: `copy(dst, p, 2)` under the exact check writes only
`dst`, which then holds `[0x10, 0]`, from a destination whose cells hold nothing. -/
example :
    wp (Module.call SemCfg.exact Copy.copyMod
        ⟨.fn 0, [.ptr (.val dstPtr), .ptr (.val fragPtr), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (Copy.wset dstPtr ys) stFrag s ∧
        IntArrW s.mem 32 4 4 dstPtr ys) ET Orc.zero stFrag [] :=
  (CopyExact.copy_rel Copy.copyMod 0 Copy.copyMod.get_f0 dstPtr fragPtr ys 2#32 rfl (by decide)
    (by decide) [] stFrag).le_wp Orc.zero stFrag [] ⟨rfl, List.not_mem_nil,
      ⟨.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true,
        .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false⟩,
      ⟨fragMem_intArr, dst_intArrU⟩, fragMem_wf, by decide +kernel⟩

end

/-! ## `copy`'s other original statements at two `int` arrays -/

/-- Two global `int` arrays aligned to 4: the destination holding `[0, 0]` (`gptr 0`) and the
source `[1, 2]` (`gptr 1`). -/
def cpMem : Mem := globalsMem [GBlock.ints 32 [0, 0] 4, GBlock.ints 32 [1, 2] 4]

/-- The caller state: `cpMem`, nothing active. -/
def stC : St := { mem := cpMem }

section
variable {w : Who}

theorem cpMem_wf : cpMem.Wf := globalsMem_wf _ _

theorem cpMem_src : IntArr cpMem 32 4 4 (gptr 1) [1, 2] := by decide +kernel

theorem cpMem_dst : IntArrW cpMem 32 4 4 (gptr 0) [0, 0] := by decide +kernel

theorem stC_ids : stC.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

/-- **The re-derived `CopyExact.copy_rel_call`, instantiated**: `copy(dst, src, 2)` under the exact
check from `stC`, at the postcondition that `dst` holds the source's values. -/
example :
    wp (Module.call SemCfg.exact Copy.copyMod
        ⟨.fn 0, [.ptr (.val (gptr 0)), .ptr (.val (gptr 1)), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 (gptr 0) [1, 2]) ET Orc.zero stC [] :=
  (CopyExact.copy_rel_call Copy.copyMod 0 Copy.copyMod.get_f0 (gptr 0) (gptr 1) [1, 2] 2#32 rfl
    (by decide) (by decide) []
    (fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 (gptr 0) [1, 2])
    (fun _ _ _ => False)).le_wp Orc.zero stC [] (by
      rw [meet_apply_3]
      exact ⟨⟨List.not_mem_nil, ⟨.of_untaggedFree rfl stC_ids rfl true,
          .of_untaggedFree rfl stC_ids rfl false⟩, ⟨cpMem_src,
          (IntArrU.of_intArrW cpMem_dst : IntArrU cpMem 32 4 4 (gptr 0) 2)⟩,
        cpMem_wf, by decide +kernel⟩, fun _ _ _ hW => ⟨rfl, hW⟩⟩)

/-- **The re-derived `CopyExact.copy_rel_spec`, instantiated**: from the unattributed caller `stC`,
`copy(dst, src, 2)` under the exact check writes only `dst`, which then holds `[1, 2]`. -/
example :
    wp (Module.call SemCfg.exact Copy.copyMod
        ⟨.fn 0, [.ptr (.val (gptr 0)), .ptr (.val (gptr 1)), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (Copy.wset (gptr 0) [1, 2]) stC s ∧
        IntArrW s.mem 32 4 4 (gptr 0) [1, 2]) ET Orc.zero stC [] :=
  (CopyExact.copy_rel_spec Copy.copyMod 0 Copy.copyMod.get_f0 (gptr 0) (gptr 1) rfl rfl [1, 2]
    [0, 0] 2#32 rfl (by decide) rfl (by decide) [] stC).le_wp Orc.zero stC []
    ⟨rfl, List.not_mem_nil, ⟨rfl, stC_ids, rfl⟩, cpMem_src, cpMem_dst, cpMem_wf, by decide +kernel⟩

/-- **The re-derived `CopyExact.copy_safeX`, instantiated**: `copy(dst, src, 2)` is
`SafeCallStrip` from `stC`, both `noalias` parameters checked exactly. -/
example : SafeCallStrip Copy.copyMod
    ⟨.fn 0, [.ptr (.val (gptr 0)), .ptr (.val (gptr 1)), .int 32 (.val 2#32)], [], {}⟩ stC :=
  CopyExact.copy_safeX (w := w) (gptr 0) (gptr 1) rfl rfl [1, 2] [0, 0] 2#32 rfl (by decide) rfl
    (by decide) [] stC List.not_mem_nil rfl stC_ids rfl cpMem_src cpMem_dst cpMem_wf
    (by decide +kernel)

end

/-! ## `accum(p, p)`: both `noalias` parameters on one `int` -/

open CaseStudies.RedTeam.RestrictAlias

/-- One global `int` holding `3`. -/
def accMem : Mem := globalsMem [GBlock.ints 32 [3] 4]

def accPtr : Ptr := gptr 0

/-- The caller state: `accMem`, nothing active. -/
def stA : St := { mem := accMem }

/-- The state's fact the specifications take: the snapshot's global records. -/
def ΦA (s : St) : Prop := (globOf s.mem).blocks = (globOf accMem).blocks

section
variable {w : Who}

theorem accMem_wf : accMem.Wf := globalsMem_wf _ _

theorem accMem_intArrW : IntArrW accMem 32 4 4 accPtr [3] := by decide +kernel

theorem ΦA_keep (s : St) (m : Mem) (h : ΦA s) (hg : glob m = glob (stL.get s)) :
    ΦA (stL.set m s) :=
  (congrArg Glob.blocks hg).trans h

theorem stA_ids : stA.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

/-- The `int` owned by its value, with its write guards. -/
theorem own_acc : own (ownReadsG accMem 32 accPtr Perm.full .write 4 [3]) accMem :=
  own_ownReadsG_of_intArrW accMem_intArrW Nat.one_pos (by decide +kernel)

theorem own_acc_vals : own (ownReads accMem 32 accPtr Perm.full [3]) accMem :=
  own_mono (fun _ h => h.2) own_acc

-- the `int` owned by its value, with its guards or alone
macro_rules | `(tactic| concrete_leaf) => `(tactic| first | exact own_acc | exact own_acc_vals)

/-- **The load through `accum`'s rooted `src`** (another pointer's roots on `accPtr`'s `int`). -/
theorem loadInt32At_applies :
    Applies (ltripleL_loadInt32At (m₀ := accMem) (a := accPtr) (π := Perm.full)
      (acc := .write) ΦA (fun _ h => h) [3] (accArg accPtr stA 1) rfl rfl
      (Ptr.masksKept_argRoot accPtr _ _ _ _) MProp.emp
      (fun _ _ _ _ => False) DivPost.total Nat.one_pos rfl) stA := by
  concrete_applies

/-- **The store of `9` through `accum`'s rooted `dst`.** -/
theorem storeInt32At_applies :
    Applies (ltripleL_storeInt32At (m₀ := accMem) (a := accPtr) ΦA (fun _ h => h) ΦA_keep
      [3] (accArg accPtr stA 0) rfl rfl
      (Ptr.masksKept_argRoot accPtr _ _ _ _) (.int 32 (.val 9)) MProp.emp (fun _ _ _ _ => False)
      DivPost.total Nat.one_pos rfl rfl) stA := by
  concrete_applies

/-- **`acc_local` applies**: `accum(p, p)` at the relaxed configuration over the `int`. -/
theorem acc_local_applies :
    Applies (acc_local (w := w) rMod 0 rfl accPtr 3 [] accMem stA) stA := fun _ _ =>
  ⟨accMem_wf, own_mono (fun _ h => ⟨⟨rfl, List.not_mem_nil,
    ⟨.of_untaggedFree rfl stA_ids rfl false, .of_untaggedFree rfl stA_ids rfl true⟩, rfl⟩, h⟩)
    own_acc⟩

/-- **`acc_local_ub` applies**: `accum(p, p)` under the exact check over the same `int`. -/
theorem acc_local_ub_applies :
    Applies (acc_local_ub (w := w) rMod 0 rfl accPtr 3 [] accMem stA) stA := fun _ _ =>
  ⟨accMem_wf, own_mono (fun _ h => ⟨⟨rfl, List.not_mem_nil, ⟨rfl, stA_ids, rfl, rfl⟩, rfl⟩, h⟩)
    own_acc⟩

/-- **The re-derived `accum_alias_safe`, instantiated**: `accum(p, p)` is safe at
`SemCfg.relaxed`. -/
example : SafeCallRelaxed rMod ⟨.fn 0, [.ptr (.val accPtr), .ptr (.val accPtr)], [], {}⟩ stA :=
  accum_alias_safe (w := w) accPtr rfl 3 [] stA List.not_mem_nil rfl stA_ids rfl accMem_intArrW
    accMem_wf (by decide +kernel)

/-- **The re-derived `accum_alias_unsafeX`, instantiated**: the same call is not `SafeCall`, with
the module's alias table. -/
example : ¬ SafeCall rMod rMod.aa ⟨.fn 0, [.ptr (.val accPtr), .ptr (.val accPtr)], [], {}⟩ stA :=
  accum_alias_unsafeX (w := w) accPtr rfl 3 [] stA List.not_mem_nil rfl stA_ids rfl accMem_intArrW
    accMem_wf (by decide +kernel)

/-- The state entering `accum(p, p)` at `SemCfg.exact` from `stA`. -/
abbrev sA0 : St := (enterR SemCfg.exact 0 rMod.f0 {} [.ptr (.val accPtr), .ptr (.val accPtr)] stA).2

theorem accRooted : rootsNeeded SemCfg.exact rMod.f0 {} [.ptr (.val accPtr), .ptr (.val accPtr)] =
    true := by
  root_simp [accPtr, gptr]

/-- **The entered state, at the first stage**: both shadows on the `int`'s block, their ledgers
empty. -/
theorem sA0_x : AccX stA accMem accPtr (act0 accPtr stA) sA0 := by
  have he := EnteredR.enter (f := 0) stA accRooted
  refine ⟨he.tagged, he.acts, rfl, stA_ids, rfl, by decide, he.meta_eq, ?_, ?_, rfl,
    he.inCall.errno⟩
  · rw [he.meta_eq]; decide +kernel
  · show (globOf (enterR SemCfg.exact 0 rMod.f0 {} _ stA).2.mem).blocks = _
    rw [enterR_mem]; rfl

/-- The state after both loads. -/
abbrev sA2 : St :=
  (sA0.accessAt (accArg accPtr stA 1) (Ty.int 32).storeSize false).accessAt (accArg accPtr stA 0)
    (Ty.int 32).storeSize false

theorem sA2_x : AccX stA accMem accPtr (act2 accPtr stA) sA2 := (sA0_x.read 1 _).read 0 _

theorem sA_wf : Wf (stL.get sA0) := by
  show (enterR SemCfg.exact 0 rMod.f0 {} [.ptr (.val accPtr), .ptr (.val accPtr)] stA).2.mem.Wf
  rw [enterR_mem]
  exact Mem.Wf.pushFrameB accMem_wf (pushFrameB_of_room trivial)

theorem sA2_wf : Wf (stL.get sA2) := by
  show sA2.mem.Wf
  simp only [St.mem_accessAt]
  exact sA_wf


/-- **The load through `src` at the entered state passes**, to the next stage
(`ltripleL_checkLoad_polTo`, `AccX.pol1`). -/
theorem checkLoad_polTo_applies :
    Applies (ltripleL_checkLoad_polTo (w := w) (#[.ptr (.val (accArg accPtr stA 0)),
      .ptr (.val (accArg accPtr stA 1))] : Env) (.int 32) 1 4 {} {}
      (AccX stA accMem accPtr (act1 accPtr stA)) MProp.emp (fun _ _ _ _ => False) DivPost.total)
      sA0 := fun _ _ =>
  ⟨sA_wf, own_mono (fun _ h => ⟨⟨_, rfl, sA0_x.pol1⟩, h⟩) (own_emp _)⟩

/-- **The store through `dst` after both loads: the policy refuses it, UB**
(`ltripleL_checkStore_refused`, `AccX.refuse`). -/
theorem checkStore_refused_applies :
    Applies (ltripleL_checkStore_refused (w := w) (#[.ptr (.val (accArg accPtr stA 0)),
      .ptr (.val (accArg accPtr stA 1))] : Env) (.int 32) (.loc 5) 0 4 {} MProp.emp UBOut
      DivPost.total (fun why _ _ _ _ => ⟨why, rfl⟩)) sA2 := fun _ _ =>
  ⟨sA2_wf, own_mono (fun _ h => ⟨⟨_, rfl, sA2_x.refuse⟩, h⟩) (own_emp _)⟩

end

end BenchProofs.OwnTests.Noalias
