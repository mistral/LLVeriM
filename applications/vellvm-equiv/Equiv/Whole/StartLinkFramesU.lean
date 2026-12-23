import Equiv.Whole.StartLinkStepMemDefs
import Equiv.Whole.UBFreeOracleIndepAClose

/-!
# `FramesU`, discharged

`StartLinkStepMem.FramesU` (StartLinkStepMemDefs.lean:44) is the frames
premise of the `.mem` arm: at every configuration of the unlinked run of `main` at `oU`
(`StartLinkOrc.orcPrime`) that runs a defined function's frame, the memory has a frame. It is the
`hfr` of `MemRen.alloca_pair` / `MemRen.charge_alloca_pair` (StartLinkAllocaPair.lean), since
`Mem.alloca`'s `[]` arm is `illFormed`.

**Route.** The invariant `InvOwn4` (UBFreeOracleIndepARoute.lean:147) holds at every
reached configuration of an `InSetting` run (`invOwn4_stmt`, :159), and is proved: AFinal's
`invOwn4_of_open3` at `UBFreeOracleIndepAFnStepRet`'s `retOwnCase_of` (`placedReach_of frameSteps_setting`) and
AClose's `globMemStep`, exactly as AFinal's `ubfreeL_of_zero_of_open` builds its `hInv`
(`invOwn4` below). At `.exec (.fn fr) st` its second conjunct is
`frames.length = fnCount (.fn fr :: st) = fnCount st + 1`, so the frames are not empty
(`frames_ne_of_invOwn4`).

**Setting.** `InSetting m f args (oU …)` needs `UBFreeF4.Setting p m file` (`InF4`,
`scalarParamsD`, `CorrP`, `FileOk`, `ArgcFileOk`), `startL m file = some (f, args)` and
`LibOk m file (oU …)`:
* `InF4`, `scalarParamsD`, `CorrP`, `startL`: fields of `Hyp`;
* `FileOk file`: from `Hyp.fileOk` (`StartFileOk`'s `utf8ByteSize + 17 ≤ 2^21 < 2^32`,
  `fileOk_of_startFileOk`);
* `LibOk m file (oU …)`: `Hyp.lib` itself (address-free form: `oU … o` is `o`);
* `ArgcFileOk m file`: **not** a field of `Hyp`. It is a premise of `startLink_stmt`,
  `startLinkCore_stmt` and `e1okLinked_stmt`, and already a premise of `RoomU`'s discharge
  (`StartLinkRoomULock.reachL_lockPair_stmt`, Hyp + `ArgcFileOk`), so it is available; no new
  premise is needed.

Results (no `sorry`):
* `invOwn4 : invOwn4_stmt`, proved;
* `fileOk_of_startFileOk : StartFileOk file → FileOk file`;
* `frames_ne_of_invOwn4`;
* `framesU_of_hyp : Hyp p m lm file f args o → ArgcFileOk m file → FramesU m lm file f args o`.

`framesU_of_hyp` adds no statement (its conclusion is the existing `FramesU`, its premises
`Hyp`'s and `startLink_stmt`'s), so its instances are those of `Hyp`/`RoomU` (StartLinkRoomULock).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkFramesU
open Equiv.Whole.StartLinkStepMem (Hyp FramesU oU)
open Equiv.Whole.UBFreeOracleIndepARoute (InvOwn4 invOwn4_stmt fnCount)
set_option autoImplicit false

/-- **`invOwn4_stmt`, proved**: AFinal's `invOwn4_of_open3` with its two hypotheses filled, as in
AFinal's `ubfreeL_of_zero_of_open` (`hInv`), `GlobMemStep` by AClose's `globMemStep`. -/
theorem invOwn4 : invOwn4_stmt :=
  UBFreeOracleIndepAFinal.invOwn4_of_open3
    (UBFreeOracleIndepAFnStepRet.retOwnCase_of
      (UBFreeOracleIndepAFnStepRetPlaced.placedReach_of
        UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting))
    UBFreeOracleIndepAClose.globMemStep

/-- `StartFileOk` (`utf8ByteSize + 17 ≤ 2^21`) is stronger than `FileOk` (`< 2^32`). -/
theorem fileOk_of_startFileOk {file : String} (h : StartLink.StartFileOk file) : FileOk file := by
  have hlen : file.toUTF8.toList.length = file.utf8ByteSize := by
    rw [Equiv.Corr.ba_toList, Array.length_toList, ByteArray.size_data]; rfl
  unfold FileOk
  rw [hlen]
  have h2 := h.2
  unfold Libc.startLimit at h2
  omega

/-- **A running function frame has a memory frame** under `InvOwn4`. -/
theorem frames_ne_of_invOwn4 {fr : FnFrame} {st : List CallFrame} {s : St}
    (h : InvOwn4 (.exec (.fn fr) st, s)) : s.mem.frames ≠ [] := by
  have hlen : s.mem.frames.length = fnCount st + 1 := h.2.1
  intro he
  rw [he] at hlen
  simp at hlen

/-- **`FramesU`, discharged**, from `Hyp` and `startLink_stmt`'s `ArgcFileOk`. -/
theorem framesU_of_hyp {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o)
    (hA : GlueF3.ArgcFileOk m file) : FramesU m lm file f args o := by
  intro xU fr st hR hx
  have hC : UBFreeOracleIndepAReach.InSetting m f args (oU m lm file o) :=
    ⟨p, file, ⟨h.inF4, h.sp, h.corr, fileOk_of_startFileOk h.fileOk, hA⟩, h.start,
      h.lib⟩
  obtain ⟨p', file', hS, hst, hL⟩ := hC
  have hI := invOwn4 p' m file' hS f args hst _ hL xU hR
  obtain ⟨c, s⟩ := xU
  simp only at hx
  subst hx
  exact frames_ne_of_invOwn4 hI

end Equiv.Whole.StartLinkFramesU
