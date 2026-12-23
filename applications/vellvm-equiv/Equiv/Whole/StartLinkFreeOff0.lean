import Equiv.Whole.StartLinkStepEnv
import Equiv.Whole.UBFreeOracleIndepARootOffFnAssembly

/-!
# The start link: `FreeOff0U_stmt` discharged

`StartLinkStepEnv.FreeOff0U_stmt`: every acting `free` of the unlinked run at `o` frees a pointer
at offset 0.
It follows from `UBFreeOracleIndepARootOffFnAssembly.freeArgOff0` (unconditional), at the oracle
`o` (option (4): the unlinked oracle is `o` itself), under `UBFreeF4.Setting p m file`, built from

* `InF4`, `scalarParamsD`, `CorrP` and `ArgcFileOk` (premises of `FreeOff0U_stmt`);
* `FileOk file` from `StartFileOk file` (`fileOk_of_startFileOk`: the file's bytes are at most
  `startLimit = 2^21 < 2^32`);
* `LibOk m file o` (a premise).

`RunHypF4`, `NoWrapGep`, `refusal?` and `link` are unused (they match `stepSim_stmt`'s binders).

Standard axioms only; no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkFreeOff0
set_option autoImplicit false

/-- **`FileOk` from `StartFileOk`**: a start file of at most
`startLimit - 17` bytes has fewer than `2^32`. -/
theorem fileOk_of_startFileOk {file : String} (h : StartLink.StartFileOk file) : FileOk file := by
  unfold FileOk
  have h2 := h.2
  have hs : file.toUTF8.toList.length = file.utf8ByteSize := by
    rw [← String.size_toByteArray, String.toUTF8_eq_toByteArray, Equiv.Corr.ba_toList,
      Array.length_toList, ByteArray.size_data]
  rw [hs]
  have : Libc.startLimit = 2 ^ 21 := rfl
  omega

/-- **`FreeOff0U_stmt`, proved.** -/
theorem freeOff0U : StartLinkStepEnv.FreeOff0U_stmt := by
  intro p m lm file f args o hp hsp hc _hrun hfile _hgep hA _href _hlink hst hlib xU hx
  exact UBFreeOracleIndepARootOffFnAssembly.freeArgOff0 p m file
    ⟨hp, hsp, hc, fileOk_of_startFileOk hfile, hA⟩ f args hst _
    hlib xU hx

end Equiv.Whole.StartLinkFreeOff0
