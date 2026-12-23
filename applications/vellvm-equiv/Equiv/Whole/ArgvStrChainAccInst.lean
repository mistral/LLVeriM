import Equiv.Whole.ArgvStrChain
import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.ArgvSealedF6Entry6

/-!
# `StrAcc.inst` from chain invariant C

`ArgvStrAccInst.strAcc_inst_of_mid` at the function-frame clause of `ChainF6`: at a configuration
`.exec (.fn fr) st` related by C, `FrameF6At` gives `MidF6R` (the lock's `R_F6R … true` at the frame's
block, executed prefix `isp` with `isp.length = fr.pc`, registers `fr.env` and state `s`), and with it
`HeadF1` at the same `w`/`d`/`cv`/`cl` as its `MidBlockF6At` and `Reach6 p F x`. `ChainCtx` gives
`CorrWith`, `InF6`, `RunHypF6` and `strAcc_inst_of_mid`'s `hI`/`h2`/`h1` at the string block `sb`.

* `strAcc_inst_of_frameF6At`: `StrAcc.inst`'s body at a frame `fr` whose `FrameF6At` holds.
* `strAcc_inst_of_chainF6`: `StrAcc.inst`'s field at every `ChainF6` configuration, in its exact
  shape (`∀ fr st i, y.1 = .exec (.fn fr) st → headInst m fr = some i → …`).
* `strAcc_inst_of_chainStmt`: from `ChainStmt`, `StrAcc.inst`'s field at every `ReachL`
  configuration of the `"todo"` run in the setting `ChainSetting` (`StrCtx`, `CorrWith ws`,
  `FunTable F genv`, and `F`/`genv` taken from an `Entry6` at `F6EntryF0.F0 p`): the `inst` half of
  F3 in the `ChainSetting` setting. `hset` is passed to `ChainStmt` and not destructed. Getting from
  `StrLinkVStmt`'s `StrCtx` to a `ChainSetting` (choosing `ws`, `F`, `genv`) is part of
  `strLinkV_of_chain : ChainStmt → StrLinkVStmt`.

`EntrySealedP p` is not a clause of C: it follows from `InF6` and `CorrWith`
(`EntryF6PtrInit.globInitPtr6_of_corrWith`, `ArgvSealedF6.entrySealedP_of_F6`). Of `RunHypF6`, only
clause 3 (`NoWildAccess`) is read (through `strAcc_inst_of_mid`). The opaque `CallF6`, `CallerF6` and
`RetF6` are not read: the other machine states have no head instruction.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.F6 (Reach6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`StrAcc.inst` at a related function frame**: under `CorrWith`, `InF6`, `RunHypF6` and an
injective `μ.ι` with `argv`'s string at `sb` and its array at `sb + 1`, every access operand of the
head instruction of a frame `fr` whose `FrameF6At` holds evaluates to `AccOffP sb`. -/
theorem strAcc_inst_of_frameF6At {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {μ : MemMap} {x : VPos} {lk : Link} {fr : FnFrame} {s : St} {sb : BlockId} {b1 b2 : Z}
    (hc : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) (hH : RunHypF6 p)
    (hF : FrameF6At p ws m F genv o μ x lk fr s)
    (hI : μ.ι.Injective) (h2 : μ.ι.blockOf (N.ofNat 2) = some (sb, b2))
    (h1 : μ.ι.blockOf (N.ofNat 1) = some (sb + 1, b1)) :
    ∀ i, headInst m fr = some i → ∀ op ∈ accOpds i, ∀ v, OpdVal o s fr.env op v → AccOffP sb v := by
  obtain ⟨cv, cl, isp, -, hf, hpc, -, d, w, hH1, -, -, -, hM, -, hx⟩ := hF
  have hS0 : Equiv.Whole.ArgvSealedF6.EntrySealedP p := Equiv.Whole.ArgvSealedF6.entrySealedP_of_F6 hp
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_corrWith hp hc)
  exact strAcc_inst_of_mid hc hp hH hS0 hx hH1 ⟨cl.fn, hf ▸ hH1.1, rfl⟩ hM hpc hI h2 h1

/-- **`StrAcc.inst` from C**: at every configuration related by `ChainF6` at string block `sb`,
`StrAcc.inst`'s field holds. Only the function-frame clause (`FrameF6At`) and `ChainCtx` are read. -/
theorem strAcc_inst_of_chainF6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {sb : BlockId} {y : MCfg} (hC : ChainF6 p ws m F genv o sb y) :
    ∀ fr st i, y.1 = .exec (.fn fr) st → headInst m fr = some i →
      ∀ op ∈ accOpds i, ∀ v, OpdVal o y.2 fr.env op v → AccOffP sb v := by
  intro fr st i hy
  obtain ⟨μ, x, lk, ⟨hc, hp, hH, hI, ⟨b2, h2⟩, ⟨b1, h1⟩⟩, hA⟩ := hC
  obtain ⟨c, s⟩ := y
  simp only at hy
  subst hy
  exact strAcc_inst_of_frameF6At hc hp hH hA.1 hI h2 h1 i

/-- **`StrAcc.inst` on the run, from `ChainStmt`**: in the setting `ChainSetting`, every `ReachL`
configuration of the `"todo"` run satisfies `StrAcc.inst`'s field at `s1.mem.blocks.size`. -/
theorem strAcc_inst_of_chainStmt (hS : ChainStmt) {p : Equiv.Fragment.Prog} {ws : List FnWit}
    {m : Module} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {f : FnId} {fn : Func} {l : List Event} {s1 : St} (hset : ChainSetting p ws m F genv f fn l s1)
    {y : MCfg} (hy : ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") y) :
    ∀ fr st i, y.1 = .exec (.fn fr) st → headInst m fr = some i →
      ∀ op ∈ accOpds i, ∀ v, OpdVal (oracleOf6 p m "todo") y.2 fr.env op v →
        AccOffP s1.mem.blocks.size v :=
  strAcc_inst_of_chainF6 (hS p ws m F genv f fn l s1 hset y hy)

end Equiv.Whole.ArgvStrEq
