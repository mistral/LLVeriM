import Equiv.Whole.GepSimWildF6
import Equiv.Whole.F6NoInbExamples

/-!
# Rule 6 for the wild arm under `GepSimWildF6.gepSimW6_of_F6`

`gepSimW6_of_F6` closes `GepSimW6` at `wild := true`, and its case is the fourth
`AddrCase6W` case: a gep whose base is Vellvm's wildcard pointer `(A, none)` (from `inttoptr`)
against LLVM2Lean's `.noprov (ofInt A) r sole st`. `GepF6Wild.gep_core6W` relates the results by
`PtrRel.noprovWild`, keeping LLVM2Lean's resolution `r`, `sole` and the `I2PStamp` `st`. This file
gives that case a concrete instance with its mutations and controls.

**Where it is reached.** The scope probe `gs_direct.ll` is
`%i = ptrtoint ptr @g to i64; %p = inttoptr i64 %i to ptr; %q = getelementptr i8, ptr %p, i64 4`,
which is this file's instance with `A` the address of `@g`. Its siblings `gs_load`, `gs_select`,
`gs_phi`, `gs_call`, `gs_dyn`, `gs_neg`, `gs_oob` and `gs_flags` reach the same arm along other
paths, with 0 fails. **Disclosure:** the theorems below are at the level of the two `gep`
handlers (`eval_gep`, `LLVM2Lean.IR.gep` under `runMG`) at the concrete operands `A = 4096`,
`i64 4`, for every `r`, `sole`, `st`, orc and LLVM2Lean state. They are not stated at a `Reach6`
position of `gs_direct.ll`; the address of `@g` is a layout choice there, and 4096 stands in
for it.

| name | kind | content |
|------|------|---------|
| `wild_gep4_vellvm` | instance | Vellvm: `gep i8, (4096, none), i64 4` is `(4100, none)` |
| `wild_gep4_llvm2lean` | instance | LLVM2Lean: the same gep off `.noprov (ofInt 4096) r sole st` is `.noprov (ofInt 4100) r sole st` |
| `wild_gep4_rel` | instance | the two results are `ResultRel.Strict` at `ptrT` (`noprovWild`), for every `r`, `sole`, `st` |
| `wild_gep_wrap0_rel` | instance | the same gep by 4 off `(2^64 - 4, none)`: Vellvm `(2^64, none)`, LLVM2Lean wraps to `.noprov 0 r sole st`; still `noprovWild`, stamp kept |
| `wild_gep4_inb_excused` | mutation | with `inbounds` the gep is `GepWildExcused` (so `NoInboundsWild` excludes it) |
| `wild_gep4_inb_bad` | mutation | at a position whose head is that `inbounds` gep, the position is `BadInboundsWild` |
| `wild_gep4_inb_not_rel` | mutation | with `inbounds`, no resolved contributor: LLVM2Lean is `unsupported`, the results are not related |
| `wild_gep4_aid_not_rel` | mutation | an allocation id on Vellvm's side is never related to LLVM2Lean's `noprov` result |
| `wild_gep4_shift_not_rel` | mutation | the base address `(4096, none)` is not related to the result `.noprov (ofInt 4100) …` (the offset is load-bearing) |
| `wild_gep_nuw_wrap` | control | `gep nuw i8 …, i64 -1` (`gs_nuw_wrap.ll`) is poison on both sides |

**The stamp.** LLVM2Lean's gep keeps `st` (`wild_gep4_llvm2lean` gives the result's stamp as the
base's), and `PtrRel` does not read it, so `wild_gep4_rel` holds at every `st`. A changed stamp
therefore does not break the relation, and there is no stamp mutation: it would be false. The
provenance mutation is on Vellvm's side (`wild_gep4_aid_not_rel`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.InstrF4Mem
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6 StackPtr6 CodeSim6A CodeLeaf6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Sim.GepF6 (AddrCase6 memTyD6)
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_index)
open Equiv.Sim.GepF6Wild (i8T i64 gepAddrWild stepsOk eq_stepsOf GepWildExcused)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.GepSimWildF6Examples

/-- `gepAddrWild`'s value as Vellvm's result: a wildcard pointer at that address. -/
theorem eval_gep_of_gepAddrWild {fl : gep_flags} {a c : Int} {vs : List dvalue}
    (h : gepAddrWild fl a vs = some c) :
    ∃ b : Z, eval_gep fl i8T (Equiv.Ops.vptr (Z.ofInt a, none)) vs =
      .raise_ret (Equiv.Ops.vptr (b, none)) ∧ b.toInt = c := by
  unfold gepAddrWild at h
  split at h
  · rename_i b hb; cases h; exact ⟨b, hb, rfl⟩
  · cases h

/-! ## Instance: `gep i8, ptr %p, i64 4` off a wildcard base (`gs_direct.ll`) -/

/-- **Instance** (Vellvm): `getelementptr i8, ptr (4096, none), i64 4` is `(4100, none)`; the
wildcard provenance is kept. -/
theorem wild_gep4_vellvm : gepAddrWild gep_no_flags 4096 [i64 4] = some 4100 := by
  decide +kernel

/-- **Instance** (LLVM2Lean): the same gep off `.noprov (ofInt 4096) r sole st` is
`.noprov (ofInt 4100) r sole st`, for every resolution, `sole` flag and stamp. -/
theorem wild_gep4_llvm2lean [Who] (o : Orc) (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem)
    (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    Equiv.Ops.runMG o (LLVM2Lean.IR.gep {} (.int 8)
      (.noprov (BitVec.ofInt 64 4096) r sole st) [⟨64, .val (BitVec.ofInt 64 4)⟩] 0) s =
      .ok (.noprov (BitVec.ofInt 64 4100) r sole st) := by
  simp [LLVM2Lean.IR.gep, LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms, LLVM2Lean.IR.gepWalk]
  rfl

/-- **Instance** (the relation `gep_core6W` concludes in the fourth case): the two results are
`ResultRel.Strict` at `ptrT`, by `PtrRel.noprovWild` with the stamp kept. -/
theorem wild_gep4_rel (ι : Equiv.Bridge.PtrMap) [Who] (o : Orc)
    (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem) (r : Option LLVM2Lean.IR.Ptr) (sole : Bool)
    (st : Option LLVM2Lean.IR.I2PStamp) :
    Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT
      (eval_gep gep_no_flags i8T (Equiv.Ops.vptr (Z.ofInt 4096, none)) [i64 4])
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr gep_no_flags) (.int 8)
        (.noprov (BitVec.ofInt 64 (4096 : Int)) r sole st) [⟨64, .val (BitVec.ofInt 64 4)⟩] 0)
        s).map .ptr) := by
  obtain ⟨b, hb, hbi⟩ := eval_gep_of_gepAddrWild wild_gep4_vellvm
  rw [hb, show Equiv.Corr.gepTr gep_no_flags = {} from rfl, wild_gep4_llvm2lean]
  have h := Equiv.Bridge.PtrRel.noprovWild (ι := ι) b r sole st
  rw [hbi] at h
  exact .val _ _ (.ptr _ _ h)

/-- **Instance** (wrap to 0): a flagless `gep i8 …, i64 4` off the wildcard
`(2^64 - 4, none)`. Vellvm's address is unbounded, `(2^64, none)`; LLVM2Lean's wraps to
`.noprov 0 r sole st`. They are still related by `noprovWild`, since it reads `ofInt 64` of Vellvm's
address, with the stamp kept. -/
theorem wild_gep_wrap0_rel (ι : Equiv.Bridge.PtrMap) [Who] (o : Orc)
    (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem) (r : Option LLVM2Lean.IR.Ptr) (sole : Bool)
    (st : Option LLVM2Lean.IR.I2PStamp) :
    Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT
      (eval_gep gep_no_flags i8T (Equiv.Ops.vptr (Z.ofInt (2^64 - 4), none)) [i64 4])
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr gep_no_flags) (.int 8)
        (.noprov (BitVec.ofInt 64 (2^64 - 4 : Int)) r sole st) [⟨64, .val (BitVec.ofInt 64 4)⟩] 0)
        s).map .ptr) := by
  have hv : gepAddrWild gep_no_flags (2^64 - 4) [i64 4] = some (2^64) := by decide +kernel
  obtain ⟨b, hb, hbi⟩ := eval_gep_of_gepAddrWild hv
  have hl : Equiv.Ops.runMG o (LLVM2Lean.IR.gep {} (.int 8)
      (.noprov (BitVec.ofInt 64 (2^64 - 4)) r sole st) [⟨64, .val (BitVec.ofInt 64 4)⟩] 0) s =
      .ok (.noprov (BitVec.ofInt 64 (2^64)) r sole st) := by
    simp [LLVM2Lean.IR.gep, LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms, LLVM2Lean.IR.gepWalk]
    rfl
  rw [hb, show Equiv.Corr.gepTr gep_no_flags = {} from rfl, hl]
  have h := Equiv.Bridge.PtrRel.noprovWild (ι := ι) b r sole st
  rw [hbi] at h
  exact .val _ _ (.ptr _ _ h)

/-- The wrapped LLVM2Lean address is 0. -/
example : BitVec.ofInt 64 (2^64 : Int) = 0 := by decide

/-! ## Mutations -/

/-- **Mutation** (`inbounds`): the same gep with `inbounds` is `GepWildExcused`, so
`NoInboundsWild` (`RunHypF6`'s clause 7) excludes it and `gepSimW6_of_F6` claims nothing there. -/
theorem wild_gep4_inb_excused :
    GepWildExcused (mk_gep_flags true false false) i8T (Equiv.Ops.vptr (Z.ofInt 4096, none))
      [i64 4] := by
  have hok : stepsOk (gep_steps i8T [i64 4]) = true := by decide +kernel
  exact ⟨rfl, by decide +kernel, Z.ofInt 4096, _, rfl, by decide, eq_stepsOf hok⟩

/-- **Mutation** (`inbounds`, at a position): a head
`%q = getelementptr inbounds i8, ptr %p, i64 4` with `%p` at Vellvm's `(4096, none)` is
`BadInboundsWild`, so `RunHypF6` (clause 7) excludes the position (`GepF6Wild.gep_hnexW`, as
`GepF6Wild.wild_inb_bad`). -/
theorem wild_gep4_inb_bad {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos}
    {x0 : raw_id} {e ie : exp dtyp} {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (.DTYPE_Base .DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: post)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st)
      (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (Z.ofInt 4096, none)))
    (hi : atomVal3 (locals x.st) (some (DTYPE_Base (DTYPE_I 64))) ie = some (i64 4)) :
    Equiv.Whole.F6.BadInboundsWild F x :=
  Classical.byContradiction fun hB =>
    Equiv.Sim.GepF6Wild.gep_hnexW hc rfl hB _ _ ha (by simp [hi]) wild_gep4_inb_excused

/-- **Mutation** (`inbounds`, why the exclusion is needed): Vellvm still gives `(4100, none)`,
while LLVM2Lean with no resolved contributor is `unsupported`, so the results are not
`ResultRel.Strict`-related. -/
theorem wild_gep4_inb_not_rel (ι : Equiv.Bridge.PtrMap) [Who] (o : Orc)
    (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem) (st : Option LLVM2Lean.IR.I2PStamp) :
    ¬ Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT
      (eval_gep (mk_gep_flags true false false) i8T (Equiv.Ops.vptr (Z.ofInt 4096, none)) [i64 4])
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr (mk_gep_flags true false false))
        (.int 8) (.noprov (BitVec.ofInt 64 (4096 : Int)) none false st)
        [⟨64, .val (BitVec.ofInt 64 4)⟩] 0) s).map .ptr) := by
  have hv : gepAddrWild (mk_gep_flags true false false) 4096 [i64 4] = some 4100 := by
    decide +kernel
  obtain ⟨b, hb, -⟩ := eval_gep_of_gepAddrWild hv
  have hl : ∃ why, Equiv.Ops.runMG o (LLVM2Lean.IR.gep { inbounds := true } (.int 8)
      (.noprov (BitVec.ofInt 64 4096) none false st) [⟨64, .val (BitVec.ofInt 64 4)⟩] 0) s =
      .error (.unsupported why) := by
    simp [LLVM2Lean.IR.gep, LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms, LLVM2Lean.IR.gepWalk]
    exact ⟨_, rfl⟩
  obtain ⟨why, hl⟩ := hl
  rw [hb, show Equiv.Corr.gepTr (mk_gep_flags true false false) = { inbounds := true } from rfl, hl]
  intro h; cases h

/-- **Mutation** (provenance): an allocation id on Vellvm's side is never related to LLVM2Lean's
`noprov` result, whatever the address and stamp. -/
theorem wild_gep4_aid_not_rel (ι : Equiv.Bridge.PtrMap) (b : Z) (aid : N) (x : BitVec 64)
    (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    ¬ Equiv.Bridge.PtrRel ι (b, some [aid]) (.noprov x r sole st) := by
  intro h; cases h

/-- **Mutation** (offset): Vellvm's base `(4096, none)` is not related to LLVM2Lean's result
`.noprov (ofInt 4100) …`; the relation reads the address, so the offset is load-bearing. -/
theorem wild_gep4_shift_not_rel (ι : Equiv.Bridge.PtrMap) (r : Option LLVM2Lean.IR.Ptr)
    (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    ¬ Equiv.Bridge.PtrRel ι (Z.ofInt 4096, none) (.noprov (BitVec.ofInt 64 4100) r sole st) := by
  intro h; cases h

/-! ## Control: `gep nuw i8 …, i64 -1` (`gs_nuw_wrap.ll`) -/

/-- **Control** (Vellvm): `gep nuw` by `-1` off `(4096, none)` is poison. -/
theorem wild_gep_nuw_wrap_vellvm :
    Equiv.Whole.F6NoInbExamples.gepPoisonProv (mk_gep_flags false false true) 4096 none [i64 (-1)] =
      true := by
  decide +kernel

/-- **Control** (LLVM2Lean): the same gep off `.noprov (ofInt 4096) r sole st` is poison. -/
theorem wild_gep_nuw_wrap_llvm2lean [Who] (o : Orc) (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem)
    (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr (mk_gep_flags false false true)) (.int 8)
      (.noprov (BitVec.ofInt 64 4096) r sole st) [⟨64, .val (BitVec.ofInt 64 (-1))⟩] 0) s =
      .ok .poison := by
  simp [Equiv.Corr.gepTr, LLVM2Lean.IR.gep, LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms,
    LLVM2Lean.IR.gepWalk, LLVM2Lean.IR.gepNoOverflow, LLVM2Lean.IR.partialSums,
    LLVM2Lean.IR.inU64, LLVM2Lean.IR.inI64]
  rfl

end Equiv.Whole.GepSimWildF6Examples
