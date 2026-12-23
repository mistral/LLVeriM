import Equiv.Whole.CallUbLawExamples
import Equiv.Whole.RelF4

/-!
# `PutsStrNoZero` on real programs: instance and mutation

`RelF4.PutsStrNoZero μ s st dv0 w0` is the third case of `call_step4_puts`'s `hstr3`: `puts`'
argument is the block pointer of `aid`'s object, and its bytes `xs`, none of them zero, load as `i8`s
on both sides up to the object's end, which is the same on both sides. This file shows the
definition is satisfiable on a real program and fails when the object holds a zero.

* **Instance** (`putsStrNoZero_unterm`): `putsunterm.ll` (`@s = global [3 x i8] c"abc"`, `@main`
  calls `puts(@s)`). Vellvm's own run reaches the `Reach4` position `x0` with head `puts(@s)`
  (`CallUbLawExamples.unterm_setup`). Take LLVM2Lean's `initModule` end state at the zero oracle,
  with `main`'s frame pushed, and the map `μ'` relating it to `x0`'s memory (`MemInv`). Then
  `PutsStrNoZero μ' s x0.st (@s) (block 1, offset 0)` holds with `xs = "abc"`, and the object's end
  is 3 on both sides. Vellvm's loads come from `unterm_setup`. LLVM2Lean's facts (`loadU` of each
  byte, `meta?`, `check`, `accessFree`) are evaluated by the kernel (`chkU_run`).
* **Mutation** (`not_putsStrNoZero_global`): `putsglobal.ll` (`@s = global [3 x i8] c"hi\00"`) at
  the same LLVM2Lean state. For every `μ`, Vellvm state and Vellvm pointer `(addr, some [aid])`
  whose LLVM2Lean counterpart is block 1 (`@s`) at offset 0, `PutsStrNoZero` fails. `@s`'s block
  has size 3, so `xs` would have 3 bytes, and LLVM2Lean loads byte 2 as `0`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Implementations.Memory
  Vellvm.Semantics.Interfaces.Memory Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Whole.PutsStrNoZeroExamples
open Equiv.Whole.CallUbLawExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- LLVM2Lean's `i8` load of byte `i` of block 1 (a global's block) in `m`, if it is an `i8`. -/
def ld8 (m : Mem) (i : Nat) : Option (BitVec 8) :=
  match m.loadU (.int 8) (.val ((⟨1, 0, []⟩ : Ptr).add i)) 1 with
  | .ok (.int 8 (.val v)) => some v
  | _ => none

theorem ld8_eq {m : Mem} {i : Nat} {v : BitVec 8} (h : ld8 m i = some v) :
    m.loadU (.int 8) (.val ((⟨1, 0, []⟩ : Ptr).add i)) 1 = .ok (.int 8 (.val v)) := by
  unfold ld8 at h
  split at h
  · rename_i v' hv; cases h; exact hv
  · cases h

/-- Block 1 of `s` with main's frame pushed: size 3, alive, visible, read-checked at offset 0, its
bytes `b0 b1 b2`, and an untagged read through its base passes `s`'s activations. -/
def chk (b0 b1 b2 : BitVec 8) (s : St) : Bool :=
  match s.mem.pushFrame.meta? 1 with
  | some k =>
    k.size == 3 && k.live == .alive && !k.hidden &&
    (match s.mem.pushFrame.check ⟨1, 0, []⟩ 1 1 .read with | .ok k' => k' == k | _ => false) &&
    ld8 s.mem.pushFrame 0 == some b0 && ld8 s.mem.pushFrame 1 == some b1 &&
    ld8 s.mem.pushFrame 2 == some b2 &&
    (s.setMem s.mem.pushFrame).accessFree
  | none => false

theorem chk_sound {b0 b1 b2 : BitVec 8} {s : St} (h : chk b0 b1 b2 s = true) :
    ∃ k, s.mem.pushFrame.meta? 1 = some k ∧ k.size = 3 ∧ k.live = .alive ∧ k.hidden = false ∧
      s.mem.pushFrame.check ⟨1, 0, []⟩ 1 1 .read = .ok k ∧
      ld8 s.mem.pushFrame 0 = some b0 ∧ ld8 s.mem.pushFrame 1 = some b1 ∧
      ld8 s.mem.pushFrame 2 = some b2 ∧ (s.setMem s.mem.pushFrame).accessFree = true := by
  unfold chk at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨k, hk, h1, h2, h3, ?_, h5, h6, h7, h8⟩
    revert h4
    split
    · rename_i k' hk'; intro e; simp only [beq_iff_eq] at e; subst e; exact hk'
    · intro e; cases e
  · cases h

set_option maxRecDepth 100000 in
/-- `putsunterm.ll`'s `@s` in LLVM2Lean at `initModule`'s end (zero oracle): `a b c` (kernel
evaluation). -/
theorem chkU_run : (match (letI : Who := Who.main; (IR.initModule untermM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init with
      | .ret [] (.ok (), s) => chk 97#8 98#8 99#8 s | _ => false) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `putsglobal.ll`'s `@s` in LLVM2Lean at `initModule`'s end (zero oracle): `h i \0` (kernel
evaluation). -/
theorem chkG_run : (match (letI : Who := Who.main; (IR.initModule PutsF4Examples.globalM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init with
      | .ret [] (.ok (), s) => chk 104#8 105#8 0#8 s | _ => false) = true := by decide +kernel

theorem blockPtr_self (b : LLVM2Lean.IR.BlockId) (addr : Z) : Equiv.Ops.blockPtr b addr addr = ⟨b, 0, []⟩ := by
  simp [Equiv.Ops.blockPtr]

theorem ofBV_abc : [97#8, 98#8, 99#8].map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) =
    [PutsF4Examples.cbv 97, PutsF4Examples.cbv 98, PutsF4Examples.cbv 99] := by decide +kernel

/-- **Instance of `PutsStrNoZero`** (module docstring): at `putsunterm.ll`'s `puts(@s)` head, `@s`'s
pointer and its block-1 counterpart satisfy `PutsStrNoZero` with `xs = "abc"`, where LLVM2Lean's
state `s` is `initModule`'s end state at the zero oracle with `main`'s frame pushed, and `μ'`
relates its memory to `x0`'s (`MemInv`). -/
theorem putsStrNoZero_unterm : ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (x0 : RunHypF3.VPos)
    (addr : Z) (aid : N) (μ : Equiv.Bridge.MemMap) (sL : St),
    GlueF4.Reach4 untermP F x0 ∧
    Maps.lookup PutsF4Examples.sId (globals x0.st) =
      some (Equiv.Ops.vptr (addr, some [aid])) ∧
    (letI : Who := Who.main; (IR.initModule untermM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init = .ret [] (.ok (), sL) ∧
    Equiv.Ops.MemInv μ x0.st.1 sL.mem.pushFrame ∧
    RelF4.PutsStrNoZero μ (sL.setMem sL.mem.pushFrame) x0.st (Equiv.Ops.vptr (addr, some [aid]))
      (.ptr (.val (Equiv.Ops.blockPtr 1 addr addr))) := by
  obtain ⟨F, x0, -, -, addr, aid, μ, sL, hR, -, -, -, -, hsl, hloads, hsz, hι, hinv, hrun⟩ :=
    unterm_setup
  have hc := chkU_run
  rw [hrun] at hc
  obtain ⟨k, hk, hks, hlive, hhid, hck, h0, h1, h2, hps⟩ := chk_sound hc
  refine ⟨F, x0, addr, aid, μ, sL, hR, hsl, hrun, hinv, addr, aid, 1, addr, [97#8, 98#8, 99#8],
    k.addr + 0, k, rfl, rfl, hι, by decide, by rw [ofBV_abc]; exact hloads,
    by rw [hsz]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [blockPtr_self]
    show sL.mem.pushFrame.loadU _ _ _ = _
    match i, hi with
    | 0, _ => exact ld8_eq h0
    | 1, _ => exact ld8_eq h1
    | 2, _ => exact ld8_eq h2
  · rw [blockPtr_self]; exact Mem.addrOf_eq hk
  · exact hk
  · show sL.mem.pushFrame.hiddenAt 1 = false
    simp [Mem.hiddenAt, hk, hhid]
  · rw [blockPtr_self]; exact hck
  · rw [hlive]; decide
  · rw [blockPtr_self, hks]; rfl
  · exact hps

/-- **Mutation** (module docstring): with `putsglobal.ll`'s `@s = c"hi\00"`, no `μ`, Vellvm state
and pointer to `@s` satisfy `PutsStrNoZero` at LLVM2Lean's `initModule` end state (zero oracle,
`main`'s frame pushed), with `@s`'s block-1 pointer at offset 0: the object's end forces 3 bytes,
and byte 2 is `0`. -/
theorem not_putsStrNoZero_global : ∃ sL : St,
    (letI : Who := Who.main; (IR.initModule PutsF4Examples.globalM : M Unit)).run
      Equiv.Ops.MemInvInitF4Examples.o0 St.init = .ret [] (.ok (), sL) ∧
    ∀ (μ : Equiv.Bridge.MemMap) (st : FusedS) (addr : Z)
      (aid : N),
      ¬ RelF4.PutsStrNoZero μ (sL.setMem sL.mem.pushFrame) st (Equiv.Ops.vptr (addr, some [aid]))
        (.ptr (.val (Equiv.Ops.blockPtr 1 addr addr))) := by
  have hc := chkG_run
  split at hc
  · rename_i sL hrun
    refine ⟨sL, hrun, fun μ st addr aid h => ?_⟩
    obtain ⟨k, hk, hks, -, -, -, -, -, h2, -⟩ := chk_sound hc
    obtain ⟨addr', aid', bk, base, xs, aa, kk, -, hw, -, hnz, -, -, hld, -, hkk, -, -, -, hoff, -⟩ := h
    have hP : Equiv.Ops.blockPtr bk addr' base = ⟨1, 0, []⟩ := by
      rw [← blockPtr_self 1 addr]
      simp only [Val.ptr.injEq, PPtr.val.injEq] at hw
      exact hw.symm
    have hb : bk = 1 := congrArg Ptr.blk hP
    subst hb
    change sL.mem.pushFrame.meta? 1 = some kk at hkk
    rw [hk] at hkk; cases hkk
    rw [hP, hks] at hoff
    have hlen : xs.length = 3 := by simpa using hoff
    have hl2 := hld 2 (by omega)
    rw [hP] at hl2
    change sL.mem.pushFrame.loadU _ _ _ = _ at hl2
    rw [ld8_eq h2] at hl2
    simp only [Except.ok.injEq, Val.int.injEq, PVal.val.injEq, true_and, heq_eq_eq] at hl2
    have hm : xs.getD 2 0#8 ∈ xs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact hnz _ hm hl2.symm
  · cases hc

end Equiv.Whole.PutsStrNoZeroExamples
