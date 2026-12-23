import Equiv.Whole.StartLinkRoomUChain
import Equiv.Whole.ArgvStrChainCover

/-!
# coverage of the `ChainF4` cases (`ChainCover4`)

`chainCover4 : ChainCover4` is the coverage premise of `chainF4_of_cases`
(StartLinkRoomUChain.lean). Every machine step `machineT {} m oU y = .ret l' (.inl y')` from a
configuration `y` with `ChainF4 … oU y` is in one of the cases 2 (plain or intrinsic) to 6. The
proof is `ArgvStrEq.chainCases_cover` (ArgvStrChainCover.lean) with case 2 split into
`ChainCase2Plain` and `ChainCase2Intr`. By machine state `y.1`:
* `.call c st`: `c.code = .fn g` is case 4, `.decl d` case 6; `.block` is UB at `init`
  (`ArgvStrEq.machineT_call_block_not_inl`).
* `.exec (.fn fr) st`: no head is case 3; a non-call head is case 2 plain; an `.intrinsic` call is
  case 2 intrinsic; a `.defined`/`.external` call is case 4; an `.indirect` call is refuted from
  `ChainF4` (`chainF4_head_not_indirect`): `FrameF4At`'s `MidF4R` gives `MidBlockF4At`, whose
  `CodeRel` relates the head, and `CalleeRel` has no `.indirect` case
  (`ArgvStrEq.instRel_not_indirect`).
* `.exec (.env e) st` is case 6.
* `.ret r (.fn fr :: st)` is case 5, `.ret r (.env e :: st)` case 6; `.ret r []` ends the run
  (`ArgvStrEq.machineT_ret_nil_not_inl`).

No premise: the theorem is `ChainCover4` itself. The setting, `ReachL` and `LibOk` are unused.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Corr (FnWit)
open Equiv.Whole.ArgvStrEq (headInst machineT_ret_nil_not_inl machineT_call_block_not_inl
  instRel_not_indirect)

/-- **At a `ChainF4` function frame, the head is not an `.indirect` call** (F6's
`chainF6_head_not_indirect` over F4): `FrameF4At`'s `MidF4R` gives `MidBlockF4At`, which relates the
rest of the block (`b.insts = isp ++ isr`, `isp.length = fr.pc`) by `CodeRel`, so the head `isr[0]`
is `InstRel`-related. -/
theorem chainF4_head_not_indirect {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Equiv.Whole.RunHypF3.FTab} {genv : Vellvm.Syntax.RawIdMaps.rmap
      Vellvm.Semantics.DynamicValues.dvalue} {o : Orc}
    {fr : FnFrame} {st : List CallFrame} {s : St} {c : Call} {q : Opd}
    (hC : ChainF4 p ws m F genv o (.exec (.fn fr) st, s))
    (hhd : headInst m fr = some (.call c)) (hq : c.callee = .indirect q) : False := by
  obtain ⟨μ, x, lk, -, ⟨cv, cl, isp, -, hfn, hlen, -, d, w, b, isr, hH, -, -, -, hM, -⟩, -⟩ := hC
  obtain ⟨vb, sc0, pre, rest, stv, hb, -, -, -, -, hins, hCR, -⟩ := hM
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c) := by
    simpa [headInst, hf, hb] using hhd
  rw [hins, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
  cases hCR with
  | nil => simp at hi
  | cons hI _ _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact instRel_not_indirect hI hq

/-- **Coverage of the `ChainF4` cases** (`ChainCover4`): every step that continues from a
related configuration is in one of the cases 2 plain, 2 intrinsic, 3, 4, 5 or 6. -/
theorem chainCover4 : ChainCover4 := by
  intro p ws m lm file f args o F genv _hS oU _hL y y' l' _hR hC hst
  obtain ⟨y1, s⟩ := y
  match y1, hC, hst with
  | .call c st, _, hst =>
    match hcc : c.code with
    | .fn g => exact .inr (.inr (.inr (.inl (.inr ⟨c, st, g, rfl, hcc⟩))))
    | .decl d => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨c, st, d, rfl, hcc⟩)))))
    | .block g lb => exact absurd hst (machineT_call_block_not_inl hcc)
  | .exec (.fn fr) st, hC, _ =>
    match hh : headInst m fr with
    | none => exact .inr (.inr (.inl ⟨fr, st, rfl, hh⟩))
    | some i =>
      by_cases hk : ∃ c, i = .call c
      · obtain ⟨c, rfl⟩ := hk
        match hq : c.callee with
        | .intrinsic ii => exact .inr (.inl ⟨fr, st, c, ii, rfl, hh, hq⟩)
        | .defined g =>
          exact .inr (.inr (.inr (.inl (.inl ⟨fr, st, c, rfl, hh, .inl ⟨g, hq⟩⟩))))
        | .external d =>
          exact .inr (.inr (.inr (.inl (.inl ⟨fr, st, c, rfl, hh, .inr ⟨d, hq⟩⟩))))
        | .indirect q => exact (chainF4_head_not_indirect hC hh hq).elim
      · exact .inl ⟨fr, st, i, rfl, hh, fun c hc => absurd ⟨c, hc⟩ hk⟩
  | .exec (.env e) st, _, _ =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e, st, rfl⟩))))))
  | .ret r (.fn fr :: st), _, _ => exact .inr (.inr (.inr (.inr (.inl ⟨r, fr, st, rfl⟩))))
  | .ret r (.env e :: st), _, _ =>
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, e, st, rfl⟩))))))
  | .ret r [], _, hst => exact absurd hst machineT_ret_nil_not_inl

end Equiv.Whole.StartLinkRoomUChain
