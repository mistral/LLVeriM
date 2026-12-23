import LLVM2Lean.Tests.CaseStudies.Ported.F1.CheckedMul
import LLVM2Lean.IR.Own.Concrete

/-!
# Concrete-state tests of `checked_mul`'s contract over an `initializes` out-parameter

`checked_mul`'s call-level native contract (`checked_mul_local`) applies at a concrete state
(`Applies`): its precondition holds there, nothing framed, with an invariant memory. The body
contract `cm_body_local` has no `Applies` test of its own: its invariant holds at the concrete
entry (below), and its owned destination is the call contract's. The state is one writable
global block of two `int`s, aligned to 4 (`globalsMem`), no activation, so every caller check
passes (`StG.CallerPasses.of_untaggedFree`). The destination is owned whatever it holds, with its
write guards, from the whole-state precondition the originals state (`IntArrU`,
`own_ownOutG_of_intArrU`). The entry gives the body's invariant (`OutInv`) at the concrete call.
The `mkpt` tests are in `LLVM2Lean/Tests/IR/Own/Initializes.lean` (user proofs do not import test modules).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace CaseStudies.OwnTests.Initializes

/-- One writable global block of two `int`s, aligned to 4. -/
def outMem : Mem := globalsMem [.ints 32 [0, 0] 4]

/-- Its start. -/
def d : Ptr := gptr 0

/-- The caller's state: the block, no activation. -/
def s₁ : St := { mem := outMem }

section
variable {w : Who}

theorem ids : s₁.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

/-- The block is a writable array of two `int`s, whatever it holds (`IntArrU`, the originals'
precondition). -/
theorem outU : IntArrU outMem 32 4 4 d 2 :=
  IntArrU.of_intArrW (xs := [0, 0]) (by decide +kernel)

/-- The destination of one `int`, owned with its write guard. -/
theorem own_out1 : own (ownOutG outMem 32 d 4 1 fun l => outMem.contents[l]?) outMem :=
  own_ownOutG_of_intArrU (outU.mono (by decide)) (by decide)

/-- `checked_mul_local`'s precondition at `s₁`. -/
theorem checked_mul_local_applies :
    Applies (CaseStudies.Ported.F1.CheckedMul.checked_mul_local (w := w)
      CaseStudies.Ported.F1.CheckedMul.cmMod 0 CaseStudies.Ported.F1.CheckedMul.cmMod.get_f0
      6 7 d [] outMem (fun l => outMem.contents[l]?) s₁) s₁ :=
  fun _ _ => ⟨globalsMem_wf _ _, own_mono (fun _ h =>
    ⟨⟨rfl, List.not_mem_nil, .of_untaggedFree rfl ids rfl true, .refl _⟩, h⟩) own_out1⟩

/-- `checked_mul_spec`'s precondition (the original's, with `Mem.Wf`) at `s₁`. -/
example : s₁ = s₁ ∧ 0 ∉ s₁.active ∧ s₁.CallerPasses d true ∧ IntArrU s₁.mem 32 4 4 d 1 ∧
    s₁.mem.Wf :=
  ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl ids rfl true, outU.mono (by decide),
    globalsMem_wf _ _⟩

/-- **The bodies' invariant holds at the concrete entries** (`OutInv`, nothing marked): `checked_mul`
entered from `s₁` with `d`. -/
example : CaseStudies.Ported.F1.CheckedMul.OI 0 s₁ (CaseStudies.Ported.F1.CheckedMul.cmArg d s₁) []
    (enterR {} 0 CaseStudies.Ported.F1.CheckedMul.cmMod.f0 {}
      (CaseStudies.Ported.F1.CheckedMul.args 6 7 d) s₁).2 :=
  CaseStudies.Ported.F1.CheckedMul.enter_inv 0 6 7 d s₁ (by decide)
    (.of_untaggedFree rfl ids rfl true) (by root_simp [show d.blk ≠ 0 by decide])


/-- **The exit writes nothing once the marks cover the range**, and poisons what they do not
(`ParamShadow.finalize`, the semantics' own definition, evaluated byte by byte on the block): a
shadow of `[0, 8)` with `[0, 4)` marked keeps bytes 0 to 3, the last marked one included, and makes
bytes 4 to 7 poison, the first unmarked one included; with `[0, 8)` marked it keeps all eight. -/
example : ∀ o < 4, (({ idx := 0, blk := 1, inits := [(0, 8)], marked := [(0, 4)] } :
    ParamShadow).finalize outMem).byteAt 1 o = outMem.byteAt 1 o := by decide +kernel

example : ∀ o < 4, (({ idx := 0, blk := 1, inits := [(0, 8)], marked := [(0, 4)] } :
    ParamShadow).finalize outMem).byteAt 1 (4 + o) = Byte.poison := by decide +kernel

example : ∀ o < 8, (({ idx := 0, blk := 1, inits := [(0, 8)], marked := [(0, 8)] } :
    ParamShadow).finalize outMem).byteAt 1 o = outMem.byteAt 1 o := by decide +kernel

end

end CaseStudies.OwnTests.Initializes
