import LLVM2Lean.Tests.IR.Own.Body.OneBlock
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.Frontend.LLDef

/-!
# A call with ABI attributes in body mode (`signext`)

`wrap x = id x` over `i16` with `signext` on the parameter, the result and the call site:
the callee's contract (`id_call`) used at the call site in body mode. The call site's argument check passes the value as it is (`signext` asks no ABI
action: `ParamAttrs.abiAction`, `triple_checkAbi_noAction`). `directOK`'s ABI rule (a call site
that omits the callee's `signext`, a `byval` naming another structure with the same body) is
checked on the literal modules by `rfl`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Body.AbiCalls

open OneBlock

ll_def sextMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define signext i16 @id(i16 signext %y) {
  ret i16 %y
}
define signext i16 @wrap(i16 signext %x) {
  %r = call signext i16 @id(i16 signext %x)
  ret i16 %r
}
define signext i16 @bad(i16 signext %x) {
  %r = call signext i16 @id(i16 %x)
  ret i16 %r
}"

/-- The caller's facts inside its call from `s₀`: an innermost frame owning no block, the
module's functions active (what the callee's contract asks). -/
abbrev WFr (s₀ s : St) : Prop := Fr s₀ s ∧ activeOK sextMod s

section
variable [Who]

/-- The caller's cut map: its entry only, the body's state over the callee's empty atom. -/
abbrev cutW (x : BitVec 16) (s₀ : St) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.int 16 (.val x)]) ∧ Body stL R [MProp.emp] (WFr s₀) s

/-- **The block of the caller `g` in body mode** (`wrap` or `bad`: the same code but for the call
site's attributes) at the frame `R`: `x` returned, the caller's state back. -/
abbrev WBg (g : FnId) (fn : Func) (x : BitVec 16) (s₀ : St) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [MProp.emp] (WFr s₀) s⦄
    fnBody {} sextMod (Module.call {} sextMod) g fn (0, #[.int 16 (.val x)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 16 (.val x)) ∧ St.Kept s₀ s) ∧ MProp.emp r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.int 16 (.val x)])⌝ ⊓ cutW x s₀ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

/-- **`wrap`'s block in body mode**: `wrap x = x`, the caller's state back. -/
abbrev WB (x : BitVec 16) (s₀ : St) (R : LProp) : Prop := WBg 1 sextMod.f1 x s₀ R

end

section
variable {w : Who}

theorem id_blk (y : BitVec 16) (s₀ : St) (call : CallTarget → M Ret) (R : LProp) :
    BB1 sextMod 0 sextMod.f0 s₀ #[.int 16 (.val y)] (.int 16 (.val y)) call R := by
  llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (Fr s₀) (fun _ h => h) DivPost.total)
    R []]
  rename_i hb
  exact hb.toPost rfl

/-- **`id` over owned memory, total correctness**: from a caller state whose active functions are
the module's, `id y = y`, the caller's state back. -/
theorem id_call (y : BitVec 16) (tys : List Ty) :
    CallSpec (Module.call {} sextMod ⟨.fn 0, [.int 16 (.val y)], tys, {}⟩)
      (fun s => activeOK sextMod s) (fun v => v = .ret (.int 16 (.val y)))
      St.Kept MProp.emp (fun _ => MProp.emp) DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 0) (fn := sextMod.f0) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK sextMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (body1 fun R => id_blk y s₁ _ R).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ fr_enter 0 {} s₁, he⟩

theorem WFr.kept {s₀ s s' : St} (h : WFr s₀ s) (hk : St.Kept s s') : WFr s₀ s' :=
  ⟨⟨h.1.1.kept hk, by obtain ⟨fr, frs, hf, hb⟩ := h.1.2; exact ⟨fr, frs, hk.frames ▸ hf, hb⟩⟩,
    fun g hg => h.2 g (hk.active ▸ hg)⟩

/-- `wrap`'s block: the `signext` call through `id`'s contract. -/
theorem wrap_blk (x : BitVec 16) (s₀ : St) (R : LProp) : WB x s₀ R := by
  -- The callee makes no claim about its result that its caller judges (`CalleeLate`).
  have hl0 : ∀ vs, CalleeLate.of sextMod vs false (.fn 0) = {} := fun _ => rfl
  llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := WFr s₀) (fun _ h => h.2)
      (fun _ _ h hk => h.kept hk) (fun s₀' => id_call (w := w) x _ s₀'))
      R [MProp.emp] [MProp.emp] [] [] rfl rfl _ (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_keptU s₀ (WFr s₀) (fun _ h => h.1) DivPost.total) R
      [MProp.emp]]
    using hl0
  rename_i hb
  exact hb.toPost1 rfl

/-- **`wrap`'s body inside the call from `s₀`**, in body mode: `wrap x = x`. -/
theorem wrap_body (x : BitVec 16) (s₀ : St) :
    LTriple stL (runBM (fnBody {} sextMod (Module.call {} sextMod) 1 sextMod.f1)
        (0, #[.int 16 (.val x)]))
      (fun _ s _ r => WFr s₀ s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret (.int 16 (.val x)) ∧ St.Kept s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutW x s₀) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩)
    fun R ⟨l, ρ'⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (wrap_blk x s₀ R).le_wp o s hi hb

/-- Entering `wrap` keeps the active functions the module's. -/
theorem activeOK_enter {s : St} (ha : activeOK sextMod s) :
    activeOK sextMod (enterSt {} 1 {} s) := fun g hg => by
  simp only [enterSt_active, List.mem_cons] at hg
  rcases hg with rfl | hg
  · decide
  · exact ha g hg

/-- **`wrap` over owned memory, total correctness**: `wrap x = x`, the caller's state back. -/
theorem wrap_call (x : BitVec 16) (tys : List Ty) :
    CallSpec (Module.call {} sextMod ⟨.fn 1, [.int 16 (.val x)], tys, {}⟩)
      (fun s => activeOK sextMod s) (fun v => v = .ret (.int 16 (.val x))) St.Kept MProp.emp
      (fun _ => MProp.emp) DivPost.total := fun s₀ =>
  ltripleL_call_of_body (cfg := {}) (f := 1) (fn := sextMod.f1) rfl rfl
    (A := fun s => s = s₀ ∧ activeOK sextMod s)
    (fun _ hs => ⟨NorecOK.of_module rfl hs.2, .cons (Or.inl rfl) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, ha⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (wrap_body x s₁).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨fr_enter 1 {} s₁, activeOK_enter ha⟩, he⟩

/-- `wrap_call`'s precondition holds at the empty memory with nothing active. -/
example (tys : List Ty) :
    Applies (wrap_call (w := w) 3#16 tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

set_option linter.unusedVariables false in
/-- **`bad`'s call omits the callee's `signext`**: with exactly `wrap_blk`'s specifications and
closer, at `wrap_blk`'s postcondition (`WBg`), the walk stops at `bad`'s `beginCall`: its one
specification, `Spec.beginCall_defined`, is skipped because its `directOK` side condition (the ABI
rule) is false. `wrap_blk` is the positive control: the same walk on `wrap`, whose call site
carries the `signext`, succeeds. (The variables are read only inside the failing walk.) -/
example (x : BitVec 16) (s₀ : St) (R : LProp) : True := by
  fail_if_success
    have : WBg 2 sextMod.f2 x s₀ R := by
      llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := WFr s₀) (fun _ h => h.2)
          (fun _ _ h hk => h.kept hk) (fun s₀' => id_call (w := w) x _ s₀'))
          R [MProp.emp] [MProp.emp] [] [] rfl rfl _ (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
        LTriple.bodySpec0 (body_popFrame_keptU s₀ (WFr s₀) (fun _ h => h.1) DivPost.total) R
          [MProp.emp]]
      rename_i hb
      exact hb.toPost1 rfl
  trivial

/-- `id_call`'s precondition holds at the empty memory with nothing active. -/
example (tys : List Ty) :
    Applies (id_call (w := w) 3#16 tys { mem := Mem.empty }) { mem := Mem.empty } :=
  fun _ _ => ⟨Mem.Wf.empty, own_mono (fun _ h => ⟨⟨rfl, fun _ hg => by simp at hg⟩, h⟩)
    (own_emp _)⟩

/-- `wrap_body`'s precondition holds at the state entering `wrap(3)` from the empty memory. -/
example :
    Applies (wrap_body (w := w) 3#16 { mem := Mem.empty }) (enterSt {} 1 {} { mem := Mem.empty }) :=
  fun _ _ => ⟨Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial),
    own_mono (fun _ h => ⟨⟨fr_enter .., activeOK_enter fun _ hg => by simp at hg⟩, h⟩)
      (own_emp _)⟩

/-! ## The whole-state statements, read back -/

/-- The state facts of the whole-state statements: a caller's frame, the module's functions
active. -/
def Ok (s : St) : Prop := s.mem.frames ≠ [] ∧ activeOK sextMod s

/-- **`id`'s contract, total** (whole-state, total, with `Mem.Wf`): `id y = y`, the state
facts kept. -/
theorem id_total (y : BitVec 16) (tys : List Ty) :
    ⦃fun _ s _ => Ok s ∧ s.mem.Wf⦄ Module.call {} sextMod ⟨.fn 0, [.int 16 (.val y)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val y)) ∧ Ok s; ET⦄ :=
  triple_of_ltripleL_at (Φ := fun _ s _ => Ok s ∧ s.mem.Wf) (id_call y tys)
    fun _ s _ ⟨hok, hw⟩ => ⟨s, ⟨hw, ⟨rfl, hok.2⟩, own_emp _⟩, fun _ _ _ _ ⟨hv, hk⟩ =>
      ⟨hv, hk.frames ▸ hok.1, fun g hg => hok.2 g (hk.active ▸ hg)⟩⟩

/-- **`id`'s contract** (whole-state, partial, with `Mem.Wf`). -/
theorem id_spec (y : BitVec 16) (tys : List Ty) :
    ⦃fun _ s _ => Ok s ∧ s.mem.Wf⦄ Module.call {} sextMod ⟨.fn 0, [.int 16 (.val y)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 16 (.val y)) ∧ Ok s; EF⦄ :=
  triple_partial_of_total (id_total y tys)

end

/-! ## The ABI rule alone

`directOK`, the static side condition of the call specification `Spec.beginCall_defined` that the
body walk takes at a direct call, includes the call's ABI rule (`IR.abiMismatch` against the
callee's attributes), decided by `rfl` on the literal module: true for matching `signext` and
`byval(%struct.S) align 4` attributes (structural `Ty` equality and the type's identity,
`AbiAttrs.typeId`), false for a call site that omits `signext` or names another structure with the
same body. -/

/-- `directOK` of the call that begins function `f`'s entry block (`false` if there is none). -/
def directOKAt (m : Module) (f : FnId) : Bool :=
  match ((m.funcs[f]?.bind (·.blocks[0]?)).bind (·.insts[0]?) : Option Inst) with
  | some (.call ⟨.defined g, fty, args, _, ra, _, _, _⟩) => directOK m g fty args ra
  | _ => false

-- `@wrap`'s call: matching `signext` on the argument and the result.
example : directOKAt sextMod 1 = true := rfl
-- `@bad`'s call omits the callee's `signext` on its argument: the ABI conjunct fails.
example : directOKAt sextMod 2 = false := rfl

ll_def byvalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
%struct.S = type { i32, i32 }
%struct.T = type { i32, i32 }
define i32 @g(ptr byval(%struct.S) align 4 %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @same(ptr %a) {
  %r = call i32 @g(ptr byval(%struct.S) align 4 %a)
  ret i32 %r
}
define i32 @named(ptr %a) {
  %r = call i32 @g(ptr byval(%struct.T) align 4 %a)
  ret i32 %r
}"

-- `byval(%struct.S) align 4` on both sides.
example : directOKAt byvalMod 1 = true := rfl
-- `%struct.T` has `%struct.S`'s body: another type (LangRef c46feed:649-650), of one allocation
-- size, which is all a `byval` type is used for (`:1373-1374`; docs: attributes and operand
-- bundles, "byval copies").
example : directOKAt byvalMod 2 = true := rfl

end LLVM2Lean.Tests.IR.Own.Body.AbiCalls
