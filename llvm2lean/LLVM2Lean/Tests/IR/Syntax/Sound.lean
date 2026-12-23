import LLVM2Lean.IR.Syntax.Sound
import LLVM2Lean.IR.Memory.Space
import LLVM2Lean.Tests.IR.Syntax.Wf

/-!
# Tests for `LLVM2Lean.IR.Syntax.Sound`: the static soundness theorems on the test modules

Each `example` instantiates a theorem on a module the checker accepts (`decide +kernel` runs the
checker in the kernel; it adds no axiom, unlike `native_decide`).
-/

namespace LLVM2Lean.Tests.IR.Syntax.Sound
open FVM
open LLVM2Lean.IR LLVM2Lean.Tests.IR.Syntax.Ast LLVM2Lean.Tests.IR.Syntax.Wf

theorem sumM_wf : sumM.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)
theorem guardedM_wf : guardedM.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)
theorem memM_wf : memM.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)
theorem gpuM_wf : gpuM.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)

/-! ## Address spaces -/

/-- **The x86-64 collapse**, instantiated on `memM` (an `alloca`, a `getelementptr`, a `store`, a
`load`): every access and the `getelementptr` go through space 0, so each access is the core one
(`Mem.x86_loadVia`), and the module has no `addrspacecast`. -/
example : (∀ i ∈ memM.insts, ∀ sp, i.accSpace? = some sp → sp.via = 0) ∧
    (∀ i ∈ memM.insts, ∀ fl t base idxs as, i = .gep fl t base idxs as → as = 0) ∧
    memM.casts = [] :=
  ⟨fun _ hi => (Module.x86_access memM_wf rfl hi).1, fun _ hi => (Module.x86_access memM_wf rfl hi).2,
   Module.x86_cast memM_wf rfl⟩

/-- The load of `memM` (`load i32, ptr %2`) is the core load, on any memory. -/
example (mem : Mem) (p : PPtr) :
    ∀ sp, (Inst.load (.int 32) (.loc 2) 4 false { range := some [(0, 100)] }).accSpace? = some sp →
      sp.noalias = [] → mem.loadVia sp (.int 32) p 4 = mem.load (.int 32) p 4 := by
  intro sp hsp hn
  have hi : Inst.load (.int 32) (.loc 2) 4 false { range := some [(0, 100)] } ∈ memM.insts := by
    simp [Module.insts, memM, memF]
  have hv := (Module.x86_access memM_wf rfl hi).1 sp hsp
  exact Mem.x86_loadVia (by rw [hv]; rfl) hn mem _ _ _

/-- No instruction of `memM` is an `addrspacecast`. -/
example (i : Inst) (hi : i ∈ memM.insts) (fl : CastFlags) (src dst : Ty) (a : Opd) :
    i ≠ .cast .addrspacecast fl src dst a := Module.x86_noCastInst memM_wf rfl hi fl src dst a

/-- On `gpuM` (nvptx64) every space it writes is the target's, and its constant global of the
read-only space 4 is constant. -/
example : ∀ s ∈ gpuM.spaces, Target.nvptx.supports s = true := Module.spaces_supported gpuM_wf
example : (gpuGlobals[1]'(by decide)).isConst = true :=
  Module.readOnly_isConst gpuM_wf (by simp [gpuM]) (by decide)

/-! ## GPU constructs -/

theorem kernelM_wf : kernelM.wf = .ok () := (Module.check_iff _).mp (by decide +kernel)

/-- **No GPU construct on x86-64**, instantiated on `guardedM` (calls, an `invoke`, definitions):
no kernel, no global of another kind, no convergent call or GPU intrinsic call, no convergent
function. -/
example : guardedM.kernels = [] ∧ (∀ g ∈ guardedM.globals.toList, g.kind = .plain) ∧
    (∀ c ∈ guardedM.calls, c.attrs.convergent = false ∧ ∀ g, c.callee ≠ .intrinsic (.gpu g)) ∧
    (∀ fn ∈ guardedM.funcs.toList, fn.attrs.convergent = false) ∧
    ∀ d ∈ guardedM.decls.toList, d.attrs.convergent = false :=
  Module.x86_noGpu guardedM_wf rfl

/-- On `kernelM` (nvptx64), the facts of `Module.gpuOk`: its kernel is the definition of
convention `ptx_kernel`, every call's convergence is allowed, and since it has GPU constructs its
target is nvptx64. -/
example : kernelM.kernels.map (·.fn) = [1] ∧ (∀ c ∈ kernelM.calls, c.convergentOk = true) ∧
    kernelM.target = .nvptx := by
  have h := Module.gpuOk_facts (Module.wf_gpuOk kernelM_wf)
  exact ⟨by rw [h.kernels]; decide, h.convergentOk, h.target (by decide)⟩

/-- The loop body reads `i` (level 1) with type `i32`. -/
example : Opd.HasTy sumM (Block.ctx (sumF.blocks[2]'(by decide)) (sumF.inCtx 2) 0) (.loc 1) (.int 32) :=
  inst_opds_typed (f := 0) (l := 2) (j := 0) (i := .bin .add { nsw := true } 32 (.loc 1) (lit 32 1))
    sumM_wf rfl (Array.getElem?_eq_getElem _) rfl (.loc 1, .int 32) (by simp [Inst.opdTys])

/-- The back edge `bb2 → bb1` builds an environment of `bb1`'s context from any typed `bb2`
scope and well-typed phi values. -/
example (ρ : Env) (ev : Opd → Option Val) (hρ : Env.Typed (sumF.endCtx 2) ρ)
    (hev : OpdEval sumM ρ ev) :
    ∃ t, sumF.blocks[1]? = some t ∧ ∃ vs, [Opd.loc 4, .loc 5].mapM ev = some vs ∧
      Env.Typed (t.ctx (sumF.inCtx 1) 0) (Env.jump ρ t.inherit ([] ++ vs)) := by
  have he : (⟨sumF.endCtx 2, [], false, ⟨1, [.loc 4, .loc 5]⟩⟩ : Edge) ∈
      (sumF.blocks[2]'(by decide)).term.edges (sumF.endCtx 2) := by
    simp [sumF, Term.edges]
  obtain ⟨t, ht, h⟩ := jump_eval_typed sumM_wf (f := 0) rfl (Array.getElem?_eq_getElem _) he
  exact ⟨t, ht, h ρ ev [] hρ hev rfl⟩

/-- The unwind edge of the `invoke` passes the payload to the landing pad's first parameter. -/
example (ρ : Env) (ev : Opd → Option Val) (x : Val) (hρ : Env.Typed (guardedF.endCtx 0) ρ)
    (hev : OpdEval guardedM ρ ev) (hx : x.hasTy Ty.lpad = true) :
    ∃ t, guardedF.blocks[2]? = some t ∧ ∃ vs, ([] : List Opd).mapM ev = some vs ∧
      Env.Typed (t.ctx (guardedF.inCtx 2) 0) (Env.jump ρ t.inherit ([x] ++ vs)) := by
  have he : (⟨guardedF.endCtx 0, [Ty.lpad], true, ⟨2, []⟩⟩ : Edge) ∈
      (guardedF.blocks[0]'(by decide)).term.edges (guardedF.endCtx 0) := by
    simp [guardedF, Term.edges]
  obtain ⟨t, ht, h⟩ := jump_eval_typed guardedM_wf (f := 0) rfl (Array.getElem?_eq_getElem _) he
  exact ⟨t, ht, h ρ ev [x] hρ hev (by simp [Val.haveTys, hx])⟩

/-- The entry block of `sum` takes one `i32`. -/
example : ∃ b, sumF.blocks[0]? = some b ∧ b.inherit = 0 ∧ b.landing = none ∧
    ∀ args : List Val, Val.haveTys args [.int 32] = true →
      Env.Typed (b.ctx (sumF.inCtx 0) 0) args.toArray :=
  entry_typed sumM_wf (f := 0) rfl

/-! ## Environment normal forms (`IR.Syntax.Env`) -/

example (n i acc : Val) (c : Val) (i' a' : Val) :
    Env.jump #[n, i, acc, c, i', a'] 1 [i', a'] = #[n, i', a'] := by
  simp [Env.jump]

example (ρ : Env) (v : Val) : (ρ.push v)[ρ.size]? = some v := by simp

example (ρ σ : Env) (vs : List Val) : Env.jump (ρ ++ σ) ρ.size vs = ρ ++ vs.toArray := by simp

end LLVM2Lean.Tests.IR.Syntax.Sound
