import Equiv.Sim.CallF3
import Equiv.Sim.InstrF3AllocaExamples
import Equiv.Corr.FragmentF3Examples
import Equiv.Corr.Literal

/-!
# `call_sim3`: an instance with a pointer argument

The program is `D-0021.ll` with `align 4` and the `tail` marker dropped
(`FragmentF3Examples.d0021n`, in F3 by `inF3D_d0021n`): `@main` passes its `alloca`'d `%a` to `@g`,
`%r = call i32 @g(ptr %a)`. LLVM2Lean's module `M` is the same text (`ll_text%`).

* `call_sim3_d0021n`: every premise of `call_sim3` is discharged at the call: `InstRel` and
  `Inst.wf` by the kernel; `EnvRel`/`LocalsLive` with `%a` holding allocation 3 (address 16),
  mapped to block 5 at base 16, a live stack block in the top frame (`AllocaExamples.mTop`,
  `KeepExamples.μ3`); `callOkD3` with `ha = false`; `argOk3`, `M`'s attributes, `M.decls.size = 0`
  and no intrinsic names. The conclusion is used: the callee is LLVM2Lean's function `0` (`@g`),
  Vellvm's argument is `%a`'s pointer, and LLVM2Lean's argument is the pointer `⟨5, 0⟩` into
  block 5, related to it by `ValRel μ3.ι`, with `PtrShape` (block 5 has a record).
* Mutations (rule 6, with `FragmentF3Examples`): the same call with `tail`, in a caller that has an
  `alloca`, is not `callOkD3` at `ha = true` (`not_callOkD3_tail`), the D-0021 clause; and a
  pointer to an allocation `μ3` does not map fails `LocalsLive`
  (`AllocaExamples.not_localsLive_unmapped`).
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open LLVM2Lean.IR (Module Func FnId Inst Who St Val Env Ctx)
open Equiv.Bridge (MemMap PtrMap TyRel ValRel)
open Equiv.Sim.InstrF3 Equiv.Sim.InstrF3.KeepExamples Equiv.Sim.InstrF3.AllocaExamples
open Equiv.Corr.FragmentF3Examples

set_option autoImplicit false

namespace Equiv.Sim.CallF3.Examples
attribute [local instance] IPZ IPZTheory

/-- LLVM2Lean's module of `d0021n`'s text. -/
def M : Module := ll_text% "define i32 @g(ptr %p) noinline {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a, align 4
  %r = call i32 @g(ptr %a)
  ret i32 %r
}"

/-- `@main`'s block. -/
def vb : Equiv.Corr.VBlock := (d0021n.m_definitions.getD 1 default).df_instrs.blks.getD 0 default
/-- `%r = call i32 @g(ptr %a)`. -/
def vc := vb.blk_code.getD 2 default
def mi : Inst := M.funcs[1]!.blocks[0]!.insts[2]!
def xa : raw_id := .Name (string.ofString "a")
/-- The scope before the call: `%a`, then the `store`. -/
def sc : Equiv.Corr.Scope := [some xa, none]
def Γ : Ctx := #[.ptr 0, .void]
/-- `%a` is allocation 3 at address 16 (`KeepExamples.p3`). -/
def l : local_env := Maps.add xa p3 Maps.empty
/-- LLVM2Lean's `%a`: block 5, offset 0. -/
def wa : Val := .ptr (.val { blk := 5, off := 0 })
def ρ : Env := #[wa, .unit]
def s₀ : St := { mem := mTop }

theorem hI : Equiv.Corr.InstRel M sc vc.1.1 vc.1.2 vc.2 mi := Equiv.Corr.inst?_sound (by decide +kernel)
theorem hF : Equiv.Corr.callOkD3 (Equiv.Corr.defNamesD d0021n) false vc.1.1 vc.1.2 = true := by
  decide +kernel
theorem hw : LLVM2Lean.IR.Inst.wf M Γ mi = .ok () := by decide +kernel

theorem hE : Equiv.Sim.Instr.EnvRel μ3.ι sc Γ l ρ := by
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp only [sc, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    refine ⟨_, _, _, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl, rfl, _, TyRel.ptr, ?_⟩
    exact ValRel.ptr _ _ (Equiv.Bridge.PtrRel.alloc 16 3 5 16 (by simp [μ3]))
  | 1, hx => simp [sc] at hx
  | n+2, hx => simp [sc] at hx

theorem hL : LocalsLive μ3 mTop none l ρ := by
  refine ⟨?_, fun w hw => ?_⟩
  rotate_left
  · simp only [ρ, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl <;> rfl
  intro x v hx _ p hp
  left
  rw [l, Equiv.Sim.RMLaw.lookup_add] at hx
  split at hx
  · cases hx
    cases hp
    exact ⟨16, 3, 5, 16, k5, rfl, by simp [μ3], rfl, rfl, rfl, rfl,
      ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩, fun _ => rfl⟩
  · exact absurd hx (by simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find,
      Vellvm.Syntax.RawIdMaps.RM.empty])

theorem hMb : M.funcs.all (fun fn => fn.paramAttrs.all (· == {}) && fn.retAttrs == {}) = true := by
  decide +kernel

theorem hM : ∀ (g : FnId) (fn : Func), M.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn h
  have := Array.all_eq_true.mp hMb g (Array.getElem?_eq_some_iff.mp h).1
  rw [(Array.getElem?_eq_some_iff.mp h).2] at this
  simpa using this

/-- **`call_sim3` on `@main`'s call `@g(ptr %a)`**: the callee is `@g` (function `0`), and the
pointer argument is related across the call: Vellvm passes `%a`'s pointer `p3` (allocation 3),
LLVM2Lean passes `⟨5, 0⟩`, with `ValRel μ3.ι` and a block record for block 5. -/
theorem call_sim3_d0021n [Who] (o : FVM.Orc) :
    ∃ (g : FnId) (dvs : List dvalue) (ws : List Val),
      g = 0 ∧ dvs = [p3] ∧ ws.length = 1 ∧
      ∀ w, ws[0]? = some w → ValRel μ3.ι (.DTYPE_Base .DTYPE_Pointer) p3 w ∧
        PtrShape s₀ (.DTYPE_Base .DTYPE_Pointer) w := by
  obtain ⟨s, g, fn, dvs, ws, post, -, -, hce, -, -, -, -, -, hdvs, hdl, hwl, -, -, -, hrel,
      -⟩ :=
    call_sim3 (o := o) (s₀ := s₀) (ex := none) hE hL (by decide +kernel) hI hF (by decide +kernel)
      (fun _ _ y hy => by cases hy) hw hM (by decide +kernel) (by decide +kernel)
  have h0 : g = 0 := by
    have : (LLVM2Lean.IR.Callee.defined g) = .defined 0 := hce.symm.trans (by decide +kernel)
    cases this; rfl
  have hd : dvs = [p3] := by
    have : some dvs = some [p3] := by
      rw [← hdvs]
      show List.mapM _ [_] = _
      simp only [List.mapM_cons, List.mapM_nil]
      have hm : atomVal3 l (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local xa)) = some p3 := by
        show Maps.lookup xa l = some p3
        rw [l, Equiv.Sim.RMLaw.lookup_add_eq]
      rw [show (Name (string.String (Ascii true false false false false true true false) EmptyString)) = xa
        by decide +kernel, hm]
      rfl
    exact Option.some.inj this
  have hl1 : ws.length = 1 := hwl.trans (by decide +kernel)
  refine ⟨g, dvs, ws, h0, hd, hl1, fun w hw0 => ?_⟩
  subst hd
  have := hrel 0 _ _ p3 w rfl rfl rfl hw0
  exact ⟨this.2.1, this.2.2.2.2.2⟩

/-- Mutation: with `tail` kept, the caller `@main` has an `alloca`, so the call is not `callOkD3`
at `ha = true` (D-0021) and `call_sim3` does not apply. -/
theorem not_callOkD3_tail :
    let vt := ((d0021a.m_definitions.getD 1 default).df_instrs.blks.getD 0 default).blk_code.getD 2 default
    Equiv.Corr.callOkD3 (Equiv.Corr.defNamesD d0021a) true vt.1.1 vt.1.2 = false := by
  decide +kernel

end Equiv.Sim.CallF3.Examples
