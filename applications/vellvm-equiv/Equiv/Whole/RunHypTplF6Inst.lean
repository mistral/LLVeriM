import Equiv.Whole.RunHypTplF6
import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.ReachDriverF6

/-!
# `sir_store_ok.ll` through the template

The template's first instance, on `sir_store_ok.ll`, whose
`RunHypF6` was proved by hand (`F6RunHypInstF4.runHypF6_sir_store_ok`):

* `soLayout`: `@main` is `soDf`, entry `soB0`, `bs = [soB0]`, call-free by `so_noCall`.
* `soI`: the table is `F6RunHypInst.InvM k` at index `k ≤ 6` of `soB0`.
* `reach_so_tpl`: every `Reach6` position satisfies `TInv soLayout soI`, by `reach6_tpl`. The steps
  are `F6RunHypInst.step0` … `step5`, the library obligation is vacuous (`tplLib_of_callFree`: no
  call), and the jump obligation is void (`soB0` ends in `ret`).
* `runHypF6_so_tpl`: `RunHypF6 sir_store_okP` again, now by `runHypF6_of_tpl`.
* `so_driver_reached`: the rule-6 instance. From `R_F6R … wild` at a
  reached position of `sir_store_ok.ll` and `WalkStep6 … wild`, `ReachDriverF6.reach_driver6` (with the
  template's `RunHypF6`) carries the pairing over the remaining code of `soB0` to the block's end, or
  LLVM2Lean's rest of the block is UB.
-/

namespace Equiv.Whole.RunHypTplF6Inst
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.F6RunHypInst
open Equiv.Whole.F6Mutations (soDf soB0 so_facts modF4_so keysBelow_va)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`sir_store_ok.ll`'s layout**: one block, `soB0`. -/
def soLayout : Layout sir_store_okP where
  df := soDf
  b0 := soB0
  bs := [soB0]
  defs := by rw [lower_sir_store_ok]; exact so_facts.1
  find0 := so_facts.2.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact .inl (so_noCall i hi).1

/-- **`sir_store_ok.ll`'s table**: `InvM k` at index `k ≤ 6` of `soB0`. -/
def soI (_ : block dtyp) (k : Nat) (x : VPos) : Prop := k ≤ 6 ∧ InvM k x

theorem so_entry : TplEntry soLayout soI := by
  intro F fv a s0 x0 he ha hP
  obtain ⟨hdf, -, hfind, hargs, -⟩ := so_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_sir_store_ok, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args soDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_so (by rw [lower_sir_store_ok]; decide +kernel) hP.1
  refine ⟨by omega, ?_, fun _ _ => rfl, fun h => absurd h (by omega)⟩
  exact keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

set_option maxRecDepth 10000 in
theorem so_instr : TplInstr soLayout soI := by
  intro F b k x i c s' log' hb hcs hc hd hI hr hla _
  have hb : b ∈ [soB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨hk, hm⟩ := hI
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, hL1, hL2, -⟩ := so_code
  have hk' : k + 1 ≤ 6 := by
    have hlen : soB0.blk_code.length = 6 := by rw [hblk]; rfl
    have : (soB0.blk_code.drop k).length ≠ 0 := by rw [hd]; simp
    rw [List.length_drop, hlen] at this
    omega
  refine ⟨hk', ?_⟩
  obtain ⟨fr, cs, s, log⟩ := x
  simp only at hcs hc hm hr hla
  subst hcs
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact step0 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact step1 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact step2 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact step3 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact step4 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hL1 hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact step5 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hL2 hm hr hla
  · omega

theorem so_jump : TplJump soLayout soI := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [soB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨-, -, -, -, -, -, -, -, -, iid, t, op, md, hret⟩ := so_code
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **Every reached position of `sir_store_ok.ll` satisfies the template invariant.** -/
theorem reach_so_tpl : ∀ F x, Reach6 sir_store_okP F x → TInv soLayout soI x :=
  reach6_tpl soLayout soI so_entry so_instr
    (tplLib_of_callFree soLayout (fun b hb i hi => by
      have hb : b ∈ [soB0] := hb
      rw [List.mem_singleton] at hb; subst hb; exact (so_noCall i hi).1) soI) so_jump

/-- **`RunHypF6` on `sir_store_ok.ll` through the template**: the reach part is `reach_so_tpl`; the
per-head facts are the existing clause lemmas. -/
theorem runHypF6_so_tpl : RunHypF6 sir_store_okP :=
  runHypF6_of_tpl soLayout soI reach_so_tpl
    (fun F x _ _ hx _ _ _ _ =>
      ⟨F6RunHypInstF4.not_bad_so F x hx, F6RunHypInstF4.not_badConstWrite_so F x hx,
        F6RunHypInstClauses.notBadPlace_so F x hx, (F6RunHypInstClauses.storeInRange_so F x hx).1,
        (F6RunHypInstClauses.storeInRange_so F x hx).2, F6RunHypInstClauses.noWildAccess_so F x hx,
        F6RunHypInstClauses.noUnnamedAddrObs_so F x hx, F6RunHypInstClauses.noDanglingObs_so F x hx,
        F6RunHypInstClauses.noPtrMix_so F x hx,
        F6RunHypInstClauses.noInboundsWild_so F x hx, F6RunHypInstF4.not_badBoundMalloc_so F x hx,
        F6RunHypInstF4.not_badPutsByte_so F x hx, F6RunHypInstF4.not_badIntrAccess_so F x hx,
        F6RunHypInstF4.not_badFree_so F x hx⟩)
    (fun F _ a s0 _ _ _ hP => F6RunHypInstClauses.notBadPlaceInit_so F s0 a hP)

/-! ## The reached instance through the driver -/

/-- At a template position, the rest of the code has no user call (an intrinsic call is not one). -/
theorem nUCalls_of_tinv {p : Equiv.Fragment.Prog} {L : Layout p} {I : block dtyp → Nat → VPos → Prop}
    {x : VPos} (hx : TInv L I x) : Equiv.Whole.RelF4.nUCalls x.top.code = 0 := by
  obtain ⟨-, -, b, hb, k, -, hcode, -⟩ := hx
  unfold Equiv.Whole.RelF4.nUCalls
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i hi
  have hi' : i ∈ b.blk_code := List.mem_of_mem_drop (by rw [← hcode]; exact hi)
  unfold Equiv.Whole.RelF4.isUCall
  rcases L.nouser b hb i hi' with hnc | hs
  · unfold isCall at hnc
    split <;> simp_all
  · obtain ⟨⟨iid, ins⟩, md⟩ := i
    cases ins <;> simp_all [GlueF4.libIntr?]
    intro h; rw [h] at hs; cases hs

section driver
open LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF6Step (R_F6R)
open Equiv.Whole.RelF6Lock (WalkStep6)

/-- **A reached pairing of `sir_store_ok.ll` carried to `soB0`'s end** (rule-6 instance for
`ReachDriverF6.reach_driver6`). At any reached position `x` paired by `R_F6R … wild`, the driver runs
the rest of `soB0` (no user call, by the template) with the template's `RunHypF6`: some `y` with
code `[]`, reached from `x`, is paired at `μ' ≥ μ`, and the template's table holds there at index 6,
i.e. `%v`'s load has run (`InvM 6`), unless LLVM2Lean's rest of the block is UB. -/
theorem so_driver_reached {wild : Bool} {ws : List Equiv.Corr.FnWit} {m : LLVM2Lean.IR.Module}
    {F : FTab} {genv : rmap dvalue} {o : Orc}
    (hW : WalkStep6 sir_store_okP ws m F genv o wild)
    {μ : Equiv.Bridge.MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (hR : R_F6R sir_store_okP ws m F genv o μ x cv cl wild) :
    (∃ μ' y, μ.Le μ' ∧ VSteps6 (lower sir_store_okP) F x y ∧ y.callers = [] ∧ y.top.code = [] ∧
      R_F6R sir_store_okP ws m F genv o μ' y cv cl wild ∧ InvM 6 y) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) := by
  have hx := reach_so_tpl F x hR.2
  rcases ReachDriverF6.reach_driver6 sir_store_okP ws m F genv o runHypF6_so_tpl hW hR x.top.code []
      (List.append_nil _).symm (nUCalls_of_tinv hx) with ⟨μ', y, hμ, hxy, hcy, hcode, hRy⟩ | hub
  · obtain ⟨hcs, -, b, hb, k, -, hck, hk, hm⟩ := reach_so_tpl F y hRy.2
    have hb : b ∈ [soB0] := hb
    rw [List.mem_singleton] at hb; subst hb
    have h6 : k = 6 := by
      have hlen : soB0.blk_code.length = 6 := by
        obtain ⟨_, _, _, _, _, _, hblk, -⟩ := so_code; rw [hblk]; rfl
      have : (soB0.blk_code.drop k).length = 0 := by rw [← hck, hcode]; rfl
      rw [List.length_drop, hlen] at this
      omega
    subst h6
    exact .inl ⟨μ', y, hμ, hxy, hcs, hcode, hRy, hm⟩
  · exact .inr hub

end driver

end Equiv.Whole.RunHypTplF6Inst
