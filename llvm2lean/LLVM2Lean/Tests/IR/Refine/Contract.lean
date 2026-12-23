import LLVM2Lean.Tests.IR.Refine.FmulAdd
import LLVM2Lean.IR.Spec.Float.Contract

/-!
# (e) `contract`: what LLVM forms refines the contracted source

`fmul contract` then `fadd contract` carries the contraction `fma(%a, %b, %c)` (`c012`): the sum
is `either` the fused result or its own (`IR.fbinCVal`). Both compilations LLVM may choose
refine it, at every configuration (both read modes, both NaN orders):

* the fused one, `llvm.fma` (`refines_contract_step_fma`; DAGCombiner's `fadd (fmul x, y), z -> fma`):
  the source answers the product's choice arbitrarily (its value is dead once fused,
  `refines_pick_left`), then "fused" (`refines_either_left`), or, under `FpReads.several` when the
  fused and own results agree, it has no choice and is the target;
* the separately rounded one, `fmul` then `fadd` without the flag (`refines_contract_step_unfused`):
  the same product, then "own" (`refines_either_right`).

On the elaborated IR (`contractM`): the front end records `c012` on the sum (`contractM_sum`); the
sum's step in `@f`'s environment is refined by `llvm.fma` of the arguments (`fmaContraction`) and
by the sum without the flag (`unfusedContraction`), whatever the product; and **the call of `@f`**
is refined by the call of `@f` computing `llvm.fma` (`fmaCall`, against `FmulAdd.fmaM`) and by the
call of `@f` computing `fmul` then `fadd` without the flag (`unfusedCall`, against
`FmulAdd.mulAddM`), for every defined argument. The source's two steps are `contractStep`: its
product's choice is answered arbitrarily against `llvm.fma` (`refines_pick_left`), kept against
`fmul` (`refines_bind`); its results are `llvm.fma`'s and the separately rounded sums
(`retsIn_contractStep`, through `fbinCVal_retsIn`), which the continuation's checks leave as they
are (`bind_ret`, `bind_ret_call`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.HasTicks LLVM2Lean.Tests.IR.Logic LLVM2Lean.IR.Logic
open LLVM2Lean.Tests.IR.Refine.FmulAdd

namespace LLVM2Lean.Tests.IR.Refine.Contract
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- The contraction `fma(%0, %1, %2)` of `fadd contract (fmul contract %0, %1), %2`. -/
def c012 : Contraction := { a := { o := .loc 0 }, b := { o := .loc 1 }, c := { o := .loc 2 } }

/-- **The source may answer a choice among candidates arbitrarily**: a `pick` followed by `k` is
refined by what `k` refines on the first candidate. -/
theorem refines_pick_left {w : Nat} {β γ : Type} {Rv : β → γ → Prop} (fp : FpCfg)
    (cs : List (BitVec w)) {k : PVal w → M β} {t : M γ} (hk : Reloc (k (decCand cs 0)))
    (h : RefinedBy Outcome.IsUB Rv IntEqv (k (decCand cs 0)) t) :
    RefinedBy Outcome.IsUB Rv IntEqv (IR.pick fp cs >>= k) t := by
  unfold IR.pick
  split
  · rw [decode_eq_map, bind_map_left]
    exact refines_choose_left 0 hk h
  · rw [pure_bind]; exact h

/-- One contraction: no choice among them. -/
theorem pickAlt_single {w : Nat} (l : List (BitVec w)) : (IR.pickAlt [l] : M _) = pure l := rfl

section Steps
variable (fp : FpCfg) {f : FTy} (hf : f.arith = true) {ρ : Env} {x y z : BitVec f.width}
  (h0 : ρ[0]? = some (.int f.width (.val x))) (h1 : ρ[1]? = some (.int f.width (.val y)))
  (h2 : ρ[2]? = some (.int f.width (.val z)))
include h0 h1 h2

/-- The contraction reads its operands from `ρ`: `llvm.fma`'s candidates. -/
theorem cands_c012 (own : List (BitVec f.width)) :
    (c012.cands fp.nan f ρ own : M (List (BitVec f.width))) = pure (fmaCands fp.nan f x y z) := by
  simp only [Contraction.cands, FmaOpd.read, Contraction.holds, c012, Opd.eval_loc h0,
    Opd.eval_loc h1, Opd.eval_loc h2, Val.asInt_int, pure_bind, Option.map_some]
  rw [← contrCands_none]; rfl

include hf

/-- **The contracted sum** on a product `p` and the addend `z`: `either` `llvm.fma`'s candidates
or its own, with no choice under `FpReads.several` when they agree. -/
theorem contract_step_eq (p : PVal f.width) :
    fbinCVal fp .fadd {} f [c012] ρ (.int f.width p) (.int f.width (.val z)) =
      if (fp.reads == .several &&
          [fmaCands fp.nan f x y z].all (· == ownCands fp.nan .fadd {} f p (.val z))) = true then
        (do return Val.int f.width (← IR.pick fp (ownCands fp.nan .fadd {} f p (.val z))) : M Val)
      else FVM.either .int
        (do return Val.int f.width (← IR.pick fp (fmaCands fp.nan f x y z)))
        (do return Val.int f.width (← IR.pick fp (ownCands fp.nan .fadd {} f p (.val z)))) := by
  rw [fbinCVal_cons_eq fp hf, List.mapM_cons, List.mapM_nil, cands_c012 fp h0 h1 h2]
  simp only [pure_bind, bind_pure_comp, map_pure, pickAlt_single]

theorem reloc_contract_step (p : PVal f.width) :
    Reloc (fbinCVal fp .fadd {} f [c012] ρ (.int f.width p) (.int f.width (.val z))) := by
  rw [contract_step_eq fp hf h0 h1 h2]
  split
  · exact reloc_pick_ret _ _ _
  · exact reloc_either _ (reloc_pick_ret _ _ _) (reloc_pick_ret _ _ _)

/-- **The fused compilation refines the contracted sum**: on any product. -/
theorem refines_contract_step_fma (p : PVal f.width) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (fbinCVal fp .fadd {} f [c012] ρ (.int f.width p) (.int f.width (.val z)))
      (fmaVal fp (.fp f) (.int f.width (.val x)) (.int f.width (.val y)) (.int f.width (.val z))) := by
  rw [contract_step_eq fp hf h0 h1 h2, fmaVal_eq' fp hf]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at h
    simp only [fusedP]
    rw [show ownCands fp.nan .fadd {} f p (.val z) = fmaCands fp.nan f x y z from h.2.symm]
    exact refines_refl (fun _ => rfl) (reloc_pick_ret _ _ _)
  · exact refines_either_left (reloc_pick_ret _ _ _)

/-- **The separately rounded compilation refines the contracted sum**: on any product. -/
theorem refines_contract_step_unfused (p : PVal f.width) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (fbinCVal fp .fadd {} f [c012] ρ (.int f.width p) (.int f.width (.val z)))
      (fbinVal fp .fadd {} f (.int f.width p) (.int f.width (.val z))) := by
  have ht : fbinVal fp .fadd {} f (.int f.width p) (.int f.width (.val z)) =
      (do return Val.int f.width (← IR.pick fp (ownCands fp.nan .fadd {} f p (.val z))) : M Val) := by
    rw [fbinVal_eq fp hf]; cases p <;> rfl
  rw [contract_step_eq fp hf h0 h1 h2, ht]
  split
  · exact refines_refl (fun _ => rfl) (reloc_pick_ret _ _ _)
  · exact refines_either_right (reloc_pick_ret _ _ _)

end Steps

/-! ## On the elaborated IR -/

ll_def contractM "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define double @f(double noundef %a, double noundef %b, double noundef %c) {
  %m = fmul contract double %a, %b
  %r = fadd contract double %m, %c
  ret double %r
}"

/-- The sum of `contractM` as the front end gives it: `fadd` of `%m` (level 3) and `%c` (level 2),
with the one contraction `fma(%a, %b, %c)`. -/
theorem contractM_sum :
    (contractM.funcs[0]!).blocks[0]!.insts[1]! = .fbin .fadd {} .double (.loc 3) (.loc 2) [c012] :=
  rfl

/-- The environment of the sum: the three arguments, then the product. -/
def envM (a b c : BitVec 64) (p : PVal 64) : Env :=
  #[.int 64 (.val a), .int 64 (.val b), .int 64 (.val c), .int 64 p]

/-- **The elaborated sum is refined by `llvm.fma` of the arguments**, whatever the product's value
(`refines_contract_step_fma` on `contractM`). -/
theorem fmaContraction (fp : FpCfg) (a b c : BitVec 64) (p : PVal 64) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Inst.exec (envM a b c p) ((contractM.funcs[0]!).blocks[0]!.insts[1]!) [] fp)
      (fmaVal fp (.fp .double) (.int 64 (.val a)) (.int 64 (.val b)) (.int 64 (.val c))) := by
  rw [contractM_sum]
  simp only [Inst.exec, envM, Opd.eval, List.getElem?_toArray,
    List.getElem?_cons_succ, List.getElem?_cons_zero, pure_bind]
  exact refines_contract_step_fma fp (f := .double) rfl rfl rfl rfl p

/-- **The elaborated sum is refined by the separately rounded sum** (`fadd` without the flag) of
the same product. -/
theorem unfusedContraction (fp : FpCfg) (a b c : BitVec 64) (p : PVal 64) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Inst.exec (envM a b c p) ((contractM.funcs[0]!).blocks[0]!.insts[1]!) [] fp)
      (Inst.exec (envM a b c p) (.fbin .fadd {} .double (.loc 3) (.loc 2)) [] fp) := by
  rw [contractM_sum]
  simp only [Inst.exec, envM, fbinCVal_nil, Opd.eval, List.getElem?_toArray,
    List.getElem?_cons_succ, List.getElem?_cons_zero, pure_bind]
  exact refines_contract_step_unfused fp (f := .double) rfl rfl rfl rfl p


/-! ## The call of `@f` -/

/-- A computation whose run is `.ret` composed with one whose runs are: its results. -/
theorem RetsIn.bind' {α β : Type} {x : M α} {k : α → M β} {R : List α} {S : List β}
    (hx : RetsIn x R) (hk : ∀ r ∈ R, RetsIn (k r) S) : RetsIn (x >>= k) S := by
  intro o s
  obtain ⟨r, hr, t, h⟩ := hx o s
  obtain ⟨r', hr', t', h'⟩ := hk r hr o (s.setTicks t)
  refine ⟨r', hr', t', ?_⟩
  rw [SemM.run_bind, h, T.ret_bind, T.prepend_nil]
  dsimp only
  rw [h']; rfl

/-- The source's two steps: the product, then the contracted sum in `@f`'s environment. -/
def contractStep (fp : FpCfg) (a b c : BitVec 64) : M Val := do
  let m ← fbinVal fp .fmul {} .double (.int 64 (.val a)) (.int 64 (.val b))
  fbinCVal fp .fadd {} .double [c012]
    { toList := [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c), m] } m (.int 64 (.val c))

theorem contractStep_eq (fp : FpCfg) (a b c : BitVec 64) :
    contractStep fp a b c = (IR.pick fp (FBinOp.fmul.bits fp.nan .double a b).cands >>= fun p =>
      fbinCVal fp .fadd {} .double [c012]
        { toList := [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c), .int 64 p] }
        (.int 64 p) (.int 64 (.val c))) := by
  have hm : fbinVal fp .fmul {} .double (.int 64 (.val a)) (.int 64 (.val b)) =
      (do return Val.int 64 (← IR.pick fp (FBinOp.fmul.bits fp.nan .double a b).cands) : M Val) :=
    fbinVal_none_val fp (f := .double) rfl .fmul a b
  unfold contractStep
  rw [hm]
  simp only [bind_assoc, pure_bind]

theorem reloc_contractStep (fp : FpCfg) (a b c : BitVec 64) : Reloc (contractStep fp a b c) := by
  rw [contractStep_eq]
  exact reloc_bind (FmulAdd.reloc_pick _ _) fun p =>
    reloc_contract_step fp (f := .double) rfl rfl rfl rfl p

/-- **The source's steps are refined by `llvm.fma`**: the product's choice answered arbitrarily. -/
theorem refines_contractStep_fma (fp : FpCfg) (a b c : BitVec 64) :
    RefinedBy Outcome.IsUB Eq IntEqv (contractStep fp a b c)
      (fmaVal fp (.fp .double) (.int 64 (.val a)) (.int 64 (.val b)) (.int 64 (.val c))) := by
  rw [contractStep_eq]
  exact refines_pick_left fp _ (reloc_contract_step fp (f := .double) rfl rfl rfl rfl _)
    (refines_contract_step_fma fp (f := .double) rfl rfl rfl rfl _)

/-- The source's steps return `llvm.fma`'s or a separately rounded result. -/
theorem retsIn_contractStep (fp : FpCfg) (a b c : BitVec 64) :
    RetsIn (contractStep fp a b c)
      ((fmaCands fp.nan .double a b c ++ mulAddCands fp.nan .double a b c).map
        fun r => Val.int 64 (.val r)) := by
  rw [contractStep_eq]
  refine RetsIn.bind' (RetsIn.pick fp _) fun p hp => ?_
  simp only [FP.Res.cands_ne_nil, ↓reduceIte] at hp
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
  have hF : RetsIn ([c012].mapM (·.cands fp.nan .double
      { toList := [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c), .int 64 (.val p)] }
      (ownCands fp.nan .fadd {} .double (.val p) (.val c)))) [[fmaCands fp.nan .double a b c]] := by
    rw [List.mapM_cons, List.mapM_nil, cands_c012 fp (f := .double) rfl rfl rfl]
    intro o s
    exact ⟨_, List.mem_singleton_self _, s.ticks, rfl⟩
  refine (fbinCVal_retsIn fp (f := .double) rfl .fadd {} c012 [] _ (.val p) (.val c) _
    (List.cons_ne_nil _ _) hF).mono fun r hr => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  have hown : fbinCands fp.nan .fadd {} .double p c = (FBinOp.fadd.bits fp.nan .double p c).cands :=
    fbinCands_none fp.nan .fadd .double p c
  simp only [contractRes, ownCands, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, hown, fmaCands, FP.Res.cands_ne_nil, ↓reduceIte] at hq
  rcases hq with hq | hq
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    have hu : d ∈ mulAddCands fp.nan .double a b c := by
      simp only [mulAddCands, List.mem_eraseDups, List.mem_flatMap]; exact ⟨p, hp', hd⟩
    exact List.mem_map_of_mem (f := fun r => Val.int 64 (.val r)) (List.mem_append_right _ hu)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (f := fun r => Val.int 64 (.val r)) (List.mem_append_left _ hd)

theorem headers_contract : contractM.SameHeaders fmaM :=
  ⟨rfl, fun g hs _ => by
    have : g = 0 := by simp [contractM] at hs; omega
    subst this; rfl⟩

/-- **The call of `@f` computing `llvm.fma` refines the call of `@f` computing `fmul contract`
then `fadd contract`**, for every defined argument, at every configuration: LLVM's fused
compilation of the elaborated module is one of its behaviours. -/
theorem fmaCall (cfg : SemCfg) (a b c : BitVec 64) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Module.call cfg contractM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩)
      (Module.call cfg fmaM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩) := by
  rw [Module.call_fn_entry contractM.get_f0 rfl, runBM_unfold,
    Module.call_fn_entry fmaM.get_f0 rfl, runBM_unfold]
  refine_norm
  refine_norm_calls [Module.func?, LLVM2Lean.IR.Intrinsic.exec_fma_mk, getElem?_one, getElem?_two,
    getElem?_three]
  rw [show ∀ k : Val → M Ret, (fbinVal cfg.fp .fmul { } .double (.int 64 (.val a))
      (.int 64 (.val b)) >>= fun x => fbinCVal cfg.fp .fadd { } .double
        [{ a := { o := .loc 0 }, b := { o := .loc 1 }, c := { o := .loc 2 } }]
        { toList := [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c), x] } x
        (.int 64 (.val c)) >>= k) = contractStep cfg.fp a b c >>= k from
    fun k => by simp only [contractStep, bind_assoc, c012]]
  rw [headers_contract.enterActive_eq, bind_ret (retsIn_contractStep cfg.fp a b c),
    bind_ret_call (retsIn_fma cfg.fp a b c)]
  refine_common
  · exact reloc_contractStep cfg.fp _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_contractStep cfg.fp _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_contractStep cfg.fp _ _ _
  · exact reloc_retDouble _
  exact refines_bind (reloc_contractStep cfg.fp _ _ _) reloc_retDouble
    (refines_contractStep_fma cfg.fp a b c)
    fun _ _ h => h ▸ refines_refl (fun _ => rfl) (reloc_retDouble _)

/-- **The source's steps are refined by the separately rounded ones** (`fmul` then `fadd`): the
same product, then the instruction's own sum. -/
theorem refines_contractStep_unfused (fp : FpCfg) (a b c : BitVec 64) :
    RefinedBy Outcome.IsUB Eq IntEqv (contractStep fp a b c) (do
        let m ← fbinVal fp .fmul FFlags.none .double (.int 64 (.val a)) (.int 64 (.val b))
        fbinVal fp .fadd FFlags.none .double m (.int 64 (.val c))) := by
  have hm : fbinVal fp .fmul FFlags.none .double (.int 64 (.val a)) (.int 64 (.val b)) =
      (do return Val.int 64 (← IR.pick fp (FBinOp.fmul.bits fp.nan .double a b).cands) : M Val) :=
    fbinVal_none_val fp (f := .double) rfl .fmul a b
  rw [contractStep_eq, hm]
  simp only [bind_assoc, pure_bind]
  exact refines_bind (FmulAdd.reloc_pick _ _) (fun p => reloc_contract_step fp (f := .double) rfl rfl rfl rfl p)
    (refines_refl (fun _ => rfl) (FmulAdd.reloc_pick _ _))
    fun p _ h => h ▸ refines_contract_step_unfused fp (f := .double) rfl rfl rfl rfl p

theorem headers_contract_mulAdd : contractM.SameHeaders mulAddM :=
  ⟨rfl, fun g hs _ => by
    have : g = 0 := by simp [contractM] at hs; omega
    subst this; rfl⟩

/-- **The call of `@f` computing `fmul` then `fadd` without the flag refines the call of `@f`
computing `fmul contract` then `fadd contract`**, for every defined argument, at every
configuration: LLVM's unfused compilation is one of its behaviours. -/
theorem unfusedCall (cfg : SemCfg) (a b c : BitVec 64) :
    RefinedBy Outcome.IsUB Eq IntEqv
      (Module.call cfg contractM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩)
      (Module.call cfg mulAddM
        ⟨.fn 0, [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c)], [], {}⟩) := by
  rw [Module.call_fn_entry contractM.get_f0 rfl, runBM_unfold,
    Module.call_fn_entry mulAddM.get_f0 rfl, runBM_unfold]
  refine_norm
  rw [show ∀ k : Val → M Ret, (fbinVal cfg.fp .fmul { } .double (.int 64 (.val a))
      (.int 64 (.val b)) >>= fun x => fbinCVal cfg.fp .fadd { } .double
        [{ a := { o := .loc 0 }, b := { o := .loc 1 }, c := { o := .loc 2 } }]
        { toList := [.int 64 (.val a), .int 64 (.val b), .int 64 (.val c), x] } x
        (.int 64 (.val c)) >>= k) = contractStep cfg.fp a b c >>= k from
    fun k => by simp only [contractStep, bind_assoc, c012]]
  rw [show ∀ k : Val → M Ret, (fbinVal cfg.fp .fmul { } .double (.int 64 (.val a))
      (.int 64 (.val b)) >>= fun x => fbinVal cfg.fp .fadd { } .double x (.int 64 (.val c)) >>= k) =
      (do
        let m ← fbinVal cfg.fp .fmul FFlags.none .double (.int 64 (.val a)) (.int 64 (.val b))
        fbinVal cfg.fp .fadd FFlags.none .double m (.int 64 (.val c))) >>= k from
    fun k => by simp only [bind_assoc]]
  rw [headers_contract_mulAdd.enterActive_eq, bind_ret (retsIn_contractStep cfg.fp a b c),
    bind_ret (retsIn_mulAdd cfg.fp a b c)]
  refine_common
  · exact reloc_contractStep cfg.fp _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_contractStep cfg.fp _ _ _
  · exact reloc_retDouble _
  refine_common
  · exact reloc_contractStep cfg.fp _ _ _
  · exact reloc_retDouble _
  exact refines_bind (reloc_contractStep cfg.fp _ _ _) reloc_retDouble
    (refines_contractStep_unfused cfg.fp a b c)
    fun _ _ h => h ▸ refines_refl (fun _ => rfl) (reloc_retDouble _)

end LLVM2Lean.Tests.IR.Refine.Contract
