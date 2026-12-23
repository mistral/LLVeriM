import Equiv.Whole.LibOkExactF4Stmt
import Equiv.Whole.CallSimRunF4

/-!
# `NoEndF4'Stmt`: the alt-7-free divergence lemma

`GlueF4.noEndF4_step` / `G3.noEndF4_div'` / `noEndF4_div` (`GlueF4.lean:2428`, `:2874`, `:2929`),
for a relation stepping by `StepF4'` (`LibOkExactF4Stmt.lean:335`) instead of `StepF4`, and
without `hLo : ∀ cl, ¬ ExcusedL4 o cl`:

* `G3.noEndF4'_step`: `noEndF4_step`'s case split over `StepF4'`'s four alternatives. `StepF4'` has
  no alternative 7 (`ExcusedL4`), the only use of `hLo` (`GlueF4.lean:2514`), so that case is gone.
  In the call case (alternative 4) `StepF3G'`'s `call_sim` takes one more premise, the callee's real
  return `(Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 = .ret lc (.ok (.ret w), s2)`. It is the
  `hcall` that `noEndF4_step` already derives from the callee's `EndsF4 … (.ret …)` (`EndsF4.sem`,
  `callL_eqR`, `restL_entryL4`), now computed before `call_sim` is applied.
* `G3.noEndF4'_div'`: `noEndF4_div'` with `noEndF4'_step` in place of `noEndF4_step`
  (the orbit, `restL_eq_div`, `ObsV_div_of_chain`, `sameLimit_Lim` read only `OutL` and
  `OutToP`, which do not mention the step relation).
* `GlueF4.noEndF4'_div : NoEndF4'Stmt`, an input of
  `LibOkExactF4Stmt.assemblyF4'` (`hNE`).

Rule 6 (section `Rule 6`): `noEndF4_div_of_noEndF4'_div` gives back `GlueF4.noEndF4_div` from
`noEndF4'_div` (a `StepF4` relation off alternative 7 steps by `StepF4'`, `CallSimRunF4.stepF4'_of_stepF4`),
so the statement is not vacuous; for `not_hLo_libOk'`, at D-0047's `LibOk'` oracle
`orcEnv1`, `noEndF4_div`'s `hLo` is false (`LibOkExactF4Stmt.excusedL4_libOk'`), so the old lemma
cannot serve `assemblyF4'`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.GlueF3 (RunHypF3 memAfter mainPos0 mainPosArgc ArgcFileOk StepF3G StepF3G' PadG)

namespace Equiv.Whole.GlueF4
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Equiv.Whole.RunHypF3 (FTab VInstrT VFrm VCaller LogE VPos VStep VSteps RunsTo EvalTo SegAt
  VMainEntry ptrOf)

namespace G3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Whole.GlueF1 (SegV SegL blockL jumpV entryV entryL thenL tv tv_eq rK rK_jump rK_call
  rK_resume restL restL_blockL callee_enter)
open Equiv.Whole.GlueF3 (callL_eqR ArgsOKrP StepF3G)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Lean.Order

/-- **A pair that never ends steps** to another that never ends, over `StepF4'` (`noEndF4_step`,
`GlueF4.lean:2428`, without alternative 7 and its premise): Vellvm's tree crosses at least one node
writing `w`, LLVM2Lean's segment steps (`OutL`) writing events whose output is `w`. The call case
feeds `call_sim`'s real-return premise with `hcall`, the callee's run read off its `EndsF4`. -/
theorem noEndF4'_step {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4' F m o q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4 q F m o R P μ x cv cl) :
    ∃ (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL) (l : List Event) (w : Out),
      NoEndF4 q F m o R P μ' x' cv' cl' ∧ OutL m o cl l cl' ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F cv K) w (tv F cv' K') := by
  obtain ⟨hRc, hPx0, hne⟩ := h
  rcases hR μ x cv cl hRc with
    ((⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI⟩ |
    ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
      hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
    hex) | hex4 | hlib | ⟨msg, msg', s', hVu, hLu⟩)
  · exact absurd ⟨_, EndsF4.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI⟩
      hne
  · exact absurd ⟨_, EndsF4.ub (fun r hr h1 h2 _ => hV r hr h1 h2) hL⟩ hne
  · have hne' : ¬ ∃ res, EndsF4 q F m o μ' x' (jumpV cv tgt b st') (jumpL4 m o cl j' s' n) res :=
      fun ⟨res, he⟩ => hne ⟨res, EndsF4.jump hb hV hL hle hxx hxc hxl he⟩
    refine ⟨_, _, _, _, [], {}, ⟨hRt, hPs hPx0 hxx, hne'⟩, .inl ⟨j', s', n, hL, rfl, rfl⟩, rfl,
      fun K => ⟨K, ?_⟩⟩
    rw [tv_eq]
    refine OutToP.pre (hV (rK F K) rfl _) ?_
    rw [rK_jump F K cv tgt b st' hb]
    exact .tau (.refl _)
  · have hPx1 : P x1 := hPs hPx0 hxx1
    by_cases hE : ∃ res, EndsF4 q F m o μ1 x1 (entryV dfg b0 dt' args st1) (entryL4 m o g fng vs s1 n0) res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ub msg msg' s2 wc =>
        exact absurd ⟨_, EndsF4.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
      | ret v w st2 s2 μ' y wc =>
        obtain ⟨hVc, ⟨⟨fm, hfm⟩, hls⟩, hgl, ⟨lc, hLc, hEc⟩, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hx1y,
          hyc, hyt, hrt, hLE, hLM, hSL, hAI⟩ := hE.sem
        have hcall : (haveI : Who := Who.main; Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1 =
            .ret lc (.ok (.ret w), s2) := by
          show Equiv.Whole.GlueF1.callL m o g vs tys s1 = _
          rw [callL_eqR m o n0 hg hok hrn hA hnr, ← restL_entryL4]; exact hLc
        obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
          hres μ' v w st2 fm s2 y hle' hval hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
            hLE hLM hSL hAI.1 hAI.2 ⟨lc, hcall⟩
        have hne' : ¬ ∃ res, EndsF4 q F m o μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
          fun ⟨res, he⟩ => hne ⟨_, EndsF4.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
            hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
        refine ⟨_, _, _, _, lc, wc, ⟨hR', hPs hPx1 (hx1y.trans (VSteps4.single hyx2)), hne'⟩,
          .inr (.inr ⟨fun X => (X ⟨.fn g, vs, tys, {}⟩).run o s1, kL, w, s2, n', hL,
            fun X hX => SemM.run_le (hX _) o s1, hcall, hn', rfl⟩), hEc, fun K => ⟨K, ?_⟩⟩
        refine OutToP.of_tau ?_
        rw [tv_eq]
        refine OutTo.pre (hV (rK F K) rfl _) ?_
        rw [rK_call]
        refine .tau (OutTo.pre (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)
          (OutTo.post (hVc _) ?_))
        refine (Run_retK (VRunner (mcfg_ctx F) _) dfg dt' args st1 st2 v fm hra hfa hfm hls _).trans
          (.of_eq ?_)
        exact rK_resume F K cv kV (.inr v) _
    · refine ⟨_, _, _, _, [], {}, ⟨hent, hPx1, hE⟩,
        .inr (.inl ⟨g, fng, vs, tys, s1, n0, kL, hg, hok, hrn, hA, hnr, hL, rfl, rfl⟩), rfl,
        fun K => ?_⟩
      have h1 := hV (rK F K) rfl (fun x => ITree.bind (Equiv.Whole.GlueF1.ocfgK cv.bmap cv.va cv.cur x)
        Equiv.Whole.GlueF1.cfgK)
      rw [rK_call, ← tv_eq] at h1
      exact ⟨_, OutToP.pre h1 (.tau (OutTo.of_TauTo
        (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _)))⟩
  · exact absurd (excusedVG_excusedV4 hex) (hPx cv hPx0)
  · exact absurd hex4 (hPx cv hPx0)
  · obtain ⟨dt', cc, fv, args, kV, st1, st2, ld, bs, v, d, dc, vs, tys, site, w, s1, s2, kL, hV, hfv,
      hld, hdc, hbi, hL, hcall, μ', x', hle, hxx, hxc, hxl, n, hn, hR'⟩ := hlib
    have hne' : ¬ ∃ res, EndsF4 q F m o μ' x' { cv with seg := kV (.inr v), st := st2 }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n } res :=
      fun ⟨res, he⟩ => hne ⟨_, EndsF4.lib hV hL hcall hle hxx hxc hxl he⟩
    refine ⟨_, _, _, _, _, _, ⟨hR', hPs hPx0 hxx, hne'⟩,
      .inr (.inr ⟨fun _ => _, kL, w, s2, n, hL, fun _ _ => PartialOrder.rel_refl, hcall, hn, rfl⟩),
      events_out1 _, fun K => ⟨K, ?_⟩⟩
    obtain ⟨h1, k', h2, h3⟩ := hV (rK F K) rfl (libCallLaw_rK F K) _
    rw [tv_eq]
    have := OutToP.pre (h1.trans h2) (.out (w := {}) (OutTo.pre h3 (.refl _)))
    rw [Out.append_empty'] at this
    rw [tv_eq]; exact this
  · exact absurd ⟨_, EndsF4.ub hVu hLu⟩ hne



/-- **G3 over `StepF4'`** (`noEndF4_div'`, `GlueF4.lean:2874`, without its oracle premise): a pair
that never ends diverges on both sides, with the same output limit. -/
theorem noEndF4'_div' {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4' F m o q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4 q F m o R P μ x cv cl) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) := by
  let β : Type _ := {t : MemMap × VPos × SegV × SegL // NoEndF4 q F m o R P t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hst : ∀ a : β, ∃ (a' : β) (l : List Event) (w : Out),
      OutL m o a.1.2.2.2 l a'.1.2.2.2 ∧ L.events l = (w, none) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
        OutToP (tv F a.1.2.2.1 K) w (tv F a'.1.2.2.1 K') := fun a => by
    obtain ⟨μ', x', cv', cl', l, w, hN, hO, he, hV⟩ := noEndF4'_step hR hPs hPx a.2
    exact ⟨⟨(μ', x', cv', cl'), hN⟩, l, w, hO, he, hV⟩
  let nx : β → β := fun a => Classical.choose (hst a)
  let l : β → List Event := fun a => Classical.choose (Classical.choose_spec (hst a))
  let W : β → Out := fun a => Classical.choose (Classical.choose_spec (Classical.choose_spec (hst a)))
  have hsp := fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hst a)))
  have hO : ∀ a, OutL m o a.1.2.2.2 (l a) (nx a).1.2.2.2 := fun a => (hsp a).1
  have hev : ∀ a, L.events (l a) = (W a, none) := fun a => (hsp a).2.1
  have hV : ∀ a {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K' : exc ⊕ dvalue → CFGtop T,
      OutToP (tv F a.1.2.2.1 K) (W a) (tv F (nx a).1.2.2.1 K') := fun a => (hsp a).2.2
  let a0 : β := ⟨(μ, x, cv, cl), h⟩
  obtain ⟨s, hs, rfl⟩ := restL_eq_div (fun a : β => a.1.2.2.2) nx l (callInduct_declFix m) (declFix_call m) hO a0
  refine ⟨_, hs, streamOut_Lim_ok nx l W hev a0, fun {T} K k => ?_⟩
  let Ks : Nat → (exc ⊕ dvalue → CFGtop T) := fun i =>
    Nat.rec K (fun j Kj => Classical.choose (hV (orb nx a0 j) Kj)) i
  have hT : ∀ i, OutToP (ITree.bind (tv F (orb nx a0 i).1.2.2.1 (Ks i)) k) (W (orb nx a0 i))
      (ITree.bind (tv F (orb nx a0 (i + 1)).1.2.2.1 (Ks (i + 1))) k) := fun i => by
    rw [orb_succ']
    exact (Classical.choose_spec (hV (orb nx a0 i) (Ks i))).bind_left k
  obtain ⟨ws, hObs, h1, h2⟩ := ObsV_div_of_chain _ _ hT
  exact ⟨_, hObs, sameLimit_Lim nx l W hev a0 ws h1 h2⟩


end G3

section G3use'
open Equiv.Whole.GlueF1 (tv restL)

/-- **`NoEndF4'Stmt`**: a pair that never ends, of a relation stepping
by `StepF4'`, diverges on both sides with the same output; no condition on the oracle. -/
theorem noEndF4'_div : NoEndF4'Stmt :=
  by
  intro q F m o R P hR hPs hPx μ x cv cl h
  exact G3.noEndF4'_div' hR hPs hPx h

/-! ## Rule 6 -/

/-- **Rule 6, instance side**: `noEndF4'_div` gives back `GlueF4.noEndF4_div` (`GlueF4.lean:2929`),
the form every F4 consumer uses: under `hLo` a `StepF4` relation steps by `StepF4'`. So the new
statement is not vacuous and no weaker than the old at the old oracles. -/
theorem noEndF4_div_of_noEndF4'_div {q : mcfg dtyp} {F : FTab} {m : Module} {o : Orc}
    {R : MemMap → VPos → SegV → SegL → Prop} {P : VPos → Prop}
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl)
    (hPs : ∀ {a b}, P a → VSteps4 q F a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ ExcusedV4 q F a cv)
    (hLo : ∀ cl, ¬ ExcusedL4 o cl)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF4 q F m o R P μ x cv cl) :
    ∃ s : Str Event, restL m o cl = .div s ∧ (∀ i, ∃ w, L.streamOut s i = .ok w) ∧
      ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (k : FusedS × T → V.Tree),
        ∃ c, ObsV (ITree.bind (tv F cv K) k) (.div c) ∧ Out.SameLimit c (L.streamOut s) :=
  noEndF4'_div (fun μ x cv cl hr => Equiv.Whole.CallSimRunF4.stepF4'_of_stepF4 (hR μ x cv cl hr) (hLo cl)) hPs hPx h

/-- **Rule 6, mutation side**: the old premise `hLo` fails at a `LibOk'` oracle. At D-0047's
`orcEnv1`, which is `LibOk'`, `ExcusedL4` holds of every segment
(`LibOkExactF4Stmt.excusedL4_libOk'`), so `noEndF4_div` proves nothing there, and
`noEndF4'_div` is the form `assemblyF4'` needs. -/
theorem not_hLo_libOk' (cl : SegL) :
    ∃ o, LibOk' Equiv.Differences.D0047.prog "D-0047.ll" o ∧ ¬ ∀ cl, ¬ ExcusedL4 o cl :=
  let ⟨o, ho, hx⟩ := Equiv.Whole.LibOkExactF4Stmt.excusedL4_libOk'
  ⟨o, ho, fun h => h cl (hx cl)⟩

end G3use'

end Equiv.Whole.GlueF4
