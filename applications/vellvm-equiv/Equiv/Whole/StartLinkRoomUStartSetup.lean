import Equiv.Whole.StartLinkRoomUChainStart
import Equiv.Whole.F4
import Equiv.Whole.WalkPin4Call

/-!
# `StartSetup4`, the unlinked set-up inverted

Piece of `ChainStart4` (StartLinkRoomUChainStart.lean:41):
`startSetup4 : StartSetup4`. From `ChainSetting4`'s `Hyp`:

* `entry_of_F4` (`InF4`, `CorrP`, `lower_F4`) gives `main`'s index `f'`, its function `fn` and its
  shape, `i32 main()` (A) or `i32 main(i32, ptr)` (B);
* `startL_main0` / `startL_argv` against `Hyp.start` identify `f = f'` and the arguments: `pure []`
  (A) or `argcArgsL file` (B);
* A: `mainSetupG`'s run splits (`run_bind_inv`) into `initModule`'s run and `pure`;
* B: `ArgcFileOk` gives `file = "todo"`, and `mainSetupG m f (argcArgsL file)` is
  `mainSetupL m f file` by `rfl`.

No premise beyond `StartSetup4`'s own; the oracle `oU` and `LibOk` are not used.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUChain

open Equiv.Whole (mainSetupG mainIdx startL)

/-- Shape A's set-up run is `initModule`'s run. -/
theorem setupA_run {m : Module} {f : FnId} {o : Orc} {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f (pure []) : M CallTarget).run o St.init = .ret l (.ok c, s)) :
    c = ⟨.fn f, [], [], {}⟩ ∧
      (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
        .ret l (.ok (), s) := by
  letI : Who := Who.main
  unfold mainSetupG at h
  obtain ⟨u, s1, l1, l2, h1, h2, hl⟩ := Equiv.Whole.WalkPin4Call.run_bind_inv h
  obtain ⟨vs, s2, l3, l4, h3, h4, hl2⟩ := Equiv.Whole.WalkPin4Call.run_bind_inv h2
  rw [SemM.run_pure] at h3 h4
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h3 h4
  obtain ⟨rfl, rfl, rfl⟩ := h3
  obtain ⟨rfl, rfl, rfl⟩ := h4
  cases u
  subst hl hl2
  refine ⟨rfl, ?_⟩
  simp only [List.append_nil]
  exact h1

/-- **`StartSetup4`**: the unlinked set-up at any oracle, inverted by `main`'s shape. -/
theorem startSetup4 : StartSetup4 := by
  intro p ws m lm file f args o F genv hSet oU _ l c s hs
  obtain ⟨hH, hA, -⟩ := hSet
  obtain ⟨df, f', fn, -, -, -, -, -, -, -, -, -, hmi, hfn, -, -, hcase⟩ :=
    Equiv.Whole.entry_of_F4 p m hH.inF4 hH.corr (Equiv.Corr.lower_F4 p hH.inF4)
  rcases hcase with ⟨-, hty, -⟩ | ⟨-, hty, -⟩
  · have hst := (Equiv.Whole.Glue.startL_main0 (file := file) hmi hfn hty).symm.trans hH.start
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
    obtain ⟨hc, hi⟩ := setupA_run hs
    exact ⟨fn, hmi, hfn, Or.inl ⟨hty, hc, hi⟩⟩
  · have hst := (Equiv.Whole.Glue.startL_argv (file := file) hmi hfn hty).symm.trans hH.start
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
    exact ⟨fn, hmi, hfn, Or.inr ⟨hty, hA _ fn hmi hfn hty, hs⟩⟩

end Equiv.Whole.StartLinkRoomUChain
