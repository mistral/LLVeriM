import Equiv.Whole.UBFreeVCArgsSetup
import Equiv.Whole.Glue

/-!
# `VC` for `mainargs.ll` through `vc_of_call_args`

A real `argc`/`argv` program whose `VC` goes
through `vc_of_call_args`. `mainargs.ll` is `define i32 @main(i32 %argc, ptr %argv) { ret i32 %argc }`.

* `mainArgs_setup_QT`: the set-up (`initModule`, then `argc = 1` and `argvSetupL`) returns with no
  event at every oracle, in `MainArgsPre`: `argc = 1`, a live `argv` block, no active function and
  no exit handler (`QT.initModule_of_globals'`, `argvSetupL_QT`).
* `mainArgs_call_noUB`: from `MainArgsPre`, `main` returns, with no exit handler
  (`run_call_main_argv`: no argument is rooted, then the one block `ret i32 %argc`).
* `vc_mainArgs : VC mainArgsM "mainargs.ll"`.
-/

namespace Equiv.Whole.UBFreeVC
open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Sim.L

set_option autoImplicit false

/-- `main` is function `0` of `mainargs.ll`, of type `(i32, ptr) -> i32`. -/
theorem mainArgs_f0 : mainArgsM.funcs[0]? = some mainArgsM.funcs[0] := rfl
theorem mainArgs_idx : mainIdx mainArgsM = some 0 := by decide +kernel
theorem mainArgs_ty : mainArgsM.funcs[0].ty = ⟨[.int 32, .ptr], .int 32, false⟩ := by decide +kernel

theorem startL_mainArgs_eq : startL mainArgsM "mainargs.ll" =
    some (0, do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "mainargs.ll"]) :=
  Glue.startL_argv mainArgs_idx mainArgs_f0 mainArgs_ty

/-- The state `main` of `mainargs.ll` is called in: `argc = 1`, `argv` a live block. -/
def MainArgsPre (vs : List Val) : SemM.Assn St Event := fun _ s _ =>
  ∃ p, vs = [.int 32 (.val 1), .ptr (.val p)] ∧ s.active = [] ∧ s.atexit.handlers = [] ∧
    (s.mem.meta? p.blk).isSome = true

/-- `mainargs.ll`'s set-up returns, with no event, in `MainArgsPre`. -/
theorem mainArgs_setup_QT [Who] :
    QT InitInv ((initModule mainArgsM : M Unit) >>= fun _ =>
        (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL "mainargs.ll"] : M (List Val)))
      (fun vs s => MainArgsPre vs Orc.zero s []) := by
  refine (QT.initModule_of_globals' mainArgs_globals.1 mainArgs_globals.2 (fun s k h => h)
    (fun s c u l p mm h e => ?_) (fun s a h => h)).bind fun _ => ?_
  · refine ⟨h.1, h.2.1, ?_⟩
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
    intro r hr
    dsimp only [StG.setMem] at hr; rw [occupied_push] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.2.2 r hr
    · simp at hr; subst hr; rfl
  refine (argvSetupL_QT "mainargs.ll" (by decide +kernel)).bind fun v => ?_
  exact QT.pure _ fun s ⟨p, hv, h1, h2, h3, _⟩ => ⟨p, by subst hv; rfl, h1, h2, h3⟩


/-- `main`'s body is its terminator `ret i32 %argc`. -/
theorem mainArgs_body [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (a p : Val) :
    fnBody cfg mainArgsM call 0 mainArgsM.funcs[0] (0, #[a, p]) =
      termB cfg mainArgsM call 0 mainArgsM.funcs[0] #[a, p] (.ret (some (.loc 0))) := by
  rw [fnBody_insts (b := mainArgsM.funcs[0].blocks[0]) rfl]
  rfl

/-- **`main`'s call triple on `mainargs.ll`**: from `argc = 1` and a live `argv`, `main` returns,
with no exit handler, and no UB. -/
theorem mainArgs_call_noUB : ∀ vs, haveI : Who := Who.main
    Triple (Module.call {} mainArgsM ⟨.fn 0, vs, [], {}⟩ : M Ret) (MainArgsPre vs)
      (fun r _ s _ => (∃ v, r = .ret v) ∧ s.atexit.handlers = []) noUB := by
  intro vs
  letI : Who := Who.main
  refine ⟨fun o s hh ⟨p, hv, ha, hx, hm⟩ => ?_⟩
  subst hv
  have hc := run_call_main_argv (cfg := {}) (o := o) (s := s) mainArgs_f0 mainArgs_ty
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ha
    (by simp [FrameRoom]) hm
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (mainArgsM.funcs[0].attrs.meet {}) s).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  have hb := run_blockStep_ret (cfg := {}) (m := mainArgsM) (call := Module.call {} mainArgsM) (f := 0)
    (fn := mainArgsM.funcs[0]) (ρ := #[.int 32 (.val 1), .ptr (.val p)]) (op := .loc 0)
    (v := .int 32 (.val 1)) (o := o)
    (s := enterSt {} 0 (mainArgsM.funcs[0].attrs.meet {}) s)
    (s₁ := enterSt {} 0 (mainArgsM.funcs[0].attrs.meet {}) s) rfl
    (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  rw [← mainArgs_body] at hb
  rw [noUB, SemM.wp_eq, hc, run_runBM_ret hb]
  exact ⟨⟨_, rfl⟩, hx⟩


/-- `St.init` meets `InitInv`. -/
theorem initInv_init : InitInv St.init := ⟨rfl, rfl, fun r hr => by
  simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hr
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hr
  have : a = BlockMeta.null := by simpa [St.init, Mem.empty] using ha
  subst this; rfl⟩

/-- **Instance (rule 6): `VC` for an `argc`/`argv` program.** `mainargs.ll` (`i32 main(i32 %argc,
ptr %argv)`, `ret i32 %argc`) meets the verification condition through `vc_of_call_args`: its
set-up (`initModule`, then `argc = 1` and `argvSetupL`) returns with no event, and `main` returns. -/
theorem vc_mainArgs : VC mainArgsM "mainargs.ll" := by
  letI : Who := Who.main
  refine vc_of_call_args mainArgsM "mainargs.ll" 0 _ MainArgsPre startL_mainArgs_eq
    ⟨fun o s hh ⟨_, hs⟩ => ?_⟩ mainArgs_call_noUB
  subst hs
  obtain ⟨vs, s', hr, p, hv, ha, hx, hm⟩ := mainArgs_setup_QT o St.init initInv_init
  rw [noUB, SemM.wp_eq, hr]
  exact ⟨⟨p, hv, ha, hx, hm⟩, hx⟩

end Equiv.Whole.UBFreeVC
