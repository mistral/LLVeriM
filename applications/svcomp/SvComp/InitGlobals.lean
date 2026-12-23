import SvComp.Logic
import SvComp.OverflowLogic
import SvComp.BigStepTotal
import LLVM2Lean.IR.Gpu.Globals

/-!
# SV-COMP bridges for modules with global variables

`LLVM2Lean.IR.Own.InitGlobals` (`init_globals_of_wf`, `InitGlobals`, `globalsInitOK`) and
`LLVM2Lean.IR.Own.Globals` (`InitGlobals.ownArr`, `InitGlobals.ownSlotI`, `InitGlobals.ownOut`,
`InitGlobals.accessOK_read`, `InitGlobals.accessOK_write`, `own_sep_globalArr`) prove generic
module initialisation and give ownership and access guards for each global block.

This module connects those theorems to `SvComp`:
- `admit_wf` and `init_globals`: obtain `TST (· = St.init) (IR.initModule m) (fun _ s => InitGlobals m s)`
  directly from `admitModule cfg m = .ok main` without re-proving `m.wf = .ok ()`;
- `body_const_global`: body-walk form (`LTriple.bodySpec0`) of `ltripleL_const_global` for
  evaluating `@g` to `globalPtr g`;
- `_own` entry bridges (`bigStepSafe_of_ltripleL_own`, `ltripleL_main_of_body_own`,
  `ltripleL_main_of_body_ov_own`, `bigStepTerminates_of_ltripleL_own`): connect a `main` contract
  owning initial global resources `F` to `BigStepSafe` and `BigStepTerminates`.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-- Every admitted module passes `m.wf = .ok ()`. -/
theorem admit_wf {cfg : Config} {m : Module} {main : FnId} (h : admitModule cfg m = .ok main) :
    m.wf = .ok () := by
  unfold admitModule at h
  cases hw : m.wf with
  | ok u => cases u; rfl
  | error e => simp [hw, bind, Except.bind] at h

/-- **Generic module initialisation from admission**: reuses `hadm : admitModule cfg m = .ok main`
(already required by `BigStepSafe` / `BigStepTerminates`) so `m.wf = .ok ()` is not re-proved. -/
theorem init_globals {cfg : Config} {m : Module} {main : FnId}
    (hadm : admitModule cfg m = .ok main) (hok : globalsInitOK m = true)
    (hT : m.target = .x86 := by rfl) :
    TST (· = St.init) (IR.initModule m) (fun _ s => InitGlobals m s) :=
  init_globals_of_wf (admit_wf hadm) hok (Module.launchOnly_x86 (admit_wf hadm) hT)

section Own
open FVM.Memory MemModel MProp LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

/-- **`@g` in body mode (`llvm_bwalk`)**: evaluates `Const.global g` to `globalPtr g` from any
state fact `Φ` implying `s.addrs.globals[g]? = some (globalPtr g)`, ready for `LTriple.bodySpec0`. -/
theorem body_const_global (g : Nat) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → s.addrs.globals[g]? = some (globalPtr g)) (D : DivPost Event) (F : LProp) :
    LTriple stL (Const.eval (.global g) : M Val) (fun _ s _ r => (Φ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = .ptr (.val (globalPtr g)) ∧ Φ s) ∧ F r)
      (fun _ _ _ _ => False) D :=
  (ltripleL_const_global g (globalPtr g) Φ hΦ F (fun _ _ _ _ => False) D).pre
    fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨h, hr⟩

/-! ## Entry bridges for `main` contracts owning initial globals -/

/-- **The big-step obligation of a safety task from a native contract on `main` owning `F`**,
allowing any error postcondition `QE` that rules out bad outcomes (`e.isBad = false`, so `oom` is
permitted without needing an `AliveG` bound on partial-correctness tasks). -/
theorem bigStepSafe_of_ltripleL_own {cfg : Config} {m : Module} {main : FnId} {I : St → Prop}
    {F : LProp} {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    (hadm : admitModule cfg m = .ok main)
    (hinit : TST (· = St.init) (IR.initModule m) (fun _ => I))
    (hF : ∀ s, I s → own F s.mem)
    (hE : ∀ e s hi r, QE e s hi r → e.isBad = false)
    (hc : LTriple stL (call cfg m ⟨.fn main, [], [], {}⟩ : M Ret) (fun _ s _ r => I s ∧ F r)
      (fun _ _ _ _ _ => True) QE DivPost.partial) :
    BigStepSafe cfg m main (fun s => I s ∧ s.mem.Wf) :=
  ⟨hadm, init_wf hinit, triple_of_ltripleL hc
    (fun _ s _ ⟨hI, hW⟩ => ⟨hW, own_mono (fun _ hr => ⟨hI, hr⟩) (hF s hI)⟩)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ e s' hi' _ ho => own_elim ho fun _ hr => hE e s' hi' _ hr)⟩

/-- **`ltripleL_main_of_body` with an arbitrary owned precondition `F`** (e.g., global slots or
constant arrays owned from `InitGlobals`), requiring only `f ∉ s.active` (`ltripleL_init_of_body_nil`). -/
theorem ltripleL_main_of_body_own {cfg : Config} (hov : Unobserved cfg) {m : Module} {f : FnId}
    {fn : Func} (hf : m.funcs[f]? = some fn) (hok : entryOKr semCfg fn [] {} = true)
    (hu : Unmonitored cfg m ⟨.fn f, [], [], {}⟩)
    (hr : rootsNeeded semCfg fn {} [] = false) {A : St → Prop} (hA : ∀ s, A s → f ∉ s.active)
    {F : LProp} {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody semCfg m (call cfg m) f fn) (0, #[]))
      (fun _ s _ r => s = enterSt semCfg f (fn.attrs.meet {}) s₀ ∧ F r) Q QE D) :
    LTriple stL (call cfg m ⟨.fn f, [], [], {}⟩ : M Ret) (fun _ s _ r => A s ∧ F r) Q QE D := by
  rw [call, callBig_unfold, init_iter_adapter hov _ hf [] [] {} hu]
  exact ltripleL_init_of_body_nil _ hf hok hr (fun s hs => ⟨hA s hs, trivial⟩) hbody

/-- **`ltripleL_main_of_body_ov` with an arbitrary owned precondition `F`** (for `no-overflow`
tasks with globals), requiring only `f ∉ s.active`. -/
theorem ltripleL_main_of_body_ov_own {m : Module} {f : FnId} {fn : Func} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr semCfg fn [] {} = true)
    (hr : rootsNeeded semCfg fn {} [] = false) {A : St → Prop} (hA : ∀ s, A s → f ∉ s.active)
    {F : LProp} {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBodyOv semCfg m (call ovConfig m) f fn) (0, #[]))
      (fun _ s _ r => s = enterSt semCfg f (fn.attrs.meet {}) s₀ ∧ F r) Q QE D) :
    LTriple stL (call ovConfig m ⟨.fn f, [], [], {}⟩ : M Ret) (fun _ s _ r => A s ∧ F r) Q QE D :=
  ltripleL_call_of_body_ov hf hok (fun s hs => entryFacts_nil (hA s hs) trivial) fun s₀ hs₀ => by
    rw [enterR_of_unrooted s₀ hr]; exact hbody s₀ hs₀

/-- **The big-step obligation of a termination task from a native contract on `main` owning `F`**. -/
theorem bigStepTerminates_of_ltripleL_own {m : Module} {main : FnId} {I : St → Prop} {F : LProp}
    (hadm : admitModule termConfig m = .ok main)
    (hinit : TST (· = St.init) (IR.initModule m) (fun _ => I))
    (hF : ∀ s, I s → own F s.mem)
    (hc : LTriple stL (call termConfig m ⟨.fn main, [], [], {}⟩ : M Ret)
      (fun _ s _ r => I s ∧ F r) (fun _ _ _ _ _ => True) (fun _ _ _ _ => False) DivPost.total) :
    BigStepTerminates m main (fun s => I s ∧ s.mem.Wf) :=
  ⟨hadm, init_wf hinit, triple_of_ltripleL_pure (A := fun _ s _ => I s) (R := F)
    (B := fun _ _ _ _ => True) (hc.post fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ s _ ⟨hI, hW⟩ => ⟨hW, hI, hF s hI⟩) fun _ _ _ _ _ _ _ _ _ => trivial⟩

end Own

end SvComp
