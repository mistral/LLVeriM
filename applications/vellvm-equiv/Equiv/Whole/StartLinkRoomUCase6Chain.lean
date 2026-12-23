import Equiv.Whole.StartLinkRoomUCase6
import Equiv.Whole.StartLinkRoomUChain

/-!
# Case 6: `ChainStep6_4` from the arms

The instance of `StartLinkRoomUCase6.chainStep6_gen` / `retOfCallDecl_of_arms` at the
skeleton (`StartLinkRoomUChain`): `Call := CallF4c`, `Stk := StackF4`, `RetC := RetF4`,
`Ctx := ChainCtx4` (independent of `μ`).

* `midF4R_iff`: the skeleton's `MidF4R` is the arms' `MidF4RL` (existentials regrouped).
* `chainAt4_to6` / `chainAt6_to4`: `ChainAt4` is `ChainAt6G` at the case-6 configurations (the env
  arm's pending-malloc pin is `Fresh`).
* `callF4c_decl_link`, `stackF4_env`: the decl link of `CallF4c` and the bottom of `StackF4`.
* `chainStep6_4_of_arm`: `ChainStep6_4` from `DeclResumeArm4 (fun _ => True)`, which
  `declResumeArm4_all` gives from the puts/putchar arm and the malloc/free arm. No other premise.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUCase6

open Equiv.Whole.StartLinkRoomUChain
open Equiv.Whole.ArgvStrEq (Link EnvPending envOf)
open Equiv.Whole (ReachL)
open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.StartLinkRoomUDecl (MidF4RL DeclResumeArm4)
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The skeleton's `MidF4R` is `MidF4RL`** (the block/suffix witnesses regrouped). -/
theorem midF4R_iff {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {lb : Label} {isp : List Inst} {ρ : Env} {s : St} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} :
    MidF4R p ws m F genv o lb isp ρ s μ x cv cl ↔ MidF4RL p ws m F genv o lb isp ρ s μ x cv cl := by
  constructor
  · rintro ⟨hS, d, w, b, isr, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hS, d, w, h1, h2, h3, h4, ⟨b, isr, h5⟩, h6, h7⟩
  · rintro ⟨hS, d, w, h1, h2, h3, h4, ⟨b, isr, h5⟩, h6, h7⟩
    exact ⟨hS, d, w, b, isr, h1, h2, h3, h4, h5, h6, h7⟩

section Inst

variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module) (F : FTab) (genv : rmap dvalue)
  (o : Orc)

/-- `ChainAt4` at a case-6 configuration is `ChainAt6G` at the skeleton's clauses. -/
theorem chainAt4_to6 {μ : MemMap} {x : VPos} {lk : Link} {y : MCfg}
    (hK : Equiv.Whole.ArgvStrEq.ChainCase6 y) (h : ChainAt4 p ws m F genv o μ x lk y) :
    ChainAt6G m o (CallF4c p ws m F genv o) (StackF4 p ws m F genv o) (RetF4 p ws m F genv o)
      μ x lk y := by
  obtain ⟨yc, ys⟩ := y
  rcases hK with ⟨c, st, d, h1, -⟩ | ⟨e, st, h1⟩ | ⟨r, e, st, h1⟩ <;> dsimp only at h1 <;> subst h1
  · exact h
  · rcases h with ⟨c, s0, l, d, sv, sl, dt, fc, hc, hlk, hcall, hP, hF, hst⟩ | h
    · exact .inl ⟨c, s0, l, d, sv, sl, dt, fc, hlk, hcall, ⟨hc, hP, hF⟩, hst⟩
    · exact .inr h
  · exact h

/-- `ChainAt6G` at the skeleton's clauses gives `ChainAt4`. -/
theorem chainAt6_to4 {μ : MemMap} {x : VPos} {lk : Link} {y : MCfg}
    (h : ChainAt6G m o (CallF4c p ws m F genv o) (StackF4 p ws m F genv o) (RetF4 p ws m F genv o)
      μ x lk y) : ChainAt4 p ws m F genv o μ x lk y := by
  obtain ⟨yc, ys⟩ := y
  cases yc with
  | exec fr st =>
    cases fr with
    | fn fr => exact h.elim
    | env e =>
      rcases h with ⟨c, s0, l, d, sv, sl, dt, fc, hlk, hcall, ⟨hc, hP, hF⟩, hst⟩ | h
      · exact .inl ⟨c, s0, l, d, sv, sl, dt, fc, hc, hlk, hcall, hP, hF, hst⟩
      · exact .inr h
  | call c st => exact h
  | ret r st => exact h

/-- **`CallF4c`'s decl link.** -/
theorem callF4c_decl_link {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget} {s : St}
    {d : DeclId} (h : CallF4c p ws m F genv o μ x lk c s) (hc : c.code = .decl d) :
    ∃ sv sl dt fc, lk = .decl c s sv sl dt fc := by
  unfold CallF4c at h; rw [hc] at h
  obtain ⟨sv, sl, dt, fc, hlk, -⟩ := h
  exact ⟨sv, sl, dt, fc, hlk⟩

/-- **`CallF4c` at a declaration** is `CallF4DeclG` (`MidF4R` read as `MidF4RL`). -/
theorem callF4c_declG {μ : MemMap} {x : VPos} {lk : Link} {c : CallTarget} {s : St} {d : DeclId}
    (hc : c.code = .decl d) (h : CallF4c p ws m F genv o μ x lk c s) :
    CallF4DeclG p ws m F genv o μ x lk c s d := by
  unfold CallF4c at h; rw [hc] at h
  obtain ⟨sv, sl, dt, fc, hlk, cv, cl, isp, c', h1, h2, h3, h4, h5, h6, h7, h8, hM⟩ := h
  exact ⟨sv, sl, dt, fc, hlk, cv, cl, isp, c', h1, h2, h3, h4, h5, h6, h7, h8, midF4R_iff.1 hM⟩

/-- **An env frame on `StackF4` is the bottom**, in exit processing. -/
theorem stackF4_env {μ : MemMap} {x : VPos} {lk : Link} {e : EnvFrame} {st : List CallFrame}
    (h : StackF4 p ws m F genv o μ x lk (.env e :: st)) : st = [] ∧ e.exit.isSome = true := by
  cases h with
  | bottom he => exact ⟨rfl, he⟩

/-- **`RetF4DeclG` over `MidF4RL` is `RetF4` at the decl link.** -/
theorem retF4_of_declG {μ : MemMap} {x : VPos} {c : CallTarget} {s0 : St}
    {sv : Vellvm.Semantics.InterpretationStack.FusedS} {sl : St}
    {dt : Vellvm.Syntax.DynamicTypes.dtyp} {fc : FnFrame} {r : Ret} {s : St}
    (h : RetF4DeclG (MidF4RL p ws m F genv o) o μ x sv sl dt fc r s) :
    RetF4 p ws m F genv o μ x (.decl c s0 sv sl dt fc) r s := by
  obtain ⟨w, hr, hpw, cv', cl', isp, c', h1, h2, hM, h3, h4, h5⟩ := h
  exact ⟨w, hr, hpw, cv', cl', isp, c', h1, h2, midF4R_iff.2 hM, h3, h4, h5⟩

end Inst

/-- **Case 6 of `ChainF4`** (`ChainStep6_4`) from the resume arm at every declaration
(`declResumeArm4_all` of the puts/putchar and malloc/free arms). -/
theorem chainStep6_4_of_arm (hA4 : DeclResumeArm4 fun _ => True) : ChainStep6_4 := by
  intro p ws m lm file f args o F genv hS oU hL y y' l' hy hC _ hK hst
  have hH := hS.1
  have hdb : Equiv.Corr.DeclsBuiltin m := StartLinkRoomUDecl.declsBuiltin_of_hyp hH
  have hs : y.2.atexit.handlers = [] :=
    UBFreeOracleIndepAEnvFacts.handlers_of_reach
      (StartLinkRoomUChain.inSetting_of_hyp hH hS.2.1 hL) hy
  obtain ⟨μ, x, lk, hctx, hat⟩ := hC
  have hR : RetOfCallDeclG m oU (CallF4c p ws m F genv oU) (StackF4 p ws m F genv oU)
      (RetF4 p ws m F genv oU) (fun _ => ChainCtx4 p ws m) :=
    retOfCallDecl_of_arms hA4 hH hS.2.1 hL hS.2.2.1 _ _ _ _
      (fun _ _ _ _ _ _ hc h => callF4c_declG p ws m F genv oU hc h)
      (fun _ _ _ _ _ _ _ _ _ _ h => retF4_of_declG p ws m F genv oU h)
      (fun μ μ' x x' lk st h hle hVS hcl hlog =>
        stackMove4 p ws m F genv oU μ μ' x x' lk st h hle hVS hcl hlog)
      (fun _ _ _ _ _ _ _ _ _ h _ _ => h)
  obtain ⟨μ', x', lk', hctx', hat'⟩ :=
    chainStep6_gen m oU (CallF4c p ws m F genv oU) (StackF4 p ws m F genv oU)
      (RetF4 p ws m F genv oU) (fun _ => ChainCtx4 p ws m) hdb
      (fun _ _ _ _ _ _ h hc => callF4c_decl_link p ws m F genv oU h hc) hR
      (fun _ _ _ _ _ h => stackF4_env p ws m F genv oU h) hs hK hctx
      (chainAt4_to6 p ws m F genv oU hK hat) hst
  exact ⟨μ', x', lk', hctx', chainAt6_to4 p ws m F genv oU hat'⟩

end Equiv.Whole.StartLinkRoomUCase6
