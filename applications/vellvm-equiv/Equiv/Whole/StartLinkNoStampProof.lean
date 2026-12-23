import Equiv.Whole.StartLinkNoStamp
import Equiv.Whole.UBFreeOracleIndepAEnvAvoidProof
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.UBFreeOracleIndepAEnvFacts

/-! # startlink (c4): `noStamp_reach4_stmt`, the proof

The proof of `StartLinkNoStamp.noStamp_reach4_stmt` is by induction on `ReachL`, in the six cases
of `UBFreeOracleIndepAEnvAvoid.envAvoidAt_of_reach`.

**The invariant** `NSAt` is stronger than `NoStamp`: every value the configuration holds (call
arguments, registers, pending call arguments, environment frame arguments and held results, a
returning result) satisfies `VAvoid []`, i.e. it contains no `PPtr.noprov` at all; every function
frame has empty `calleeLate`; and there is no exit handler. `VAvoid [] v` gives `Val.noStamp v`
(`noStamp_of_vAvoid_nil`). Unlike `EnvAvoidAt`, the invariant has no `@main` `argv` exemption: at
`A = []` the `argv` pointer `.ptr (.val arr)` avoids `A` too.

**The setting** `NSSetting` is the statement's premises (`InF4 p`, `CorrP p m`, `startL`). It is
weaker than `UBFreeOracleIndepAReach.InSetting`: no `scalarParamsD`, `FileOk`, `ArgcFileOk` or
`LibOk`. So the module is not known to satisfy `InF4L` (whose `sigL4?` asks for scalar parameters
of every non-`main` definition), only `InF4B`: F4 bodies (`bodyL4? false`) and non-variadic
definitions (`inF4B_of`). The step lemmas of the `EnvAvoid` proof that read the setting are re-proved
here from `InF4B`.

`noStamp_reach4_of_cases` proves the statement from the six case Props. The cases are proved in
`StartLinkNoStampFnStep` and `StartLinkNoStampRest`, and the theorem is
`StartLinkNoStampProof.noStamp_reach4` in `StartLinkNoStampRest`.
-/

namespace Equiv.Whole.StartLinkNoStampProof

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok)
open Equiv.Whole.StartLinkOptnone (NoStamp Val.noStamp cfgVals)

set_option autoImplicit false

/-! ## The module facts: `InF4B` -/

/-- **The F4 facts of the module that the statement's premises give**: F4 bodies, and no variadic
definition. (`InF4L` also asks for `sigL4?`, which needs `scalarParamsD`.) -/
def InF4B (m : Module) : Prop :=
  Equiv.Corr.bodyL4? false m = true ∧ ∀ fn ∈ m.funcs, fn.ty.varargs = false

section Sig
open Vellvm.Syntax.LLVMAst
open Equiv.Fragment (defs defNames isMain mainProtoOk)

/-- An F4 program's definitions are not variadic (`sig4_of` without `scalarParamsD`). -/
theorem varargs_of {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (h : Equiv.Corr.ProtoRel p m) : ∀ fn ∈ m.funcs, fn.ty.varargs = false := by
  unfold Equiv.Fragment.InF4 Equiv.FragX.f4? Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  intro fn hfn
  obtain ⟨d, hdz⟩ := Equiv.Corr.mem_zip_right hlen' (Array.mem_toList_iff.2 hfn)
  have hd := (List.of_mem_zip hdz).1
  obtain ⟨-, r, ps, va, hty, hva, -, -⟩ := hz _ hdz
  obtain ⟨hmain, hother⟩ := Equiv.Corr.defX4_proto (hdefs d hd)
  rw [← hva]
  cases hm : isMain d.df_prototype.dc_name
  · have := hother hm
    rw [hty] at this
    cases va
    · rfl
    · exact absurd this (by simp [Equiv.FragX.protoX])
  · have := hmain hm
    rw [hty] at this
    cases va
    · rfl
    · exfalso; revert this; unfold mainProtoOk; split <;> simp_all

end Sig

/-- **`InF4B` from the statement's premises.** -/
theorem inF4B_of {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : InF4B m :=
  ⟨Equiv.Corr.bodyF4L_of_corr hc.1 (Equiv.Corr.lower_F4 p hp), varargs_of hp hc.2⟩

/-! ## `VAvoid []` gives `noStamp` -/

/-- A value that avoids `[]` holds no `noprov` pointer, so no stamp. -/
theorem noStamp_of_vAvoid_nil {v : Val} (h : VAvoid [] v) : Val.noStamp v = true := by
  induction h with
  | int => simp [Val.noStamp]
  | ptr p hp =>
    cases p with
    | val => simp [Val.noStamp]
    | poison => simp [Val.noStamp]
    | noprov a r s st => exact absurd rfl (hp.2 a r s st)
  | byte => simp [Val.noStamp]
  | vec vs _ ih =>
    simp only [Val.noStamp, List.all_eq_true]
    exact fun ⟨v, hv⟩ _ => ih v hv
  | agg vs _ ih =>
    simp only [Val.noStamp, List.all_eq_true]
    exact fun ⟨v, hv⟩ _ => ih v hv
  | unit => simp [Val.noStamp]

/-! ## The invariant -/

/-- **A function frame**: its registers and pending call arguments avoid `[]`, and it makes no
late claims (`calleeLate = {}`, so `calleeLate.retd = []`). -/
def FnNS (fr : FnFrame) : Prop :=
  (∀ v ∈ fr.env.toList, VAvoid [] v) ∧ (∀ v ∈ fr.callArgs, VAvoid [] v) ∧ fr.calleeLate = {}

/-- **A machine frame**: a function frame is `FnNS`; an environment frame's arguments and held
result avoid `[]`. -/
def CFNS : CallFrame → Prop
  | .fn fr => FnNS fr
  | .env e => (∀ v ∈ e.args, VAvoid [] v) ∧ ∀ v, e.exit = some (.ret v) → VAvoid [] v

/-- **The machine part**. -/
def MNS : MState CallTarget CallFrame Ret → Prop
  | .call c st => (∀ v ∈ c.args, VAvoid [] v) ∧ ∀ fr ∈ st, CFNS fr
  | .exec fr st => CFNS fr ∧ ∀ fr' ∈ st, CFNS fr'
  | .ret r st => RetAvoid [] r ∧ ∀ fr ∈ st, CFNS fr

/-- **The invariant**: the machine part, and no exit handler. -/
def NSAt (x : MCfg) : Prop := MNS x.1 ∧ x.2.atexit.handlers = []

theorem frameVals_of {fr : CallFrame} (h : CFNS fr) :
    ∀ v ∈ cfgVals.frameVals fr, VAvoid [] v := by
  intro v hv
  cases fr with
  | fn f =>
    obtain ⟨he, hc, hl⟩ := h
    simp only [cfgVals.frameVals, hl, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact he v hv
    · exact hc v hv
    · simp at hv
  | env e => exact h.1 v hv

theorem stackVals_of {st : List CallFrame} (h : ∀ fr ∈ st, CFNS fr) :
    ∀ v ∈ st.flatMap cfgVals.frameVals, VAvoid [] v := by
  intro v hv
  obtain ⟨fr, hfr, hv⟩ := List.mem_flatMap.mp hv
  exact frameVals_of (h fr hfr) v hv

/-- **`NSAt` gives `NoStamp`.** -/
theorem noStamp_of_ns {x : MCfg} (h : NSAt x) : NoStamp x := by
  obtain ⟨mc, s⟩ := x
  obtain ⟨hM, hh⟩ := h
  refine ⟨fun v hv => noStamp_of_vAvoid_nil ?_, fun hd hd' => by simp_all⟩
  match mc, hM, hv with
  | .call c st, ⟨ha, hs⟩, hv =>
    simp only [cfgVals, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ha v hv
    · exact stackVals_of hs v hv
  | .exec fr st, ⟨hf, hs⟩, hv =>
    simp only [cfgVals, List.mem_append] at hv
    rcases hv with hv | hv
    · exact frameVals_of hf v hv
    · exact stackVals_of hs v hv
  | .ret r st, ⟨hr, hs⟩, hv =>
    simp only [cfgVals, List.mem_cons] at hv
    rcases hv with rfl | hv
    · cases r with
      | ret v => exact hr
      | unwind v => exact hr
    · exact stackVals_of hs v hv

/-! ## The setting and the cases -/

/-- **The statement's premises** for the run of `f` with `args` of `m`. -/
def NSSetting (m : Module) (f : FnId) (args : M (List Val)) : Prop :=
  ∃ p file, Equiv.Fragment.InF4 p ∧ Equiv.Corr.CorrP p m ∧ startL m file = some (f, args)

/-- **The set-up**. -/
def StartCase : Prop :=
  ∀ m f args o, NSSetting m f args →
    ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      NSAt (.call c rootStack, s)

/-- **A call starts** (`init`). -/
def InitCase : Prop :=
  ∀ m f args o, NSSetting m f args →
    ∀ c st s, ReachL m f args o (.call c st, s) → NSAt (.call c st, s) →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s') →
        NSAt (.exec fr st, s')

/-- **A defined function's frame steps** (`fnStep`). -/
def FnStepCase : Prop :=
  ∀ m f args o, NSSetting m f args →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → NSAt (.exec (.fn fr) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → NSAt (x', s')

/-- **An environment frame steps** (`envStep`). -/
def EnvStepCase : Prop :=
  ∀ m f args o, NSSetting m f args →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → NSAt (.exec (.env e) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → NSAt (x', s')

/-- **A result comes back to a defined function's frame** (`fnResume`). -/
def FnResumeCase : Prop :=
  ∀ m f args o, NSSetting m f args →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) → NSAt (.ret r (.fn fr :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → NSAt (x', s')

/-- **A result comes back to an environment frame** (`EnvFrame.resume`). -/
def EnvResumeCase : Prop :=
  ∀ m f args o, NSSetting m f args →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) → NSAt (.ret r (.env e :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → NSAt (x', s')

/-! ## The assembly -/

/-- **`NSAt` at every reached configuration**, from the six cases. -/
theorem ns_of_reach (hS : StartCase) (hI : InitCase) (hF : FnStepCase) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) {m : Module} {f : FnId} {args : M (List Val)}
    {o : Orc} (hC : NSSetting m f args) {x : MCfg} (hx : ReachL m f args o x) : NSAt x := by
  induction hx with
  | start h => exact hS m f args o hC _ _ _ h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h
    match c, hx, ih, h with
    | .call cc st, hx, ih, h =>
      obtain ⟨fr, h1, h2⟩ := run_map_ok h
      cases h2
      exact hI m f args o hC cc st s hx ih l fr s' h1
    | .exec (.fn fr) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hF m f args o hC fr st s hx ih l y s' h1 c' h2
    | .exec (.env e) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hE m f args o hC e st s hx ih l y s' h1 c' h2
    | .ret r [], hx, ih, h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hR m f args o hC r fr st s hx ih l y s' h1 c' h2
    | .ret r (.env e :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hER m f args o hC r e st s hx ih l y s' h1 c' h2

/-- **`noStamp_reach4_stmt` from the six cases.** -/
theorem noStamp_reach4_of_cases (hS : StartCase) (hI : InitCase) (hF : FnStepCase)
    (hE : EnvStepCase) (hR : FnResumeCase) (hER : EnvResumeCase) :
    StartLinkNoStamp.noStamp_reach4_stmt :=
  fun p _ file _ _ hp hc hst _ _ hx =>
    noStamp_of_ns (ns_of_reach hS hI hF hE hR hER ⟨p, file, hp, hc, hst⟩ hx)

end Equiv.Whole.StartLinkNoStampProof
